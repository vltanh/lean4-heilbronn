module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmmmmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmppmStage0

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
   Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(406079167/500000000)⟩, ⟨areaIndex (3,4,9),false,(100615830907/200000000000)⟩, ⟨areaIndex (2,3,5),false,(189828497/200000000)⟩,
   ⟨areaIndex (2,3,4),false,(14816947/25000000)⟩, ⟨areaIndex (1,4,5),false,(710671/1000000)⟩, ⟨areaIndex (1,3,9),false,(174934498071/250000000000)⟩,
   ⟨areaIndex (1,3,5),false,(247437013/250000000)⟩, ⟨areaIndex (1,2,5),false,(771341/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,9),false,(786431/1000000)⟩, ⟨areaIndex (0,2,3),false,(875720577741/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(600585109883/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(374579965063/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(61860561/200000000)⟩, ⟨areaIndex (4,5,7),true,(35710679151/200000000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(10554737923/100000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(78603/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(814569/1000000)⟩, ⟨areaIndex (1,8,9),true,(2464085877/25000000000)⟩,
   ⟨areaIndex (1,4,9),true,(255282963/1000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(814569/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(427280620151/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(85851/500000)⟩,
   ⟨areaIndex (0,3,4),true,(169421336757/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(5599454259/12500000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (406079167/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (100615830907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (14816947/25000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (247437013/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (771341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (786431/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (61860561/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (35710679151/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,8,9) false true
      [((1),[10, 13]), ((-1),[1, 13]), ((-1),[11, 12]), ((1),[1, 11])] (2464085877/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (255282963/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (814569/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (427280620151/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (5599454259/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,3,4,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 1 4 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 8 2 3 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 9 1 3 4 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 2 0 3 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 4 0 3 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 3 0 4 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 3 4 5 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 5 2 4 7 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 4 9 0 2 3 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 8 0 2 3 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 9 1 2 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 9 2 3 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,3,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,3,5,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (3,4,7,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((879431/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (0,3,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (0,4,7) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,2,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,3,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,3,4) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,5,7) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨8,0,3,7,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 3 2 4 7 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 0 8 2 3 4 5

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 0 8 3 4 7 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 1 4 0 2 3 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 2 5 0 1 4 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 2 5 1 3 4 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 4 8 1 2 3 5

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,2,3,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,2,4,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,5,7,8)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (1,4,5,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def terms67 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation68 : Relation := .fan (0,2,3) 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨8,1,2,3,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨9,0,2,7,8⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨9,2,4,7,8⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 0 3 2 5 7 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 0 7 2 3 4 8

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 0 8 2 4 7 9

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 0 9 2 3 4 8

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 2 4 0 3 7 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 2 7 0 3 4 5

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 7 9 0 2 3 4

def clause85 : Clause := [(relation85.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hbox hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   clause67_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 46, 18],⟨areaIndex (0,7,9),false,(414431/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 28, 24],⟨areaIndex (3,5,7),false,(577143/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[21, 20, 17],⟨areaIndex (3,4,9),true,(291547/1000000)⟩⟩, .regular ⟨.polynomial 3,[58, 47, 57, 52, 13],⟨areaIndex (0,1,9),true,(10333/100000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 38, 57, 40, 16],⟨areaIndex (1,2,5),true,(67877/500000)⟩⟩, .regular ⟨.polynomial 5,[52, 32, 51, 33, 15],⟨areaIndex (3,5,7),true,(277751/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 32, 51, 34, 16],⟨areaIndex (3,5,8),true,(141209/1000000)⟩⟩, .regular ⟨.polynomial 7,[53, 32, 51, 34, 17],⟨areaIndex (3,7,9),true,(10333/100000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 5, 40, 28, 8],⟨areaIndex (1,3,4),true,(8109/25000)⟩⟩, .regular ⟨.polynomial 9,[4, 2, 43, 31, 11],⟨areaIndex (1,5,8),true,(10001/100000)⟩⟩,
   .regular ⟨.polynomial 10,[56, 25, 52, 2, 9],⟨areaIndex (3,4,7),true,(132171/1000000)⟩⟩, .regular ⟨.polynomial 11,[7, 36, 55, 46, 16],⟨areaIndex (0,2,9),true,(10597/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(10597/100000)⟩, ⟨areaIndex (3,4,7),true,(132171/1000000)⟩, ⟨areaIndex (1,5,8),true,(10001/100000)⟩,
   ⟨areaIndex (1,3,4),true,(8109/25000)⟩, ⟨areaIndex (3,7,9),true,(10333/100000)⟩, ⟨areaIndex (3,5,8),true,(141209/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(277751/1000000)⟩, ⟨areaIndex (1,2,5),true,(67877/500000)⟩, ⟨areaIndex (0,1,9),true,(10333/100000)⟩,
   ⟨areaIndex (3,4,9),true,(291547/1000000)⟩, ⟨areaIndex (3,5,7),false,(577143/1000000)⟩, ⟨areaIndex (0,7,9),false,(414431/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[0, 27, 52, 33, 11],⟨areaIndex (2,4,9),true,(119663/1000000)⟩⟩, .regular ⟨.polynomial 13,[57, 28, 53, 5, 14],⟨areaIndex (0,7,9),true,(43211/200000)⟩⟩,
   .regular ⟨.polynomial 14,[45, 58, 43, 62, 44, 59, 26],⟨areaIndex (4,8,9),true,(140133/1000000)⟩⟩, .regular ⟨.polynomial 15,[43, 52, 38, 60, 42, 53, 13],⟨areaIndex (0,2,8),true,(95601/500000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 2, 5, 12, 49, 56, 25],⟨areaIndex (1,4,7),true,(31401/200000)⟩⟩, .regular ⟨.polynomial 17,[63, 52, 9, 72, 3, 53, 26],⟨areaIndex (1,2,7),true,(121861/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[64, 49, 55, 9, 63, 1, 29],⟨areaIndex (3,7,8),true,(117741/1000000)⟩⟩, .regular ⟨.polynomial 19,[61, 44, 34, 70, 59, 46, 22],⟨areaIndex (0,7,9),true,(54931/250000)⟩⟩,
   .regular ⟨.polynomial 20,[37, 45, 35, 48, 36, 47, 23],⟨areaIndex (5,7,9),true,(204369/1000000)⟩⟩, .regular ⟨.polynomial 21,[36, 49, 42, 41, 8, 15, 21],⟨areaIndex (2,4,7),true,(144849/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[73, 37, 49, 62, 68, 9, 23],⟨areaIndex (0,2,7),true,(68411/250000)⟩⟩, .regular ⟨.polynomial 23,[74, 36, 48, 60, 11, 4, 32],⟨areaIndex (2,7,8),true,(27233/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(27233/250000)⟩, ⟨areaIndex (0,2,7),true,(68411/250000)⟩, ⟨areaIndex (2,4,7),true,(144849/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(204369/1000000)⟩, ⟨areaIndex (0,7,9),true,(54931/250000)⟩, ⟨areaIndex (3,7,8),true,(117741/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(121861/1000000)⟩, ⟨areaIndex (1,4,7),true,(31401/200000)⟩, ⟨areaIndex (0,2,8),true,(95601/500000)⟩,
   ⟨areaIndex (4,8,9),true,(140133/1000000)⟩, ⟨areaIndex (0,7,9),true,(43211/200000)⟩, ⟨areaIndex (2,4,9),true,(119663/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[60, 3, 58, 45, 19, 16, 26],⟨areaIndex (1,7,9),true,(154667/1000000)⟩⟩, .regular ⟨.polynomial 25,[45, 46, 49, 17, 53, 40, 28],⟨areaIndex (5,7,9),true,(210931/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[71, 63, 7],⟨areaIndex (0,3,7),true,(303741/1000000)⟩⟩, .regular ⟨.polynomial 27,[36, 7, 19],⟨areaIndex (0,3,7),false,(463377/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 61, 55],⟨areaIndex (1,2,3),true,(307861/1000000)⟩⟩, .regular ⟨.polynomial 29,[62, 4, 21],⟨areaIndex (1,3,9),true,(350997/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[57, 8, 19],⟨areaIndex (2,3,4),true,(18501/50000)⟩⟩, .regular ⟨.polynomial 31,[33, 58, 25],⟨areaIndex (2,5,7),false,(72299/125000)⟩⟩,
   .regular ⟨.polynomial 32,[54, 8, 46],⟨areaIndex (2,5,7),true,(73733/250000)⟩⟩, .regular ⟨.polynomial 33,[22, 25, 48],⟨areaIndex (3,4,9),true,(328501/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[54],⟨areaIndex (3,5,9),false,(786431/1000000)⟩⟩, .support 35 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [74, 3] ⟨areaIndex (0,2,5),true,(15157/125000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(15157/125000)⟩, ⟨areaIndex (3,5,9),false,(786431/1000000)⟩, ⟨areaIndex (3,4,9),true,(328501/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(73733/250000)⟩, ⟨areaIndex (2,5,7),false,(72299/125000)⟩, ⟨areaIndex (2,3,4),true,(18501/50000)⟩,
   ⟨areaIndex (1,3,9),true,(350997/1000000)⟩, ⟨areaIndex (1,2,3),true,(307861/1000000)⟩, ⟨areaIndex (0,3,7),false,(463377/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(303741/1000000)⟩, ⟨areaIndex (5,7,9),true,(210931/1000000)⟩, ⟨areaIndex (1,7,9),true,(154667/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[7],⟨areaIndex (1,2,5),true,(307861/1000000)⟩⟩, .regular ⟨.polynomial 37,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 38,[7],⟨areaIndex (2,4,5),false,(31499/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[50, 70, 80, 91, 90, 10, 8],⟨areaIndex (2,3,8),true,(377279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[51, 71, 81, 92, 13, 73, 29],⟨areaIndex (3,7,8),true,(65849/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[52, 72, 82, 93, 85, 11, 7],⟨areaIndex (3,8,9),true,(388581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[53, 73, 83, 94, 22, 17, 57],⟨areaIndex (7,8,9),true,(30543/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[53, 70, 16, 20, 96, 50, 49],⟨areaIndex (1,5,7),false,(799009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[54, 71, 17, 21, 8, 6],⟨areaIndex (2,5,7),false,(483211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[55, 72, 18, 22, 92, 73],⟨areaIndex (3,5,7),true,(60153/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[56, 73, 19, 23, 90, 71],⟨areaIndex (3,7,9),true,(52979/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[57, 7, 92, 31, 90, 71, 67],⟨areaIndex (4,5,8),true,(124861/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(124861/1000000)⟩, ⟨areaIndex (3,7,9),true,(52979/500000)⟩, ⟨areaIndex (3,5,7),true,(60153/200000)⟩,
   ⟨areaIndex (2,5,7),false,(483211/1000000)⟩, ⟨areaIndex (1,5,7),false,(799009/1000000)⟩, ⟨areaIndex (7,8,9),true,(30543/250000)⟩,
   ⟨areaIndex (3,8,9),true,(388581/1000000)⟩, ⟨areaIndex (3,7,8),true,(65849/500000)⟩, ⟨areaIndex (2,3,8),true,(377279/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(31499/50000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(307861/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[20, 7, 85, 93, 92, 28],⟨areaIndex (0,8,9),true,(22923/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[58, 2, 29, 22, 104, 20, 84],⟨areaIndex (1,2,7),true,(15303/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, false⟩,[59, 3, 30, 23, 98, 16],⟨areaIndex (3,4,7),true,(74851/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[60, 9, 2, 96, 60],⟨areaIndex (0,8,9),false,(6097/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[61, 10, 3, 97, 62, 77],⟨areaIndex (2,3,8),false,(556959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,4, false⟩,[62, 11, 4, 98, 101, 19],⟨areaIndex (3,4,8),true,(122559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[59, 7, 29, 87, 85, 0, 39],⟨areaIndex (4,7,8),true,(105797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[59, 7, 45, 86, 5, 33, 22],⟨areaIndex (2,7,8),true,(82963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 70, 0, 78, 25, 76, 5],⟨areaIndex (3,4,8),true,(39307/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 71, 1, 79, 85, 11],⟨areaIndex (3,5,8),true,(214659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[59, 73, 11, 7, 109, 108, 46],⟨areaIndex (0,2,7),true,(143351/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,3, false⟩,[60, 74, 12, 8, 107, 68],⟨areaIndex (0,3,7),false,(43973/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(43973/100000)⟩, ⟨areaIndex (0,2,7),true,(143351/500000)⟩, ⟨areaIndex (3,5,8),true,(214659/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(39307/250000)⟩, ⟨areaIndex (2,7,8),true,(82963/500000)⟩, ⟨areaIndex (4,7,8),true,(105797/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(122559/1000000)⟩, ⟨areaIndex (2,3,8),false,(556959/1000000)⟩, ⟨areaIndex (0,8,9),false,(6097/20000)⟩,
   ⟨areaIndex (3,4,7),true,(74851/500000)⟩, ⟨areaIndex (1,2,7),true,(15303/100000)⟩, ⟨areaIndex (0,8,9),true,(22923/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[61, 75, 13, 9, 80, 25],⟨areaIndex (3,5,7),false,(227913/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[26, 35, 14, 15, 32, 24, 96],⟨areaIndex (1,2,7),true,(179577/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[99, 6],⟨areaIndex (0,2,3),true,(47861/62500)⟩⟩, .regular ⟨.polynomial 40,[100, 20],⟨areaIndex (0,3,9),true,(361011/500000)⟩⟩,
   .regular ⟨.polynomial 41,[109, 101, 23],⟨areaIndex (0,3,7),true,(158849/500000)⟩⟩, .regular ⟨.polynomial 41,[5, 110, 102],⟨areaIndex (3,7,8),false,(25373/100000)⟩⟩,
   .regular ⟨.polynomial 0,[75, 1, 19],⟨areaIndex (0,7,9),false,(14511/40000)⟩⟩, .regular ⟨.polynomial 42,[108, 104, 12],⟨areaIndex (0,4,7),true,(291797/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 101, 95],⟨areaIndex (1,2,3),true,(365577/1000000)⟩⟩, .regular ⟨.polynomial 44,[102, 44, 22],⟨areaIndex (1,3,9),true,(2829/8000)⟩⟩,
   .regular ⟨.polynomial 45,[97, 48, 19],⟨areaIndex (2,3,4),true,(387551/1000000)⟩⟩, .regular ⟨.polynomial 46,[93, 15, 85],⟨areaIndex (2,5,7),true,(175963/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(175963/500000)⟩, ⟨areaIndex (2,3,4),true,(387551/1000000)⟩, ⟨areaIndex (1,3,9),true,(2829/8000)⟩,
   ⟨areaIndex (1,2,3),true,(365577/1000000)⟩, ⟨areaIndex (0,4,7),true,(291797/1000000)⟩, ⟨areaIndex (0,7,9),false,(14511/40000)⟩,
   ⟨areaIndex (3,7,8),false,(25373/100000)⟩, ⟨areaIndex (0,3,7),true,(158849/500000)⟩, ⟨areaIndex (0,3,9),true,(361011/500000)⟩,
   ⟨areaIndex (0,2,3),true,(47861/62500)⟩, ⟨areaIndex (1,2,7),true,(179577/1000000)⟩, ⟨areaIndex (3,5,7),false,(227913/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 2,[21, 25, 87],⟨areaIndex (3,4,9),true,(17433/50000)⟩⟩, .regular ⟨.polynomial 47,[10, 110, 14, 118, 13],⟨areaIndex (0,2,8),true,(3478/15625)⟩⟩,
   .regular ⟨.polynomial 48,[129, 99, 11, 109, 82],⟨areaIndex (0,2,9),true,(2877/25000)⟩⟩, .regular ⟨.polynomial 49,[12, 3, 39, 102, 37],⟨areaIndex (0,2,7),true,(154781/500000)⟩⟩,
   .regular ⟨.polynomial 50,[7, 100, 39, 5, 38],⟨areaIndex (1,2,4),true,(144977/500000)⟩⟩, .regular ⟨.polynomial 51,[40, 102, 112, 105, 85],⟨areaIndex (2,5,9),true,(37603/250000)⟩⟩,
   .regular ⟨.polynomial 5,[125, 105, 13, 106, 88],⟨areaIndex (3,5,7),true,(313747/1000000)⟩⟩, .regular ⟨.polynomial 7,[14, 104, 15, 106, 89],⟨areaIndex (3,7,9),true,(6901/62500)⟩⟩,
   .regular ⟨.polynomial 8,[114, 7, 10, 100, 45],⟨areaIndex (1,3,4),true,(402953/1000000)⟩⟩, .regular ⟨.polynomial 52,[134, 9, 120, 44, 37],⟨areaIndex (0,2,5),true,(148461/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[45, 24, 116, 104, 44],⟨areaIndex (1,5,8),true,(156383/1000000)⟩⟩, .regular ⟨.polynomial 53,[111, 97, 105, 4, 38],⟨areaIndex (3,5,8),true,(108579/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(108579/500000)⟩, ⟨areaIndex (1,5,8),true,(156383/1000000)⟩, ⟨areaIndex (0,2,5),true,(148461/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(402953/1000000)⟩, ⟨areaIndex (3,7,9),true,(6901/62500)⟩, ⟨areaIndex (3,5,7),true,(313747/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(37603/250000)⟩, ⟨areaIndex (1,2,4),true,(144977/500000)⟩, ⟨areaIndex (0,2,7),true,(154781/500000)⟩,
   ⟨areaIndex (0,2,9),true,(2877/25000)⟩, ⟨areaIndex (0,2,8),true,(3478/15625)⟩, ⟨areaIndex (3,4,9),true,(17433/50000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[129, 98, 121, 0, 18],⟨areaIndex (0,5,8),true,(56841/500000)⟩⟩, .regular ⟨.polynomial 55,[130, 42, 122, 43, 33],⟨areaIndex (3,7,8),true,(77907/500000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 101, 126, 107, 19],⟨areaIndex (2,4,9),true,(69519/500000)⟩⟩, .regular ⟨.polynomial 56,[102, 24, 108, 135, 0, 22, 96],⟨areaIndex (2,4,7),true,(4169/25000)⟩⟩,
   .regular ⟨.polynomial 57,[17, 3, 108, 14, 112, 133, 50],⟨areaIndex (0,4,8),true,(6981/62500)⟩⟩, .regular ⟨.polynomial 15,[117, 126, 17, 134, 116, 4, 28],⟨areaIndex (0,2,8),true,(65297/250000)⟩⟩,
   .regular ⟨.polynomial 58,[105, 135, 10, 1, 17, 127, 38],⟨areaIndex (3,4,7),true,(21899/125000)⟩⟩, .regular ⟨.polynomial 59,[28, 122, 136, 14, 1, 10, 38],⟨areaIndex (0,1,4),true,(1461/4000)⟩⟩,
   .regular ⟨.polynomial 19,[24, 117, 107, 29, 132, 119, 95],⟨areaIndex (0,7,9),true,(46599/200000)⟩⟩, .regular ⟨.polynomial 60,[1, 115, 124, 11, 4, 56, 54],⟨areaIndex (0,1,8),true,(130419/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[13, 116, 37, 57, 125, 122, 55],⟨areaIndex (1,3,8),true,(256569/1000000)⟩⟩, .regular ⟨.polynomial 62,[26, 47, 123, 126, 58, 38, 101],⟨areaIndex (2,4,8),true,(42891/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(42891/250000)⟩, ⟨areaIndex (1,3,8),true,(256569/1000000)⟩, ⟨areaIndex (0,1,8),true,(130419/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(46599/200000)⟩, ⟨areaIndex (0,1,4),true,(1461/4000)⟩, ⟨areaIndex (3,4,7),true,(21899/125000)⟩,
   ⟨areaIndex (0,2,8),true,(65297/250000)⟩, ⟨areaIndex (0,4,8),true,(6981/62500)⟩, ⟨areaIndex (2,4,7),true,(4169/25000)⟩,
   ⟨areaIndex (2,4,9),true,(69519/500000)⟩, ⟨areaIndex (3,7,8),true,(77907/500000)⟩, ⟨areaIndex (0,5,8),true,(56841/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[27, 70, 130, 117, 59, 16, 58],⟨areaIndex (1,7,9),true,(103009/500000)⟩⟩, .regular ⟨.polynomial 25,[117, 118, 121, 17, 125, 112, 100],⟨areaIndex (5,7,9),true,(215629/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[108, 8, 143],⟨areaIndex (2,3,8),false,(521533/1000000)⟩⟩, .regular ⟨.polynomial 64,[9, 10, 3],⟨areaIndex (0,2,4),true,(8507/15625)⟩⟩,
   .regular ⟨.polynomial 26,[145, 137, 14],⟨areaIndex (0,3,7),true,(170907/500000)⟩⟩, .regular ⟨.polynomial 27,[0, 110, 21],⟨areaIndex (0,7,9),false,(334201/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[17, 139, 116],⟨areaIndex (0,5,7),true,(149841/500000)⟩⟩, .regular ⟨.polynomial 29,[136, 6, 23],⟨areaIndex (1,3,9),true,(204717/500000)⟩⟩,
   .regular ⟨.polynomial 66,[135, 21, 56],⟨areaIndex (1,4,5),true,(93561/250000)⟩⟩, .regular ⟨.polynomial 30,[132, 17, 14],⟨areaIndex (2,3,4),true,(54369/125000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 26, 121],⟨areaIndex (3,4,9),true,(23663/62500)⟩⟩, .regular ⟨.polynomial 67,[26],⟨areaIndex (0,1,4),false,(597047/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(597047/1000000)⟩, ⟨areaIndex (3,4,9),true,(23663/62500)⟩, ⟨areaIndex (2,3,4),true,(54369/125000)⟩,
   ⟨areaIndex (1,4,5),true,(93561/250000)⟩, ⟨areaIndex (1,3,9),true,(204717/500000)⟩, ⟨areaIndex (0,5,7),true,(149841/500000)⟩,
   ⟨areaIndex (0,7,9),false,(334201/1000000)⟩, ⟨areaIndex (0,3,7),true,(170907/500000)⟩, ⟨areaIndex (0,2,4),true,(8507/15625)⟩,
   ⟨areaIndex (2,3,8),false,(521533/1000000)⟩, ⟨areaIndex (5,7,9),true,(215629/1000000)⟩, ⟨areaIndex (1,7,9),true,(103009/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 35 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [5, 63] ⟨areaIndex (0,2,5),true,(9883/62500)⟩, .regular ⟨.polynomial 36,[40],⟨areaIndex (1,2,5),true,(365577/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4],⟨areaIndex (2,4,5),false,(70631/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[123, 16, 156, 17, 154, 6, 131],⟨areaIndex (4,5,8),true,(127913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[4, 143, 23, 18, 49, 43, 6],⟨areaIndex (2,3,8),true,(110767/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[5, 144, 24, 19, 49, 9, 6],⟨areaIndex (3,8,9),true,(437867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[6, 145, 25, 20, 21, 17, 129],⟨areaIndex (7,8,9),true,(2719/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[125, 142, 14, 39, 125],⟨areaIndex (0,2,7),false,(440907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,4, false⟩,[126, 143, 15, 40, 16, 119],⟨areaIndex (2,4,7),false,(120291/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[127, 144, 16, 41, 8, 79],⟨areaIndex (2,5,7),false,(439863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[128, 145, 17, 42, 165, 146],⟨areaIndex (3,5,7),true,(336179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,9, true⟩,[129, 146, 18, 43, 55, 144],⟨areaIndex (3,7,9),true,(112977/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(112977/1000000)⟩, ⟨areaIndex (3,5,7),true,(336179/1000000)⟩, ⟨areaIndex (2,5,7),false,(439863/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(120291/500000)⟩, ⟨areaIndex (0,2,7),false,(440907/1000000)⟩, ⟨areaIndex (7,8,9),true,(2719/20000)⟩,
   ⟨areaIndex (3,8,9),true,(437867/1000000)⟩, ⟨areaIndex (2,3,8),true,(110767/250000)⟩, ⟨areaIndex (4,5,8),true,(127913/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(70631/125000)⟩, ⟨areaIndex (1,2,5),true,(365577/1000000)⟩, ⟨areaIndex (0,2,5),true,(9883/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[130, 7, 165, 30, 132, 51],⟨areaIndex (1,3,8),false,(407337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[61, 35, 158, 166, 57, 28],⟨areaIndex (0,8,9),true,(201979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[62, 36, 159, 167, 6, 149],⟨areaIndex (2,7,8),false,(234741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,7,9, false⟩,[63, 37, 160, 168, 21, 3],⟨areaIndex (7,8,9),false,(33789/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[133, 4, 31, 23, 133],⟨areaIndex (0,7,9),false,(8291/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, false⟩,[134, 5, 32, 24, 173, 18],⟨areaIndex (3,4,7),true,(5903/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,3, false⟩,[135, 12, 4, 171, 135],⟨areaIndex (0,3,8),false,(29317/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[136, 13, 5, 172, 136],⟨areaIndex (0,8,9),false,(63891/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[137, 14, 6, 173, 137],⟨areaIndex (3,8,9),false,(122863/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[133, 17, 46, 160, 67, 41, 57],⟨areaIndex (2,7,8),true,(96649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[134, 18, 47, 161, 165, 43, 52],⟨areaIndex (2,8,9),true,(110643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,3, false⟩,[32, 45, 1, 158, 141, 4],⟨areaIndex (0,3,7),false,(421129/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(421129/1000000)⟩, ⟨areaIndex (2,8,9),true,(110643/1000000)⟩, ⟨areaIndex (2,7,8),true,(96649/500000)⟩,
   ⟨areaIndex (3,8,9),false,(122863/250000)⟩, ⟨areaIndex (0,8,9),false,(63891/250000)⟩, ⟨areaIndex (0,3,8),false,(29317/200000)⟩,
   ⟨areaIndex (3,4,7),true,(5903/31250)⟩, ⟨areaIndex (0,7,9),false,(8291/25000)⟩, ⟨areaIndex (7,8,9),false,(33789/200000)⟩,
   ⟨areaIndex (2,7,8),false,(234741/1000000)⟩, ⟨areaIndex (0,8,9),true,(201979/1000000)⟩, ⟨areaIndex (1,3,8),false,(407337/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[14, 146, 2, 154, 21, 44],⟨areaIndex (2,4,8),false,(58171/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[15, 147, 3, 155, 27, 153, 7],⟨areaIndex (3,4,8),true,(185573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,3,5, true⟩,[135, 149, 14, 8, 154, 99],⟨areaIndex (3,5,7),false,(110889/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[100, 37, 15, 16, 66, 25, 170],⟨areaIndex (1,2,7),true,(103447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[7, 21, 16, 50, 72, 14],⟨areaIndex (0,7,9),true,(61541/250000)⟩⟩, .regular ⟨.polynomial 40,[174, 22],⟨areaIndex (0,3,9),true,(3679/5000)⟩⟩,
   .regular ⟨.polynomial 68,[48, 183, 25],⟨areaIndex (0,2,3),true,(99657/125000)⟩⟩, .regular ⟨.polynomial 41,[7, 184, 176],⟨areaIndex (3,7,8),false,(235129/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 173, 167],⟨areaIndex (1,2,3),true,(196447/500000)⟩⟩, .regular ⟨.polynomial 45,[168, 53, 15],⟨areaIndex (2,3,4),true,(28041/62500)⟩⟩,
   .regular ⟨.polynomial 46,[164, 12, 156],⟨areaIndex (2,5,7),true,(189649/500000)⟩⟩, .regular ⟨.polynomial 69,[188, 6, 5, 180, 15],⟨areaIndex (0,3,7),true,(357337/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(357337/1000000)⟩, ⟨areaIndex (2,5,7),true,(189649/500000)⟩, ⟨areaIndex (2,3,4),true,(28041/62500)⟩,
   ⟨areaIndex (1,2,3),true,(196447/500000)⟩, ⟨areaIndex (3,7,8),false,(235129/1000000)⟩, ⟨areaIndex (0,2,3),true,(99657/125000)⟩,
   ⟨areaIndex (0,3,9),true,(3679/5000)⟩, ⟨areaIndex (0,7,9),true,(61541/250000)⟩, ⟨areaIndex (1,2,7),true,(103447/500000)⟩,
   ⟨areaIndex (3,5,7),false,(110889/250000)⟩, ⟨areaIndex (3,4,8),true,(185573/1000000)⟩, ⟨areaIndex (2,4,8),false,(58171/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 48,[199, 169, 5, 179, 152],⟨areaIndex (0,2,9),true,(119299/1000000)⟩⟩, .regular ⟨.polynomial 70,[4, 167, 35, 32, 107],⟨areaIndex (1,2,8),true,(218869/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[2, 3, 43, 173, 11],⟨areaIndex (0,2,7),true,(368403/1000000)⟩⟩, .regular ⟨.polynomial 72,[3, 168, 10, 174, 31],⟨areaIndex (3,7,9),true,(25459/200000)⟩⟩,
   .regular ⟨.polynomial 73,[58, 162, 185, 170, 25],⟨areaIndex (0,5,8),true,(70161/500000)⟩⟩, .regular ⟨.polynomial 55,[194, 34, 186, 35, 9],⟨areaIndex (0,8,9),true,(2837/12500)⟩⟩,
   .regular ⟨.polynomial 55,[195, 35, 187, 36, 22],⟨areaIndex (3,7,8),true,(52203/250000)⟩⟩, .regular ⟨.polynomial 55,[23, 11, 188, 37, 36],⟨areaIndex (0,3,8),false,(142471/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[6, 18, 183, 39, 19],⟨areaIndex (1,3,8),true,(281313/1000000)⟩⟩, .regular ⟨.polynomial 74,[7, 19, 184, 40, 32],⟨areaIndex (2,4,8),true,(200869/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[8, 40, 1, 23, 55],⟨areaIndex (1,8,9),true,(243437/1000000)⟩⟩, .regular ⟨.polynomial 76,[186, 41, 0, 21, 34],⟨areaIndex (4,8,9),true,(105437/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(105437/500000)⟩, ⟨areaIndex (1,8,9),true,(243437/1000000)⟩, ⟨areaIndex (2,4,8),true,(200869/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(281313/1000000)⟩, ⟨areaIndex (0,3,8),false,(142471/1000000)⟩, ⟨areaIndex (3,7,8),true,(52203/250000)⟩,
   ⟨areaIndex (0,8,9),true,(2837/12500)⟩, ⟨areaIndex (0,5,8),true,(70161/500000)⟩, ⟨areaIndex (3,7,9),true,(25459/200000)⟩,
   ⟨areaIndex (0,2,7),true,(368403/1000000)⟩, ⟨areaIndex (1,2,8),true,(218869/1000000)⟩, ⟨areaIndex (0,2,9),true,(119299/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 77,[11, 41, 6, 177, 31],⟨areaIndex (2,8,9),true,(112549/1000000)⟩⟩, .regular ⟨.polynomial 78,[178, 1, 0, 172, 33],⟨areaIndex (2,4,9),true,(44509/250000)⟩⟩,
   .regular ⟨.polynomial 79,[172, 19, 180, 14, 40, 6, 35],⟨areaIndex (0,3,5),true,(95231/500000)⟩⟩, .regular ⟨.polynomial 80,[17, 196, 25, 12, 5, 15, 60],⟨areaIndex (0,4,7),true,(348719/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 11, 180, 70, 184, 205, 122],⟨areaIndex (0,4,8),true,(13649/100000)⟩⟩, .regular ⟨.polynomial 15,[189, 198, 18, 206, 188, 12, 26],⟨areaIndex (0,2,8),true,(139869/500000)⟩⟩,
   .regular ⟨.polynomial 81,[177, 0, 183, 1, 4, 199, 34],⟨areaIndex (2,4,7),true,(216253/1000000)⟩⟩, .regular ⟨.polynomial 81,[178, 1, 184, 2, 5, 200, 46],⟨areaIndex (0,8,9),true,(5743/25000)⟩⟩,
   .regular ⟨.polynomial 82,[22, 0, 30, 19, 10, 26, 65],⟨areaIndex (0,4,9),true,(523463/1000000)⟩⟩, .regular ⟨.polynomial 19,[5, 190, 180, 26, 0, 192, 40],⟨areaIndex (2,3,4),true,(468151/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[22, 12, 203, 0, 211, 3, 26],⟨areaIndex (0,2,4),true,(575971/1000000)⟩⟩, .regular ⟨.polynomial 84,[187, 20, 210, 194, 8, 4, 49],⟨areaIndex (0,3,4),true,(23899/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(23899/125000)⟩, ⟨areaIndex (0,2,4),true,(575971/1000000)⟩, ⟨areaIndex (2,3,4),true,(468151/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(523463/1000000)⟩, ⟨areaIndex (0,8,9),true,(5743/25000)⟩, ⟨areaIndex (2,4,7),true,(216253/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(139869/500000)⟩, ⟨areaIndex (0,4,8),true,(13649/100000)⟩, ⟨areaIndex (0,4,7),true,(348719/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(95231/500000)⟩, ⟨areaIndex (2,4,9),true,(44509/250000)⟩, ⟨areaIndex (2,8,9),true,(112549/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 85,[29, 183, 0, 189, 1, 20, 171],⟨areaIndex (0,7,9),true,(34851/125000)⟩⟩, .regular ⟨.polynomial 26,[214, 206, 18],⟨areaIndex (0,3,7),true,(98703/250000)⟩⟩,
   .regular ⟨.polynomial 27,[179, 1, 22],⟨areaIndex (0,3,7),false,(47541/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(47541/125000)⟩, ⟨areaIndex (0,3,7),true,(98703/250000)⟩, ⟨areaIndex (0,7,9),true,(34851/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (0,3,7)) (low := (98703/250000))
    (high := (47541/125000)) hb15
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmppmStage0
