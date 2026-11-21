module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(285409/500000)), ((21139/200000),(130979/250000)), ((115839/250000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((230809/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((9899/40000),(181481/250000)), ((212863/1000000),(160913/250000)), ((50799/200000),(907/1000)), ((45259/100000),(883379/1000000)), ((159939/200000),(1)), ((119863/1000000),(299699/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) true, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(101797332461/125000000000)⟩, ⟨areaIndex (2,4,9),false,(375512644039/500000000000)⟩, ⟨areaIndex (2,3,5),false,(239226973/250000000)⟩,
   ⟨areaIndex (1,5,9),false,(95765837161/100000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,9),false,(116265529759/250000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(29800673533/50000000000)⟩, ⟨areaIndex (0,2,8),false,(793278514697/1000000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(7322393991/12500000000)⟩,
   ⟨areaIndex (0,1,2),false,(110721852869/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (101797332461/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (375512644039/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (239226973/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95765837161/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (116265529759/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (29800673533/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (793278514697/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (846296644443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (7322393991/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (110721852869/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,5,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,5,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (2,5,9) 8

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨8,0,4,7,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨8,1,4,7,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,0,2,5,8⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨9,0,4,5,8⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 5 1 7 8 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 7 1 2 5 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 0 9 1 4 7 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 2 7 0 5 8 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 7 1 3 5 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 3 4 1 5 8 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 9 1 2 3 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 7 8 0 1 4 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 8 0 4 5 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 8 1 2 3 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,3,4,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,5,8,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,7,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,2,4,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,2,5,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (1,7,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,3,4,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,4,5,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,4,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,5,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,5,8,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (3,5,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (5,7,8,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def terms50 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms54 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms55 : SignedPoly := [((-1),[(2,7,9),(1,2,9)]), ((1023/1000),[(2,7,9)]), ((-1023/1000),[(1,7,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 7) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms56 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms57 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .fan (0,1,3) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (0,2,4) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,3,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (1,2,4) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,2,8) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (1,8,9) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (2,3,4) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (2,4,5) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (2,4,9) 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (3,5,7) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (4,7,9) 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 1 7 2 3 5 8

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 1 7 2 3 5 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 1 7 2 5 8 9

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 1 8 0 2 7 9

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 1 8 0 4 7 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 1 8 0 5 7 9

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 2 4 0 1 7 9

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 2 4 0 3 7 9

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 2 4 0 5 8 9

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 2 4 1 3 5 8

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 2 4 1 3 7 8

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 2 4 1 7 8 9

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 2 4 3 5 7 8

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .six 2 4 3 5 8 9

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 5 9 0 4 7 8

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .affine (1,2,7,8)

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .affine (1,3,7,8)

def clause92 : Clause := [(relation92.index facts false).getD []]

def terms93 : SignedPoly := [((1),[(2,7,9),(0,7,9)]), ((1023/1000),[(2,7,9)]), ((1023/1000),[(0,2,9)])]

def clause93 : Clause := [(terms93.index facts).getD []]

theorem clause93_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause93).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms93 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms93,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms94 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause94 : Clause := [(terms94.index facts).getD []]

theorem clause94_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause94).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms94 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms94,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms95 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause95 : Clause := [(terms95.index facts).getD []]

theorem clause95_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause95).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms95 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms95,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms96 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause96 : Clause := [(terms96.index facts).getD []]

theorem clause96_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause96).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms96 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms96,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms97 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause97 : Clause := [(terms97.index facts).getD []]

theorem clause97_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause97).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms97 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms97,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms98 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause98 : Clause := [(terms98.index facts).getD []]

theorem clause98_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause98).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms98 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms98,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation99 : Relation := .plucker ⟨7,0,1,5,9⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 8 9 2 3 4 5

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .affine (0,2,4,7)

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .affine (1,2,8,9)

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .affine (4,7,8,9)

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .fan (1,3,5) 8

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .six 7 9 0 1 2 5

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .affine (0,2,7,8)

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .affine (0,2,8,9)

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .affine (0,3,5,8)

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .affine (2,3,5,8)

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .fan (2,3,5) 8

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .six 2 4 0 1 7 8

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .six 2 4 3 7 8 9

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .six 7 8 0 1 3 5

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .affine (0,2,5,7)

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .affine (0,5,7,9)

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .fan (0,5,9) 7

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .plucker ⟨1,2,3,8,9⟩

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .plucker ⟨8,0,1,7,9⟩

def clause121 : Clause := [(relation121.index facts false).getD []]

def relation122 : Relation := .affine (0,4,7,9)

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .fan (0,8,9) 7

def clause123 : Clause := [(relation123.index facts false).getD []]

def relation124 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause124 : Clause := [(relation124.index facts true).getD []]

def relation125 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause125 : Clause := [(relation125.index facts false).getD []]

def relation126 : Relation := .plucker ⟨8,0,1,5,7⟩

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .six 2 4 1 5 8 9

def clause127 : Clause := [(relation127.index facts true).getD []]

def relation128 : Relation := .six 4 7 0 5 8 9

def clause128 : Clause := [(relation128.index facts false).getD []]

def relation129 : Relation := .affine (0,1,3,7)

def clause129 : Clause := [(relation129.index facts true).getD []]

def relation130 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause130 : Clause := [(relation130.index facts true).getD []]

def relation131 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause131 : Clause := [(relation131.index facts true).getD []]

def relation132 : Relation := .plucker ⟨7,0,1,5,8⟩

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .plucker ⟨7,0,5,8,9⟩

def clause133 : Clause := [(relation133.index facts true).getD []]

def relation134 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause134 : Clause := [(relation134.index facts true).getD []]

def relation135 : Relation := .plucker ⟨7,1,3,8,9⟩

def clause135 : Clause := [(relation135.index facts true).getD []]

def relation136 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause136 : Clause := [(relation136.index facts true).getD []]

def relation137 : Relation := .six 1 8 3 5 7 9

def clause137 : Clause := [(relation137.index facts false).getD []]

def relation138 : Relation := .six 2 4 1 5 7 8

def clause138 : Clause := [(relation138.index facts false).getD []]

def relation139 : Relation := .affine (1,5,8,9)

def clause139 : Clause := [(relation139.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   clause50_holds S hbox hs,
   clause51_holds S hbox hs,
   clause52_holds S hbox hs,
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   clause93_holds S hs,
   clause94_holds S hs,
   clause95_holds S hs,
   clause96_holds S hs,
   clause97_holds S hs,
   clause98_holds S hs,
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation139 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 29],⟨areaIndex (7,8,9),false,(214529/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 54, 21],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 54, 19],⟨areaIndex (0,5,8),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 41, 20],⟨areaIndex (1,5,8),false,(585659/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 36, 22],⟨areaIndex (2,7,9),false,(442379/1000000)⟩⟩, .regular ⟨.polynomial 5,[5, 36, 22],⟨areaIndex (2,8,9),false,(442379/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[72, 61, 69, 67, 20],⟨areaIndex (0,2,5),true,(124943/1000000)⟩⟩, .regular ⟨.polynomial 7,[73, 48, 71, 55, 14],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 8,[59, 51, 56, 55, 12],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 9,[75, 39, 2, 57, 19],⟨areaIndex (1,2,5),true,(25557/200000)⟩⟩,
   .regular ⟨.polynomial 10,[73, 40, 65, 0, 13],⟨areaIndex (0,2,5),true,(159999/1000000)⟩⟩, .regular ⟨.polynomial 11,[0, 28, 66, 42, 11],⟨areaIndex (0,5,8),true,(25603/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(25603/100000)⟩, ⟨areaIndex (0,2,5),true,(159999/1000000)⟩, ⟨areaIndex (1,2,5),true,(25557/200000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (0,2,5),true,(124943/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(442379/1000000)⟩, ⟨areaIndex (2,7,9),false,(442379/1000000)⟩, ⟨areaIndex (1,5,8),false,(585659/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(508137/1000000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩, ⟨areaIndex (7,8,9),false,(214529/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[2, 29, 52, 43, 12],⟨areaIndex (1,5,8),true,(252351/1000000)⟩⟩, .regular ⟨.polynomial 13,[48, 38, 43, 41, 15],⟨areaIndex (4,5,9),true,(94563/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 31, 45, 39, 14],⟨areaIndex (3,5,8),true,(55557/500000)⟩⟩, .regular ⟨.polynomial 15,[75, 35, 68, 42, 13],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 34, 48, 36, 11],⟨areaIndex (4,5,7),true,(58653/500000)⟩⟩, .regular ⟨.polynomial 17,[71, 36, 69, 38, 16],⟨areaIndex (0,4,8),true,(10079/62500)⟩⟩,
   .regular ⟨.polynomial 18,[57, 37, 56, 39, 17],⟨areaIndex (1,4,8),true,(10079/62500)⟩⟩, .regular ⟨.polynomial 19,[11, 49, 74, 67, 22],⟨areaIndex (0,2,9),true,(136859/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 40, 73, 61, 29],⟨areaIndex (1,7,9),true,(103717/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 38, 73, 51, 29],⟨areaIndex (2,8,9),true,(29307/125000)⟩⟩,
   .regular ⟨.polynomial 21,[30, 16, 2, 39, 52],⟨areaIndex (0,8,9),false,(54269/100000)⟩⟩, .regular ⟨.polynomial 22,[81, 9, 78, 49, 32],⟨areaIndex (3,5,9),true,(103307/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(103307/1000000)⟩, ⟨areaIndex (0,8,9),false,(54269/100000)⟩, ⟨areaIndex (2,8,9),true,(29307/125000)⟩,
   ⟨areaIndex (1,7,9),true,(103717/1000000)⟩, ⟨areaIndex (0,2,9),true,(136859/1000000)⟩, ⟨areaIndex (1,4,8),true,(10079/62500)⟩,
   ⟨areaIndex (0,4,8),true,(10079/62500)⟩, ⟨areaIndex (4,5,7),true,(58653/500000)⟩, ⟨areaIndex (3,7,9),true,(51063/500000)⟩,
   ⟨areaIndex (3,5,8),true,(55557/500000)⟩, ⟨areaIndex (4,5,9),true,(94563/1000000)⟩, ⟨areaIndex (1,5,8),true,(252351/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[80, 41, 76, 10, 32],⟨areaIndex (4,8,9),true,(103307/1000000)⟩⟩, .regular ⟨.polynomial 24,[73, 51, 66, 61, 26],⟨areaIndex (1,3,9),true,(48727/500000)⟩⟩,
   .regular ⟨.polynomial 25,[29, 20, 74, 43, 56],⟨areaIndex (1,8,9),false,(298991/500000)⟩⟩, .regular ⟨.polynomial 26,[66, 82, 43, 90, 6, 15, 0],⟨areaIndex (0,5,7),true,(166803/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 81, 58, 90, 76, 0, 31],⟨areaIndex (0,2,7),true,(96003/1000000)⟩⟩, .regular ⟨.polynomial 28,[50, 21, 68, 85, 10, 82, 6],⟨areaIndex (1,4,7),true,(162991/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[47, 1, 82, 62, 85, 59, 27],⟨areaIndex (2,7,9),true,(3913/20000)⟩⟩, .regular ⟨.polynomial 30,[77, 60, 16, 81, 75, 63, 27],⟨areaIndex (2,3,7),true,(21519/125000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 58, 49, 79, 70, 60, 35],⟨areaIndex (3,4,8),true,(29749/250000)⟩⟩, .regular ⟨.polynomial 32,[24, 50, 77, 63, 82, 9, 36],⟨areaIndex (2,3,8),true,(24211/100000)⟩⟩,
   .regular ⟨.polynomial 33,[98, 50, 90, 73, 26, 55, 38],⟨areaIndex (0,7,8),true,(93129/1000000)⟩⟩, .regular ⟨.polynomial 34,[92, 51, 21, 0, 90, 56, 44],⟨areaIndex (5,7,8),true,(23291/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(23291/250000)⟩, ⟨areaIndex (0,7,8),true,(93129/1000000)⟩, ⟨areaIndex (2,3,8),true,(24211/100000)⟩,
   ⟨areaIndex (3,4,8),true,(29749/250000)⟩, ⟨areaIndex (2,3,7),true,(21519/125000)⟩, ⟨areaIndex (2,7,9),true,(3913/20000)⟩,
   ⟨areaIndex (1,4,7),true,(162991/1000000)⟩, ⟨areaIndex (0,2,7),true,(96003/1000000)⟩, ⟨areaIndex (0,5,7),true,(166803/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(298991/500000)⟩, ⟨areaIndex (1,3,9),true,(48727/500000)⟩, ⟨areaIndex (4,8,9),true,(103307/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[72, 75, 10, 65, 84, 60, 35],⟨areaIndex (1,2,3),true,(122879/1000000)⟩⟩, .regular ⟨.polynomial 36,[96, 19, 4],⟨areaIndex (0,3,4),true,(18663/50000)⟩⟩,
   .regular ⟨.polynomial 37,[98, 91, 22],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 38,[27, 47, 56],⟨areaIndex (0,8,9),false,(531107/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 93, 56],⟨areaIndex (0,8,9),true,(279129/1000000)⟩⟩, .regular ⟨.polynomial 40,[91, 11, 75],⟨areaIndex (1,2,4),true,(348991/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[48, 45, 72],⟨areaIndex (1,2,5),false,(728721/1000000)⟩⟩, .regular ⟨.polynomial 42,[82, 22, 59],⟨areaIndex (1,8,9),true,(289717/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 77, 11],⟨areaIndex (2,3,4),true,(227053/500000)⟩⟩, .regular ⟨.polynomial 44,[79, 77, 28],⟨areaIndex (2,4,5),true,(151653/500000)⟩⟩,
   .regular ⟨.polynomial 45,[79, 24, 21],⟨areaIndex (2,4,9),true,(430763/1000000)⟩⟩, .regular ⟨.polynomial 46,[79, 76, 11],⟨areaIndex (2,5,8),true,(69791/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(69791/250000)⟩, ⟨areaIndex (2,4,9),true,(430763/1000000)⟩, ⟨areaIndex (2,4,5),true,(151653/500000)⟩,
   ⟨areaIndex (2,3,4),true,(227053/500000)⟩, ⟨areaIndex (1,8,9),true,(289717/1000000)⟩, ⟨areaIndex (1,2,5),false,(728721/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(348991/1000000)⟩, ⟨areaIndex (0,8,9),true,(279129/1000000)⟩, ⟨areaIndex (0,8,9),false,(531107/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(144063/500000)⟩, ⟨areaIndex (0,3,4),true,(18663/50000)⟩, ⟨areaIndex (1,2,3),true,(122879/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[0, 48, 65],⟨areaIndex (2,8,9),false,(88443/200000)⟩⟩, .regular ⟨.polynomial 48,[34, 73, 13],⟨areaIndex (3,5,7),true,(148639/500000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 67, 66],⟨areaIndex (5,7,9),true,(69791/250000)⟩⟩, .regular ⟨.polynomial 50,[13],⟨areaIndex (0,1,3),false,(31337/50000)⟩⟩,
   .regular ⟨.polynomial 50,[117],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 51,[7],⟨areaIndex (2,4,9),false,(348347/500000)⟩⟩,
   .regular ⟨.polynomial 51,[7],⟨areaIndex (2,4,5),false,(569237/1000000)⟩⟩, .regular ⟨.polynomial 52,[85],⟨areaIndex (4,5,9),false,(153/500)⟩⟩,
   .support 53 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [17, 4] ⟨areaIndex (1,3,9),true,(22321/200000)⟩, .support 54 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [15, 2] ⟨areaIndex (1,2,5),true,(77399/500000)⟩,
   .support 55 ⟨areaIndex (2,7,9), areaIndex (1,2,9), areaIndex (1,7,9), (1023/1000)⟩ [27, 64] ⟨areaIndex (1,7,9),true,(53353/500000)⟩, .regular ⟨.polynomial 56,[87],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,7,9),true,(53353/500000)⟩, ⟨areaIndex (1,2,5),true,(77399/500000)⟩,
   ⟨areaIndex (1,3,9),true,(22321/200000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(569237/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(348347/500000)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(31337/50000)⟩,
   ⟨areaIndex (5,7,9),true,(69791/250000)⟩, ⟨areaIndex (3,5,7),true,(148639/500000)⟩, ⟨areaIndex (2,8,9),false,(88443/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 57,[15],⟨areaIndex (2,4,5),false,(272947/500000)⟩⟩, .regular ⟨.polynomial 57,[15],⟨areaIndex (2,3,4),false,(348347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[73, 91, 27, 33, 23, 98, 85],⟨areaIndex (3,7,9),true,(927/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,5, false⟩,[71, 80, 22, 51, 71],⟨areaIndex (0,5,8),false,(63501/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, true⟩,[72, 81, 23, 52, 79, 21, 70],⟨areaIndex (1,2,8),false,(621821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,9, true⟩,[73, 82, 24, 53, 121, 51],⟨areaIndex (4,8,9),true,(103321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[26, 82, 119, 31, 132, 115, 114],⟨areaIndex (1,2,7),true,(125569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[2, 96, 106, 0, 109, 21, 89],⟨areaIndex (4,5,7),true,(7897/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[73, 53, 55, 112, 116, 104, 98],⟨areaIndex (2,8,9),true,(262343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[72, 86, 25, 56, 116, 97, 95],⟨areaIndex (3,4,8),true,(37841/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[43, 86, 11, 109, 134, 52, 126],⟨areaIndex (0,4,7),true,(41421/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,2,9, true⟩,[44, 87, 12, 110, 77, 22],⟨areaIndex (2,7,9),false,(194329/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,9),false,(194329/500000)⟩, ⟨areaIndex (0,4,7),true,(41421/200000)⟩, ⟨areaIndex (3,4,8),true,(37841/250000)⟩,
   ⟨areaIndex (2,8,9),true,(262343/1000000)⟩, ⟨areaIndex (4,5,7),true,(7897/62500)⟩, ⟨areaIndex (1,2,7),true,(125569/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(103321/1000000)⟩, ⟨areaIndex (1,2,8),false,(621821/1000000)⟩, ⟨areaIndex (0,5,8),false,(63501/125000)⟩,
   ⟨areaIndex (3,7,9),true,(927/8000)⟩, ⟨areaIndex (2,3,4),false,(348347/500000)⟩, ⟨areaIndex (2,4,5),false,(272947/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[10, 2, 105, 38, 10],⟨areaIndex (2,3,8),false,(45233/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 23, 105, 41, 139, 138, 136],⟨areaIndex (0,1,7),true,(112071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 59, 26, 40, 140, 139, 137],⟨areaIndex (0,1,8),true,(18781/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[14, 7, 107, 109, 75, 61],⟨areaIndex (5,7,9),false,(52079/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,9, true⟩,[76, 93, 7, 28, 56, 84],⟨areaIndex (0,8,9),false,(231147/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[77, 94, 8, 29, 40, 82, 20],⟨areaIndex (1,3,8),false,(242691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[78, 95, 9, 30, 20, 118],⟨areaIndex (1,5,8),true,(31947/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[79, 96, 10, 31, 127, 82],⟨areaIndex (1,8,9),false,(509397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[80, 97, 11, 32, 117, 56],⟨areaIndex (3,5,8),true,(57333/500000)⟩⟩, .regular ⟨.polynomial 58,[7, 141, 126],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[53, 11, 116],⟨areaIndex (0,2,4),true,(99027/250000)⟩⟩, .regular ⟨.polynomial 60,[143, 136, 20],⟨areaIndex (0,3,9),true,(483/1600)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(483/1600)⟩, ⟨areaIndex (0,2,4),true,(99027/250000)⟩, ⟨areaIndex (0,1,3),true,(298071/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(57333/500000)⟩, ⟨areaIndex (1,8,9),false,(509397/1000000)⟩, ⟨areaIndex (1,5,8),true,(31947/125000)⟩,
   ⟨areaIndex (1,3,8),false,(242691/500000)⟩, ⟨areaIndex (0,8,9),false,(231147/500000)⟩, ⟨areaIndex (5,7,9),false,(52079/100000)⟩,
   ⟨areaIndex (0,1,8),true,(18781/125000)⟩, ⟨areaIndex (0,1,7),true,(112071/1000000)⟩, ⟨areaIndex (2,3,8),false,(45233/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 61,[17, 54, 118],⟨areaIndex (1,2,4),true,(9539/25000)⟩⟩, .regular ⟨.polynomial 62,[18, 124, 114],⟨areaIndex (1,2,8),true,(311569/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[125, 27, 102],⟨areaIndex (1,8,9),true,(146353/500000)⟩⟩, .regular ⟨.polynomial 64,[53, 120, 17],⟨areaIndex (2,3,4),true,(243237/500000)⟩⟩,
   .regular ⟨.polynomial 65,[122, 120, 20],⟨areaIndex (2,4,5),true,(9761/31250)⟩⟩, .regular ⟨.polynomial 66,[122, 20, 23],⟨areaIndex (2,4,9),true,(57333/125000)⟩⟩,
   .regular ⟨.polynomial 67,[9, 114, 54],⟨areaIndex (3,5,7),true,(30083/100000)⟩⟩, .regular ⟨.polynomial 68,[112, 25, 107],⟨areaIndex (4,7,9),true,(289321/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[158, 132, 155, 140, 49],⟨areaIndex (0,1,9),true,(100437/1000000)⟩⟩, .regular ⟨.polynomial 70,[5, 125, 130, 127, 32],⟨areaIndex (2,3,7),true,(50277/250000)⟩⟩,
   .regular ⟨.polynomial 71,[128, 124, 4, 126, 33],⟨areaIndex (2,7,9),true,(196371/1000000)⟩⟩, .regular ⟨.polynomial 72,[132, 121, 131, 123, 33],⟨areaIndex (3,5,9),true,(52527/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(52527/500000)⟩, ⟨areaIndex (2,7,9),true,(196371/1000000)⟩, ⟨areaIndex (2,3,7),true,(50277/250000)⟩,
   ⟨areaIndex (0,1,9),true,(100437/1000000)⟩, ⟨areaIndex (4,7,9),true,(289321/1000000)⟩, ⟨areaIndex (3,5,7),true,(30083/100000)⟩,
   ⟨areaIndex (2,4,9),true,(57333/125000)⟩, ⟨areaIndex (2,4,5),true,(9761/31250)⟩, ⟨areaIndex (2,3,4),true,(243237/500000)⟩,
   ⟨areaIndex (1,8,9),true,(146353/500000)⟩, ⟨areaIndex (1,2,8),true,(311569/1000000)⟩, ⟨areaIndex (1,2,4),true,(9539/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 73,[43, 40, 153, 122, 152],⟨areaIndex (3,4,5),false,(305443/1000000)⟩⟩, .regular ⟨.polynomial 74,[12, 27, 144, 130, 35],⟨areaIndex (1,4,8),true,(87769/500000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 2, 128, 126, 38],⟨areaIndex (4,5,9),true,(53669/500000)⟩⟩, .regular ⟨.polynomial 14,[136, 116, 51, 3, 99],⟨areaIndex (3,5,8),true,(1801/15625)⟩⟩,
   .regular ⟨.polynomial 75,[139, 5, 41, 129, 99],⟨areaIndex (1,2,7),true,(65693/500000)⟩⟩, .regular ⟨.polynomial 16,[135, 50, 133, 9, 29],⟨areaIndex (4,5,7),true,(136029/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 132, 157, 150, 105],⟨areaIndex (0,2,9),true,(7009/50000)⟩⟩, .regular ⟨.polynomial 22,[19, 4, 158, 129, 112],⟨areaIndex (3,5,9),true,(110147/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[125, 11, 143, 160, 6, 157, 27],⟨areaIndex (1,4,7),true,(19513/100000)⟩⟩, .regular ⟨.polynomial 76,[142, 144, 5, 4, 57, 150, 32],⟨areaIndex (1,5,7),true,(58391/250000)⟩⟩,
   .regular ⟨.polynomial 77,[2, 5, 136, 151, 142, 0, 46],⟨areaIndex (1,7,9),true,(13883/125000)⟩⟩, .regular ⟨.polynomial 78,[59, 0, 124, 6, 137, 146, 58],⟨areaIndex (1,5,7),true,(48739/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(48739/200000)⟩, ⟨areaIndex (1,7,9),true,(13883/125000)⟩, ⟨areaIndex (1,5,7),true,(58391/250000)⟩,
   ⟨areaIndex (1,4,7),true,(19513/100000)⟩, ⟨areaIndex (3,5,9),true,(110147/1000000)⟩, ⟨areaIndex (0,2,9),true,(7009/50000)⟩,
   ⟨areaIndex (4,5,7),true,(136029/1000000)⟩, ⟨areaIndex (1,2,7),true,(65693/500000)⟩, ⟨areaIndex (3,5,8),true,(1801/15625)⟩,
   ⟨areaIndex (4,5,9),true,(53669/500000)⟩, ⟨areaIndex (1,4,8),true,(87769/500000)⟩, ⟨areaIndex (3,4,5),false,(305443/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 79,[13, 33, 161, 22, 5, 147, 28],⟨areaIndex (0,2,7),true,(28079/200000)⟩⟩, .regular ⟨.polynomial 80,[17, 34, 162, 11, 165, 148, 29],⟨areaIndex (0,4,7),true,(122043/500000)⟩⟩,
   .regular ⟨.polynomial 81,[59, 35, 163, 31, 165, 149, 30],⟨areaIndex (0,5,7),true,(255703/1000000)⟩⟩, .regular ⟨.polynomial 82,[37, 21, 164, 26, 18, 145, 124],⟨areaIndex (1,7,9),true,(22741/200000)⟩⟩,
   .regular ⟨.polynomial 83,[172, 22, 165, 24, 28, 146, 125],⟨areaIndex (3,7,9),true,(68517/500000)⟩⟩, .regular ⟨.polynomial 84,[130, 30, 72, 24, 168, 146, 59],⟨areaIndex (0,5,8),true,(270659/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[160, 147, 14, 29, 158, 25, 52],⟨areaIndex (1,5,8),true,(70213/250000)⟩⟩, .regular ⟨.polynomial 86,[160, 148, 154, 27, 159, 149, 122],⟨areaIndex (3,7,8),true,(102899/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[155, 26, 29, 150, 4, 149, 123],⟨areaIndex (7,8,9),true,(10369/100000)⟩⟩, .regular ⟨.polynomial 88,[26, 150, 1, 28, 17, 151, 55],⟨areaIndex (5,7,8),true,(25419/250000)⟩⟩,
   .regular ⟨.polynomial 89,[135, 30, 141, 29, 14, 151, 64],⟨areaIndex (3,5,8),true,(15167/125000)⟩⟩, .regular ⟨.polynomial 29,[136, 10, 78, 151, 174, 148, 55],⟨areaIndex (2,7,9),true,(4077/20000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(4077/20000)⟩, ⟨areaIndex (3,5,8),true,(15167/125000)⟩, ⟨areaIndex (5,7,8),true,(25419/250000)⟩,
   ⟨areaIndex (7,8,9),true,(10369/100000)⟩, ⟨areaIndex (3,7,8),true,(102899/1000000)⟩, ⟨areaIndex (1,5,8),true,(70213/250000)⟩,
   ⟨areaIndex (0,5,8),true,(270659/1000000)⟩, ⟨areaIndex (3,7,9),true,(68517/500000)⟩, ⟨areaIndex (1,7,9),true,(22741/200000)⟩,
   ⟨areaIndex (0,5,7),true,(255703/1000000)⟩, ⟨areaIndex (0,4,7),true,(122043/500000)⟩, ⟨areaIndex (0,2,7),true,(28079/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 90,[10, 137, 141, 175, 85, 21, 44],⟨areaIndex (0,4,8),true,(186713/1000000)⟩⟩, .regular ⟨.polynomial 32,[84, 138, 165, 151, 35, 17, 124],⟨areaIndex (2,3,8),true,(49991/200000)⟩⟩,
   .regular ⟨.polynomial 33,[186, 5, 178, 161, 29, 143, 126],⟨areaIndex (0,7,8),true,(94869/1000000)⟩⟩, .regular ⟨.polynomial 36,[182, 2, 53],⟨areaIndex (0,3,4),true,(431077/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[184, 177, 11],⟨areaIndex (0,3,9),true,(161517/500000)⟩⟩, .regular ⟨.polynomial 39,[2, 178, 8],⟨areaIndex (0,8,9),true,(291559/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 49, 9],⟨areaIndex (0,7,9),false,(52747/200000)⟩⟩, .regular ⟨.polynomial 91,[26, 166, 156],⟨areaIndex (1,2,8),true,(158693/500000)⟩⟩,
   .regular ⟨.polynomial 92,[173, 167, 12],⟨areaIndex (1,3,8),true,(288899/1000000)⟩⟩, .regular ⟨.polynomial 42,[168, 17, 12],⟨areaIndex (1,8,9),true,(62079/200000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 163, 60],⟨areaIndex (2,3,4),true,(494319/1000000)⟩⟩, .regular ⟨.polynomial 44,[165, 163, 29],⟨areaIndex (2,4,5),true,(322029/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(322029/1000000)⟩, ⟨areaIndex (2,3,4),true,(494319/1000000)⟩, ⟨areaIndex (1,8,9),true,(62079/200000)⟩,
   ⟨areaIndex (1,3,8),true,(288899/1000000)⟩, ⟨areaIndex (1,2,8),true,(158693/500000)⟩, ⟨areaIndex (0,7,9),false,(52747/200000)⟩,
   ⟨areaIndex (0,8,9),true,(291559/1000000)⟩, ⟨areaIndex (0,3,9),true,(161517/500000)⟩, ⟨areaIndex (0,3,4),true,(431077/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(94869/1000000)⟩, ⟨areaIndex (2,3,8),true,(49991/200000)⟩, ⟨areaIndex (0,4,8),true,(186713/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 46,[164, 161, 14],⟨areaIndex (2,5,8),true,(71919/250000)⟩⟩, .regular ⟨.polynomial 47,[0, 133, 150],⟨areaIndex (2,8,9),false,(433703/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[15, 18, 16],⟨areaIndex (3,5,7),true,(325911/1000000)⟩⟩, .regular ⟨.polynomial 49,[17, 152, 18],⟨areaIndex (5,7,9),true,(149183/500000)⟩⟩,
   .regular ⟨.polynomial 50,[12],⟨areaIndex (0,1,3),false,(568923/1000000)⟩⟩, .regular ⟨.polynomial 50,[55],⟨areaIndex (0,3,4),false,(701929/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[6],⟨areaIndex (2,4,9),false,(677971/1000000)⟩⟩, .support 53 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [14, 2] ⟨areaIndex (1,3,9),true,(17923/125000)⟩,
   .support 93 ⟨areaIndex (2,7,9), areaIndex (0,7,9), areaIndex (0,2,9), (1023/1000)⟩ [20, 13] ⟨areaIndex (0,2,9),true,(2364/15625)⟩, .support 94 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [13, 63] ⟨areaIndex (1,2,3),true,(41699/250000)⟩,
   .regular ⟨.polynomial 57,[11],⟨areaIndex (2,4,5),false,(505681/1000000)⟩⟩, .regular ⟨.polynomial 57,[11],⟨areaIndex (2,3,4),false,(677971/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(677971/1000000)⟩, ⟨areaIndex (2,4,5),false,(505681/1000000)⟩, ⟨areaIndex (1,2,3),true,(41699/250000)⟩,
   ⟨areaIndex (0,2,9),true,(2364/15625)⟩, ⟨areaIndex (1,3,9),true,(17923/125000)⟩, ⟨areaIndex (2,4,9),false,(677971/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(701929/1000000)⟩, ⟨areaIndex (0,1,3),false,(568923/1000000)⟩, ⟨areaIndex (5,7,9),true,(149183/500000)⟩,
   ⟨areaIndex (3,5,7),true,(325911/1000000)⟩, ⟨areaIndex (2,8,9),false,(433703/1000000)⟩, ⟨areaIndex (2,5,8),true,(71919/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,0,5, false⟩,[152, 8, 197, 33, 152],⟨areaIndex (0,5,7),false,(488771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,5, false⟩,[153, 162, 19, 31, 153],⟨areaIndex (0,5,8),false,(247789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,9, true⟩,[154, 163, 20, 32, 202, 47],⟨areaIndex (4,8,9),true,(108889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[70, 30, 200, 24, 213, 19, 195],⟨areaIndex (1,2,7),true,(138139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[153, 29, 33, 19, 196, 184, 178],⟨areaIndex (2,8,9),true,(268351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,2,9, true⟩,[69, 32, 37, 188, 155, 15],⟨areaIndex (2,7,9),false,(373157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 80, 183, 28, 6],⟨areaIndex (2,3,8),false,(433607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[91, 16, 183, 57, 217, 69, 214],⟨areaIndex (0,1,7),true,(114027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[92, 33, 19, 30, 218, 70, 215],⟨areaIndex (0,1,8),true,(158043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 51, 185, 187, 9, 56],⟨areaIndex (3,4,7),false,(242387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[11, 52, 186, 188, 154, 55],⟨areaIndex (5,7,9),false,(495093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,9, true⟩,[155, 172, 6, 22, 14, 163],⟨areaIndex (0,8,9),false,(225723/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(225723/500000)⟩, ⟨areaIndex (5,7,9),false,(495093/1000000)⟩, ⟨areaIndex (3,4,7),false,(242387/500000)⟩,
   ⟨areaIndex (0,1,8),true,(158043/1000000)⟩, ⟨areaIndex (0,1,7),true,(114027/1000000)⟩, ⟨areaIndex (2,3,8),false,(433607/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(373157/1000000)⟩, ⟨areaIndex (2,8,9),true,(268351/1000000)⟩, ⟨areaIndex (1,2,7),true,(138139/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(108889/1000000)⟩, ⟨areaIndex (0,5,8),false,(247789/500000)⟩, ⟨areaIndex (0,5,7),false,(488771/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[156, 173, 7, 23, 14, 161, 16],⟨areaIndex (1,3,8),false,(3661/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[157, 174, 8, 24, 205, 160],⟨areaIndex (1,8,9),false,(499387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[4, 179, 42, 88, 205, 53],⟨areaIndex (1,4,8),true,(12129/62500)⟩⟩, .regular ⟨.polynomial 95,[36, 180],⟨areaIndex (0,4,9),true,(694719/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[37, 42],⟨areaIndex (0,5,9),true,(140679/200000)⟩⟩, .regular ⟨.polynomial 97,[200, 43],⟨areaIndex (1,3,5),true,(350763/500000)⟩⟩,
   .regular ⟨.polynomial 98,[191, 46],⟨areaIndex (2,3,5),true,(702749/1000000)⟩⟩, .regular ⟨.polynomial 0,[192, 46],⟨areaIndex (2,5,9),true,(35177/50000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 224, 209],⟨areaIndex (0,1,3),true,(300027/1000000)⟩⟩, .regular ⟨.polynomial 61,[17, 60, 199],⟨areaIndex (1,2,4),true,(426269/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 205, 195],⟨areaIndex (1,2,8),true,(324139/1000000)⟩⟩, .regular ⟨.polynomial 66,[200, 18, 20],⟨areaIndex (2,4,9),true,(2939/6250)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(2939/6250)⟩, ⟨areaIndex (1,2,8),true,(324139/1000000)⟩, ⟨areaIndex (1,2,4),true,(426269/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(300027/1000000)⟩, ⟨areaIndex (2,5,9),true,(35177/50000)⟩, ⟨areaIndex (2,3,5),true,(702749/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(350763/500000)⟩, ⟨areaIndex (0,5,9),true,(140679/200000)⟩, ⟨areaIndex (0,4,9),true,(694719/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(12129/62500)⟩, ⟨areaIndex (1,8,9),false,(499387/1000000)⟩, ⟨areaIndex (1,3,8),false,(3661/8000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 68,[189, 21, 51],⟨areaIndex (4,7,9),true,(305579/1000000)⟩⟩, .regular ⟨.polynomial 6,[235, 8, 232, 28, 181],⟨areaIndex (0,1,9),true,(51221/500000)⟩⟩,
   .regular ⟨.polynomial 70,[39, 202, 7, 204, 27],⟨areaIndex (2,3,7),true,(220153/1000000)⟩⟩, .regular ⟨.polynomial 71,[205, 7, 3, 203, 28],⟨areaIndex (2,7,9),true,(21587/100000)⟩⟩,
   .regular ⟨.polynomial 73,[34, 116, 229, 198, 12],⟨areaIndex (3,4,5),false,(296727/1000000)⟩⟩, .regular ⟨.polynomial 13,[41, 69, 9, 201, 113],⟨areaIndex (4,5,9),true,(22249/200000)⟩⟩,
   .regular ⟨.polynomial 99,[22, 38, 227, 66, 29],⟨areaIndex (1,7,9),true,(4639/40000)⟩⟩, .regular ⟨.polynomial 75,[214, 3, 0, 204, 174],⟨areaIndex (1,2,7),true,(143857/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[210, 40, 208, 7, 26],⟨areaIndex (4,5,7),true,(75259/500000)⟩⟩, .regular ⟨.polynomial 100,[10, 58, 48, 44, 26],⟨areaIndex (1,5,8),true,(282373/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[53, 4, 17, 204, 187],⟨areaIndex (3,5,9),true,(57577/500000)⟩⟩, .regular ⟨.polynomial 28,[200, 9, 218, 19, 20, 232, 23],⟨areaIndex (1,4,7),true,(204197/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(204197/1000000)⟩, ⟨areaIndex (3,5,9),true,(57577/500000)⟩, ⟨areaIndex (1,5,8),true,(282373/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(75259/500000)⟩, ⟨areaIndex (1,2,7),true,(143857/1000000)⟩, ⟨areaIndex (1,7,9),true,(4639/40000)⟩,
   ⟨areaIndex (4,5,9),true,(22249/200000)⟩, ⟨areaIndex (3,4,5),false,(296727/1000000)⟩, ⟨areaIndex (2,7,9),true,(21587/100000)⟩,
   ⟨areaIndex (2,3,7),true,(220153/1000000)⟩, ⟨areaIndex (0,1,9),true,(51221/500000)⟩, ⟨areaIndex (4,7,9),true,(305579/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 76,[17, 219, 61, 4, 47, 225, 29],⟨areaIndex (1,5,7),true,(252681/1000000)⟩⟩, .regular ⟨.polynomial 77,[2, 5, 17, 226, 217, 0, 121],⟨areaIndex (1,7,9),true,(116311/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[49, 0, 199, 6, 18, 221, 48],⟨areaIndex (1,5,7),true,(129429/500000)⟩⟩, .regular ⟨.polynomial 79,[11, 30, 236, 16, 42, 222, 25],⟨areaIndex (0,2,7),true,(19607/125000)⟩⟩,
   .regular ⟨.polynomial 80,[15, 31, 237, 25, 24, 223, 26],⟨areaIndex (0,4,7),true,(16389/62500)⟩⟩, .regular ⟨.polynomial 81,[49, 32, 238, 7, 24, 224, 27],⟨areaIndex (0,5,7),true,(139001/500000)⟩⟩,
   .regular ⟨.polynomial 82,[34, 18, 239, 20, 16, 220, 199],⟨areaIndex (1,7,9),true,(60729/500000)⟩⟩, .regular ⟨.polynomial 83,[247, 19, 240, 56, 62, 221, 200],⟨areaIndex (3,7,9),true,(70747/500000)⟩⟩,
   .regular ⟨.polynomial 85,[26, 221, 69, 22, 59, 56, 44],⟨areaIndex (1,5,8),true,(19359/62500)⟩⟩, .regular ⟨.polynomial 86,[234, 222, 228, 58, 60, 223, 196],⟨areaIndex (3,7,8),true,(52513/500000)⟩⟩,
   .regular ⟨.polynomial 87,[229, 22, 60, 224, 3, 223, 197],⟨areaIndex (7,8,9),true,(3379/31250)⟩⟩, .regular ⟨.polynomial 88,[56, 224, 1, 59, 72, 225, 47],⟨areaIndex (5,7,8),true,(27809/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(27809/250000)⟩, ⟨areaIndex (7,8,9),true,(3379/31250)⟩, ⟨areaIndex (3,7,8),true,(52513/500000)⟩,
   ⟨areaIndex (1,5,8),true,(19359/62500)⟩, ⟨areaIndex (3,7,9),true,(70747/500000)⟩, ⟨areaIndex (1,7,9),true,(60729/500000)⟩,
   ⟨areaIndex (0,5,7),true,(139001/500000)⟩, ⟨areaIndex (0,4,7),true,(16389/62500)⟩, ⟨areaIndex (0,2,7),true,(19607/125000)⟩,
   ⟨areaIndex (1,5,7),true,(129429/500000)⟩, ⟨areaIndex (1,7,9),true,(116311/1000000)⟩, ⟨areaIndex (1,5,7),true,(252681/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 89,[209, 61, 215, 60, 13, 225, 53],⟨areaIndex (3,5,8),true,(127777/1000000)⟩⟩, .regular ⟨.polynomial 29,[210, 9, 67, 225, 32, 222, 47],⟨areaIndex (2,7,9),true,(54037/250000)⟩⟩,
   .regular ⟨.polynomial 90,[9, 211, 215, 33, 71, 20, 39],⟨areaIndex (0,4,8),true,(202701/1000000)⟩⟩, .regular ⟨.polynomial 32,[53, 212, 66, 31, 28, 16, 198],⟨areaIndex (2,3,8),true,(66853/250000)⟩⟩,
   .regular ⟨.polynomial 33,[260, 5, 36, 235, 26, 217, 200],⟨areaIndex (0,7,8),true,(95677/1000000)⟩⟩, .regular ⟨.polynomial 101,[66, 214, 225, 48, 65, 220, 137],⟨areaIndex (4,8,9),true,(5561/50000)⟩⟩,
   .regular ⟨.polynomial 102,[14, 13, 232],⟨areaIndex (0,2,4),true,(6401/12500)⟩⟩, .regular ⟨.polynomial 36,[258, 4, 129],⟨areaIndex (0,3,4),true,(89413/200000)⟩⟩,
   .regular ⟨.polynomial 37,[260, 253, 12],⟨areaIndex (0,3,9),true,(163747/500000)⟩⟩, .regular ⟨.polynomial 39,[4, 254, 10],⟨areaIndex (0,8,9),true,(59361/200000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 46, 11],⟨areaIndex (0,7,9),false,(247641/1000000)⟩⟩, .regular ⟨.polynomial 40,[27, 23, 237],⟨areaIndex (1,2,4),true,(220527/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(220527/500000)⟩, ⟨areaIndex (0,7,9),false,(247641/1000000)⟩, ⟨areaIndex (0,8,9),true,(59361/200000)⟩,
   ⟨areaIndex (0,3,9),true,(163747/500000)⟩, ⟨areaIndex (0,3,4),true,(89413/200000)⟩, ⟨areaIndex (0,2,4),true,(6401/12500)⟩,
   ⟨areaIndex (4,8,9),true,(5561/50000)⟩, ⟨areaIndex (0,7,8),true,(95677/1000000)⟩, ⟨areaIndex (2,3,8),true,(66853/250000)⟩,
   ⟨areaIndex (0,4,8),true,(202701/1000000)⟩, ⟨areaIndex (2,7,9),true,(54037/250000)⟩, ⟨areaIndex (3,5,8),true,(127777/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 41,[210, 207, 40],⟨areaIndex (1,2,5),false,(719181/1000000)⟩⟩, .regular ⟨.polynomial 91,[29, 244, 234],⟨areaIndex (1,2,8),true,(329857/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[0, 48, 57],⟨areaIndex (1,2,9),true,(98821/1000000)⟩⟩, .regular ⟨.polynomial 92,[252, 246, 17],⟨areaIndex (1,3,8),true,(145513/500000)⟩⟩,
   .regular ⟨.polynomial 42,[247, 21, 17],⟨areaIndex (1,8,9),true,(161293/500000)⟩⟩, .regular ⟨.polynomial 43,[13, 242, 139],⟨areaIndex (2,3,4),true,(15993/31250)⟩⟩,
   .regular ⟨.polynomial 44,[244, 242, 33],⟨areaIndex (2,4,5),true,(168259/500000)⟩⟩, .regular ⟨.polynomial 46,[243, 240, 19],⟨areaIndex (2,5,8),true,(74309/250000)⟩⟩,
   .regular ⟨.polynomial 47,[0, 212, 229],⟨areaIndex (2,8,9),false,(424143/1000000)⟩⟩, .regular ⟨.polynomial 48,[20, 23, 21],⟨areaIndex (3,5,7),true,(344039/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[235, 16, 23],⟨areaIndex (4,7,9),true,(78087/250000)⟩⟩, .regular ⟨.polynomial 49,[23, 232, 24],⟨areaIndex (5,7,9),true,(78091/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(78091/250000)⟩, ⟨areaIndex (4,7,9),true,(78087/250000)⟩, ⟨areaIndex (3,5,7),true,(344039/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(424143/1000000)⟩, ⟨areaIndex (2,5,8),true,(74309/250000)⟩, ⟨areaIndex (2,4,5),true,(168259/500000)⟩,
   ⟨areaIndex (2,3,4),true,(15993/31250)⟩, ⟨areaIndex (1,8,9),true,(161293/500000)⟩, ⟨areaIndex (1,3,8),true,(145513/500000)⟩,
   ⟨areaIndex (1,2,9),true,(98821/1000000)⟩, ⟨areaIndex (1,2,8),true,(329857/1000000)⟩, ⟨areaIndex (1,2,5),false,(719181/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 50,[16],⟨areaIndex (0,1,3),false,(110587/200000)⟩⟩, .regular ⟨.polynomial 51,[6],⟨areaIndex (2,4,9),false,(331741/500000)⟩⟩,
   .support 53 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [17, 1] ⟨areaIndex (1,3,9),true,(75241/500000)⟩, .support 54 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [15, 76] ⟨areaIndex (1,2,5),true,(44607/200000)⟩,
   .support 93 ⟨areaIndex (2,7,9), areaIndex (0,7,9), areaIndex (0,2,9), (1023/1000)⟩ [26, 17] ⟨areaIndex (0,2,9),true,(10239/62500)⟩, .support 94 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [15, 64] ⟨areaIndex (1,2,3),true,(1823/10000)⟩,
   .regular ⟨.polynomial 57,[12],⟨areaIndex (2,4,5),false,(15257/31250)⟩⟩, .regular ⟨.polynomial 57,[12],⟨areaIndex (2,3,4),false,(331741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,0,5, false⟩,[232, 8, 277, 38, 232],⟨areaIndex (0,5,7),false,(474773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[230, 32, 36, 17, 18, 261, 61],⟨areaIndex (2,8,9),true,(136599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,2,9, true⟩,[68, 35, 39, 265, 232, 13],⟨areaIndex (2,7,9),false,(368503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[167, 13, 259, 56, 293, 62, 290],⟨areaIndex (0,1,7),true,(114227/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(114227/1000000)⟩, ⟨areaIndex (2,7,9),false,(368503/1000000)⟩, ⟨areaIndex (2,8,9),true,(136599/500000)⟩,
   ⟨areaIndex (0,5,7),false,(474773/1000000)⟩, ⟨areaIndex (2,3,4),false,(331741/500000)⟩, ⟨areaIndex (2,4,5),false,(15257/31250)⟩,
   ⟨areaIndex (1,2,3),true,(1823/10000)⟩, ⟨areaIndex (0,2,9),true,(10239/62500)⟩, ⟨areaIndex (1,2,5),true,(44607/200000)⟩,
   ⟨areaIndex (1,3,9),true,(75241/500000)⟩, ⟨areaIndex (2,4,9),false,(331741/500000)⟩, ⟨areaIndex (0,1,3),false,(110587/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[168, 35, 16, 32, 294, 63, 291],⟨areaIndex (0,1,8),true,(32169/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 52, 261, 263, 5, 56],⟨areaIndex (3,4,7),false,(116809/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,9, true⟩,[230, 247, 4, 18, 9, 238],⟨areaIndex (0,8,9),false,(439683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,3, true⟩,[231, 248, 5, 19, 9, 236, 12],⟨areaIndex (1,3,8),false,(439957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[232, 249, 6, 20, 25, 235],⟨areaIndex (1,8,9),false,(487481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[3, 254, 43, 163, 280, 53],⟨areaIndex (1,4,8),true,(102143/500000)⟩⟩,
   .regular ⟨.polynomial 95,[37, 255],⟨areaIndex (0,4,9),true,(695527/1000000)⟩⟩, .regular ⟨.polynomial 96,[38, 43],⟨areaIndex (0,5,9),true,(713763/1000000)⟩⟩,
   .regular ⟨.polynomial 98,[265, 46],⟨areaIndex (2,3,5),true,(176219/250000)⟩⟩, .regular ⟨.polynomial 0,[266, 46],⟨areaIndex (2,5,9),true,(353989/500000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 298, 283],⟨areaIndex (0,1,3),true,(300227/1000000)⟩⟩, .regular ⟨.polynomial 105,[31, 50, 46],⟨areaIndex (1,3,5),true,(728547/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(728547/1000000)⟩, ⟨areaIndex (0,1,3),true,(300227/1000000)⟩, ⟨areaIndex (2,5,9),true,(353989/500000)⟩,
   ⟨areaIndex (2,3,5),true,(176219/250000)⟩, ⟨areaIndex (0,5,9),true,(713763/1000000)⟩, ⟨areaIndex (0,4,9),true,(695527/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(102143/500000)⟩, ⟨areaIndex (1,8,9),false,(487481/1000000)⟩, ⟨areaIndex (1,3,8),false,(439957/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(439683/1000000)⟩, ⟨areaIndex (3,4,7),false,(116809/250000)⟩, ⟨areaIndex (0,1,8),true,(32169/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 3,[51, 31, 257],⟨areaIndex (1,5,9),true,(72533/100000)⟩⟩, .regular ⟨.polynomial 63,[8, 280, 50],⟨areaIndex (1,7,9),false,(286353/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[275, 16, 44],⟨areaIndex (2,4,9),true,(238709/500000)⟩⟩, .regular ⟨.polynomial 69,[309, 2, 306, 36, 38],⟨areaIndex (0,1,9),true,(53287/500000)⟩⟩,
   .regular ⟨.polynomial 70,[34, 276, 7, 278, 21],⟨areaIndex (2,3,7),true,(46351/200000)⟩⟩, .regular ⟨.polynomial 71,[279, 7, 2, 277, 22],⟨areaIndex (2,7,9),true,(225801/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[35, 67, 8, 274, 186],⟨areaIndex (4,5,9),true,(115317/1000000)⟩⟩, .regular ⟨.polynomial 99,[19, 31, 300, 64, 22],⟨areaIndex (1,7,9),true,(62929/500000)⟩⟩,
   .regular ⟨.polynomial 75,[287, 2, 0, 277, 247],⟨areaIndex (1,2,7),true,(76223/500000)⟩⟩, .regular ⟨.polynomial 16,[283, 33, 281, 34, 22],⟨areaIndex (4,5,7),true,(7883/50000)⟩⟩,
   .regular ⟨.polynomial 22,[49, 3, 14, 276, 259],⟨areaIndex (3,5,9),true,(14791/125000)⟩⟩, .regular ⟨.polynomial 28,[272, 7, 290, 16, 17, 304, 20],⟨areaIndex (1,4,7),true,(106433/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(106433/500000)⟩, ⟨areaIndex (3,5,9),true,(14791/125000)⟩, ⟨areaIndex (4,5,7),true,(7883/50000)⟩,
   ⟨areaIndex (1,2,7),true,(76223/500000)⟩, ⟨areaIndex (1,7,9),true,(62929/500000)⟩, ⟨areaIndex (4,5,9),true,(115317/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(225801/1000000)⟩, ⟨areaIndex (2,3,7),true,(46351/200000)⟩, ⟨areaIndex (0,1,9),true,(53287/500000)⟩,
   ⟨areaIndex (2,4,9),true,(238709/500000)⟩, ⟨areaIndex (1,7,9),false,(286353/1000000)⟩, ⟨areaIndex (1,5,9),true,(72533/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 78,[40, 4, 269, 3, 14, 291, 39],⟨areaIndex (1,5,7),true,(276861/1000000)⟩⟩, .regular ⟨.polynomial 79,[7, 24, 306, 47, 32, 292, 20],⟨areaIndex (0,2,7),true,(84343/500000)⟩⟩,
   .regular ⟨.polynomial 80,[39, 25, 307, 20, 19, 293, 21],⟨areaIndex (0,4,7),true,(137361/500000)⟩⟩, .regular ⟨.polynomial 81,[39, 26, 308, 66, 19, 294, 22],⟨areaIndex (0,5,7),true,(149163/500000)⟩⟩,
   .regular ⟨.polynomial 83,[316, 13, 309, 46, 55, 290, 269],⟨areaIndex (3,7,9),true,(144691/1000000)⟩⟩, .regular ⟨.polynomial 84,[274, 58, 55, 46, 21, 290, 39],⟨areaIndex (0,5,8),true,(64473/200000)⟩⟩,
   .regular ⟨.polynomial 85,[18, 291, 65, 54, 50, 47, 34],⟨areaIndex (1,5,8),true,(334669/1000000)⟩⟩, .regular ⟨.polynomial 86,[304, 292, 298, 49, 51, 293, 266],⟨areaIndex (3,7,8),true,(53687/500000)⟩⟩,
   .regular ⟨.polynomial 87,[299, 17, 51, 294, 12, 293, 267],⟨areaIndex (7,8,9),true,(110977/1000000)⟩⟩, .regular ⟨.polynomial 88,[47, 294, 1, 50, 68, 295, 37],⟨areaIndex (5,7,8),true,(60297/500000)⟩⟩,
   .regular ⟨.polynomial 89,[279, 52, 285, 51, 11, 295, 44],⟨areaIndex (3,5,8),true,(135491/1000000)⟩⟩, .regular ⟨.polynomial 32,[41, 280, 55, 25, 57, 12, 266],⟨areaIndex (2,3,8),true,(27361/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(27361/100000)⟩, ⟨areaIndex (3,5,8),true,(135491/1000000)⟩, ⟨areaIndex (5,7,8),true,(60297/500000)⟩,
   ⟨areaIndex (7,8,9),true,(110977/1000000)⟩, ⟨areaIndex (3,7,8),true,(53687/500000)⟩, ⟨areaIndex (1,5,8),true,(334669/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(64473/200000)⟩, ⟨areaIndex (3,7,9),true,(144691/1000000)⟩, ⟨areaIndex (0,5,7),true,(149163/500000)⟩,
   ⟨areaIndex (0,4,7),true,(137361/500000)⟩, ⟨areaIndex (0,2,7),true,(84343/500000)⟩, ⟨areaIndex (1,5,7),true,(276861/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 33,[328, 3, 29, 303, 20, 285, 268],⟨areaIndex (0,7,8),true,(96527/1000000)⟩⟩, .regular ⟨.polynomial 106,[331, 49, 45, 318, 328, 19, 23],⟨areaIndex (0,2,5),true,(247217/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[56, 283, 294, 40, 55, 289, 206],⟨areaIndex (4,8,9),true,(114993/1000000)⟩⟩, .regular ⟨.polynomial 102,[13, 12, 301],⟨areaIndex (0,2,4),true,(67051/125000)⟩⟩,
   .regular ⟨.polynomial 107,[14, 3, 297],⟨areaIndex (0,2,8),true,(358213/1000000)⟩⟩, .regular ⟨.polynomial 108,[0, 38, 43],⟨areaIndex (0,2,9),true,(11983/62500)⟩⟩,
   .regular ⟨.polynomial 109,[329, 12, 7],⟨areaIndex (0,3,5),true,(68857/125000)⟩⟩, .regular ⟨.polynomial 37,[331, 324, 14],⟨areaIndex (0,3,9),true,(330691/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 325, 11],⟨areaIndex (0,8,9),true,(37563/125000)⟩⟩, .regular ⟨.polynomial 40,[24, 21, 307],⟨areaIndex (1,2,4),true,(57289/125000)⟩⟩,
   .regular ⟨.polynomial 41,[280, 277, 36],⟨areaIndex (1,2,5),false,(714743/1000000)⟩⟩, .regular ⟨.polynomial 91,[26, 314, 304],⟨areaIndex (1,2,8),true,(169223/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(169223/500000)⟩, ⟨areaIndex (1,2,5),false,(714743/1000000)⟩, ⟨areaIndex (1,2,4),true,(57289/125000)⟩,
   ⟨areaIndex (0,8,9),true,(37563/125000)⟩, ⟨areaIndex (0,3,9),true,(330691/1000000)⟩, ⟨areaIndex (0,3,5),true,(68857/125000)⟩,
   ⟨areaIndex (0,2,9),true,(11983/62500)⟩, ⟨areaIndex (0,2,8),true,(358213/1000000)⟩, ⟨areaIndex (0,2,4),true,(67051/125000)⟩,
   ⟨areaIndex (4,8,9),true,(114993/1000000)⟩, ⟨areaIndex (0,2,5),true,(247217/1000000)⟩, ⟨areaIndex (0,7,8),true,(96527/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 103,[0, 43, 50],⟨areaIndex (1,2,9),true,(124163/1000000)⟩⟩, .regular ⟨.polynomial 92,[322, 316, 17],⟨areaIndex (1,3,8),true,(146687/500000)⟩⟩,
   .regular ⟨.polynomial 42,[317, 30, 17],⟨areaIndex (1,8,9),true,(65967/200000)⟩⟩, .regular ⟨.polynomial 43,[15, 312, 209],⟨areaIndex (2,3,4),true,(258987/500000)⟩⟩,
   .regular ⟨.polynomial 110,[16, 68, 17],⟨areaIndex (2,3,5),true,(706337/1000000)⟩⟩, .regular ⟨.polynomial 44,[315, 313, 31],⟨areaIndex (2,4,5),true,(17183/50000)⟩⟩,
   .regular ⟨.polynomial 46,[314, 311, 20],⟨areaIndex (2,5,8),true,(153297/500000)⟩⟩, .regular ⟨.polynomial 47,[0, 283, 300],⟨areaIndex (2,8,9),false,(82957/200000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 24, 22],⟨areaIndex (3,5,7),true,(363459/1000000)⟩⟩, .regular ⟨.polynomial 104,[306, 18, 24],⟨areaIndex (4,7,9),true,(31897/100000)⟩⟩,
   .regular ⟨.polynomial 49,[24, 303, 25],⟨areaIndex (5,7,9),true,(324571/1000000)⟩⟩, .regular ⟨.polynomial 51,[5],⟨areaIndex (2,4,9),false,(32817/50000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(32817/50000)⟩, ⟨areaIndex (5,7,9),true,(324571/1000000)⟩, ⟨areaIndex (4,7,9),true,(31897/100000)⟩,
   ⟨areaIndex (3,5,7),true,(363459/1000000)⟩, ⟨areaIndex (2,8,9),false,(82957/200000)⟩, ⟨areaIndex (2,5,8),true,(153297/500000)⟩,
   ⟨areaIndex (2,4,5),true,(17183/50000)⟩, ⟨areaIndex (2,3,5),true,(706337/1000000)⟩, ⟨areaIndex (2,3,4),true,(258987/500000)⟩,
   ⟨areaIndex (1,8,9),true,(65967/200000)⟩, ⟨areaIndex (1,3,8),true,(146687/500000)⟩, ⟨areaIndex (1,2,9),true,(124163/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.support 94 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [12, 56] ⟨areaIndex (1,2,3),true,(48223/250000)⟩, .regular ⟨.polynomial 57,[9],⟨areaIndex (2,4,5),false,(241013/500000)⟩⟩,
   .regular ⟨.polynomial 57,[8],⟨areaIndex (2,3,4),false,(32817/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,5, false⟩,[299, 4, 344, 35, 299],⟨areaIndex (0,5,7),false,(231283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,2,5, false⟩,[300, 309, 19, 34, 26, 292],⟨areaIndex (2,5,8),false,(424153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[298, 30, 34, 15, 16, 329, 55],⟨areaIndex (2,8,9),true,(279473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,2,9, true⟩,[61, 33, 46, 333, 300, 10],⟨areaIndex (2,7,9),false,(363359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[235, 10, 327, 50, 361, 56, 358],⟨areaIndex (0,1,7),true,(14281/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[236, 33, 13, 32, 362, 57, 359],⟨areaIndex (0,1,8),true,(163049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 47, 329, 331, 17, 16],⟨areaIndex (2,3,7),true,(236213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[8, 48, 330, 332, 238, 326],⟨areaIndex (3,5,7),false,(8423/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[9, 49, 331, 333, 299, 52],⟨areaIndex (5,7,9),false,(95577/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(95577/200000)⟩, ⟨areaIndex (3,5,7),false,(8423/15625)⟩, ⟨areaIndex (2,3,7),true,(236213/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(163049/1000000)⟩, ⟨areaIndex (0,1,7),true,(14281/125000)⟩, ⟨areaIndex (2,7,9),false,(363359/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(279473/1000000)⟩, ⟨areaIndex (2,5,8),false,(424153/1000000)⟩, ⟨areaIndex (0,5,7),false,(231283/500000)⟩,
   ⟨areaIndex (2,3,4),false,(32817/50000)⟩, ⟨areaIndex (2,4,5),false,(241013/500000)⟩, ⟨areaIndex (1,2,3),true,(48223/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,5, false⟩,[7, 38, 329, 332, 7],⟨areaIndex (2,5,7),false,(210559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,8,9, false⟩,[8, 39, 330, 333, 17, 318],⟨areaIndex (7,8,9),false,(106251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,9, true⟩,[302, 319, 8, 19, 32, 310],⟨areaIndex (0,8,9),false,(426383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[303, 320, 9, 20, 26, 306],⟨areaIndex (1,8,9),false,(236791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[304, 321, 10, 21, 6, 5, 47],⟨areaIndex (3,7,8),false,(193117/1000000)⟩⟩, .regular ⟨.polynomial 95,[40, 326],⟨areaIndex (0,4,9),true,(696377/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[41, 44],⟨areaIndex (0,5,9),true,(723971/1000000)⟩⟩, .regular ⟨.polynomial 0,[336, 46],⟨areaIndex (2,5,9),true,(710827/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[12, 368, 353],⟨areaIndex (0,1,3),true,(37531/125000)⟩⟩, .regular ⟨.polynomial 105,[31, 50, 46],⟨areaIndex (1,3,5),true,(381767/500000)⟩⟩,
   .regular ⟨.polynomial 3,[51, 31, 327],⟨areaIndex (1,5,9),true,(11836/15625)⟩⟩, .regular ⟨.polynomial 111,[47, 28, 48],⟨areaIndex (2,3,5),true,(143139/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(143139/200000)⟩, ⟨areaIndex (1,5,9),true,(11836/15625)⟩, ⟨areaIndex (1,3,5),true,(381767/500000)⟩,
   ⟨areaIndex (0,1,3),true,(37531/125000)⟩, ⟨areaIndex (2,5,9),true,(710827/1000000)⟩, ⟨areaIndex (0,5,9),true,(723971/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(696377/1000000)⟩, ⟨areaIndex (3,7,8),false,(193117/1000000)⟩, ⟨areaIndex (1,8,9),false,(236791/500000)⟩,
   ⟨areaIndex (0,8,9),false,(426383/1000000)⟩, ⟨areaIndex (7,8,9),false,(106251/500000)⟩, ⟨areaIndex (2,5,7),false,(210559/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 66,[345, 18, 45],⟨areaIndex (2,4,9),true,(243733/500000)⟩⟩, .regular ⟨.polynomial 69,[379, 2, 376, 36, 38],⟨areaIndex (0,1,9),true,(114719/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[34, 346, 2, 348, 24],⟨areaIndex (2,3,7),true,(119009/500000)⟩⟩, .regular ⟨.polynomial 71,[349, 7, 2, 347, 25],⟨areaIndex (2,7,9),true,(231193/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[34, 342, 3, 344, 25],⟨areaIndex (4,5,9),true,(58883/500000)⟩⟩, .regular ⟨.polynomial 99,[21, 30, 370, 64, 25],⟨areaIndex (1,7,9),true,(33957/250000)⟩⟩,
   .regular ⟨.polynomial 75,[357, 2, 0, 347, 16],⟨areaIndex (1,2,7),true,(10039/62500)⟩⟩, .regular ⟨.polynomial 16,[353, 32, 351, 33, 24],⟨areaIndex (4,5,7),true,(164711/1000000)⟩⟩,
   .regular ⟨.polynomial 113,[42, 341, 359, 250, 15],⟨areaIndex (1,4,8),true,(214173/1000000)⟩⟩, .regular ⟨.polynomial 22,[49, 4, 14, 347, 330],⟨areaIndex (3,5,9),true,(60373/500000)⟩⟩,
   .regular ⟨.polynomial 28,[343, 8, 361, 16, 1, 375, 19],⟨areaIndex (1,4,7),true,(1789/8000)⟩⟩, .regular ⟨.polynomial 78,[40, 5, 340, 4, 15, 362, 39],⟨areaIndex (1,5,7),true,(295789/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(295789/1000000)⟩, ⟨areaIndex (1,4,7),true,(1789/8000)⟩, ⟨areaIndex (3,5,9),true,(60373/500000)⟩,
   ⟨areaIndex (1,4,8),true,(214173/1000000)⟩, ⟨areaIndex (4,5,7),true,(164711/1000000)⟩, ⟨areaIndex (1,2,7),true,(10039/62500)⟩,
   ⟨areaIndex (1,7,9),true,(33957/250000)⟩, ⟨areaIndex (4,5,9),true,(58883/500000)⟩, ⟨areaIndex (2,7,9),true,(231193/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(119009/500000)⟩, ⟨areaIndex (0,1,9),true,(114719/1000000)⟩, ⟨areaIndex (2,4,9),true,(243733/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 79,[8, 27, 377, 48, 54, 363, 20],⟨areaIndex (0,2,7),true,(18371/100000)⟩⟩, .regular ⟨.polynomial 80,[39, 28, 378, 4, 19, 364, 21],⟨areaIndex (0,4,7),true,(288627/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[39, 29, 379, 67, 19, 365, 22],⟨areaIndex (0,5,7),true,(319637/1000000)⟩⟩, .regular ⟨.polynomial 114,[31, 360, 366, 59, 30, 361, 334],⟨areaIndex (0,7,8),true,(97533/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[388, 15, 381, 48, 56, 362, 341],⟨areaIndex (3,7,9),true,(36707/250000)⟩⟩, .regular ⟨.polynomial 84,[346, 61, 56, 47, 22, 362, 41],⟨areaIndex (0,5,8),true,(335933/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[20, 363, 67, 56, 52, 48, 39],⟨areaIndex (1,5,8),true,(35641/100000)⟩⟩, .regular ⟨.polynomial 86,[376, 364, 370, 51, 53, 365, 338],⟨areaIndex (3,7,8),true,(54199/500000)⟩⟩,
   .regular ⟨.polynomial 88,[47, 365, 0, 50, 69, 366, 41],⟨areaIndex (5,7,8),true,(25491/200000)⟩⟩, .regular ⟨.polynomial 89,[350, 53, 356, 51, 11, 366, 45],⟨areaIndex (3,5,8),true,(69599/500000)⟩⟩,
   .regular ⟨.polynomial 115,[2, 21, 357, 368, 5, 367, 43],⟨areaIndex (7,8,9),true,(114489/1000000)⟩⟩, .regular ⟨.polynomial 90,[9, 352, 356, 28, 7, 18, 35],⟨areaIndex (0,4,8),true,(110547/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(110547/500000)⟩, ⟨areaIndex (7,8,9),true,(114489/1000000)⟩, ⟨areaIndex (3,5,8),true,(69599/500000)⟩,
   ⟨areaIndex (5,7,8),true,(25491/200000)⟩, ⟨areaIndex (3,7,8),true,(54199/500000)⟩, ⟨areaIndex (1,5,8),true,(35641/100000)⟩,
   ⟨areaIndex (0,5,8),true,(335933/1000000)⟩, ⟨areaIndex (3,7,9),true,(36707/250000)⟩, ⟨areaIndex (0,7,8),true,(97533/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(319637/1000000)⟩, ⟨areaIndex (0,4,7),true,(288627/1000000)⟩, ⟨areaIndex (0,2,7),true,(18371/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 32,[47, 353, 58, 28, 60, 14, 339],⟨areaIndex (2,3,8),true,(279163/1000000)⟩⟩, .regular ⟨.polynomial 116,[28, 4, 66, 376, 400, 5, 342],⟨areaIndex (0,7,8),true,(100567/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[58, 355, 366, 44, 56, 361, 278],⟨areaIndex (4,8,9),true,(29251/250000)⟩⟩, .regular ⟨.polynomial 102,[14, 13, 373],⟨areaIndex (0,2,4),true,(565337/1000000)⟩⟩,
   .regular ⟨.polynomial 117,[15, 13, 39],⟨areaIndex (0,2,5),true,(73197/250000)⟩⟩, .regular ⟨.polynomial 107,[16, 3, 370],⟨areaIndex (0,2,8),true,(377277/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[0, 39, 48],⟨areaIndex (0,2,9),true,(230367/1000000)⟩⟩, .regular ⟨.polynomial 36,[402, 7, 273],⟨areaIndex (0,3,4),true,(232729/500000)⟩⟩,
   .regular ⟨.polynomial 109,[403, 14, 10],⟨areaIndex (0,3,5),true,(568131/1000000)⟩⟩, .regular ⟨.polynomial 37,[405, 398, 16],⟨areaIndex (0,3,9),true,(83207/250000)⟩⟩,
   .regular ⟨.polynomial 118,[19, 354, 399],⟨areaIndex (5,7,9),false,(187/400)⟩⟩, .regular ⟨.polynomial 39,[9, 400, 12],⟨areaIndex (0,8,9),true,(38507/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(38507/125000)⟩, ⟨areaIndex (5,7,9),false,(187/400)⟩, ⟨areaIndex (0,3,9),true,(83207/250000)⟩,
   ⟨areaIndex (0,3,5),true,(568131/1000000)⟩, ⟨areaIndex (0,3,4),true,(232729/500000)⟩, ⟨areaIndex (0,2,9),true,(230367/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(377277/1000000)⟩, ⟨areaIndex (0,2,5),true,(73197/250000)⟩, ⟨areaIndex (0,2,4),true,(565337/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(29251/250000)⟩, ⟨areaIndex (0,7,8),true,(100567/1000000)⟩, ⟨areaIndex (2,3,8),true,(279163/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 91,[29, 387, 377],⟨areaIndex (1,2,8),true,(5416/15625)⟩⟩, .regular ⟨.polynomial 103,[0, 45, 55],⟨areaIndex (1,2,9),true,(30503/200000)⟩⟩,
   .regular ⟨.polynomial 92,[395, 389, 18],⟨areaIndex (1,3,8),true,(147199/500000)⟩⟩, .regular ⟨.polynomial 43,[14, 384, 281],⟨areaIndex (2,3,4),true,(523527/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[15, 69, 18],⟨areaIndex (2,3,5),true,(144991/200000)⟩⟩, .regular ⟨.polynomial 44,[387, 385, 33],⟨areaIndex (2,4,5),true,(350711/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[386, 383, 21],⟨areaIndex (2,5,8),true,(62691/200000)⟩⟩, .regular ⟨.polynomial 47,[0, 355, 372],⟨areaIndex (2,8,9),false,(101981/250000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 24, 23],⟨areaIndex (3,5,7),true,(375051/1000000)⟩⟩, .regular ⟨.polynomial 104,[378, 18, 22],⟨areaIndex (4,7,9),true,(324493/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[25, 375, 23],⟨areaIndex (5,7,9),true,(10467/31250)⟩⟩, .regular ⟨.polynomial 50,[15],⟨areaIndex (0,1,3),false,(267271/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(267271/500000)⟩, ⟨areaIndex (5,7,9),true,(10467/31250)⟩, ⟨areaIndex (4,7,9),true,(324493/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(375051/1000000)⟩, ⟨areaIndex (2,8,9),false,(101981/250000)⟩, ⟨areaIndex (2,5,8),true,(62691/200000)⟩,
   ⟨areaIndex (2,4,5),true,(350711/1000000)⟩, ⟨areaIndex (2,3,5),true,(144991/200000)⟩, ⟨areaIndex (2,3,4),true,(523527/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(147199/500000)⟩, ⟨areaIndex (1,2,9),true,(30503/200000)⟩, ⟨areaIndex (1,2,8),true,(5416/15625)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 51,[6],⟨areaIndex (2,4,9),false,(649289/1000000)⟩⟩, .support 53 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [15, 1] ⟨areaIndex (1,3,9),true,(158917/1000000)⟩,
   .regular ⟨.polynomial 57,[10],⟨areaIndex (2,4,5),false,(476473/1000000)⟩⟩, .regular ⟨.polynomial 57,[9],⟨areaIndex (2,3,4),false,(649289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,0,5, false⟩,[372, 5, 417, 37, 372],⟨areaIndex (0,5,7),false,(452193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,5, false⟩,[373, 382, 17, 35, 373],⟨areaIndex (0,5,8),false,(479081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,2,5, false⟩,[374, 383, 18, 36, 25, 366],⟨areaIndex (2,5,8),false,(8247/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[64, 32, 420, 29, 433, 18, 17],⟨areaIndex (1,2,7),true,(40589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[373, 34, 37, 17, 18, 404, 60],⟨areaIndex (2,8,9),true,(285059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,2,9, true⟩,[65, 34, 51, 408, 375, 13],⟨areaIndex (2,7,9),false,(89337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[310, 13, 402, 55, 436, 61, 433],⟨areaIndex (0,1,7),true,(457/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[311, 37, 16, 34, 437, 62, 434],⟨areaIndex (0,1,8),true,(164623/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(164623/1000000)⟩, ⟨areaIndex (0,1,7),true,(457/4000)⟩, ⟨areaIndex (2,7,9),false,(89337/250000)⟩,
   ⟨areaIndex (2,8,9),true,(285059/1000000)⟩, ⟨areaIndex (1,2,7),true,(40589/250000)⟩, ⟨areaIndex (2,5,8),false,(8247/20000)⟩,
   ⟨areaIndex (0,5,8),false,(479081/1000000)⟩, ⟨areaIndex (0,5,7),false,(452193/1000000)⟩, ⟨areaIndex (2,3,4),false,(649289/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(476473/1000000)⟩, ⟨areaIndex (1,3,9),true,(158917/1000000)⟩, ⟨areaIndex (2,4,9),false,(649289/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 52, 404, 406, 20, 19],⟨areaIndex (2,3,7),true,(243683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 53, 405, 407, 313, 401],⟨areaIndex (3,5,7),false,(8356/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,8,9, false⟩,[7, 41, 403, 406, 18, 391],⟨areaIndex (7,8,9),false,(101473/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,9, true⟩,[375, 392, 6, 20, 32, 383],⟨areaIndex (0,8,9),false,(82911/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[376, 393, 7, 21, 26, 379],⟨areaIndex (1,8,9),false,(115569/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[377, 394, 8, 22, 4, 3, 48],⟨areaIndex (3,7,8),false,(183533/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[407, 43],⟨areaIndex (2,5,9),true,(714339/1000000)⟩⟩, .regular ⟨.polynomial 58,[8, 439, 424],⟨areaIndex (0,1,3),true,(1201/4000)⟩⟩,
   .regular ⟨.polynomial 1,[54, 433, 22],⟨areaIndex (0,4,9),true,(17653/25000)⟩⟩, .regular ⟨.polynomial 119,[54, 434, 22],⟨areaIndex (0,5,9),true,(747581/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 59, 416],⟨areaIndex (1,2,4),true,(478981/1000000)⟩⟩, .regular ⟨.polynomial 62,[15, 422, 412],⟨areaIndex (1,2,8),true,(87089/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(87089/250000)⟩, ⟨areaIndex (1,2,4),true,(478981/1000000)⟩, ⟨areaIndex (0,5,9),true,(747581/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(17653/25000)⟩, ⟨areaIndex (0,1,3),true,(1201/4000)⟩, ⟨areaIndex (2,5,9),true,(714339/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(183533/1000000)⟩, ⟨areaIndex (1,8,9),false,(115569/250000)⟩, ⟨areaIndex (0,8,9),false,(82911/200000)⟩,
   ⟨areaIndex (7,8,9),false,(101473/500000)⟩, ⟨areaIndex (3,5,7),false,(8356/15625)⟩, ⟨areaIndex (2,3,7),true,(243683/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 105,[33, 53, 50],⟨areaIndex (1,3,5),true,(395003/500000)⟩⟩, .regular ⟨.polynomial 66,[418, 16, 46],⟨areaIndex (2,4,9),true,(495063/1000000)⟩⟩,
   .regular ⟨.polynomial 120,[2, 24, 36, 35, 9],⟨areaIndex (1,2,3),true,(108441/500000)⟩⟩, .regular ⟨.polynomial 71,[421, 8, 1, 419, 24],⟨areaIndex (2,7,9),true,(29507/125000)⟩⟩,
   .regular ⟨.polynomial 112,[34, 414, 2, 416, 24],⟨areaIndex (4,5,9),true,(121143/1000000)⟩⟩, .regular ⟨.polynomial 99,[18, 30, 442, 65, 24],⟨areaIndex (1,7,9),true,(145459/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[429, 2, 0, 419, 15],⟨areaIndex (1,2,7),true,(174829/1000000)⟩⟩, .regular ⟨.polynomial 16,[425, 32, 423, 33, 21],⟨areaIndex (4,5,7),true,(85809/500000)⟩⟩,
   .regular ⟨.polynomial 121,[20, 57, 44, 431, 15],⟨areaIndex (0,7,8),true,(20549/200000)⟩⟩, .regular ⟨.polynomial 113,[42, 414, 432, 323, 15],⟨areaIndex (1,4,8),true,(56469/250000)⟩⟩,
   .regular ⟨.polynomial 22,[48, 5, 12, 420, 403],⟨areaIndex (3,5,9),true,(31201/250000)⟩⟩, .regular ⟨.polynomial 78,[40, 5, 412, 4, 16, 434, 39],⟨areaIndex (1,5,7),true,(39311/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(39311/125000)⟩, ⟨areaIndex (3,5,9),true,(31201/250000)⟩, ⟨areaIndex (1,4,8),true,(56469/250000)⟩,
   ⟨areaIndex (0,7,8),true,(20549/200000)⟩, ⟨areaIndex (4,5,7),true,(85809/500000)⟩, ⟨areaIndex (1,2,7),true,(174829/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(145459/1000000)⟩, ⟨areaIndex (4,5,9),true,(121143/1000000)⟩, ⟨areaIndex (2,7,9),true,(29507/125000)⟩,
   ⟨areaIndex (1,2,3),true,(108441/500000)⟩, ⟨areaIndex (2,4,9),true,(495063/1000000)⟩, ⟨areaIndex (1,3,5),true,(395003/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 79,[8, 24, 449, 12, 53, 435, 19],⟨areaIndex (0,2,7),true,(200489/1000000)⟩⟩, .regular ⟨.polynomial 80,[39, 25, 450, 3, 16, 436, 20],⟨areaIndex (0,4,7),true,(151527/500000)⟩⟩,
   .regular ⟨.polynomial 81,[39, 26, 451, 67, 16, 437, 21],⟨areaIndex (0,5,7),true,(341377/1000000)⟩⟩, .regular ⟨.polynomial 81,[40, 27, 452, 68, 17, 438, 34],⟨areaIndex (1,8,9),true,(348989/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[460, 14, 453, 48, 54, 434, 413],⟨areaIndex (3,7,9),true,(37127/250000)⟩⟩, .regular ⟨.polynomial 84,[418, 61, 53, 47, 19, 434, 40],⟨areaIndex (0,5,8),true,(354449/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[17, 435, 68, 19, 51, 48, 38],⟨areaIndex (1,5,8),true,(374859/1000000)⟩⟩, .regular ⟨.polynomial 86,[448, 436, 442, 51, 52, 437, 410],⟨areaIndex (3,7,8),true,(54593/500000)⟩⟩,
   .regular ⟨.polynomial 87,[443, 18, 4, 438, 14, 437, 411],⟨areaIndex (7,8,9),true,(59303/500000)⟩⟩, .regular ⟨.polynomial 88,[48, 438, 1, 51, 71, 439, 41],⟨areaIndex (5,7,8),true,(66317/500000)⟩⟩,
   .regular ⟨.polynomial 89,[423, 54, 429, 52, 11, 439, 45],⟨areaIndex (3,5,8),true,(17887/125000)⟩⟩, .regular ⟨.polynomial 29,[424, 10, 59, 439, 25, 436, 41],⟨areaIndex (2,7,9),true,(243841/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(243841/1000000)⟩, ⟨areaIndex (3,5,8),true,(17887/125000)⟩, ⟨areaIndex (5,7,8),true,(66317/500000)⟩,
   ⟨areaIndex (7,8,9),true,(59303/500000)⟩, ⟨areaIndex (3,7,8),true,(54593/500000)⟩, ⟨areaIndex (1,5,8),true,(374859/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(354449/1000000)⟩, ⟨areaIndex (3,7,9),true,(37127/250000)⟩, ⟨areaIndex (1,8,9),true,(348989/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(341377/1000000)⟩, ⟨areaIndex (0,4,7),true,(151527/500000)⟩, ⟨areaIndex (0,2,7),true,(200489/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 90,[10, 425, 429, 26, 15, 19, 61],⟨areaIndex (0,4,8),true,(235627/1000000)⟩⟩, .regular ⟨.polynomial 32,[22, 426, 58, 30, 25, 14, 412],⟨areaIndex (2,3,8),true,(143029/500000)⟩⟩,
   .regular ⟨.polynomial 116,[30, 4, 65, 449, 473, 6, 415],⟨areaIndex (0,7,8),true,(51917/500000)⟩⟩, .regular ⟨.polynomial 101,[59, 428, 439, 42, 57, 434, 351],⟨areaIndex (4,8,9),true,(118869/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[15, 14, 446],⟨areaIndex (0,2,4),true,(596543/1000000)⟩⟩, .regular ⟨.polynomial 107,[16, 2, 442],⟨areaIndex (0,2,8),true,(397323/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[0, 38, 45],⟨areaIndex (0,2,9),true,(267827/1000000)⟩⟩, .regular ⟨.polynomial 36,[474, 6, 345],⟨areaIndex (0,3,4),true,(479991/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[476, 469, 15],⟨areaIndex (0,3,9),true,(83627/250000)⟩⟩, .regular ⟨.polynomial 122,[19, 470, 59],⟨areaIndex (0,4,9),true,(720547/1000000)⟩⟩,
   .regular ⟨.polynomial 118,[19, 426, 471],⟨areaIndex (5,7,9),false,(1393/3125)⟩⟩, .regular ⟨.polynomial 39,[8, 472, 14],⟨areaIndex (0,8,9),true,(3943/12500)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(3943/12500)⟩, ⟨areaIndex (5,7,9),false,(1393/3125)⟩, ⟨areaIndex (0,4,9),true,(720547/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(83627/250000)⟩, ⟨areaIndex (0,3,4),true,(479991/1000000)⟩, ⟨areaIndex (0,2,9),true,(267827/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(397323/1000000)⟩, ⟨areaIndex (0,2,4),true,(596543/1000000)⟩, ⟨areaIndex (4,8,9),true,(118869/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(51917/500000)⟩, ⟨areaIndex (2,3,8),true,(143029/500000)⟩, ⟨areaIndex (0,4,8),true,(235627/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 41,[426, 423, 41],⟨areaIndex (1,2,5),false,(354191/500000)⟩⟩, .regular ⟨.polynomial 91,[30, 460, 450],⟨areaIndex (1,2,8),true,(360829/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[0, 45, 53],⟨areaIndex (1,2,9),true,(45903/250000)⟩⟩, .regular ⟨.polynomial 92,[468, 462, 19],⟨areaIndex (1,3,8),true,(147593/500000)⟩⟩,
   .regular ⟨.polynomial 42,[463, 34, 19],⟨areaIndex (1,8,9),true,(71413/200000)⟩⟩, .regular ⟨.polynomial 43,[15, 458, 355],⟨areaIndex (2,3,4),true,(265211/500000)⟩⟩,
   .regular ⟨.polynomial 110,[16, 71, 19],⟨areaIndex (2,3,5),true,(742609/1000000)⟩⟩, .regular ⟨.polynomial 44,[461, 459, 35],⟨areaIndex (2,4,5),true,(178809/500000)⟩⟩,
   .regular ⟨.polynomial 46,[460, 457, 22],⟨areaIndex (2,5,8),true,(159317/500000)⟩⟩, .regular ⟨.polynomial 47,[0, 429, 446],⟨areaIndex (2,8,9),false,(80549/200000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 26, 24],⟨areaIndex (3,5,7),true,(96229/250000)⟩⟩, .regular ⟨.polynomial 104,[452, 19, 26],⟨areaIndex (4,7,9),true,(13219/40000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(13219/40000)⟩, ⟨areaIndex (3,5,7),true,(96229/250000)⟩, ⟨areaIndex (2,8,9),false,(80549/200000)⟩,
   ⟨areaIndex (2,5,8),true,(159317/500000)⟩, ⟨areaIndex (2,4,5),true,(178809/500000)⟩, ⟨areaIndex (2,3,5),true,(742609/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(265211/500000)⟩, ⟨areaIndex (1,8,9),true,(71413/200000)⟩, ⟨areaIndex (1,3,8),true,(147593/500000)⟩,
   ⟨areaIndex (1,2,9),true,(45903/250000)⟩, ⟨areaIndex (1,2,8),true,(360829/1000000)⟩, ⟨areaIndex (1,2,5),false,(354191/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 49,[26, 449, 27],⟨areaIndex (5,7,9),true,(4303/12500)⟩⟩, .regular ⟨.polynomial 50,[17],⟨areaIndex (0,1,3),false,(520009/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[6],⟨areaIndex (2,4,9),false,(321191/500000)⟩⟩, .support 53 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [18, 1] ⟨areaIndex (1,3,9),true,(164471/1000000)⟩,
   .regular ⟨.polynomial 57,[10],⟨areaIndex (2,4,5),false,(234789/500000)⟩⟩, .regular ⟨.polynomial 57,[9],⟨areaIndex (2,3,4),false,(321191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,0,5, false⟩,[446, 5, 491, 39, 446],⟨areaIndex (0,5,7),false,(442897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[447, 6, 492, 40, 502, 442],⟨areaIndex (1,5,7),false,(445533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,0,5, false⟩,[448, 457, 20, 38, 448],⟨areaIndex (0,5,8),false,(471697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[449, 458, 21, 39, 504, 444],⟨areaIndex (1,5,8),false,(503417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,9, true⟩,[450, 459, 22, 40, 24, 53],⟨areaIndex (4,8,9),true,(59777/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[67, 38, 496, 32, 509, 21, 20],⟨areaIndex (1,2,7),true,(175779/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(175779/1000000)⟩, ⟨areaIndex (4,8,9),true,(59777/500000)⟩, ⟨areaIndex (1,5,8),false,(503417/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(471697/1000000)⟩, ⟨areaIndex (1,5,7),false,(445533/1000000)⟩, ⟨areaIndex (0,5,7),false,(442897/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(321191/500000)⟩, ⟨areaIndex (2,4,5),false,(234789/500000)⟩, ⟨areaIndex (1,3,9),true,(164471/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(321191/500000)⟩, ⟨areaIndex (0,1,3),false,(520009/1000000)⟩, ⟨areaIndex (5,7,9),true,(4303/12500)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[449, 37, 41, 20, 21, 480, 65],⟨areaIndex (2,8,9),true,(145663/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,8, true⟩,[68, 40, 55, 484, 73, 25],⟨areaIndex (0,7,8),true,(105697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,2,9, true⟩,[69, 41, 56, 485, 452, 16],⟨areaIndex (2,7,9),false,(175947/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[387, 40, 18, 37, 513, 67, 510],⟨areaIndex (0,1,8),true,(10363/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 56, 480, 482, 22, 21],⟨areaIndex (2,3,7),true,(252123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 57, 481, 483, 389, 477],⟨areaIndex (3,5,7),false,(529319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,7, true⟩,[450, 467, 5, 21, 53, 11, 503],⟨areaIndex (0,7,8),false,(159749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,9, true⟩,[451, 468, 6, 22, 36, 459],⟨areaIndex (0,8,9),false,(10117/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[452, 469, 7, 23, 29, 455],⟨areaIndex (1,8,9),false,(90527/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[453, 470, 8, 24, 4, 3, 52],⟨areaIndex (3,7,8),false,(87437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,7,9, true⟩,[454, 471, 9, 25, 46, 35],⟨areaIndex (7,8,9),false,(96301/500000)⟩⟩, .regular ⟨.polynomial 0,[484, 50],⟨areaIndex (2,5,9),true,(89807/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(89807/125000)⟩, ⟨areaIndex (7,8,9),false,(96301/500000)⟩, ⟨areaIndex (3,7,8),false,(87437/500000)⟩,
   ⟨areaIndex (1,8,9),false,(90527/200000)⟩, ⟨areaIndex (0,8,9),false,(10117/25000)⟩, ⟨areaIndex (0,7,8),false,(159749/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(529319/1000000)⟩, ⟨areaIndex (2,3,7),true,(252123/1000000)⟩, ⟨areaIndex (0,1,8),true,(10363/62500)⟩,
   ⟨areaIndex (2,7,9),false,(175947/500000)⟩, ⟨areaIndex (0,7,8),true,(105697/1000000)⟩, ⟨areaIndex (2,8,9),true,(145663/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 1,[58, 509, 24],⟨areaIndex (0,4,9),true,(726529/1000000)⟩⟩, .regular ⟨.polynomial 119,[58, 510, 24],⟨areaIndex (0,5,9),true,(778617/1000000)⟩⟩,
   .regular ⟨.polynomial 123,[12, 511, 53],⟨areaIndex (0,8,9),true,(317303/1000000)⟩⟩, .regular ⟨.polynomial 62,[15, 498, 488],⟨areaIndex (1,2,8),true,(361779/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[57, 35, 477],⟨areaIndex (1,5,9),true,(206231/250000)⟩⟩, .regular ⟨.polynomial 66,[494, 16, 18],⟨areaIndex (2,4,9),true,(12597/25000)⟩⟩,
   .regular ⟨.polynomial 68,[483, 19, 57],⟨areaIndex (4,7,9),true,(8279/25000)⟩⟩, .regular ⟨.polynomial 69,[529, 2, 526, 40, 42],⟨areaIndex (0,1,9),true,(26481/200000)⟩⟩,
   .regular ⟨.polynomial 120,[4, 28, 41, 40, 11],⟨areaIndex (1,2,3),true,(251199/1000000)⟩⟩, .regular ⟨.polynomial 112,[37, 491, 3, 493, 27],⟨areaIndex (4,5,9),true,(62361/500000)⟩⟩,
   .regular ⟨.polynomial 124,[526, 70, 67, 511, 16],⟨areaIndex (0,1,7),true,(115233/1000000)⟩⟩, .regular ⟨.polynomial 99,[0, 34, 520, 71, 28],⟨areaIndex (1,7,9),true,(389/2500)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(389/2500)⟩, ⟨areaIndex (0,1,7),true,(115233/1000000)⟩, ⟨areaIndex (4,5,9),true,(62361/500000)⟩,
   ⟨areaIndex (1,2,3),true,(251199/1000000)⟩, ⟨areaIndex (0,1,9),true,(26481/200000)⟩, ⟨areaIndex (4,7,9),true,(8279/25000)⟩,
   ⟨areaIndex (2,4,9),true,(12597/25000)⟩, ⟨areaIndex (1,5,9),true,(206231/250000)⟩, ⟨areaIndex (1,2,8),true,(361779/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(317303/1000000)⟩, ⟨areaIndex (0,5,9),true,(778617/1000000)⟩, ⟨areaIndex (0,4,9),true,(726529/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 125,[528, 35, 521, 37, 29],⟨areaIndex (3,7,9),true,(38277/250000)⟩⟩, .regular ⟨.polynomial 75,[508, 61, 1, 498, 14],⟨areaIndex (1,2,7),true,(96437/500000)⟩⟩,
   .regular ⟨.polynomial 16,[504, 37, 502, 7, 23],⟨areaIndex (4,5,7),true,(178497/1000000)⟩⟩, .regular ⟨.polynomial 126,[23, 65, 69, 510, 29],⟨areaIndex (0,7,8),true,(21833/200000)⟩⟩,
   .regular ⟨.polynomial 113,[48, 493, 511, 402, 18],⟨areaIndex (1,4,8),true,(5937/25000)⟩⟩, .regular ⟨.polynomial 22,[56, 7, 15, 499, 482],⟨areaIndex (3,5,9),true,(5187/40000)⟩⟩,
   .regular ⟨.polynomial 28,[495, 10, 513, 17, 1, 527, 22],⟨areaIndex (1,4,7),true,(3937/15625)⟩⟩, .regular ⟨.polynomial 78,[46, 7, 492, 5, 19, 514, 35],⟨areaIndex (2,8,9),true,(301511/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[68, 28, 529, 16, 61, 515, 23],⟨areaIndex (0,2,7),true,(54671/250000)⟩⟩, .regular ⟨.polynomial 80,[14, 29, 530, 4, 20, 516, 24],⟨areaIndex (0,4,7),true,(159689/500000)⟩⟩,
   .regular ⟨.polynomial 81,[45, 30, 531, 75, 20, 517, 25],⟨areaIndex (0,5,7),true,(181549/500000)⟩⟩, .regular ⟨.polynomial 81,[46, 31, 532, 76, 21, 518, 40],⟨areaIndex (1,8,9),true,(371081/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(371081/1000000)⟩, ⟨areaIndex (0,5,7),true,(181549/500000)⟩, ⟨areaIndex (0,4,7),true,(159689/500000)⟩,
   ⟨areaIndex (0,2,7),true,(54671/250000)⟩, ⟨areaIndex (2,8,9),true,(301511/1000000)⟩, ⟨areaIndex (1,4,7),true,(3937/15625)⟩,
   ⟨areaIndex (3,5,9),true,(5187/40000)⟩, ⟨areaIndex (1,4,8),true,(5937/25000)⟩, ⟨areaIndex (0,7,8),true,(21833/200000)⟩,
   ⟨areaIndex (4,5,7),true,(178497/1000000)⟩, ⟨areaIndex (1,2,7),true,(96437/500000)⟩, ⟨areaIndex (3,7,9),true,(38277/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 114,[13, 513, 519, 67, 32, 514, 29],⟨areaIndex (1,2,4),true,(510897/1000000)⟩⟩, .regular ⟨.polynomial 84,[498, 68, 22, 53, 23, 514, 46],⟨areaIndex (0,5,8),true,(375731/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[499, 69, 23, 54, 24, 515, 41],⟨areaIndex (2,4,9),true,(511691/1000000)⟩⟩, .regular ⟨.polynomial 86,[528, 516, 522, 57, 59, 517, 490],⟨areaIndex (3,7,8),true,(110107/1000000)⟩⟩,
   .regular ⟨.polynomial 127,[501, 3, 4, 56, 23, 517, 49],⟨areaIndex (1,5,8),true,(199987/500000)⟩⟩, .regular ⟨.polynomial 87,[524, 2, 5, 519, 17, 518, 492],⟨areaIndex (7,8,9),true,(62231/500000)⟩⟩,
   .regular ⟨.polynomial 88,[55, 519, 2, 58, 79, 520, 48],⟨areaIndex (5,7,8),true,(137739/1000000)⟩⟩, .regular ⟨.polynomial 89,[504, 61, 510, 59, 13, 520, 52],⟨areaIndex (3,5,8),true,(73669/500000)⟩⟩,
   .regular ⟨.polynomial 29,[505, 11, 29, 520, 30, 517, 47],⟨areaIndex (2,7,9),true,(259187/1000000)⟩⟩, .regular ⟨.polynomial 128,[506, 11, 30, 18, 31, 510, 48],⟨areaIndex (4,7,9),true,(336553/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[25, 507, 66, 34, 30, 16, 493],⟨areaIndex (2,3,8),true,(294837/1000000)⟩⟩, .regular ⟨.polynomial 129,[24, 551, 536],⟨areaIndex (0,1,3),true,(301233/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(301233/1000000)⟩, ⟨areaIndex (2,3,8),true,(294837/1000000)⟩, ⟨areaIndex (4,7,9),true,(336553/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(259187/1000000)⟩, ⟨areaIndex (3,5,8),true,(73669/500000)⟩, ⟨areaIndex (5,7,8),true,(137739/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(62231/500000)⟩, ⟨areaIndex (1,5,8),true,(199987/500000)⟩, ⟨areaIndex (3,7,8),true,(110107/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(511691/1000000)⟩, ⟨areaIndex (0,5,8),true,(375731/1000000)⟩, ⟨areaIndex (1,2,4),true,(510897/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 102,[15, 14, 526],⟨areaIndex (0,2,4),true,(315531/500000)⟩⟩, .regular ⟨.polynomial 37,[553, 546, 24],⟨areaIndex (0,3,9),true,(84777/250000)⟩⟩,
   .regular ⟨.polynomial 122,[16, 547, 4],⟨areaIndex (0,4,9),true,(748931/1000000)⟩⟩, .regular ⟨.polynomial 118,[16, 503, 548],⟨areaIndex (5,7,9),false,(424039/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[24, 549, 10],⟨areaIndex (0,8,9),true,(326627/1000000)⟩⟩, .regular ⟨.polynomial 91,[27, 536, 526],⟨areaIndex (1,2,8),true,(189437/500000)⟩⟩,
   .regular ⟨.polynomial 103,[0, 45, 22],⟨areaIndex (1,2,9),true,(911/4000)⟩⟩, .regular ⟨.polynomial 92,[544, 538, 15],⟨areaIndex (1,3,8),true,(296107/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[539, 32, 14],⟨areaIndex (1,8,9),true,(186531/500000)⟩⟩, .regular ⟨.polynomial 43,[10, 534, 431],⟨areaIndex (2,3,4),true,(539201/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[11, 73, 14],⟨areaIndex (2,3,5),true,(760809/1000000)⟩⟩, .regular ⟨.polynomial 44,[537, 535, 32],⟨areaIndex (2,4,5),true,(364497/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(364497/1000000)⟩, ⟨areaIndex (2,3,5),true,(760809/1000000)⟩, ⟨areaIndex (2,3,4),true,(539201/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(186531/500000)⟩, ⟨areaIndex (1,3,8),true,(296107/1000000)⟩, ⟨areaIndex (1,2,9),true,(911/4000)⟩,
   ⟨areaIndex (1,2,8),true,(189437/500000)⟩, ⟨areaIndex (0,8,9),true,(326627/1000000)⟩, ⟨areaIndex (5,7,9),false,(424039/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(748931/1000000)⟩, ⟨areaIndex (0,3,9),true,(84777/250000)⟩, ⟨areaIndex (0,2,4),true,(315531/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 46,[536, 533, 17],⟨areaIndex (2,5,8),true,(323739/1000000)⟩⟩, .regular ⟨.polynomial 47,[0, 505, 522],⟨areaIndex (2,8,9),false,(9941/25000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 22, 19],⟨areaIndex (3,5,7),true,(24699/62500)⟩⟩, .regular ⟨.polynomial 49,[20, 524, 21],⟨areaIndex (5,7,9),true,(355201/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[4],⟨areaIndex (2,4,9),false,(635503/1000000)⟩⟩, .regular ⟨.polynomial 56,[6],⟨areaIndex (3,4,5),false,(239191/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[8],⟨areaIndex (2,4,5),false,(460799/1000000)⟩⟩, .regular ⟨.polynomial 57,[7],⟨areaIndex (2,3,4),false,(635503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,0,5, false⟩,[520, 4, 565, 33, 520],⟨areaIndex (0,5,7),false,(6749/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[521, 5, 566, 34, 576, 516],⟨areaIndex (1,5,7),false,(6757/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[522, 531, 17, 32, 577, 517],⟨areaIndex (1,5,8),false,(98249/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,9, true⟩,[523, 532, 18, 33, 20, 49],⟨areaIndex (4,8,9),true,(125421/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(125421/1000000)⟩, ⟨areaIndex (1,5,8),false,(98249/200000)⟩, ⟨areaIndex (1,5,7),false,(6757/15625)⟩,
   ⟨areaIndex (0,5,7),false,(6749/15625)⟩, ⟨areaIndex (2,3,4),false,(635503/1000000)⟩, ⟨areaIndex (2,4,5),false,(460799/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(239191/1000000)⟩, ⟨areaIndex (2,4,9),false,(635503/1000000)⟩, ⟨areaIndex (5,7,9),true,(355201/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(24699/62500)⟩, ⟨areaIndex (2,8,9),false,(9941/25000)⟩, ⟨areaIndex (2,5,8),true,(323739/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[524, 533, 19, 34, 37, 20],⟨areaIndex (5,7,8),false,(91751/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[65, 31, 570, 45, 583, 19, 18],⟨areaIndex (1,2,7),true,(97523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,9, false⟩,[521, 535, 17, 33, 19, 62],⟨areaIndex (2,8,9),true,(75499/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[459, 31, 14, 28, 585, 27, 582],⟨areaIndex (0,1,8),true,(6693/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 49, 552, 554, 8, 10],⟨areaIndex (3,4,7),false,(427259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,7, true⟩,[521, 538, 2, 16, 44, 8, 574],⟨areaIndex (0,7,8),false,(931/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[522, 539, 3, 17, 23, 525],⟨areaIndex (1,8,9),false,(441591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,7,9, true⟩,[523, 540, 4, 18, 34, 27],⟨areaIndex (7,8,9),false,(177449/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[553, 38],⟨areaIndex (2,5,9),true,(90539/125000)⟩⟩, .regular ⟨.polynomial 119,[46, 578, 17],⟨areaIndex (0,5,9),true,(811299/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[8, 565, 555],⟨areaIndex (1,2,8),true,(190523/500000)⟩⟩, .regular ⟨.polynomial 105,[27, 42, 39],⟨areaIndex (1,3,5),true,(843419/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(843419/1000000)⟩, ⟨areaIndex (1,2,8),true,(190523/500000)⟩, ⟨areaIndex (0,5,9),true,(811299/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(90539/125000)⟩, ⟨areaIndex (7,8,9),false,(177449/1000000)⟩, ⟨areaIndex (1,8,9),false,(441591/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(931/6250)⟩, ⟨areaIndex (3,4,7),false,(427259/1000000)⟩, ⟨areaIndex (0,1,8),true,(6693/40000)⟩,
   ⟨areaIndex (2,8,9),true,(75499/250000)⟩, ⟨areaIndex (1,2,7),true,(97523/500000)⟩, ⟨areaIndex (5,7,8),false,(91751/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 3,[43, 27, 545],⟨areaIndex (1,5,9),true,(216509/250000)⟩⟩, .regular ⟨.polynomial 63,[6, 568, 43],⟨areaIndex (1,7,9),false,(224129/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[563, 11, 14],⟨areaIndex (2,4,9),true,(520417/1000000)⟩⟩, .regular ⟨.polynomial 68,[552, 15, 45],⟨areaIndex (4,7,9),true,(342883/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[28, 558, 1, 560, 20],⟨areaIndex (4,5,9),true,(64749/500000)⟩⟩, .regular ⟨.polynomial 130,[593, 58, 55, 578, 12],⟨areaIndex (0,1,7),true,(62181/500000)⟩⟩,
   .regular ⟨.polynomial 131,[0, 555, 56, 573, 12],⟨areaIndex (1,4,7),true,(277039/1000000)⟩⟩, .regular ⟨.polynomial 132,[1, 48, 56, 574, 21],⟨areaIndex (0,7,8),true,(1839/15625)⟩⟩,
   .regular ⟨.polynomial 132,[2, 49, 57, 575, 14],⟨areaIndex (1,5,7),true,(170843/500000)⟩⟩, .regular ⟨.polynomial 99,[3, 29, 590, 0, 24],⟨areaIndex (1,7,9),true,(43959/250000)⟩⟩,
   .regular ⟨.polynomial 125,[598, 30, 591, 31, 25],⟨areaIndex (3,7,9),true,(32313/200000)⟩⟩, .regular ⟨.polynomial 133,[3, 31, 592, 52, 26],⟨areaIndex (7,8,9),true,(126443/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(126443/1000000)⟩, ⟨areaIndex (3,7,9),true,(32313/200000)⟩, ⟨areaIndex (1,7,9),true,(43959/250000)⟩,
   ⟨areaIndex (1,5,7),true,(170843/500000)⟩, ⟨areaIndex (0,7,8),true,(1839/15625)⟩, ⟨areaIndex (1,4,7),true,(277039/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(62181/500000)⟩, ⟨areaIndex (4,5,9),true,(64749/500000)⟩, ⟨areaIndex (4,7,9),true,(342883/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(520417/1000000)⟩, ⟨areaIndex (1,7,9),false,(224129/1000000)⟩, ⟨areaIndex (1,5,9),true,(216509/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 75,[579, 51, 2, 569, 16],⟨areaIndex (1,2,7),true,(227993/1000000)⟩⟩, .regular ⟨.polynomial 134,[586, 9, 6, 2, 20],⟨areaIndex (1,7,9),true,(89697/500000)⟩⟩,
   .regular ⟨.polynomial 135,[587, 2, 581, 3, 12],⟨areaIndex (3,7,8),true,(23901/200000)⟩⟩, .regular ⟨.polynomial 100,[16, 55, 43, 38, 28],⟨areaIndex (2,3,8),true,(12377/40000)⟩⟩,
   .regular ⟨.polynomial 136,[0, 561, 39, 567, 38],⟨areaIndex (3,5,8),true,(37021/250000)⟩⟩, .regular ⟨.polynomial 22,[51, 12, 19, 571, 554],⟨areaIndex (3,5,9),true,(6781/50000)⟩⟩,
   .regular ⟨.polynomial 78,[41, 4, 563, 5, 21, 585, 40],⟨areaIndex (1,5,7),true,(184389/500000)⟩⟩, .regular ⟨.polynomial 81,[39, 27, 600, 62, 21, 586, 24],⟨areaIndex (0,5,7),true,(389687/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[40, 28, 601, 63, 22, 587, 35],⟨areaIndex (1,8,9),true,(398397/1000000)⟩⟩, .regular ⟨.polynomial 137,[41, 49, 10, 64, 3, 588, 26],⟨areaIndex (3,5,7),true,(206539/500000)⟩⟩,
   .regular ⟨.polynomial 114,[16, 583, 589, 57, 30, 584, 28],⟨areaIndex (1,2,4),true,(288049/500000)⟩⟩, .regular ⟨.polynomial 85,[23, 584, 6, 0, 51, 47, 39],⟨areaIndex (1,5,8),true,(213751/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(213751/500000)⟩, ⟨areaIndex (1,2,4),true,(288049/500000)⟩, ⟨areaIndex (3,5,7),true,(206539/500000)⟩,
   ⟨areaIndex (1,8,9),true,(398397/1000000)⟩, ⟨areaIndex (0,5,7),true,(389687/1000000)⟩, ⟨areaIndex (1,5,7),true,(184389/500000)⟩,
   ⟨areaIndex (3,5,9),true,(6781/50000)⟩, ⟨areaIndex (3,5,8),true,(37021/250000)⟩, ⟨areaIndex (2,3,8),true,(12377/40000)⟩,
   ⟨areaIndex (3,7,8),true,(23901/200000)⟩, ⟨areaIndex (1,7,9),true,(89697/500000)⟩, ⟨areaIndex (1,2,7),true,(227993/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 138,[5, 585, 591, 48, 0, 586, 35],⟨areaIndex (1,2,4),true,(588289/1000000)⟩⟩, .regular ⟨.polynomial 127,[570, 0, 4, 49, 24, 586, 44],⟨areaIndex (1,5,8),true,(44133/100000)⟩⟩,
   .regular ⟨.polynomial 127,[571, 1, 5, 50, 25, 587, 39],⟨areaIndex (2,4,9),true,(57093/100000)⟩⟩, .regular ⟨.polynomial 88,[5, 588, 12, 51, 10, 589, 43],⟨areaIndex (5,7,8),true,(150663/1000000)⟩⟩,
   .regular ⟨.polynomial 115,[13, 1, 579, 590, 17, 589, 44],⟨areaIndex (7,8,9),true,(28923/200000)⟩⟩, .regular ⟨.polynomial 139,[3, 560, 574],⟨areaIndex (1,8,9),false,(423329/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[597, 0, 1],⟨areaIndex (1,7,9),false,(92857/500000)⟩⟩, .regular ⟨.polynomial 49,[3, 576, 2],⟨areaIndex (5,7,9),true,(194139/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(194139/500000)⟩, ⟨areaIndex (1,7,9),false,(92857/500000)⟩, ⟨areaIndex (1,8,9),false,(423329/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(28923/200000)⟩, ⟨areaIndex (5,7,8),true,(150663/1000000)⟩, ⟨areaIndex (2,4,9),true,(57093/100000)⟩,
   ⟨areaIndex (1,5,8),true,(44133/100000)⟩, ⟨areaIndex (1,2,4),true,(588289/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def zeroTest : BaryTest := ⟨(0,9,5), 7,1,7, false⟩

def zeroInputs : List Endpoint := [⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (5,7,9),true,(194139/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(389687/1000000)⟩, ⟨areaIndex (0,1,7),true,(62181/500000)⟩, ⟨areaIndex (1,5,7),true,(184389/500000)⟩,
   ⟨areaIndex (1,7,9),false,(92857/500000)⟩]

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
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hsub : zeroInputs.all (state46.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb47 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-283656077/29337900000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmpppStage0
