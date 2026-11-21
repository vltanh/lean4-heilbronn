module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(669361/1000000)), ((21139/200000),(129537/250000)), ((117281/250000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((477303/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((256979/1000000),(181481/250000)), ((212863/1000000),(624479/1000000)), ((293983/1000000),(907/1000)), ((29253/62500),(54979/62500)), ((71/100),(1)), ((119863/1000000),(273939/500000))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(239092867/250000000)⟩,
   ⟨areaIndex (2,3,4),false,(860506103/1000000000)⟩, ⟨areaIndex (1,5,9),false,(95221296521/100000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,8),false,(21328608239/31250000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (239092867/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (860506103/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95221296521/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (21328608239/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 4 2 3 5 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 7 2 3 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 7 1 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 9 1 3 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 0 4 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 3 5 1 4 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 8 2 3 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 8 9 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,4,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (3,5,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,3,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (0,5,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (0,8,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (1,2,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,8,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,4,5) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,5,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (3,4,7) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,4,9) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (3,5,9) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 1 7 2 3 5 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 2 4 1 3 5 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 4 1 3 7 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 3 5 1 2 4 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 4 7 2 3 5 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 4 8 0 3 5 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,3,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (1,7,8,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (3,5,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def terms52 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation53 : Relation := .fan (0,4,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (2,3,4) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def terms60 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation61 : Relation := .plucker ⟨7,1,3,8,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   clause60_holds S hs,
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 36, 23],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 0,[8, 40, 24],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 41, 22],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 30, 23],⟨areaIndex (2,3,8),false,(146093/250000)⟩⟩,
   .regular ⟨.polynomial 3,[51, 42, 47, 46, 9],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 4,[47, 40, 45, 41, 4],⟨areaIndex (1,4,7),true,(25833/250000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 28, 48, 37, 9],⟨areaIndex (1,3,9),true,(107811/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 27, 46, 39, 13],⟨areaIndex (2,3,8),true,(205051/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[54, 28, 49, 35, 10],⟨areaIndex (1,5,8),true,(105751/500000)⟩⟩, .regular ⟨.polynomial 8,[48, 25, 42, 32, 7],⟨areaIndex (3,8,9),true,(19871/200000)⟩⟩,
   .regular ⟨.polynomial 9,[29, 57, 36, 52, 41, 47, 12],⟨areaIndex (1,4,9),true,(294129/1000000)⟩⟩, .regular ⟨.polynomial 10,[43, 46, 31, 56, 38, 51, 7],⟨areaIndex (1,5,7),true,(10603/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(10603/62500)⟩, ⟨areaIndex (1,4,9),true,(294129/1000000)⟩, ⟨areaIndex (3,8,9),true,(19871/200000)⟩,
   ⟨areaIndex (1,5,8),true,(105751/500000)⟩, ⟨areaIndex (2,3,8),true,(205051/1000000)⟩, ⟨areaIndex (1,3,9),true,(107811/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(25833/250000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (2,3,8),false,(146093/250000)⟩,
   ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (1,4,8),false,(104461/200000)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[53, 37, 32, 57, 51, 40, 9],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩, .regular ⟨.polynomial 12,[33, 56, 4, 44, 52, 39, 19],⟨areaIndex (2,8,9),true,(107213/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[30, 72, 62, 38, 67, 34, 14],⟨areaIndex (0,4,8),true,(19123/200000)⟩⟩, .regular ⟨.polynomial 14,[31, 56, 48, 39, 4, 35, 15],⟨areaIndex (1,4,8),true,(144751/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[48, 32, 42, 39, 47, 33, 16],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 16,[41, 3, 47, 7, 49, 33, 20],⟨areaIndex (5,8,9),true,(23761/200000)⟩⟩,
   .regular ⟨.polynomial 17,[74, 3, 41],⟨areaIndex (0,3,4),true,(56323/200000)⟩⟩, .regular ⟨.polynomial 18,[64, 13, 48],⟨areaIndex (1,2,4),true,(72333/250000)⟩⟩,
   .regular ⟨.polynomial 19,[27, 4, 43],⟨areaIndex (1,3,8),false,(328277/500000)⟩⟩, .regular ⟨.polynomial 20,[13, 4, 44],⟨areaIndex (2,3,4),true,(209913/500000)⟩⟩,
   .regular ⟨.polynomial 21,[45, 12, 38],⟨areaIndex (3,4,9),true,(57071/200000)⟩⟩, .regular ⟨.polynomial 22,[43, 13, 5],⟨areaIndex (3,5,9),true,(7779/25000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(7779/25000)⟩, ⟨areaIndex (3,4,9),true,(57071/200000)⟩, ⟨areaIndex (2,3,4),true,(209913/500000)⟩,
   ⟨areaIndex (1,3,8),false,(328277/500000)⟩, ⟨areaIndex (1,2,4),true,(72333/250000)⟩, ⟨areaIndex (0,3,4),true,(56323/200000)⟩,
   ⟨areaIndex (5,8,9),true,(23761/200000)⟩, ⟨areaIndex (2,4,8),true,(4871/40000)⟩, ⟨areaIndex (1,4,8),true,(144751/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(19123/200000)⟩, ⟨areaIndex (2,8,9),true,(107213/1000000)⟩, ⟨areaIndex (2,3,7),true,(160373/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[87],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 24,[49],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,5),false,(290087/500000)⟩⟩,
   .regular ⟨.polynomial 26,[58],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[43, 58, 83, 89, 77, 15, 45],⟨areaIndex (7,8,9),true,(115001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, true⟩,[5, 53, 15, 86, 42, 41],⟨areaIndex (0,8,9),false,(377139/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[44, 51, 83, 87, 90, 62, 57],⟨areaIndex (2,8,9),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[1, 2, 81, 82, 96, 76, 75],⟨areaIndex (1,2,7),true,(115933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[42, 62, 27, 0, 66, 1, 49],⟨areaIndex (7,8,9),true,(14739/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[42, 59, 69, 1, 71, 64, 51],⟨areaIndex (4,5,7),true,(60037/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[42, 58, 19, 74, 96, 93, 90],⟨areaIndex (0,5,8),true,(24621/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(24621/200000)⟩, ⟨areaIndex (4,5,7),true,(60037/500000)⟩, ⟨areaIndex (7,8,9),true,(14739/125000)⟩,
   ⟨areaIndex (1,2,7),true,(115933/1000000)⟩, ⟨areaIndex (2,8,9),true,(112653/1000000)⟩, ⟨areaIndex (0,8,9),false,(377139/500000)⟩,
   ⟨areaIndex (7,8,9),true,(115001/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(290087/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[43, 59, 20, 75, 29, 13],⟨areaIndex (3,8,9),true,(50117/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[43, 58, 25, 77, 80, 68, 63],⟨areaIndex (2,7,9),true,(110469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[44, 58, 29, 77, 81, 69, 64],⟨areaIndex (2,8,9),true,(145409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[18, 57, 74, 79, 101, 20, 24],⟨areaIndex (0,4,7),true,(123389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[19, 58, 75, 80, 101, 98, 4],⟨areaIndex (0,5,7),true,(12361/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[20, 59, 76, 81, 83, 25],⟨areaIndex (1,4,7),true,(118807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[46, 57, 76, 30, 26, 59, 58],⟨areaIndex (4,7,8),true,(49027/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[14, 66, 26, 35, 102, 55, 54],⟨areaIndex (0,8,9),false,(184727/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[15, 67, 27, 36, 54, 53],⟨areaIndex (1,2,8),false,(330987/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[16, 68, 28, 37, 25, 87],⟨areaIndex (1,4,8),true,(77267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 67, 74, 33, 110, 109, 107],⟨areaIndex (0,1,7),true,(112071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[20, 67, 74, 39, 42, 53],⟨areaIndex (1,3,8),false,(143421/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(143421/250000)⟩, ⟨areaIndex (0,1,7),true,(112071/1000000)⟩, ⟨areaIndex (1,4,8),true,(77267/500000)⟩,
   ⟨areaIndex (1,2,8),false,(330987/500000)⟩, ⟨areaIndex (0,8,9),false,(184727/250000)⟩, ⟨areaIndex (4,7,8),true,(49027/500000)⟩,
   ⟨areaIndex (1,4,7),true,(118807/1000000)⟩, ⟨areaIndex (0,5,7),true,(12361/100000)⟩, ⟨areaIndex (0,4,7),true,(123389/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(145409/1000000)⟩, ⟨areaIndex (2,7,9),true,(110469/1000000)⟩, ⟨areaIndex (3,8,9),true,(50117/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[20, 13, 76, 77, 26, 80],⟨areaIndex (2,3,7),true,(89271/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[21, 14, 77, 78, 80, 26, 25],⟨areaIndex (3,7,9),true,(39701/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[51, 66, 13, 73, 108, 105, 101],⟨areaIndex (0,5,8),true,(2857/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[52, 67, 14, 74, 83, 81, 77],⟨areaIndex (2,5,8),true,(83653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[53, 68, 15, 75, 3, 81, 14],⟨areaIndex (2,7,8),true,(26701/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[54, 69, 16, 76, 74, 18, 68],⟨areaIndex (5,7,8),true,(24367/200000)⟩⟩,
   .regular ⟨.polynomial 27,[89, 11],⟨areaIndex (1,3,4),true,(43619/62500)⟩⟩, .regular ⟨.polynomial 28,[90, 1],⟨areaIndex (1,3,5),true,(144337/200000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 74],⟨areaIndex (2,3,5),true,(353327/500000)⟩⟩, .regular ⟨.polynomial 30,[10, 114, 97],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[114, 7, 78],⟨areaIndex (0,3,5),true,(6577/20000)⟩⟩, .regular ⟨.polynomial 32,[116, 108, 9],⟨areaIndex (0,3,9),true,(86201/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(86201/250000)⟩, ⟨areaIndex (0,3,5),true,(6577/20000)⟩, ⟨areaIndex (0,1,3),true,(298071/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(353327/500000)⟩, ⟨areaIndex (1,3,5),true,(144337/200000)⟩, ⟨areaIndex (1,3,4),true,(43619/62500)⟩,
   ⟨areaIndex (5,7,8),true,(24367/200000)⟩, ⟨areaIndex (2,7,8),true,(26701/250000)⟩, ⟨areaIndex (2,5,8),true,(83653/250000)⟩,
   ⟨areaIndex (0,5,8),true,(2857/20000)⟩, ⟨areaIndex (3,7,9),true,(39701/250000)⟩, ⟨areaIndex (2,3,7),true,(89271/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[19, 109, 75],⟨areaIndex (0,5,9),true,(30961/100000)⟩⟩, .regular ⟨.polynomial 34,[111, 110, 27],⟨areaIndex (0,8,9),true,(37989/125000)⟩⟩,
   .regular ⟨.polynomial 35,[29, 20, 91],⟨areaIndex (1,2,4),true,(16387/50000)⟩⟩, .regular ⟨.polynomial 36,[30, 98, 10],⟨areaIndex (1,2,8),true,(315737/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[99, 98, 30],⟨areaIndex (1,8,9),true,(37989/125000)⟩⟩, .regular ⟨.polynomial 2,[38, 13, 85],⟨areaIndex (2,3,8),false,(119847/250000)⟩⟩,
   .regular ⟨.polynomial 38,[95, 94, 31],⟨areaIndex (2,4,5),true,(153037/500000)⟩⟩, .regular ⟨.polynomial 39,[95, 29, 82],⟨areaIndex (2,5,9),true,(296469/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[91, 86, 25],⟨areaIndex (3,4,7),true,(142027/500000)⟩⟩, .regular ⟨.polynomial 41,[92, 32, 85],⟨areaIndex (3,4,9),true,(143117/500000)⟩⟩,
   .regular ⟨.polynomial 42,[90, 33, 52],⟨areaIndex (3,5,9),true,(312039/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 64, 114, 16, 76],⟨areaIndex (1,2,3),true,(22417/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(22417/200000)⟩, ⟨areaIndex (3,5,9),true,(312039/1000000)⟩, ⟨areaIndex (3,4,9),true,(143117/500000)⟩,
   ⟨areaIndex (3,4,7),true,(142027/500000)⟩, ⟨areaIndex (2,5,9),true,(296469/1000000)⟩, ⟨areaIndex (2,4,5),true,(153037/500000)⟩,
   ⟨areaIndex (2,3,8),false,(119847/250000)⟩, ⟨areaIndex (1,8,9),true,(37989/125000)⟩, ⟨areaIndex (1,2,8),true,(315737/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(16387/50000)⟩, ⟨areaIndex (0,8,9),true,(37989/125000)⟩, ⟨areaIndex (0,5,9),true,(30961/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 4,[17, 107, 112, 26, 24],⟨areaIndex (1,4,7),true,(34547/250000)⟩⟩, .regular ⟨.polynomial 5,[1, 3, 18, 104, 44],⟨areaIndex (1,3,9),true,(67259/500000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 94, 113, 17, 80],⟨areaIndex (2,3,8),true,(209641/1000000)⟩⟩, .regular ⟨.polynomial 8,[114, 91, 10, 98, 73],⟨areaIndex (3,8,9),true,(103791/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 111, 96, 43, 24, 116, 10],⟨areaIndex (1,5,7),true,(224493/1000000)⟩⟩, .regular ⟨.polynomial 43,[6, 44, 9, 117, 108, 0, 50],⟨areaIndex (1,7,9),true,(46651/500000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 61, 98, 15, 117, 11, 49],⟨areaIndex (1,5,8),true,(70651/250000)⟩⟩, .regular ⟨.polynomial 45,[119, 62, 114, 57, 118, 108, 88],⟨areaIndex (3,7,8),true,(2459/25000)⟩⟩,
   .regular ⟨.polynomial 11,[24, 27, 100, 47, 119, 108, 77],⟨areaIndex (2,3,7),true,(184103/1000000)⟩⟩, .regular ⟨.polynomial 46,[18, 101, 64, 25, 17, 105, 54],⟨areaIndex (1,4,8),true,(162873/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 111, 14, 13, 113, 47, 55],⟨areaIndex (4,7,9),true,(27431/200000)⟩⟩, .regular ⟨.polynomial 48,[24, 99, 22, 106, 23, 100, 57],⟨areaIndex (0,4,8),true,(29043/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(29043/250000)⟩, ⟨areaIndex (4,7,9),true,(27431/200000)⟩, ⟨areaIndex (1,4,8),true,(162873/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(184103/1000000)⟩, ⟨areaIndex (3,7,8),true,(2459/25000)⟩, ⟨areaIndex (1,5,8),true,(70651/250000)⟩,
   ⟨areaIndex (1,7,9),true,(46651/500000)⟩, ⟨areaIndex (1,5,7),true,(224493/1000000)⟩, ⟨areaIndex (3,8,9),true,(103791/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(209641/1000000)⟩, ⟨areaIndex (1,3,9),true,(67259/500000)⟩, ⟨areaIndex (1,4,7),true,(34547/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 15,[27, 100, 16, 107, 115, 101, 58],⟨areaIndex (2,4,8),true,(64753/500000)⟩⟩, .regular ⟨.polynomial 16,[109, 46, 18, 9, 28, 101, 56],⟨areaIndex (5,8,9),true,(76983/500000)⟩⟩,
   .regular ⟨.polynomial 17,[142, 2, 109],⟨areaIndex (0,3,4),true,(75543/250000)⟩⟩, .regular ⟨.polynomial 18,[54, 14, 116],⟨areaIndex (1,2,4),true,(347121/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[128, 123, 8],⟨areaIndex (1,3,8),true,(7109/25000)⟩⟩, .regular ⟨.polynomial 50,[124, 11, 55],⟨areaIndex (1,8,9),true,(152107/500000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 5, 113],⟨areaIndex (2,3,4),true,(432147/1000000)⟩⟩, .regular ⟨.polynomial 51,[111, 11, 37],⟨areaIndex (3,5,7),true,(62639/200000)⟩⟩,
   .regular ⟨.polynomial 22,[112, 16, 6],⟨areaIndex (3,5,9),true,(350757/1000000)⟩⟩, .regular ⟨.polynomial 23,[35],⟨areaIndex (0,3,4),false,(701929/1000000)⟩⟩,
   .support 52 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [30, 46] ⟨areaIndex (1,2,3),true,(34669/250000)⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (2,4,5),false,(567853/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(567853/1000000)⟩, ⟨areaIndex (1,2,3),true,(34669/250000)⟩, ⟨areaIndex (0,3,4),false,(701929/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(350757/1000000)⟩, ⟨areaIndex (3,5,7),true,(62639/200000)⟩, ⟨areaIndex (2,3,4),true,(432147/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(152107/500000)⟩, ⟨areaIndex (1,3,8),true,(7109/25000)⟩, ⟨areaIndex (1,2,4),true,(347121/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(75543/250000)⟩, ⟨areaIndex (5,8,9),true,(76983/500000)⟩, ⟨areaIndex (2,4,8),true,(64753/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[29],⟨areaIndex (2,3,4),false,(346963/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[111, 126, 57, 157, 35, 58, 113],⟨areaIndex (7,8,9),true,(61909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[54, 0, 147, 148, 162, 34, 141],⟨areaIndex (1,2,7),true,(121033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[108, 128, 26, 0, 9, 60, 115],⟨areaIndex (7,8,9),true,(127651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[55, 47, 135, 1, 137, 33, 117],⟨areaIndex (4,5,7),true,(62491/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[107, 9, 24, 141, 144, 132, 33],⟨areaIndex (2,7,9),true,(11211/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[108, 122, 23, 13, 108],⟨areaIndex (1,5,8),false,(612811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[109, 123, 24, 14, 8, 46],⟨areaIndex (2,3,8),true,(215963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[110, 124, 25, 15, 147, 135, 36],⟨areaIndex (2,8,9),true,(18929/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[111, 125, 26, 16, 31, 12],⟨areaIndex (3,8,9),true,(22673/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[58, 26, 141, 146, 168, 19, 22],⟨areaIndex (0,4,7),true,(34811/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[59, 27, 142, 147, 168, 48, 56],⟨areaIndex (0,5,7),true,(69657/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(69657/500000)⟩, ⟨areaIndex (0,4,7),true,(34811/250000)⟩, ⟨areaIndex (3,8,9),true,(22673/200000)⟩,
   ⟨areaIndex (2,8,9),true,(18929/125000)⟩, ⟨areaIndex (2,3,8),true,(215963/1000000)⟩, ⟨areaIndex (1,5,8),false,(612811/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(11211/100000)⟩, ⟨areaIndex (4,5,7),true,(62491/500000)⟩, ⟨areaIndex (7,8,9),true,(127651/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(121033/1000000)⟩, ⟨areaIndex (7,8,9),true,(61909/500000)⟩, ⟨areaIndex (2,3,4),false,(346963/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[60, 28, 143, 148, 53, 26],⟨areaIndex (1,4,7),true,(6977/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[113, 124, 31, 32, 27, 126, 125],⟨areaIndex (4,7,8),true,(6239/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[13, 133, 25, 6, 120, 119],⟨areaIndex (1,2,8),false,(656617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[14, 134, 26, 7, 23, 56],⟨areaIndex (1,4,8),true,(176769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[85, 20, 140, 31, 176, 54, 173],⟨areaIndex (0,1,7),true,(114027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[86, 133, 61, 9, 18, 119],⟨areaIndex (1,3,8),false,(63641/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[18, 13, 142, 143, 23, 57],⟨areaIndex (2,3,7),true,(93253/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[116, 131, 9, 138, 56, 170, 54],⟨areaIndex (0,5,8),true,(4801/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[117, 132, 10, 139, 59, 49, 48],⟨areaIndex (2,5,8),true,(70601/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[118, 133, 11, 140, 2, 146, 15],⟨areaIndex (2,7,8),true,(108091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[119, 134, 12, 141, 26, 17, 133],⟨areaIndex (5,7,8),true,(127731/1000000)⟩⟩, .regular ⟨.polynomial 27,[154, 9],⟨areaIndex (1,3,4),true,(349837/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(349837/500000)⟩, ⟨areaIndex (5,7,8),true,(127731/1000000)⟩, ⟨areaIndex (2,7,8),true,(108091/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(70601/200000)⟩, ⟨areaIndex (0,5,8),true,(4801/31250)⟩, ⟨areaIndex (2,3,7),true,(93253/500000)⟩,
   ⟨areaIndex (1,3,8),false,(63641/125000)⟩, ⟨areaIndex (0,1,7),true,(114027/1000000)⟩, ⟨areaIndex (1,4,8),true,(176769/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(656617/1000000)⟩, ⟨areaIndex (4,7,8),true,(6239/62500)⟩, ⟨areaIndex (1,4,7),true,(6977/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 28,[155, 1],⟨areaIndex (1,3,5),true,(727581/1000000)⟩⟩, .regular ⟨.polynomial 29,[3, 41],⟨areaIndex (2,3,5),true,(713301/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 179, 162],⟨areaIndex (0,1,3),true,(300027/1000000)⟩⟩, .regular ⟨.polynomial 31,[179, 7, 143],⟨areaIndex (0,3,5),true,(21227/62500)⟩⟩,
   .regular ⟨.polynomial 53,[17, 173, 41],⟨areaIndex (0,4,9),true,(369399/1000000)⟩⟩, .regular ⟨.polynomial 33,[17, 174, 140],⟨areaIndex (0,5,9),true,(162657/500000)⟩⟩,
   .regular ⟨.polynomial 34,[176, 175, 26],⟨areaIndex (0,8,9),true,(313651/1000000)⟩⟩, .regular ⟨.polynomial 35,[28, 18, 156],⟨areaIndex (1,2,4),true,(353573/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 163, 10],⟨areaIndex (1,2,8),true,(80531/250000)⟩⟩, .regular ⟨.polynomial 37,[164, 51, 29],⟨areaIndex (1,8,9),true,(313953/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[26, 45, 153],⟨areaIndex (2,3,4),true,(438469/1000000)⟩⟩, .regular ⟨.polynomial 2,[104, 14, 151],⟨areaIndex (2,3,8),false,(92199/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(92199/200000)⟩, ⟨areaIndex (2,3,4),true,(438469/1000000)⟩, ⟨areaIndex (1,8,9),true,(313953/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(80531/250000)⟩, ⟨areaIndex (1,2,4),true,(353573/1000000)⟩, ⟨areaIndex (0,8,9),true,(313651/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(162657/500000)⟩, ⟨areaIndex (0,4,9),true,(369399/1000000)⟩, ⟨areaIndex (0,3,5),true,(21227/62500)⟩,
   ⟨areaIndex (0,1,3),true,(300027/1000000)⟩, ⟨areaIndex (2,3,5),true,(713301/1000000)⟩, ⟨areaIndex (1,3,5),true,(727581/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 38,[161, 160, 31],⟨areaIndex (2,4,5),true,(155491/500000)⟩⟩, .regular ⟨.polynomial 39,[161, 31, 148],⟨areaIndex (2,5,9),true,(29811/100000)⟩⟩,
   .regular ⟨.polynomial 40,[157, 54, 24],⟨areaIndex (3,4,7),true,(18199/62500)⟩⟩, .regular ⟨.polynomial 41,[158, 29, 151],⟨areaIndex (3,4,9),true,(59873/200000)⟩⟩,
   .regular ⟨.polynomial 42,[156, 30, 50],⟨areaIndex (3,5,9),true,(360331/1000000)⟩⟩, .regular ⟨.polynomial 4,[17, 172, 177, 25, 23],⟨areaIndex (1,4,7),true,(32019/200000)⟩⟩,
   .regular ⟨.polynomial 5,[43, 2, 18, 169, 41],⟨areaIndex (1,3,9),true,(38399/250000)⟩⟩, .regular ⟨.polynomial 6,[44, 159, 50, 17, 145],⟨areaIndex (2,3,8),true,(13617/62500)⟩⟩,
   .regular ⟨.polynomial 55,[202, 164, 195, 20, 46],⟨areaIndex (1,4,5),true,(6669/62500)⟩⟩, .regular ⟨.polynomial 56,[13, 164, 21, 56, 44],⟨areaIndex (1,4,8),true,(44491/250000)⟩⟩,
   .regular ⟨.polynomial 57,[53, 56, 12, 162, 39],⟨areaIndex (3,8,9),true,(119089/1000000)⟩⟩, .regular ⟨.polynomial 10,[21, 178, 163, 44, 26, 183, 11],⟨areaIndex (1,5,7),true,(23953/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(23953/100000)⟩, ⟨areaIndex (3,8,9),true,(119089/1000000)⟩, ⟨areaIndex (1,4,8),true,(44491/250000)⟩,
   ⟨areaIndex (1,4,5),true,(6669/62500)⟩, ⟨areaIndex (2,3,8),true,(13617/62500)⟩, ⟨areaIndex (1,3,9),true,(38399/250000)⟩,
   ⟨areaIndex (1,4,7),true,(32019/200000)⟩, ⟨areaIndex (3,5,9),true,(360331/1000000)⟩, ⟨areaIndex (3,4,9),true,(59873/200000)⟩,
   ⟨areaIndex (3,4,7),true,(18199/62500)⟩, ⟨areaIndex (2,5,9),true,(29811/100000)⟩, ⟨areaIndex (2,4,5),true,(155491/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 43,[7, 45, 10, 184, 175, 0, 117],⟨areaIndex (1,7,9),true,(103211/1000000)⟩⟩, .regular ⟨.polynomial 44,[24, 60, 165, 17, 56, 12, 48],⟨areaIndex (1,5,8),true,(19413/62500)⟩⟩,
   .regular ⟨.polynomial 45,[186, 61, 181, 15, 57, 175, 155],⟨areaIndex (3,7,8),true,(102163/1000000)⟩⟩, .regular ⟨.polynomial 11,[26, 29, 167, 48, 58, 175, 44],⟨areaIndex (2,3,7),true,(189857/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[164, 24, 21, 172, 23, 168, 122],⟨areaIndex (0,4,8),true,(120829/1000000)⟩⟩, .regular ⟨.polynomial 47,[12, 178, 15, 14, 180, 48, 122],⟨areaIndex (4,7,9),true,(145467/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[28, 166, 16, 173, 181, 167, 124],⟨areaIndex (2,4,8),true,(26097/200000)⟩⟩, .regular ⟨.polynomial 16,[175, 46, 18, 8, 29, 167, 54],⟨areaIndex (5,8,9),true,(169261/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[208, 3, 175],⟨areaIndex (0,3,4),true,(306829/1000000)⟩⟩, .regular ⟨.polynomial 18,[54, 15, 182],⟨areaIndex (1,2,4),true,(23383/62500)⟩⟩,
   .regular ⟨.polynomial 49,[194, 189, 7],⟨areaIndex (1,3,8),true,(288163/1000000)⟩⟩, .regular ⟨.polynomial 50,[190, 10, 55],⟨areaIndex (1,8,9),true,(161931/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(161931/500000)⟩, ⟨areaIndex (1,3,8),true,(288163/1000000)⟩, ⟨areaIndex (1,2,4),true,(23383/62500)⟩,
   ⟨areaIndex (0,3,4),true,(306829/1000000)⟩, ⟨areaIndex (5,8,9),true,(169261/1000000)⟩, ⟨areaIndex (2,4,8),true,(26097/200000)⟩,
   ⟨areaIndex (4,7,9),true,(145467/1000000)⟩, ⟨areaIndex (0,4,8),true,(120829/1000000)⟩, ⟨areaIndex (2,3,7),true,(189857/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(102163/1000000)⟩, ⟨areaIndex (1,5,8),true,(19413/62500)⟩, ⟨areaIndex (1,7,9),true,(103211/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 20,[16, 5, 179],⟨areaIndex (2,3,4),true,(441357/1000000)⟩⟩, .regular ⟨.polynomial 51,[177, 10, 38],⟨areaIndex (3,5,7),true,(161447/500000)⟩⟩,
   .regular ⟨.polynomial 22,[178, 15, 6],⟨areaIndex (3,5,9),true,(7627/20000)⟩⟩, .regular ⟨.polynomial 23,[36],⟨areaIndex (0,3,4),false,(699973/1000000)⟩⟩,
   .support 52 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [31, 46] ⟨areaIndex (1,2,3),true,(10113/62500)⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (2,4,5),false,(558643/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[29],⟨areaIndex (2,3,4),false,(344509/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[174, 13, 212, 56, 227, 9, 206],⟨areaIndex (1,2,7),true,(24541/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[173, 193, 26, 0, 8, 59, 180],⟨areaIndex (7,8,9),true,(16591/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[54, 47, 200, 1, 24, 32, 182],⟨areaIndex (4,5,7),true,(126129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[172, 8, 22, 206, 209, 197, 32],⟨areaIndex (2,7,9),true,(14033/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[173, 187, 21, 12, 173],⟨areaIndex (1,5,8),false,(38063/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(38063/62500)⟩, ⟨areaIndex (2,7,9),true,(14033/125000)⟩, ⟨areaIndex (4,5,7),true,(126129/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(16591/125000)⟩, ⟨areaIndex (1,2,7),true,(24541/200000)⟩, ⟨areaIndex (2,3,4),false,(344509/500000)⟩,
   ⟨areaIndex (2,4,5),false,(558643/1000000)⟩, ⟨areaIndex (1,2,3),true,(10113/62500)⟩, ⟨areaIndex (0,3,4),false,(699973/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(7627/20000)⟩, ⟨areaIndex (3,5,7),true,(161447/500000)⟩, ⟨areaIndex (2,3,4),true,(441357/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[174, 188, 22, 13, 7, 46],⟨areaIndex (2,3,8),true,(3481/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[175, 189, 23, 14, 212, 200, 35],⟨areaIndex (2,8,9),true,(152691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[176, 190, 24, 15, 31, 11],⟨areaIndex (3,8,9),true,(3919/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[57, 24, 206, 211, 233, 18, 22],⟨areaIndex (0,4,7),true,(145199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[58, 25, 207, 212, 233, 48, 56],⟨areaIndex (0,5,7),true,(74563/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[59, 26, 208, 213, 53, 31],⟨areaIndex (1,4,7),true,(160313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[178, 189, 29, 30, 32, 191, 190],⟨areaIndex (4,7,8),true,(50649/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[12, 198, 24, 6, 185, 184],⟨areaIndex (1,2,8),false,(655651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[13, 199, 25, 7, 22, 56],⟨areaIndex (1,4,8),true,(183/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[150, 19, 205, 29, 241, 54, 238],⟨areaIndex (0,1,7),true,(114227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[151, 198, 61, 9, 17, 184],⟨areaIndex (1,3,8),false,(486677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[17, 13, 207, 208, 22, 57],⟨areaIndex (2,3,7),true,(192221/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(192221/1000000)⟩, ⟨areaIndex (1,3,8),false,(486677/1000000)⟩, ⟨areaIndex (0,1,7),true,(114227/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(183/1000)⟩, ⟨areaIndex (1,2,8),false,(655651/1000000)⟩, ⟨areaIndex (4,7,8),true,(50649/500000)⟩,
   ⟨areaIndex (1,4,7),true,(160313/1000000)⟩, ⟨areaIndex (0,5,7),true,(74563/500000)⟩, ⟨areaIndex (0,4,7),true,(145199/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(3919/31250)⟩, ⟨areaIndex (2,8,9),true,(152691/1000000)⟩, ⟨areaIndex (2,3,8),true,(3481/15625)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[181, 196, 9, 203, 56, 235, 54],⟨areaIndex (0,5,8),true,(157181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[182, 197, 10, 204, 59, 48, 47],⟨areaIndex (2,5,8),true,(356073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[183, 198, 11, 205, 2, 211, 15],⟨areaIndex (2,7,8),true,(108877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[184, 199, 12, 206, 25, 17, 198],⟨areaIndex (5,7,8),true,(129793/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[219, 9],⟨areaIndex (1,3,4),true,(175287/250000)⟩⟩, .regular ⟨.polynomial 28,[220, 1],⟨areaIndex (1,3,5),true,(729643/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 39],⟨areaIndex (2,3,5),true,(71789/100000)⟩⟩, .regular ⟨.polynomial 30,[9, 244, 227],⟨areaIndex (0,1,3),true,(300227/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[244, 7, 208],⟨areaIndex (0,3,5),true,(343181/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 238, 39],⟨areaIndex (0,4,9),true,(191833/500000)⟩⟩,
   .regular ⟨.polynomial 33,[17, 239, 205],⟨areaIndex (0,5,9),true,(167563/500000)⟩⟩, .regular ⟨.polynomial 34,[241, 240, 26],⟨areaIndex (0,8,9),true,(39841/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(39841/125000)⟩, ⟨areaIndex (0,5,9),true,(167563/500000)⟩, ⟨areaIndex (0,4,9),true,(191833/500000)⟩,
   ⟨areaIndex (0,3,5),true,(343181/1000000)⟩, ⟨areaIndex (0,1,3),true,(300227/1000000)⟩, ⟨areaIndex (2,3,5),true,(71789/100000)⟩,
   ⟨areaIndex (1,3,5),true,(729643/1000000)⟩, ⟨areaIndex (1,3,4),true,(175287/250000)⟩, ⟨areaIndex (5,7,8),true,(129793/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(108877/1000000)⟩, ⟨areaIndex (2,5,8),true,(356073/1000000)⟩, ⟨areaIndex (0,5,8),true,(157181/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 35,[28, 18, 221],⟨areaIndex (1,2,4),true,(188009/500000)⟩⟩, .regular ⟨.polynomial 36,[29, 228, 10],⟨areaIndex (1,2,8),true,(162291/500000)⟩⟩,
   .regular ⟨.polynomial 37,[229, 49, 29],⟨areaIndex (1,8,9),true,(328939/1000000)⟩⟩, .regular ⟨.polynomial 54,[26, 44, 218],⟨areaIndex (2,3,4),true,(446269/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[169, 14, 216],⟨areaIndex (2,3,8),false,(457927/1000000)⟩⟩, .regular ⟨.polynomial 38,[226, 225, 31],⟨areaIndex (2,4,5),true,(312129/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[226, 31, 213],⟨areaIndex (2,5,9),true,(37283/125000)⟩⟩, .regular ⟨.polynomial 40,[222, 52, 24],⟨areaIndex (3,4,7),true,(296461/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[223, 29, 216],⟨areaIndex (3,4,9),true,(19463/62500)⟩⟩, .regular ⟨.polynomial 42,[221, 30, 49],⟨areaIndex (3,5,9),true,(387669/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[17, 237, 242, 25, 23],⟨areaIndex (1,4,7),true,(168953/1000000)⟩⟩, .regular ⟨.polynomial 58,[7, 231, 16, 232, 41],⟨areaIndex (2,3,7),true,(193803/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(193803/1000000)⟩, ⟨areaIndex (1,4,7),true,(168953/1000000)⟩, ⟨areaIndex (3,5,9),true,(387669/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(19463/62500)⟩, ⟨areaIndex (3,4,7),true,(296461/1000000)⟩, ⟨areaIndex (2,5,9),true,(37283/125000)⟩,
   ⟨areaIndex (2,4,5),true,(312129/1000000)⟩, ⟨areaIndex (2,3,8),false,(457927/1000000)⟩, ⟨areaIndex (2,3,4),true,(446269/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(328939/1000000)⟩, ⟨areaIndex (1,2,8),true,(162291/500000)⟩, ⟨areaIndex (1,2,4),true,(188009/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 5,[43, 3, 19, 235, 41],⟨areaIndex (1,3,9),true,(167767/1000000)⟩⟩, .regular ⟨.polynomial 6,[44, 225, 50, 18, 211],⟨areaIndex (2,3,8),true,(5603/25000)⟩⟩,
   .regular ⟨.polynomial 55,[268, 230, 261, 21, 46],⟨areaIndex (1,4,5),true,(53599/500000)⟩⟩, .regular ⟨.polynomial 56,[14, 230, 22, 56, 44],⟨areaIndex (1,4,8),true,(36707/200000)⟩⟩,
   .regular ⟨.polynomial 57,[53, 56, 13, 228, 40],⟨areaIndex (3,8,9),true,(1629/12500)⟩⟩, .regular ⟨.polynomial 10,[22, 244, 229, 45, 27, 249, 12],⟨areaIndex (1,5,7),true,(24303/100000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 46, 11, 250, 241, 0, 183],⟨areaIndex (1,7,9),true,(26987/250000)⟩⟩, .regular ⟨.polynomial 44,[25, 60, 231, 18, 56, 13, 48],⟨areaIndex (1,5,8),true,(31947/100000)⟩⟩,
   .regular ⟨.polynomial 45,[252, 61, 247, 16, 57, 241, 221],⟨areaIndex (3,7,8),true,(12959/125000)⟩⟩, .regular ⟨.polynomial 13,[229, 24, 21, 237, 23, 233, 187],⟨areaIndex (0,4,8),true,(61767/500000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 243, 15, 14, 245, 48, 187],⟨areaIndex (4,7,9),true,(37543/250000)⟩⟩, .regular ⟨.polynomial 15,[28, 231, 16, 238, 246, 232, 189],⟨areaIndex (2,4,8),true,(65523/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(65523/500000)⟩, ⟨areaIndex (4,7,9),true,(37543/250000)⟩, ⟨areaIndex (0,4,8),true,(61767/500000)⟩,
   ⟨areaIndex (3,7,8),true,(12959/125000)⟩, ⟨areaIndex (1,5,8),true,(31947/100000)⟩, ⟨areaIndex (1,7,9),true,(26987/250000)⟩,
   ⟨areaIndex (1,5,7),true,(24303/100000)⟩, ⟨areaIndex (3,8,9),true,(1629/12500)⟩, ⟨areaIndex (1,4,8),true,(36707/200000)⟩,
   ⟨areaIndex (1,4,5),true,(53599/500000)⟩, ⟨areaIndex (2,3,8),true,(5603/25000)⟩, ⟨areaIndex (1,3,9),true,(167767/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 16,[240, 46, 18, 7, 29, 232, 53],⟨areaIndex (5,8,9),true,(88271/500000)⟩⟩, .regular ⟨.polynomial 17,[273, 3, 240],⟨areaIndex (0,3,4),true,(154767/500000)⟩⟩,
   .regular ⟨.polynomial 18,[54, 15, 247],⟨areaIndex (1,2,4),true,(192329/500000)⟩⟩, .regular ⟨.polynomial 49,[259, 254, 6],⟨areaIndex (1,3,8),true,(36209/125000)⟩⟩,
   .regular ⟨.polynomial 50,[255, 9, 55],⟨areaIndex (1,8,9),true,(83419/250000)⟩⟩, .regular ⟨.polynomial 20,[15, 5, 244],⟨areaIndex (2,3,4),true,(224083/500000)⟩⟩,
   .regular ⟨.polynomial 51,[242, 9, 38],⟨areaIndex (3,5,7),true,(65293/200000)⟩⟩, .regular ⟨.polynomial 22,[243, 14, 6],⟨areaIndex (3,5,9),true,(199931/500000)⟩⟩,
   .regular ⟨.polynomial 23,[36],⟨areaIndex (0,3,4),false,(699773/1000000)⟩⟩, .support 52 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [31, 46] ⟨areaIndex (1,2,3),true,(85083/500000)⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (2,4,5),false,(275917/500000)⟩⟩, .regular ⟨.polynomial 26,[29],⟨areaIndex (2,3,4),false,(687871/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(687871/1000000)⟩, ⟨areaIndex (2,4,5),false,(275917/500000)⟩, ⟨areaIndex (1,2,3),true,(85083/500000)⟩,
   ⟨areaIndex (0,3,4),false,(699773/1000000)⟩, ⟨areaIndex (3,5,9),true,(199931/500000)⟩, ⟨areaIndex (3,5,7),true,(65293/200000)⟩,
   ⟨areaIndex (2,3,4),true,(224083/500000)⟩, ⟨areaIndex (1,8,9),true,(83419/250000)⟩, ⟨areaIndex (1,3,8),true,(36209/125000)⟩,
   ⟨areaIndex (1,2,4),true,(192329/500000)⟩, ⟨areaIndex (0,3,4),true,(154767/500000)⟩, ⟨areaIndex (5,8,9),true,(88271/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[239, 13, 277, 56, 292, 9, 271],⟨areaIndex (1,2,7),true,(61909/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[238, 258, 26, 0, 8, 59, 245],⟨areaIndex (7,8,9),true,(67423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[54, 47, 265, 1, 23, 32, 247],⟨areaIndex (4,5,7),true,(126439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[237, 8, 21, 271, 274, 262, 32],⟨areaIndex (2,7,9),true,(112279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[238, 252, 20, 12, 238],⟨areaIndex (1,5,8),false,(607499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[239, 253, 21, 13, 7, 46],⟨areaIndex (2,3,8),true,(225999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[240, 254, 22, 14, 277, 265, 35],⟨areaIndex (2,8,9),true,(153049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[241, 255, 23, 15, 50, 259],⟨areaIndex (3,4,8),true,(93061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[242, 256, 24, 16, 31, 12],⟨areaIndex (3,8,9),true,(26547/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[58, 24, 272, 277, 299, 19, 23],⟨areaIndex (0,4,7),true,(29611/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[59, 25, 273, 278, 299, 49, 57],⟨areaIndex (0,5,7),true,(9567/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[60, 26, 274, 279, 54, 31],⟨areaIndex (1,4,7),true,(33811/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(33811/200000)⟩, ⟨areaIndex (0,5,7),true,(9567/62500)⟩, ⟨areaIndex (0,4,7),true,(29611/200000)⟩,
   ⟨areaIndex (3,8,9),true,(26547/200000)⟩, ⟨areaIndex (3,4,8),true,(93061/1000000)⟩, ⟨areaIndex (2,8,9),true,(153049/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(225999/1000000)⟩, ⟨areaIndex (1,5,8),false,(607499/1000000)⟩, ⟨areaIndex (2,7,9),true,(112279/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(126439/1000000)⟩, ⟨areaIndex (7,8,9),true,(67423/500000)⟩, ⟨areaIndex (1,2,7),true,(61909/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[244, 255, 29, 30, 32, 257, 256],⟨areaIndex (4,7,8),true,(50921/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[13, 5, 25, 7, 251, 250],⟨areaIndex (1,2,8),false,(131063/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[14, 6, 26, 8, 23, 57],⟨areaIndex (1,4,8),true,(37123/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[216, 20, 271, 39, 307, 55, 304],⟨areaIndex (0,1,7),true,(14281/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[217, 264, 62, 10, 18, 250],⟨areaIndex (1,3,8),false,(482471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[18, 14, 273, 274, 23, 58],⟨areaIndex (2,3,7),true,(98257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[247, 262, 9, 10, 57, 301, 55],⟨areaIndex (0,5,8),true,(158993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[248, 263, 10, 11, 60, 49, 48],⟨areaIndex (2,5,8),true,(89287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[249, 264, 11, 12, 2, 277, 16],⟨areaIndex (2,7,8),true,(6841/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[250, 265, 12, 13, 26, 18, 264],⟨areaIndex (5,7,8),true,(130681/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[285, 9],⟨areaIndex (1,3,4),true,(175423/250000)⟩⟩, .regular ⟨.polynomial 28,[286, 1],⟨areaIndex (1,3,5),true,(730531/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(730531/1000000)⟩, ⟨areaIndex (1,3,4),true,(175423/250000)⟩, ⟨areaIndex (5,7,8),true,(130681/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(6841/62500)⟩, ⟨areaIndex (2,5,8),true,(89287/250000)⟩, ⟨areaIndex (0,5,8),true,(158993/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(98257/500000)⟩, ⟨areaIndex (1,3,8),false,(482471/1000000)⟩, ⟨areaIndex (0,1,7),true,(14281/125000)⟩,
   ⟨areaIndex (1,4,8),true,(37123/200000)⟩, ⟨areaIndex (1,2,8),false,(131063/200000)⟩, ⟨areaIndex (4,7,8),true,(50921/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 29,[3, 39],⟨areaIndex (2,3,5),true,(359989/500000)⟩⟩, .regular ⟨.polynomial 30,[9, 310, 293],⟨areaIndex (0,1,3),true,(37531/125000)⟩⟩,
   .regular ⟨.polynomial 31,[310, 7, 274],⟨areaIndex (0,3,5),true,(344993/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 304, 40],⟨areaIndex (0,4,9),true,(391227/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[17, 305, 271],⟨areaIndex (0,5,9),true,(5298/15625)⟩⟩, .regular ⟨.polynomial 34,[307, 306, 27],⟨areaIndex (0,8,9),true,(160423/500000)⟩⟩,
   .regular ⟨.polynomial 35,[29, 18, 287],⟨areaIndex (1,2,4),true,(385873/1000000)⟩⟩, .regular ⟨.polynomial 36,[30, 294, 10],⟨areaIndex (1,2,8),true,(163137/500000)⟩⟩,
   .regular ⟨.polynomial 37,[295, 49, 30],⟨areaIndex (1,8,9),true,(167897/500000)⟩⟩, .regular ⟨.polynomial 54,[27, 45, 25],⟨areaIndex (2,3,4),true,(225053/500000)⟩⟩,
   .regular ⟨.polynomial 2,[235, 14, 282],⟨areaIndex (2,3,8),false,(114213/250000)⟩⟩, .regular ⟨.polynomial 38,[292, 291, 32],⟨areaIndex (2,4,5),true,(312439/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(312439/1000000)⟩, ⟨areaIndex (2,3,8),false,(114213/250000)⟩, ⟨areaIndex (2,3,4),true,(225053/500000)⟩,
   ⟨areaIndex (1,8,9),true,(167897/500000)⟩, ⟨areaIndex (1,2,8),true,(163137/500000)⟩, ⟨areaIndex (1,2,4),true,(385873/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(160423/500000)⟩, ⟨areaIndex (0,5,9),true,(5298/15625)⟩, ⟨areaIndex (0,4,9),true,(391227/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(344993/1000000)⟩, ⟨areaIndex (0,1,3),true,(37531/125000)⟩, ⟨areaIndex (2,3,5),true,(359989/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 39,[292, 32, 279],⟨areaIndex (2,5,9),true,(298279/1000000)⟩⟩, .regular ⟨.polynomial 40,[29, 52, 24],⟨areaIndex (3,4,7),true,(11943/40000)⟩⟩,
   .regular ⟨.polynomial 41,[30, 29, 282],⟨areaIndex (3,4,9),true,(79699/250000)⟩⟩, .regular ⟨.polynomial 42,[287, 30, 50],⟨areaIndex (3,5,9),true,(402277/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[17, 303, 308, 25, 23],⟨areaIndex (1,4,7),true,(34207/200000)⟩⟩, .regular ⟨.polynomial 58,[7, 297, 16, 298, 42],⟨areaIndex (2,3,7),true,(197193/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[44, 3, 19, 301, 42],⟨areaIndex (1,3,9),true,(43433/250000)⟩⟩, .regular ⟨.polynomial 6,[45, 291, 51, 18, 277],⟨areaIndex (2,3,8),true,(22661/100000)⟩⟩,
   .regular ⟨.polynomial 59,[21, 292, 52, 296, 278],⟨areaIndex (3,4,8),true,(11639/125000)⟩⟩, .regular ⟨.polynomial 55,[335, 297, 328, 22, 48],⟨areaIndex (1,4,5),true,(107301/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[15, 1, 23, 58, 46],⟨areaIndex (1,4,8),true,(185911/1000000)⟩⟩, .regular ⟨.polynomial 57,[55, 58, 14, 295, 42],⟨areaIndex (3,8,9),true,(27117/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(27117/200000)⟩, ⟨areaIndex (1,4,8),true,(185911/1000000)⟩, ⟨areaIndex (1,4,5),true,(107301/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(11639/125000)⟩, ⟨areaIndex (2,3,8),true,(22661/100000)⟩, ⟨areaIndex (1,3,9),true,(43433/250000)⟩,
   ⟨areaIndex (2,3,7),true,(197193/1000000)⟩, ⟨areaIndex (1,4,7),true,(34207/200000)⟩, ⟨areaIndex (3,5,9),true,(402277/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(79699/250000)⟩, ⟨areaIndex (3,4,7),true,(11943/40000)⟩, ⟨areaIndex (2,5,9),true,(298279/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 10,[23, 311, 296, 47, 28, 316, 13],⟨areaIndex (1,5,7),true,(30559/125000)⟩⟩, .regular ⟨.polynomial 43,[9, 48, 12, 317, 308, 0, 250],⟨areaIndex (1,7,9),true,(110567/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[26, 62, 298, 19, 58, 14, 50],⟨areaIndex (1,5,8),true,(64583/200000)⟩⟩, .regular ⟨.polynomial 45,[319, 63, 314, 17, 59, 308, 288],⟨areaIndex (3,7,8),true,(5219/50000)⟩⟩,
   .regular ⟨.polynomial 13,[296, 25, 22, 304, 24, 300, 254],⟨areaIndex (0,4,8),true,(31223/250000)⟩⟩, .regular ⟨.polynomial 47,[13, 310, 16, 15, 312, 50, 254],⟨areaIndex (4,7,9),true,(76201/500000)⟩⟩,
   .regular ⟨.polynomial 15,[29, 298, 17, 9, 313, 299, 256],⟨areaIndex (2,4,8),true,(131337/1000000)⟩⟩, .regular ⟨.polynomial 16,[307, 48, 19, 7, 30, 299, 55],⟨areaIndex (5,8,9),true,(179617/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[340, 3, 11],⟨areaIndex (0,3,4),true,(77751/250000)⟩⟩, .regular ⟨.polynomial 18,[56, 16, 314],⟨areaIndex (1,2,4),true,(387853/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[326, 321, 6],⟨areaIndex (1,3,8),true,(14519/50000)⟩⟩, .regular ⟨.polynomial 50,[322, 9, 57],⟨areaIndex (1,8,9),true,(338413/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(338413/1000000)⟩, ⟨areaIndex (1,3,8),true,(14519/50000)⟩, ⟨areaIndex (1,2,4),true,(387853/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(77751/250000)⟩, ⟨areaIndex (5,8,9),true,(179617/1000000)⟩, ⟨areaIndex (2,4,8),true,(131337/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(76201/500000)⟩, ⟨areaIndex (0,4,8),true,(31223/250000)⟩, ⟨areaIndex (3,7,8),true,(5219/50000)⟩,
   ⟨areaIndex (1,5,8),true,(64583/200000)⟩, ⟨areaIndex (1,7,9),true,(110567/1000000)⟩, ⟨areaIndex (1,5,7),true,(30559/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 20,[16, 5, 15],⟨areaIndex (2,3,4),true,(451059/1000000)⟩⟩, .regular ⟨.polynomial 21,[16, 13, 305],⟨areaIndex (3,4,9),true,(321697/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[310, 10, 40],⟨areaIndex (3,5,7),true,(328061/1000000)⟩⟩, .regular ⟨.polynomial 22,[311, 15, 7],⟨areaIndex (3,5,9),true,(204101/500000)⟩⟩,
   .regular ⟨.polynomial 23,[38],⟨areaIndex (0,3,4),false,(87469/125000)⟩⟩, .support 60 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [7, 66] ⟨areaIndex (1,2,5),true,(89317/500000)⟩,
   .support 52 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [34, 49] ⟨areaIndex (1,2,3),true,(34479/200000)⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,4,5),false,(548941/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[32],⟨areaIndex (2,3,4),false,(687561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[308, 15, 346, 59, 361, 11, 340],⟨areaIndex (1,2,7),true,(24831/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[307, 327, 29, 0, 10, 63, 314],⟨areaIndex (7,8,9),true,(135653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[57, 50, 334, 1, 25, 35, 316],⟨areaIndex (4,5,7),true,(12653/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(12653/100000)⟩, ⟨areaIndex (7,8,9),true,(135653/1000000)⟩, ⟨areaIndex (1,2,7),true,(24831/200000)⟩,
   ⟨areaIndex (2,3,4),false,(687561/1000000)⟩, ⟨areaIndex (2,4,5),false,(548941/1000000)⟩, ⟨areaIndex (1,2,3),true,(34479/200000)⟩,
   ⟨areaIndex (1,2,5),true,(89317/500000)⟩, ⟨areaIndex (0,3,4),false,(87469/125000)⟩, ⟨areaIndex (3,5,9),true,(204101/500000)⟩,
   ⟨areaIndex (3,5,7),true,(328061/1000000)⟩, ⟨areaIndex (3,4,9),true,(321697/1000000)⟩, ⟨areaIndex (2,3,4),true,(451059/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[306, 9, 23, 340, 343, 331, 35],⟨areaIndex (2,7,9),true,(2807/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[307, 321, 22, 14, 307],⟨areaIndex (1,5,8),false,(606791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[308, 322, 23, 15, 7, 49],⟨areaIndex (2,3,8),true,(113667/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[309, 323, 24, 16, 9, 276],⟨areaIndex (2,5,8),false,(107809/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[310, 324, 25, 17, 347, 335, 39],⟨areaIndex (2,8,9),true,(383/2500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[311, 325, 26, 18, 54, 329],⟨areaIndex (3,4,8),true,(46589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[312, 326, 27, 19, 35, 14],⟨areaIndex (3,8,9),true,(136027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[62, 27, 342, 347, 369, 22, 26],⟨areaIndex (0,4,7),true,(14897/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[63, 28, 343, 348, 369, 53, 61],⟨areaIndex (0,5,7),true,(77147/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[64, 29, 344, 349, 58, 34],⟨areaIndex (1,4,7),true,(42773/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[314, 325, 32, 33, 35, 327, 326],⟨areaIndex (4,7,8),true,(51037/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[14, 5, 28, 8, 321, 320],⟨areaIndex (1,2,8),false,(327547/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(327547/500000)⟩, ⟨areaIndex (4,7,8),true,(51037/500000)⟩, ⟨areaIndex (1,4,7),true,(42773/250000)⟩,
   ⟨areaIndex (0,5,7),true,(77147/500000)⟩, ⟨areaIndex (0,4,7),true,(14897/100000)⟩, ⟨areaIndex (3,8,9),true,(136027/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(46589/500000)⟩, ⟨areaIndex (2,8,9),true,(383/2500)⟩, ⟨areaIndex (2,5,8),false,(107809/200000)⟩,
   ⟨areaIndex (2,3,8),true,(113667/500000)⟩, ⟨areaIndex (1,5,8),false,(606791/1000000)⟩, ⟨areaIndex (2,7,9),true,(2807/25000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[15, 6, 29, 9, 26, 61],⟨areaIndex (1,4,8),true,(186597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[286, 22, 341, 43, 377, 59, 374],⟨areaIndex (0,1,7),true,(457/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[287, 334, 66, 11, 19, 320],⟨areaIndex (1,3,8),false,(120267/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[19, 15, 343, 344, 26, 62],⟨areaIndex (2,3,7),true,(198393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[20, 16, 344, 345, 347, 26, 24],⟨areaIndex (3,7,9),true,(37029/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[13, 67, 68, 345, 54, 337],⟨areaIndex (3,7,8),false,(266383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[319, 334, 11, 12, 63, 373, 61],⟨areaIndex (0,5,8),true,(79903/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[320, 335, 12, 13, 66, 55, 54],⟨areaIndex (2,5,8),true,(89391/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[321, 336, 13, 14, 4, 349, 19],⟨areaIndex (2,7,8),true,(109711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[322, 337, 14, 15, 30, 21, 336],⟨areaIndex (5,7,8),true,(131071/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[357, 11],⟨areaIndex (1,3,4),true,(175481/250000)⟩⟩, .regular ⟨.polynomial 28,[358, 1],⟨areaIndex (1,3,5),true,(730921/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(730921/1000000)⟩, ⟨areaIndex (1,3,4),true,(175481/250000)⟩, ⟨areaIndex (5,7,8),true,(131071/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(109711/1000000)⟩, ⟨areaIndex (2,5,8),true,(89391/250000)⟩, ⟨areaIndex (0,5,8),true,(79903/500000)⟩,
   ⟨areaIndex (3,7,8),false,(266383/1000000)⟩, ⟨areaIndex (3,7,9),true,(37029/200000)⟩, ⟨areaIndex (2,3,7),true,(198393/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(120267/250000)⟩, ⟨areaIndex (0,1,7),true,(457/4000)⟩, ⟨areaIndex (1,4,8),true,(186597/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 29,[3, 44],⟨areaIndex (2,3,5),true,(720941/1000000)⟩⟩, .regular ⟨.polynomial 30,[11, 382, 365],⟨areaIndex (0,1,3),true,(1201/4000)⟩⟩,
   .regular ⟨.polynomial 31,[382, 7, 346],⟨areaIndex (0,3,5),true,(172903/500000)⟩⟩, .regular ⟨.polynomial 53,[19, 376, 45],⟨areaIndex (0,4,9),true,(98593/250000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 377, 343],⟨areaIndex (0,5,9),true,(170147/500000)⟩⟩, .regular ⟨.polynomial 34,[379, 378, 30],⟨areaIndex (0,8,9),true,(321653/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[32, 20, 359],⟨areaIndex (1,2,4),true,(388247/1000000)⟩⟩, .regular ⟨.polynomial 36,[33, 366, 10],⟨areaIndex (1,2,8),true,(163433/500000)⟩⟩,
   .regular ⟨.polynomial 37,[367, 54, 33],⟨areaIndex (1,8,9),true,(16961/50000)⟩⟩, .regular ⟨.polynomial 54,[30, 50, 27],⟨areaIndex (2,3,4),true,(451849/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[307, 14, 354],⟨areaIndex (2,3,8),false,(114109/250000)⟩⟩, .regular ⟨.polynomial 38,[364, 363, 35],⟨areaIndex (2,4,5),true,(31253/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(31253/100000)⟩, ⟨areaIndex (2,3,8),false,(114109/250000)⟩, ⟨areaIndex (2,3,4),true,(451849/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(16961/50000)⟩, ⟨areaIndex (1,2,8),true,(163433/500000)⟩, ⟨areaIndex (1,2,4),true,(388247/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(321653/1000000)⟩, ⟨areaIndex (0,5,9),true,(170147/500000)⟩, ⟨areaIndex (0,4,9),true,(98593/250000)⟩,
   ⟨areaIndex (0,3,5),true,(172903/500000)⟩, ⟨areaIndex (0,1,3),true,(1201/4000)⟩, ⟨areaIndex (2,3,5),true,(720941/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 39,[364, 35, 351],⟨areaIndex (2,5,9),true,(7457/25000)⟩⟩, .regular ⟨.polynomial 40,[31, 57, 26],⟨areaIndex (3,4,7),true,(18727/62500)⟩⟩,
   .regular ⟨.polynomial 42,[358, 31, 54],⟨areaIndex (3,5,9),true,(102161/250000)⟩⟩, .regular ⟨.polynomial 4,[16, 374, 379, 26, 24],⟨areaIndex (1,4,7),true,(21471/125000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 360, 53, 15, 346],⟨areaIndex (2,3,8),true,(7113/31250)⟩⟩, .regular ⟨.polynomial 59,[18, 361, 54, 365, 347],⟨areaIndex (3,4,8),true,(233/2500)⟩⟩,
   .regular ⟨.polynomial 55,[404, 366, 397, 19, 49],⟨areaIndex (1,4,5),true,(21467/200000)⟩⟩, .regular ⟨.polynomial 56,[12, 1, 20, 60, 46],⟨areaIndex (1,4,8),true,(46677/250000)⟩⟩,
   .regular ⟨.polynomial 61,[384, 45, 379, 27, 26],⟨areaIndex (1,7,9),true,(111997/1000000)⟩⟩, .regular ⟨.polynomial 57,[58, 61, 12, 365, 43],⟨areaIndex (3,8,9),true,(68973/500000)⟩⟩,
   .regular ⟨.polynomial 10,[21, 381, 366, 48, 26, 386, 11],⟨areaIndex (1,5,7),true,(49009/200000)⟩⟩, .regular ⟨.polynomial 44,[23, 64, 367, 16, 60, 11, 50],⟨areaIndex (1,5,8),true,(162063/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(162063/500000)⟩, ⟨areaIndex (1,5,7),true,(49009/200000)⟩, ⟨areaIndex (3,8,9),true,(68973/500000)⟩,
   ⟨areaIndex (1,7,9),true,(111997/1000000)⟩, ⟨areaIndex (1,4,8),true,(46677/250000)⟩, ⟨areaIndex (1,4,5),true,(21467/200000)⟩,
   ⟨areaIndex (3,4,8),true,(233/2500)⟩, ⟨areaIndex (2,3,8),true,(7113/31250)⟩, ⟨areaIndex (1,4,7),true,(21471/125000)⟩,
   ⟨areaIndex (3,5,9),true,(102161/250000)⟩, ⟨areaIndex (3,4,7),true,(18727/62500)⟩, ⟨areaIndex (2,5,9),true,(7457/25000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 45,[388, 65, 383, 14, 61, 377, 357],⟨areaIndex (3,7,8),true,(26177/250000)⟩⟩, .regular ⟨.polynomial 13,[365, 22, 19, 373, 21, 369, 323],⟨areaIndex (0,4,8),true,(25091/200000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 379, 13, 12, 381, 50, 323],⟨areaIndex (4,7,9),true,(38353/250000)⟩⟩, .regular ⟨.polynomial 15,[26, 367, 14, 9, 382, 368, 325],⟨areaIndex (2,4,8),true,(32871/250000)⟩⟩,
   .regular ⟨.polynomial 16,[376, 47, 16, 6, 27, 368, 55],⟨areaIndex (5,8,9),true,(9047/50000)⟩⟩, .regular ⟨.polynomial 17,[409, 3, 11],⟨areaIndex (0,3,4),true,(62331/200000)⟩⟩,
   .regular ⟨.polynomial 18,[56, 14, 383],⟨areaIndex (1,2,4),true,(388923/1000000)⟩⟩, .regular ⟨.polynomial 49,[395, 390, 6],⟨areaIndex (1,3,8),true,(72677/250000)⟩⟩,
   .regular ⟨.polynomial 50,[391, 11, 57],⟨areaIndex (1,8,9),true,(6813/20000)⟩⟩, .regular ⟨.polynomial 20,[16, 5, 15],⟨areaIndex (2,3,4),true,(4523/10000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 12, 374],⟨areaIndex (3,4,9),true,(162073/500000)⟩⟩, .regular ⟨.polynomial 51,[379, 10, 37],⟨areaIndex (3,5,7),true,(328779/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(328779/1000000)⟩, ⟨areaIndex (3,4,9),true,(162073/500000)⟩, ⟨areaIndex (2,3,4),true,(4523/10000)⟩,
   ⟨areaIndex (1,8,9),true,(6813/20000)⟩, ⟨areaIndex (1,3,8),true,(72677/250000)⟩, ⟨areaIndex (1,2,4),true,(388923/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(62331/200000)⟩, ⟨areaIndex (5,8,9),true,(9047/50000)⟩, ⟨areaIndex (2,4,8),true,(32871/250000)⟩,
   ⟨areaIndex (4,7,9),true,(38353/250000)⟩, ⟨areaIndex (0,4,8),true,(25091/200000)⟩, ⟨areaIndex (3,7,8),true,(26177/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 22,[380, 14, 7],⟨areaIndex (3,5,9),true,(205943/500000)⟩⟩, .regular ⟨.polynomial 23,[35],⟨areaIndex (0,3,4),false,(2799/4000)⟩⟩,
   .support 60 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [7, 66] ⟨areaIndex (1,2,5),true,(180227/1000000)⟩, .support 52 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [31, 48] ⟨areaIndex (1,2,3),true,(43289/250000)⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (2,4,5),false,(5477/10000)⟩⟩, .regular ⟨.polynomial 26,[29],⟨areaIndex (2,3,4),false,(68747/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[377, 15, 415, 58, 430, 11, 409],⟨areaIndex (1,2,7),true,(31067/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[376, 396, 27, 0, 10, 62, 383],⟨areaIndex (7,8,9),true,(136011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[56, 47, 403, 1, 25, 32, 385],⟨areaIndex (4,5,7),true,(63283/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[375, 389, 21, 13, 375],⟨areaIndex (1,5,8),false,(606463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[376, 390, 22, 14, 6, 45],⟨areaIndex (2,3,8),true,(227927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[377, 391, 23, 15, 8, 344],⟨areaIndex (2,5,8),false,(107719/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(107719/200000)⟩, ⟨areaIndex (2,3,8),true,(227927/1000000)⟩, ⟨areaIndex (1,5,8),false,(606463/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(63283/500000)⟩, ⟨areaIndex (7,8,9),true,(136011/1000000)⟩, ⟨areaIndex (1,2,7),true,(31067/250000)⟩,
   ⟨areaIndex (2,3,4),false,(68747/100000)⟩, ⟨areaIndex (2,4,5),false,(5477/10000)⟩, ⟨areaIndex (1,2,3),true,(43289/250000)⟩,
   ⟨areaIndex (1,2,5),true,(180227/1000000)⟩, ⟨areaIndex (0,3,4),false,(2799/4000)⟩, ⟨areaIndex (3,5,9),true,(205943/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[378, 392, 24, 16, 415, 403, 35],⟨areaIndex (2,8,9),true,(38317/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[379, 393, 25, 17, 50, 397],⟨areaIndex (3,4,8),true,(93231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[59, 25, 409, 414, 436, 20, 24],⟨areaIndex (0,4,7),true,(149331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[60, 26, 410, 415, 436, 48, 56],⟨areaIndex (0,5,7),true,(154787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[61, 27, 411, 416, 53, 32],⟨areaIndex (1,4,7),true,(17179/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[381, 392, 32, 30, 33, 394, 393],⟨areaIndex (4,7,8),true,(12769/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[12, 4, 26, 7, 388, 387],⟨areaIndex (1,2,8),false,(655001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[13, 5, 27, 8, 24, 56],⟨areaIndex (1,4,8),true,(11687/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[353, 400, 60, 9, 16, 386],⟨areaIndex (1,3,8),false,(60067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[16, 12, 409, 410, 23, 56],⟨areaIndex (2,3,7),true,(199217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 13, 410, 411, 413, 23, 21],⟨areaIndex (3,7,9),true,(37279/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[11, 61, 62, 411, 48, 403],⟨areaIndex (3,7,8),false,(33213/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(33213/125000)⟩, ⟨areaIndex (3,7,9),true,(37279/200000)⟩, ⟨areaIndex (2,3,7),true,(199217/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(60067/125000)⟩, ⟨areaIndex (1,4,8),true,(11687/62500)⟩, ⟨areaIndex (1,2,8),false,(655001/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(12769/125000)⟩, ⟨areaIndex (1,4,7),true,(17179/100000)⟩, ⟨areaIndex (0,5,7),true,(154787/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(149331/1000000)⟩, ⟨areaIndex (3,4,8),true,(93231/1000000)⟩, ⟨areaIndex (2,8,9),true,(38317/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[385, 400, 38, 10, 57, 439, 55],⟨areaIndex (0,5,8),true,(80049/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[386, 401, 39, 11, 60, 49, 48],⟨areaIndex (2,5,8),true,(357751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[387, 402, 40, 12, 4, 415, 85],⟨areaIndex (2,7,8),true,(109823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[388, 403, 41, 13, 27, 18, 402],⟨areaIndex (5,7,8),true,(131267/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[423, 10],⟨areaIndex (1,3,4),true,(351001/500000)⟩⟩, .regular ⟨.polynomial 28,[424, 1],⟨areaIndex (1,3,5),true,(731117/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 41],⟨areaIndex (2,3,5),true,(721381/1000000)⟩⟩, .regular ⟨.polynomial 31,[447, 6, 411],⟨areaIndex (0,3,5),true,(173049/500000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 441, 41],⟨areaIndex (0,4,9),true,(395743/1000000)⟩⟩, .regular ⟨.polynomial 33,[17, 442, 408],⟨areaIndex (0,5,9),true,(340787/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[444, 443, 26],⟨areaIndex (0,8,9),true,(322011/1000000)⟩⟩, .regular ⟨.polynomial 35,[28, 18, 424],⟨areaIndex (1,2,4),true,(194529/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(194529/500000)⟩, ⟨areaIndex (0,8,9),true,(322011/1000000)⟩, ⟨areaIndex (0,5,9),true,(340787/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(395743/1000000)⟩, ⟨areaIndex (0,3,5),true,(173049/500000)⟩, ⟨areaIndex (2,3,5),true,(721381/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(731117/1000000)⟩, ⟨areaIndex (1,3,4),true,(351001/500000)⟩, ⟨areaIndex (5,7,8),true,(131267/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(109823/1000000)⟩, ⟨areaIndex (2,5,8),true,(357751/1000000)⟩, ⟨areaIndex (0,5,8),true,(80049/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 36,[29, 431, 9],⟨areaIndex (1,2,8),true,(327091/1000000)⟩⟩, .regular ⟨.polynomial 37,[432, 52, 29],⟨areaIndex (1,8,9),true,(21313/62500)⟩⟩,
   .regular ⟨.polynomial 54,[27, 46, 24],⟨areaIndex (2,3,4),true,(226321/500000)⟩⟩, .regular ⟨.polynomial 2,[372, 13, 419],⟨areaIndex (2,3,8),false,(456249/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[429, 428, 31],⟨areaIndex (2,4,5),true,(156283/500000)⟩⟩, .regular ⟨.polynomial 40,[27, 52, 23],⟨areaIndex (3,4,7),true,(300091/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 437, 442, 22, 21],⟨areaIndex (1,4,7),true,(3441/20000)⟩⟩, .regular ⟨.polynomial 6,[39, 423, 47, 12, 409],⟨areaIndex (2,3,8),true,(28507/125000)⟩⟩,
   .regular ⟨.polynomial 59,[15, 424, 48, 428, 410],⟨areaIndex (3,4,8),true,(46619/500000)⟩⟩, .regular ⟨.polynomial 55,[467, 429, 460, 16, 43],⟨areaIndex (1,4,5),true,(53673/500000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 1, 17, 54, 40],⟨areaIndex (1,4,8),true,(187029/1000000)⟩⟩, .regular ⟨.polynomial 61,[447, 39, 442, 24, 23],⟨areaIndex (1,7,9),true,(56423/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(56423/500000)⟩, ⟨areaIndex (1,4,8),true,(187029/1000000)⟩, ⟨areaIndex (1,4,5),true,(53673/500000)⟩,
   ⟨areaIndex (3,4,8),true,(46619/500000)⟩, ⟨areaIndex (2,3,8),true,(28507/125000)⟩, ⟨areaIndex (1,4,7),true,(3441/20000)⟩,
   ⟨areaIndex (3,4,7),true,(300091/1000000)⟩, ⟨areaIndex (2,4,5),true,(156283/500000)⟩, ⟨areaIndex (2,3,8),false,(456249/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(226321/500000)⟩, ⟨areaIndex (1,8,9),true,(21313/62500)⟩, ⟨areaIndex (1,2,8),true,(327091/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 57,[52, 55, 10, 428, 38],⟨areaIndex (3,8,9),true,(69513/500000)⟩⟩, .regular ⟨.polynomial 10,[18, 444, 429, 42, 23, 449, 9],⟨areaIndex (1,5,7),true,(15331/62500)⟩⟩,
   .regular ⟨.polynomial 44,[20, 58, 430, 14, 54, 9, 44],⟨areaIndex (1,5,8),true,(81159/250000)⟩⟩, .regular ⟨.polynomial 45,[451, 59, 446, 12, 55, 440, 420],⟨areaIndex (3,7,8),true,(5243/50000)⟩⟩,
   .regular ⟨.polynomial 13,[428, 20, 17, 436, 19, 432, 386],⟨areaIndex (0,4,8),true,(125693/1000000)⟩⟩, .regular ⟨.polynomial 47,[52, 442, 76, 11, 444, 44, 386],⟨areaIndex (4,7,9),true,(153899/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[23, 430, 77, 9, 445, 431, 388],⟨areaIndex (2,4,8),true,(2631/20000)⟩⟩, .regular ⟨.polynomial 16,[439, 42, 14, 6, 24, 431, 49],⟨areaIndex (5,8,9),true,(181531/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[472, 3, 11],⟨areaIndex (0,3,4),true,(311931/1000000)⟩⟩, .regular ⟨.polynomial 18,[50, 14, 446],⟨areaIndex (1,2,4),true,(194659/500000)⟩⟩,
   .regular ⟨.polynomial 49,[458, 453, 6],⟨areaIndex (1,3,8),true,(14543/50000)⟩⟩, .regular ⟨.polynomial 50,[454, 11, 51],⟨areaIndex (1,8,9),true,(341857/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(341857/1000000)⟩, ⟨areaIndex (1,3,8),true,(14543/50000)⟩, ⟨areaIndex (1,2,4),true,(194659/500000)⟩,
   ⟨areaIndex (0,3,4),true,(311931/1000000)⟩, ⟨areaIndex (5,8,9),true,(181531/1000000)⟩, ⟨areaIndex (2,4,8),true,(2631/20000)⟩,
   ⟨areaIndex (4,7,9),true,(153899/1000000)⟩, ⟨areaIndex (0,4,8),true,(125693/1000000)⟩, ⟨areaIndex (3,7,8),true,(5243/50000)⟩,
   ⟨areaIndex (1,5,8),true,(81159/250000)⟩, ⟨areaIndex (1,5,7),true,(15331/62500)⟩, ⟨areaIndex (3,8,9),true,(69513/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 20,[16, 5, 15],⟨areaIndex (2,3,4),true,(113211/250000)⟩⟩, .regular ⟨.polynomial 21,[16, 12, 437],⟨areaIndex (3,4,9),true,(20329/62500)⟩⟩,
   .regular ⟨.polynomial 51,[442, 10, 34],⟨areaIndex (3,5,7),true,(329127/1000000)⟩⟩, .regular ⟨.polynomial 22,[443, 14, 7],⟨areaIndex (3,5,9),true,(413557/1000000)⟩⟩,
   .support 60 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [6, 59] ⟨areaIndex (1,2,5),true,(90441/500000)⟩, .support 52 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [28, 44] ⟨areaIndex (1,2,3),true,(34689/200000)⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,5),false,(136789/250000)⟩⟩, .regular ⟨.polynomial 26,[26],⟨areaIndex (2,3,4),false,(343717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[439, 14, 477, 53, 492, 10, 471],⟨areaIndex (1,2,7),true,(12431/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[438, 458, 26, 0, 9, 56, 445],⟨areaIndex (7,8,9),true,(136193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[51, 43, 465, 1, 24, 29, 447],⟨areaIndex (4,5,7),true,(6329/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[437, 451, 20, 12, 437],⟨areaIndex (1,5,8),false,(606311/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(606311/1000000)⟩, ⟨areaIndex (4,5,7),true,(6329/50000)⟩, ⟨areaIndex (7,8,9),true,(136193/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(12431/100000)⟩, ⟨areaIndex (2,3,4),false,(343717/500000)⟩, ⟨areaIndex (2,4,5),false,(136789/250000)⟩,
   ⟨areaIndex (1,2,3),true,(34689/200000)⟩, ⟨areaIndex (1,2,5),true,(90441/500000)⟩, ⟨areaIndex (3,5,9),true,(413557/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(329127/1000000)⟩, ⟨areaIndex (3,4,9),true,(20329/62500)⟩, ⟨areaIndex (2,3,4),true,(113211/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[438, 452, 21, 13, 6, 41],⟨areaIndex (2,3,8),true,(114097/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[439, 453, 22, 14, 8, 406],⟨areaIndex (2,5,8),false,(269197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[440, 454, 23, 15, 477, 465, 97],⟨areaIndex (2,8,9),true,(1533/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[441, 455, 24, 16, 46, 459],⟨areaIndex (3,4,8),true,(23313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[55, 24, 471, 476, 498, 19, 23],⟨areaIndex (0,4,7),true,(74739/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[56, 25, 472, 477, 498, 45, 52],⟨areaIndex (0,5,7),true,(19371/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[57, 26, 473, 478, 49, 31],⟨areaIndex (1,4,7),true,(172057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[443, 454, 31, 29, 32, 456, 455],⟨areaIndex (4,7,8),true,(102183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[12, 4, 25, 7, 450, 449],⟨areaIndex (1,2,8),false,(654963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[13, 5, 26, 8, 23, 52],⟨areaIndex (1,4,8),true,(187149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[415, 462, 56, 9, 16, 448],⟨areaIndex (1,3,8),false,(240151/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[16, 12, 471, 472, 22, 52],⟨areaIndex (2,3,7),true,(99791/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(99791/500000)⟩, ⟨areaIndex (1,3,8),false,(240151/500000)⟩, ⟨areaIndex (1,4,8),true,(187149/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(654963/1000000)⟩, ⟨areaIndex (4,7,8),true,(102183/1000000)⟩, ⟨areaIndex (1,4,7),true,(172057/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(19371/125000)⟩, ⟨areaIndex (0,4,7),true,(74739/500000)⟩, ⟨areaIndex (3,4,8),true,(23313/250000)⟩,
   ⟨areaIndex (2,8,9),true,(1533/10000)⟩, ⟨areaIndex (2,5,8),false,(269197/500000)⟩, ⟨areaIndex (2,3,8),true,(114097/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 13, 472, 473, 475, 22, 20],⟨areaIndex (3,7,9),true,(93481/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[11, 57, 58, 473, 45, 465],⟨areaIndex (3,7,8),false,(132701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[447, 462, 37, 10, 54, 501, 52],⟨areaIndex (0,5,8),true,(160211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[448, 463, 38, 11, 56, 46, 110],⟨areaIndex (2,5,8),true,(357839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[449, 464, 39, 12, 4, 477, 147],⟨areaIndex (2,7,8),true,(109873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[450, 465, 40, 13, 26, 18, 464],⟨areaIndex (5,7,8),true,(131369/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[485, 10],⟨areaIndex (1,3,4),true,(702033/1000000)⟩⟩, .regular ⟨.polynomial 28,[486, 1],⟨areaIndex (1,3,5),true,(731219/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 40],⟨areaIndex (2,3,5),true,(721583/1000000)⟩⟩, .regular ⟨.polynomial 31,[509, 6, 473],⟨areaIndex (0,3,5),true,(346211/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 503, 40],⟨areaIndex (0,4,9),true,(396377/1000000)⟩⟩, .regular ⟨.polynomial 33,[17, 504, 470],⟨areaIndex (0,5,9),true,(42621/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(42621/125000)⟩, ⟨areaIndex (0,4,9),true,(396377/1000000)⟩, ⟨areaIndex (0,3,5),true,(346211/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(721583/1000000)⟩, ⟨areaIndex (1,3,5),true,(731219/1000000)⟩, ⟨areaIndex (1,3,4),true,(702033/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(131369/1000000)⟩, ⟨areaIndex (2,7,8),true,(109873/1000000)⟩, ⟨areaIndex (2,5,8),true,(357839/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(160211/1000000)⟩, ⟨areaIndex (3,7,8),false,(132701/500000)⟩, ⟨areaIndex (3,7,9),true,(93481/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 34,[506, 505, 26],⟨areaIndex (0,8,9),true,(322193/1000000)⟩⟩, .regular ⟨.polynomial 35,[28, 18, 486],⟨areaIndex (1,2,4),true,(389367/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 493, 9],⟨areaIndex (1,2,8),true,(327183/1000000)⟩⟩, .regular ⟨.polynomial 37,[494, 51, 29],⟨areaIndex (1,8,9),true,(342039/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[27, 45, 24],⟨areaIndex (2,3,4),true,(113249/250000)⟩⟩, .regular ⟨.polynomial 2,[434, 13, 481],⟨areaIndex (2,3,8),false,(456161/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[491, 490, 31],⟨areaIndex (2,4,5),true,(15629/50000)⟩⟩, .regular ⟨.polynomial 40,[27, 51, 23],⟨areaIndex (3,4,7),true,(60059/200000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 499, 504, 22, 21],⟨areaIndex (1,4,7),true,(17217/100000)⟩⟩, .regular ⟨.polynomial 6,[39, 485, 46, 12, 471],⟨areaIndex (2,3,8),true,(228253/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[15, 486, 47, 490, 472],⟨areaIndex (3,4,8),true,(18651/200000)⟩⟩, .regular ⟨.polynomial 55,[529, 491, 522, 16, 105],⟨areaIndex (1,4,5),true,(2147/20000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(2147/20000)⟩, ⟨areaIndex (3,4,8),true,(18651/200000)⟩, ⟨areaIndex (2,3,8),true,(228253/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(17217/100000)⟩, ⟨areaIndex (3,4,7),true,(60059/200000)⟩, ⟨areaIndex (2,4,5),true,(15629/50000)⟩,
   ⟨areaIndex (2,3,8),false,(456161/1000000)⟩, ⟨areaIndex (2,3,4),true,(113249/250000)⟩, ⟨areaIndex (1,8,9),true,(342039/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(327183/1000000)⟩, ⟨areaIndex (1,2,4),true,(389367/1000000)⟩, ⟨areaIndex (0,8,9),true,(322193/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 56,[10, 1, 17, 53, 40],⟨areaIndex (1,4,8),true,(187163/1000000)⟩⟩, .regular ⟨.polynomial 61,[509, 39, 504, 24, 23],⟨areaIndex (1,7,9),true,(113237/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[51, 54, 10, 490, 38],⟨areaIndex (3,8,9),true,(34887/250000)⟩⟩, .regular ⟨.polynomial 10,[18, 506, 491, 42, 23, 511, 9],⟨areaIndex (1,5,7),true,(245411/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[20, 57, 492, 14, 53, 9, 44],⟨areaIndex (1,5,8),true,(16243/50000)⟩⟩, .regular ⟨.polynomial 45,[513, 58, 508, 12, 54, 502, 482],⟨areaIndex (3,7,8),true,(104929/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[490, 20, 17, 498, 19, 494, 448],⟨areaIndex (0,4,8),true,(125803/1000000)⟩⟩, .regular ⟨.polynomial 47,[51, 504, 138, 11, 506, 44, 448],⟨areaIndex (4,7,9),true,(154139/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[23, 492, 139, 9, 507, 493, 450],⟨areaIndex (2,4,8),true,(131581/1000000)⟩⟩, .regular ⟨.polynomial 16,[501, 42, 14, 6, 24, 493, 49],⟨areaIndex (5,8,9),true,(45453/250000)⟩⟩,
   .regular ⟨.polynomial 17,[534, 3, 11],⟨areaIndex (0,3,4),true,(156029/500000)⟩⟩, .regular ⟨.polynomial 18,[50, 14, 508],⟨areaIndex (1,2,4),true,(9737/25000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(9737/25000)⟩, ⟨areaIndex (0,3,4),true,(156029/500000)⟩, ⟨areaIndex (5,8,9),true,(45453/250000)⟩,
   ⟨areaIndex (2,4,8),true,(131581/1000000)⟩, ⟨areaIndex (4,7,9),true,(154139/1000000)⟩, ⟨areaIndex (0,4,8),true,(125803/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(104929/1000000)⟩, ⟨areaIndex (1,5,8),true,(16243/50000)⟩, ⟨areaIndex (1,5,7),true,(245411/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(34887/250000)⟩, ⟨areaIndex (1,7,9),true,(113237/1000000)⟩, ⟨areaIndex (1,4,8),true,(187163/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 49,[520, 515, 6],⟨areaIndex (1,3,8),true,(290929/1000000)⟩⟩, .regular ⟨.polynomial 50,[516, 11, 51],⟨areaIndex (1,8,9),true,(34243/100000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 5, 15],⟨areaIndex (2,3,4),true,(453089/1000000)⟩⟩, .regular ⟨.polynomial 21,[16, 12, 499],⟨areaIndex (3,4,9),true,(325803/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[504, 10, 34],⟨areaIndex (3,5,7),true,(164649/500000)⟩⟩, .regular ⟨.polynomial 22,[505, 14, 7],⟨areaIndex (3,5,9),true,(10359/25000)⟩⟩,
   .support 60 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [6, 59] ⟨areaIndex (1,2,5),true,(45291/250000)⟩, .support 52 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [28, 44] ⟨areaIndex (1,2,3),true,(173569/1000000)⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,5),false,(546911/1000000)⟩⟩, .regular ⟨.polynomial 26,[26],⟨areaIndex (2,3,4),false,(34371/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[501, 14, 539, 53, 554, 10, 533],⟨areaIndex (1,2,7),true,(124327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[500, 520, 26, 0, 9, 56, 507],⟨areaIndex (7,8,9),true,(68139/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(68139/500000)⟩, ⟨areaIndex (1,2,7),true,(124327/1000000)⟩, ⟨areaIndex (2,3,4),false,(34371/50000)⟩,
   ⟨areaIndex (2,4,5),false,(546911/1000000)⟩, ⟨areaIndex (1,2,3),true,(173569/1000000)⟩, ⟨areaIndex (1,2,5),true,(45291/250000)⟩,
   ⟨areaIndex (3,5,9),true,(10359/25000)⟩, ⟨areaIndex (3,5,7),true,(164649/500000)⟩, ⟨areaIndex (3,4,9),true,(325803/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(453089/1000000)⟩, ⟨areaIndex (1,8,9),true,(34243/100000)⟩, ⟨areaIndex (1,3,8),true,(290929/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[51, 43, 527, 1, 24, 29, 509],⟨areaIndex (4,5,7),true,(63293/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[499, 513, 20, 12, 499],⟨areaIndex (1,5,8),false,(303121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[500, 514, 21, 13, 6, 41],⟨areaIndex (2,3,8),true,(45663/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[501, 515, 22, 14, 8, 468],⟨areaIndex (2,5,8),false,(8411/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[502, 516, 23, 15, 539, 527, 159],⟨areaIndex (2,8,9),true,(76657/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[503, 517, 24, 16, 46, 521],⟨areaIndex (3,4,8),true,(46631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[55, 24, 533, 538, 560, 19, 23],⟨areaIndex (0,4,7),true,(74773/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[56, 25, 534, 539, 560, 45, 52],⟨areaIndex (0,5,7),true,(77521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[57, 26, 535, 540, 49, 31],⟨areaIndex (1,4,7),true,(172173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[505, 516, 31, 29, 32, 518, 517],⟨areaIndex (4,7,8),true,(25549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[12, 4, 25, 7, 512, 511],⟨areaIndex (1,2,8),false,(327473/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[13, 5, 26, 8, 23, 52],⟨areaIndex (1,4,8),true,(93609/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(93609/500000)⟩, ⟨areaIndex (1,2,8),false,(327473/500000)⟩, ⟨areaIndex (4,7,8),true,(25549/250000)⟩,
   ⟨areaIndex (1,4,7),true,(172173/1000000)⟩, ⟨areaIndex (0,5,7),true,(77521/500000)⟩, ⟨areaIndex (0,4,7),true,(74773/500000)⟩,
   ⟨areaIndex (3,4,8),true,(46631/500000)⟩, ⟨areaIndex (2,8,9),true,(76657/500000)⟩, ⟨areaIndex (2,5,8),false,(8411/15625)⟩,
   ⟨areaIndex (2,3,8),true,(45663/200000)⟩, ⟨areaIndex (1,5,8),false,(303121/500000)⟩, ⟨areaIndex (4,5,7),true,(63293/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[477, 524, 56, 9, 16, 510],⟨areaIndex (1,3,8),false,(240097/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[16, 12, 533, 534, 22, 52],⟨areaIndex (2,3,7),true,(49937/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 13, 534, 535, 537, 22, 20],⟨areaIndex (3,7,9),true,(187233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[11, 57, 58, 535, 45, 527],⟨areaIndex (3,7,8),false,(16579/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[509, 524, 37, 10, 54, 563, 52],⟨areaIndex (0,5,8),true,(80127/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[510, 525, 38, 11, 56, 46, 172],⟨areaIndex (2,5,8),true,(8947/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[511, 526, 39, 12, 4, 539, 209],⟨areaIndex (2,7,8),true,(21979/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[512, 527, 40, 13, 26, 18, 526],⟨areaIndex (5,7,8),true,(65709/500000)⟩⟩,
   .regular ⟨.polynomial 27,[547, 10],⟨areaIndex (1,3,4),true,(351023/500000)⟩⟩, .regular ⟨.polynomial 28,[548, 1],⟨areaIndex (1,3,5),true,(182817/250000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 40],⟨areaIndex (2,3,5),true,(360837/500000)⟩⟩, .regular ⟨.polynomial 31,[571, 6, 535],⟨areaIndex (0,3,5),true,(173127/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(173127/500000)⟩, ⟨areaIndex (2,3,5),true,(360837/500000)⟩, ⟨areaIndex (1,3,5),true,(182817/250000)⟩,
   ⟨areaIndex (1,3,4),true,(351023/500000)⟩, ⟨areaIndex (5,7,8),true,(65709/500000)⟩, ⟨areaIndex (2,7,8),true,(21979/200000)⟩,
   ⟨areaIndex (2,5,8),true,(8947/25000)⟩, ⟨areaIndex (0,5,8),true,(80127/500000)⟩, ⟨areaIndex (3,7,8),false,(16579/62500)⟩,
   ⟨areaIndex (3,7,9),true,(187233/1000000)⟩, ⟨areaIndex (2,3,7),true,(49937/250000)⟩, ⟨areaIndex (1,3,8),false,(240097/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 53,[17, 565, 40],⟨areaIndex (0,4,9),true,(79337/200000)⟩⟩, .regular ⟨.polynomial 33,[17, 566, 532],⟨areaIndex (0,5,9),true,(170521/500000)⟩⟩,
   .regular ⟨.polynomial 34,[568, 567, 26],⟨areaIndex (0,8,9),true,(161139/500000)⟩⟩, .regular ⟨.polynomial 35,[28, 18, 548],⟨areaIndex (1,2,4),true,(779/2000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 555, 9],⟨areaIndex (1,2,8),true,(163611/500000)⟩⟩, .regular ⟨.polynomial 37,[556, 51, 29],⟨areaIndex (1,8,9),true,(68503/200000)⟩⟩,
   .regular ⟨.polynomial 54,[27, 45, 24],⟨areaIndex (2,3,4),true,(226579/500000)⟩⟩, .regular ⟨.polynomial 2,[496, 13, 543],⟨areaIndex (2,3,8),false,(11403/25000)⟩⟩,
   .regular ⟨.polynomial 38,[553, 552, 31],⟨areaIndex (2,4,5),true,(156293/500000)⟩⟩, .regular ⟨.polynomial 40,[27, 51, 23],⟨areaIndex (3,4,7),true,(300387/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 561, 566, 22, 21],⟨areaIndex (1,4,7),true,(6889/40000)⟩⟩, .regular ⟨.polynomial 6,[39, 547, 46, 12, 533],⟨areaIndex (2,3,8),true,(114171/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(114171/500000)⟩, ⟨areaIndex (1,4,7),true,(6889/40000)⟩, ⟨areaIndex (3,4,7),true,(300387/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(156293/500000)⟩, ⟨areaIndex (2,3,8),false,(11403/25000)⟩, ⟨areaIndex (2,3,4),true,(226579/500000)⟩,
   ⟨areaIndex (1,8,9),true,(68503/200000)⟩, ⟨areaIndex (1,2,8),true,(163611/500000)⟩, ⟨areaIndex (1,2,4),true,(779/2000)⟩,
   ⟨areaIndex (0,8,9),true,(161139/500000)⟩, ⟨areaIndex (0,5,9),true,(170521/500000)⟩, ⟨areaIndex (0,4,9),true,(79337/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 59,[15, 548, 47, 552, 534],⟨areaIndex (3,4,8),true,(93263/1000000)⟩⟩, .regular ⟨.polynomial 55,[591, 553, 584, 16, 167],⟨areaIndex (1,4,5),true,(13419/125000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 1, 17, 53, 40],⟨areaIndex (1,4,8),true,(23403/125000)⟩⟩, .regular ⟨.polynomial 61,[571, 39, 566, 24, 23],⟨areaIndex (1,7,9),true,(113421/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[51, 54, 10, 552, 38],⟨areaIndex (3,8,9),true,(8737/62500)⟩⟩, .regular ⟨.polynomial 10,[18, 568, 553, 42, 23, 573, 9],⟨areaIndex (1,5,7),true,(245463/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[20, 57, 554, 14, 53, 9, 44],⟨areaIndex (1,5,8),true,(324961/1000000)⟩⟩, .regular ⟨.polynomial 45,[575, 58, 570, 12, 54, 564, 544],⟨areaIndex (3,7,8),true,(328/3125)⟩⟩,
   .regular ⟨.polynomial 13,[552, 20, 17, 560, 19, 556, 510],⟨areaIndex (0,4,8),true,(25171/200000)⟩⟩, .regular ⟨.polynomial 47,[51, 566, 200, 11, 568, 44, 510],⟨areaIndex (4,7,9),true,(38563/250000)⟩⟩,
   .regular ⟨.polynomial 15,[23, 554, 201, 9, 569, 555, 512],⟨areaIndex (2,4,8),true,(65797/500000)⟩⟩, .regular ⟨.polynomial 16,[563, 42, 14, 6, 24, 555, 49],⟨areaIndex (5,8,9),true,(90971/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(90971/500000)⟩, ⟨areaIndex (2,4,8),true,(65797/500000)⟩, ⟨areaIndex (4,7,9),true,(38563/250000)⟩,
   ⟨areaIndex (0,4,8),true,(25171/200000)⟩, ⟨areaIndex (3,7,8),true,(328/3125)⟩, ⟨areaIndex (1,5,8),true,(324961/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(245463/1000000)⟩, ⟨areaIndex (3,8,9),true,(8737/62500)⟩, ⟨areaIndex (1,7,9),true,(113421/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(23403/125000)⟩, ⟨areaIndex (1,4,5),true,(13419/125000)⟩, ⟨areaIndex (3,4,8),true,(93263/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 17,[596, 3, 11],⟨areaIndex (0,3,4),true,(156059/500000)⟩⟩, .regular ⟨.polynomial 18,[50, 14, 570],⟨areaIndex (1,2,4),true,(24347/62500)⟩⟩,
   .regular ⟨.polynomial 49,[582, 577, 6],⟨areaIndex (1,3,8),true,(3637/12500)⟩⟩, .regular ⟨.polynomial 50,[578, 11, 51],⟨areaIndex (1,8,9),true,(342699/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 5, 15],⟨areaIndex (2,3,4),true,(453199/1000000)⟩⟩, .regular ⟨.polynomial 21,[16, 12, 561],⟨areaIndex (3,4,9),true,(65211/200000)⟩⟩,
   .regular ⟨.polynomial 51,[566, 10, 34],⟨areaIndex (3,5,7),true,(164689/500000)⟩⟩, .regular ⟨.polynomial 22,[567, 14, 7],⟨areaIndex (3,5,9),true,(207367/500000)⟩⟩,
   .support 52 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [27, 43] ⟨areaIndex (1,2,3),true,(21703/125000)⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (2,4,5),false,(546801/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[25],⟨areaIndex (2,3,4),false,(343707/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[562, 13, 600, 52, 615, 9, 594],⟨areaIndex (1,2,7),true,(24867/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(24867/200000)⟩, ⟨areaIndex (2,3,4),false,(343707/500000)⟩, ⟨areaIndex (2,4,5),false,(546801/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(21703/125000)⟩, ⟨areaIndex (3,5,9),true,(207367/500000)⟩, ⟨areaIndex (3,5,7),true,(164689/500000)⟩,
   ⟨areaIndex (3,4,9),true,(65211/200000)⟩, ⟨areaIndex (2,3,4),true,(453199/1000000)⟩, ⟨areaIndex (1,8,9),true,(342699/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(3637/12500)⟩, ⟨areaIndex (1,2,4),true,(24347/62500)⟩, ⟨areaIndex (0,3,4),true,(156059/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[561, 581, 25, 0, 8, 55, 568],⟨areaIndex (7,8,9),true,(136317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[50, 42, 588, 1, 23, 28, 570],⟨areaIndex (4,5,7),true,(31647/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[560, 574, 19, 11, 560],⟨areaIndex (1,5,8),false,(606211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[561, 575, 20, 12, 6, 40],⟨areaIndex (2,3,8),true,(22837/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[562, 576, 21, 13, 599, 587, 219],⟨areaIndex (2,8,9),true,(153321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[563, 577, 22, 14, 44, 581],⟨areaIndex (3,4,8),true,(46633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[53, 22, 593, 598, 620, 17, 21],⟨areaIndex (0,4,7),true,(149577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[54, 23, 594, 599, 620, 43, 50],⟨areaIndex (0,5,7),true,(155073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[55, 24, 595, 600, 47, 29],⟨areaIndex (1,4,7),true,(86113/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[565, 576, 29, 27, 30, 578, 577],⟨areaIndex (4,7,8),true,(51101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 4, 23, 6, 572, 571],⟨areaIndex (1,2,8),false,(654939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[12, 5, 24, 7, 21, 50],⟨areaIndex (1,4,8),true,(11703/62500)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(11703/62500)⟩, ⟨areaIndex (1,2,8),false,(654939/1000000)⟩, ⟨areaIndex (4,7,8),true,(51101/500000)⟩,
   ⟨areaIndex (1,4,7),true,(86113/500000)⟩, ⟨areaIndex (0,5,7),true,(155073/1000000)⟩, ⟨areaIndex (0,4,7),true,(149577/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(46633/500000)⟩, ⟨areaIndex (2,8,9),true,(153321/1000000)⟩, ⟨areaIndex (2,3,8),true,(22837/100000)⟩,
   ⟨areaIndex (1,5,8),false,(606211/1000000)⟩, ⟨areaIndex (4,5,7),true,(31647/250000)⟩, ⟨areaIndex (7,8,9),true,(136317/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[537, 584, 54, 8, 15, 570],⟨areaIndex (1,3,8),false,(480143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[15, 11, 593, 594, 20, 50],⟨areaIndex (2,3,7),true,(99911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 12, 594, 595, 597, 20, 18],⟨areaIndex (3,7,9),true,(93679/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[568, 583, 34, 9, 51, 622, 49],⟨areaIndex (0,5,8),true,(160271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[569, 584, 35, 10, 53, 43, 231],⟨areaIndex (2,5,8),true,(178949/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[570, 585, 36, 11, 3, 598, 268],⟨areaIndex (2,7,8),true,(21981/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[571, 586, 37, 12, 23, 16, 585],⟨areaIndex (5,7,8),true,(131441/1000000)⟩⟩, .regular ⟨.polynomial 27,[606, 9],⟨areaIndex (1,3,4),true,(175513/250000)⟩⟩,
   .regular ⟨.polynomial 28,[607, 1],⟨areaIndex (1,3,5),true,(731291/1000000)⟩⟩, .regular ⟨.polynomial 29,[3, 37],⟨areaIndex (2,3,5),true,(144343/200000)⟩⟩,
   .regular ⟨.polynomial 31,[630, 6, 594],⟨areaIndex (0,3,5),true,(346271/1000000)⟩⟩, .regular ⟨.polynomial 32,[632, 624, 8],⟨areaIndex (0,3,9),true,(186679/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(186679/500000)⟩, ⟨areaIndex (0,3,5),true,(346271/1000000)⟩, ⟨areaIndex (2,3,5),true,(144343/200000)⟩,
   ⟨areaIndex (1,3,5),true,(731291/1000000)⟩, ⟨areaIndex (1,3,4),true,(175513/250000)⟩, ⟨areaIndex (5,7,8),true,(131441/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(21981/200000)⟩, ⟨areaIndex (2,5,8),true,(178949/500000)⟩, ⟨areaIndex (0,5,8),true,(160271/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(93679/500000)⟩, ⟨areaIndex (2,3,7),true,(99911/500000)⟩, ⟨areaIndex (1,3,8),false,(480143/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 33,[16, 625, 591],⟨areaIndex (0,5,9),true,(341073/1000000)⟩⟩, .regular ⟨.polynomial 35,[25, 16, 606],⟨areaIndex (1,2,4),true,(389561/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[613, 46, 25],⟨areaIndex (1,8,9),true,(171369/500000)⟩⟩, .regular ⟨.polynomial 54,[23, 40, 21],⟨areaIndex (2,3,4),true,(45323/100000)⟩⟩,
   .regular ⟨.polynomial 2,[553, 11, 600],⟨areaIndex (2,3,8),false,(228051/500000)⟩⟩, .regular ⟨.polynomial 38,[610, 609, 27],⟨areaIndex (2,4,5),true,(78147/250000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 46, 20],⟨areaIndex (3,4,7),true,(75107/250000)⟩⟩, .regular ⟨.polynomial 4,[11, 618, 623, 19, 18],⟨areaIndex (1,4,7),true,(689/4000)⟩⟩,
   .regular ⟨.polynomial 6,[35, 604, 41, 10, 590],⟨areaIndex (2,3,8),true,(114191/500000)⟩⟩, .regular ⟨.polynomial 55,[647, 609, 640, 13, 223],⟨areaIndex (1,4,5),true,(107353/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[43, 46, 7, 606, 31],⟨areaIndex (3,8,9),true,(27981/200000)⟩⟩, .regular ⟨.polynomial 10,[13, 622, 607, 35, 18, 627, 6],⟨areaIndex (1,5,7),true,(245487/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(245487/1000000)⟩, ⟨areaIndex (3,8,9),true,(27981/200000)⟩, ⟨areaIndex (1,4,5),true,(107353/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(114191/500000)⟩, ⟨areaIndex (1,4,7),true,(689/4000)⟩, ⟨areaIndex (3,4,7),true,(75107/250000)⟩,
   ⟨areaIndex (2,4,5),true,(78147/250000)⟩, ⟨areaIndex (2,3,8),false,(228051/500000)⟩, ⟨areaIndex (2,3,4),true,(45323/100000)⟩,
   ⟨areaIndex (1,8,9),true,(171369/500000)⟩, ⟨areaIndex (1,2,4),true,(389561/1000000)⟩, ⟨areaIndex (0,5,9),true,(341073/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 44,[15, 49, 608, 10, 45, 6, 37],⟨areaIndex (1,5,8),true,(65001/200000)⟩⟩, .regular ⟨.polynomial 45,[629, 50, 624, 9, 46, 618, 598],⟨areaIndex (3,7,8),true,(52487/500000)⟩⟩,
   .regular ⟨.polynomial 47,[42, 619, 253, 7, 621, 36, 563],⟨areaIndex (4,7,9),true,(2411/15625)⟩⟩, .regular ⟨.polynomial 15,[17, 607, 254, 33, 622, 608, 565],⟨areaIndex (2,4,8),true,(329/2500)⟩⟩,
   .regular ⟨.polynomial 16,[616, 35, 10, 5, 18, 608, 41],⟨areaIndex (5,8,9),true,(91001/500000)⟩⟩, .regular ⟨.polynomial 18,[41, 9, 622],⟨areaIndex (1,2,4),true,(77917/200000)⟩⟩,
   .regular ⟨.polynomial 49,[634, 629, 4],⟨areaIndex (1,3,8),true,(145487/500000)⟩⟩, .regular ⟨.polynomial 20,[10, 3, 37],⟨areaIndex (2,3,4),true,(7082/15625)⟩⟩,
   .regular ⟨.polynomial 22,[616, 9, 3],⟨areaIndex (3,5,9),true,(414907/1000000)⟩⟩, .regular ⟨.polynomial 26,[1],⟨areaIndex (2,4,5),false,(8543/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[609, 7, 647, 39, 662, 4, 641],⟨areaIndex (1,2,7),true,(62169/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[36, 29, 634, 0, 13, 17, 616],⟨areaIndex (4,5,7),true,(126589/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(126589/1000000)⟩, ⟨areaIndex (1,2,7),true,(62169/500000)⟩, ⟨areaIndex (2,4,5),false,(8543/15625)⟩,
   ⟨areaIndex (3,5,9),true,(414907/1000000)⟩, ⟨areaIndex (2,3,4),true,(7082/15625)⟩, ⟨areaIndex (1,3,8),true,(145487/500000)⟩,
   ⟨areaIndex (1,2,4),true,(77917/200000)⟩, ⟨areaIndex (5,8,9),true,(91001/500000)⟩, ⟨areaIndex (2,4,8),true,(329/2500)⟩,
   ⟨areaIndex (4,7,9),true,(2411/15625)⟩, ⟨areaIndex (3,7,8),true,(52487/500000)⟩, ⟨areaIndex (1,5,8),true,(65001/200000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[606, 620, 11, 5, 28, 624],⟨areaIndex (3,4,8),true,(23317/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[3, 1, 629, 630, 5, 27],⟨areaIndex (2,3,7),true,(39971/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[603, 618, 15, 1, 0, 631, 301],⟨areaIndex (2,7,8),true,(10991/100000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(10991/100000)⟩, ⟨areaIndex (2,3,7),true,(39971/200000)⟩, ⟨areaIndex (3,4,8),true,(23317/250000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(346271/1000000)⟩, ⟨areaIndex (0,3,9),true,(186679/500000)⟩, ⟨areaIndex (0,5,9),true,(341073/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(77917/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,3,4),true,(175513/250000)⟩,
   ⟨areaIndex (1,3,5),true,(731291/1000000)⟩, ⟨areaIndex (1,4,7),true,(689/4000)⟩, ⟨areaIndex (1,5,7),true,(245487/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(65001/200000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(144343/200000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(10991/100000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(414907/1000000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmmpStage0
