module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmpmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(601293/1000000)), ((21139/200000),(50647/100000)), ((473211/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(50647/100000)), ((51857/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((485093/1000000),(907/1000)), ((259461/1000000),(767131/1000000)), ((39739/200000),(156827/250000)), ((16981/62500),(161133/200000)), ((71/100),(1)), ((119863/1000000),(529269/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(955991377/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(215031503/250000000)⟩, ⟨areaIndex (1,5,9),false,(190049217391/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,3),false,(870797259939/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(75612442429/100000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(7267363667/25000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955991377/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (215031503/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190049217391/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (870797259939/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (75612442429/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (7267363667/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 0 2 5 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 4 2 3 5 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 4 3 5 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 8 2 3 5 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 9 1 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 9 0 1 3 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 9 1 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 9 1 2 3 4

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 9 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 8 9 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,1,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,5,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,3,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-1),[(1,2,4),(1,4,7)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,7)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,4,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,5,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,2,4) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,4,7) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (1,4,9) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,5,9) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (3,4,9) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (3,5,9) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,8,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 3 1 2 4 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 0 3 1 4 5 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 0 3 1 4 7 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 1 4 0 3 8 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 1 4 3 5 7 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 7 0 1 3 5

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,3,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,4,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 4 8 0 1 3 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (3,5,7,9)

def clause61 : Clause := [(relation61.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 41, 38],⟨areaIndex (3,4,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 1,[47, 41, 46, 45, 6],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 40, 43, 41, 9],⟨areaIndex (1,5,8),true,(13143/125000)⟩⟩, .regular ⟨.polynomial 3,[61, 45, 60, 47, 15],⟨areaIndex (3,4,7),true,(59837/500000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 27, 48, 36, 7],⟨areaIndex (1,3,9),true,(53929/500000)⟩⟩, .regular ⟨.polynomial 5,[36, 27, 32, 29, 7],⟨areaIndex (4,5,9),true,(21713/200000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 36, 44, 39, 5],⟨areaIndex (1,2,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 7,[67, 49, 36, 72, 57, 5, 13],⟨areaIndex (0,2,7),true,(57929/500000)⟩⟩,
   .regular ⟨.polynomial 8,[30, 54, 35, 52, 40, 47, 10],⟨areaIndex (1,4,9),true,(58849/200000)⟩⟩, .regular ⟨.polynomial 9,[22, 53, 28, 48, 31, 47, 14],⟨areaIndex (3,5,8),true,(134157/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[32, 3, 37, 51, 42, 7, 12],⟨areaIndex (1,8,9),true,(120649/1000000)⟩⟩, .regular ⟨.polynomial 11,[1, 56, 8, 43, 52, 38, 17],⟨areaIndex (2,8,9),true,(101089/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(101089/1000000)⟩, ⟨areaIndex (1,8,9),true,(120649/1000000)⟩, ⟨areaIndex (3,5,8),true,(134157/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(58849/200000)⟩, ⟨areaIndex (0,2,7),true,(57929/500000)⟩, ⟨areaIndex (1,2,8),true,(19871/200000)⟩,
   ⟨areaIndex (4,5,9),true,(21713/200000)⟩, ⟨areaIndex (1,3,9),true,(53929/500000)⟩, ⟨areaIndex (3,4,7),true,(59837/500000)⟩,
   ⟨areaIndex (1,5,8),true,(13143/125000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (3,4,8),false,(104461/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 27, 39, 8, 44, 30, 12],⟨areaIndex (2,4,7),true,(32729/250000)⟩⟩, .regular ⟨.polynomial 13,[78, 28, 55, 64, 70, 4, 14],⟨areaIndex (0,1,7),true,(28943/250000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 27, 52, 36, 55, 8, 18],⟨areaIndex (3,4,8),true,(63551/500000)⟩⟩, .regular ⟨.polynomial 15,[13, 30, 59, 40, 61, 35, 18],⟨areaIndex (1,7,9),true,(7259/62500)⟩⟩,
   .regular ⟨.polynomial 16,[40, 41, 47, 36, 51, 31, 19],⟨areaIndex (5,7,9),true,(115259/1000000)⟩⟩, .regular ⟨.polynomial 17,[53, 30, 41, 5, 48, 36, 19],⟨areaIndex (4,8,9),true,(118399/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 75, 60],⟨areaIndex (0,1,3),true,(75443/250000)⟩⟩, .regular ⟨.polynomial 19,[11, 76, 53],⟨areaIndex (0,2,3),true,(150929/500000)⟩⟩,
   .regular ⟨.polynomial 20,[76, 72, 5],⟨areaIndex (0,3,4),true,(156551/500000)⟩⟩, .regular ⟨.polynomial 21,[77, 70, 11],⟨areaIndex (0,3,5),true,(320157/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 60, 52],⟨areaIndex (1,2,4),true,(57071/200000)⟩⟩, .regular ⟨.polynomial 23,[30, 65, 19],⟨areaIndex (1,4,7),false,(681631/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(681631/1000000)⟩, ⟨areaIndex (1,2,4),true,(57071/200000)⟩, ⟨areaIndex (0,3,5),true,(320157/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(156551/500000)⟩, ⟨areaIndex (0,2,3),true,(150929/500000)⟩, ⟨areaIndex (0,1,3),true,(75443/250000)⟩,
   ⟨areaIndex (4,8,9),true,(118399/1000000)⟩, ⟨areaIndex (5,7,9),true,(115259/1000000)⟩, ⟨areaIndex (1,7,9),true,(7259/62500)⟩,
   ⟨areaIndex (3,4,8),true,(63551/500000)⟩, ⟨areaIndex (0,1,7),true,(28943/250000)⟩, ⟨areaIndex (2,4,7),true,(32729/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[62, 13, 6],⟨areaIndex (1,4,9),true,(20753/62500)⟩⟩, .regular ⟨.polynomial 25,[22, 62, 39],⟨areaIndex (1,5,7),true,(36393/125000)⟩⟩,
   .regular ⟨.polynomial 26,[60, 13, 22],⟨areaIndex (2,3,4),true,(34359/100000)⟩⟩, .regular ⟨.polynomial 27,[55, 15, 40],⟨areaIndex (2,5,9),true,(287089/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7],⟨areaIndex (0,1,3),false,(343449/500000)⟩⟩, .regular ⟨.polynomial 28,[10],⟨areaIndex (0,3,4),false,(174557/250000)⟩⟩,
   .regular ⟨.polynomial 29,[74],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .support 30 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [8, 7] ⟨areaIndex (1,2,7),true,(95221/1000000)⟩,
   .regular ⟨.polynomial 31,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 32,[6],⟨areaIndex (2,4,5),false,(65641/100000)⟩⟩,
   .regular ⟨.polynomial 32,[65],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[6, 77, 92, 21, 4, 5],⟨areaIndex (0,4,7),false,(55059/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(55059/100000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(65641/100000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,7),true,(95221/1000000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩,
   ⟨areaIndex (0,3,4),false,(174557/250000)⟩, ⟨areaIndex (0,1,3),false,(343449/500000)⟩, ⟨areaIndex (2,5,9),true,(287089/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(34359/100000)⟩, ⟨areaIndex (1,5,7),true,(36393/125000)⟩, ⟨areaIndex (1,4,9),true,(20753/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[7, 78, 93, 22, 100, 43],⟨areaIndex (1,4,7),false,(637833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[8, 79, 94, 23, 100, 43],⟨areaIndex (1,5,7),false,(709459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 80, 95, 24, 17, 82],⟨areaIndex (3,4,7),true,(4261/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[10, 81, 96, 25, 17, 82],⟨areaIndex (3,5,7),true,(34327/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[51, 74, 97, 32, 94, 71, 64],⟨areaIndex (4,5,7),true,(3527/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[5, 57, 89, 93, 107, 18, 9],⟨areaIndex (1,2,8),true,(25173/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[6, 58, 90, 94, 104, 17, 26],⟨areaIndex (1,8,9),true,(68643/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[53, 56, 90, 92, 96, 2, 58],⟨areaIndex (4,7,8),true,(1793/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[52, 74, 82, 2, 53, 9],⟨areaIndex (2,3,8),false,(631343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[51, 5, 19, 87, 90, 77, 17],⟨areaIndex (2,7,9),true,(111229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[52, 36, 43, 87, 91, 78, 18],⟨areaIndex (2,8,9),true,(18461/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[10, 3, 84, 85, 110, 101, 97],⟨areaIndex (0,5,8),true,(120119/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(120119/1000000)⟩, ⟨areaIndex (2,8,9),true,(18461/125000)⟩, ⟨areaIndex (2,7,9),true,(111229/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(631343/1000000)⟩, ⟨areaIndex (4,7,8),true,(1793/15625)⟩, ⟨areaIndex (1,8,9),true,(68643/500000)⟩,
   ⟨areaIndex (1,2,8),true,(25173/200000)⟩, ⟨areaIndex (4,5,7),true,(3527/31250)⟩, ⟨areaIndex (3,5,7),true,(34327/250000)⟩,
   ⟨areaIndex (3,4,7),true,(4261/31250)⟩, ⟨areaIndex (1,5,7),false,(709459/1000000)⟩, ⟨areaIndex (1,4,7),false,(637833/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[10, 62, 85, 45, 92, 72, 9],⟨areaIndex (3,4,8),true,(178207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 9, 78, 83, 115, 30, 112],⟨areaIndex (0,1,7),true,(157219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[5, 71, 76, 84, 81, 74, 67],⟨areaIndex (4,5,7),true,(60199/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[17, 68, 79, 81, 5, 66, 34],⟨areaIndex (7,8,9),true,(6171/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[53, 67, 72, 13, 32, 113, 111],⟨areaIndex (0,2,7),true,(145913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[54, 68, 73, 14, 51, 30, 98],⟨areaIndex (1,2,7),true,(119873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[55, 69, 74, 15, 89, 85, 26],⟨areaIndex (2,5,7),true,(336201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[56, 70, 75, 16, 45, 72, 68],⟨areaIndex (5,7,8),true,(19703/200000)⟩⟩,
   .regular ⟨.polynomial 33,[77, 12],⟨areaIndex (1,3,4),true,(357301/500000)⟩⟩, .regular ⟨.polynomial 34,[78, 1],⟨areaIndex (1,3,5),true,(139673/200000)⟩⟩,
   .regular ⟨.polynomial 35,[79, 2],⟨areaIndex (2,3,5),true,(139673/200000)⟩⟩, .regular ⟨.polynomial 36,[9, 116, 101],⟨areaIndex (0,1,3),true,(343219/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(343219/1000000)⟩, ⟨areaIndex (2,3,5),true,(139673/200000)⟩, ⟨areaIndex (1,3,5),true,(139673/200000)⟩,
   ⟨areaIndex (1,3,4),true,(357301/500000)⟩, ⟨areaIndex (5,7,8),true,(19703/200000)⟩, ⟨areaIndex (2,5,7),true,(336201/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(119873/1000000)⟩, ⟨areaIndex (0,2,7),true,(145913/1000000)⟩, ⟨areaIndex (7,8,9),true,(6171/62500)⟩,
   ⟨areaIndex (4,5,7),true,(60199/500000)⟩, ⟨areaIndex (0,1,7),true,(157219/1000000)⟩, ⟨areaIndex (3,4,8),true,(178207/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[7, 117, 94],⟨areaIndex (0,2,3),true,(331913/1000000)⟩⟩, .regular ⟨.polynomial 38,[117, 113, 12],⟨areaIndex (0,3,4),true,(364207/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[118, 14, 52],⟨areaIndex (0,3,5),true,(86819/250000)⟩⟩, .regular ⟨.polynomial 40,[115, 111, 19],⟨areaIndex (0,4,7),true,(18797/62500)⟩⟩,
   .regular ⟨.polynomial 41,[16, 112, 8],⟨areaIndex (0,5,7),true,(155817/500000)⟩⟩, .regular ⟨.polynomial 42,[23, 103, 95],⟨areaIndex (1,2,4),true,(62373/200000)⟩⟩,
   .regular ⟨.polynomial 43,[104, 103, 22],⟨areaIndex (1,4,7),true,(18797/62500)⟩⟩, .regular ⟨.polynomial 44,[105, 24, 49],⟨areaIndex (1,4,9),true,(69737/200000)⟩⟩,
   .regular ⟨.polynomial 45,[96, 21, 81],⟨areaIndex (2,5,9),true,(41711/125000)⟩⟩, .regular ⟨.polynomial 46,[30, 89, 84],⟨areaIndex (3,4,9),true,(20147/62500)⟩⟩,
   .regular ⟨.polynomial 47,[30, 90, 53],⟨areaIndex (3,5,9),true,(345567/1000000)⟩⟩, .regular ⟨.polynomial 48,[92, 91, 19],⟨areaIndex (3,8,9),true,(4449/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(4449/15625)⟩, ⟨areaIndex (3,5,9),true,(345567/1000000)⟩, ⟨areaIndex (3,4,9),true,(20147/62500)⟩,
   ⟨areaIndex (2,5,9),true,(41711/125000)⟩, ⟨areaIndex (1,4,9),true,(69737/200000)⟩, ⟨areaIndex (1,4,7),true,(18797/62500)⟩,
   ⟨areaIndex (1,2,4),true,(62373/200000)⟩, ⟨areaIndex (0,5,7),true,(155817/500000)⟩, ⟨areaIndex (0,4,7),true,(18797/62500)⟩,
   ⟨areaIndex (0,3,5),true,(86819/250000)⟩, ⟨areaIndex (0,3,4),true,(364207/1000000)⟩, ⟨areaIndex (0,2,3),true,(331913/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 1,[6, 67, 117, 15, 77],⟨areaIndex (1,2,3),true,(4477/40000)⟩⟩, .regular ⟨.polynomial 49,[10, 115, 130, 15, 44],⟨areaIndex (3,5,7),true,(14157/100000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 4, 17, 106, 39],⟨areaIndex (1,3,9),true,(28443/200000)⟩⟩, .regular ⟨.polynomial 50,[139, 99, 129, 18, 45],⟨areaIndex (1,4,5),true,(54629/500000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 132, 106, 16, 114, 15, 46],⟨areaIndex (1,2,8),true,(65731/500000)⟩⟩, .regular ⟨.polynomial 52,[1, 133, 94, 17, 115, 14, 47],⟨areaIndex (1,5,8),true,(53261/500000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 134, 34, 18, 116, 135, 48],⟨areaIndex (1,7,8),true,(27213/250000)⟩⟩, .regular ⟨.polynomial 54,[135, 11, 7, 143, 134, 117, 86],⟨areaIndex (0,8,9),true,(3957/40000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 118, 24, 23, 101, 4, 43],⟨areaIndex (3,5,8),true,(2296/15625)⟩⟩, .regular ⟨.polynomial 10,[10, 4, 12, 122, 113, 3, 48],⟨areaIndex (1,8,9),true,(81827/500000)⟩⟩,
   .regular ⟨.polynomial 56,[22, 27, 19, 28, 145, 116, 88],⟨areaIndex (0,2,7),true,(167313/1000000)⟩⟩, .regular ⟨.polynomial 16,[107, 37, 114, 103, 24, 98, 48],⟨areaIndex (5,7,9),true,(28083/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(28083/200000)⟩, ⟨areaIndex (0,2,7),true,(167313/1000000)⟩, ⟨areaIndex (1,8,9),true,(81827/500000)⟩,
   ⟨areaIndex (3,5,8),true,(2296/15625)⟩, ⟨areaIndex (0,8,9),true,(3957/40000)⟩, ⟨areaIndex (1,7,8),true,(27213/250000)⟩,
   ⟨areaIndex (1,5,8),true,(53261/500000)⟩, ⟨areaIndex (1,2,8),true,(65731/500000)⟩, ⟨areaIndex (1,4,5),true,(54629/500000)⟩,
   ⟨areaIndex (1,3,9),true,(28443/200000)⟩, ⟨areaIndex (3,5,7),true,(14157/100000)⟩, ⟨areaIndex (1,2,3),true,(4477/40000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[1, 141, 118],⟨areaIndex (0,2,3),true,(353313/1000000)⟩⟩, .regular ⟨.polynomial 21,[141, 37, 4],⟨areaIndex (0,3,5),true,(360063/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 124, 116],⟨areaIndex (1,2,4),true,(158731/500000)⟩⟩, .regular ⟨.polynomial 57,[129, 8, 108],⟨areaIndex (1,3,8),true,(73713/250000)⟩⟩,
   .regular ⟨.polynomial 58,[126, 9, 44],⟨areaIndex (1,4,7),true,(79151/250000)⟩⟩, .regular ⟨.polynomial 25,[11, 10, 33],⟨areaIndex (1,5,7),true,(313889/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[28],⟨areaIndex (0,1,3),false,(635793/1000000)⟩⟩, .regular ⟨.polynomial 28,[31],⟨areaIndex (0,3,4),false,(656781/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[35],⟨areaIndex (0,1,4),false,(142699/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[2, 135, 150, 43, 0, 1],⟨areaIndex (0,4,7),false,(126597/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 136, 151, 44, 158, 101],⟨areaIndex (1,4,7),false,(308609/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 137, 152, 45, 158, 101],⟨areaIndex (1,5,7),false,(137379/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(137379/200000)⟩, ⟨areaIndex (1,4,7),false,(308609/500000)⟩, ⟨areaIndex (0,4,7),false,(126597/250000)⟩,
   ⟨areaIndex (0,1,4),false,(142699/500000)⟩, ⟨areaIndex (0,3,4),false,(656781/1000000)⟩, ⟨areaIndex (0,1,3),false,(635793/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(313889/1000000)⟩, ⟨areaIndex (1,4,7),true,(79151/250000)⟩, ⟨areaIndex (1,3,8),true,(73713/250000)⟩,
   ⟨areaIndex (1,2,4),true,(158731/500000)⟩, ⟨areaIndex (0,3,5),true,(360063/1000000)⟩, ⟨areaIndex (0,2,3),true,(353313/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 138, 153, 46, 34, 39],⟨areaIndex (3,4,7),true,(157801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 139, 154, 47, 11, 39],⟨areaIndex (3,5,7),true,(7741/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[4, 54, 146, 150, 164, 11, 44],⟨areaIndex (1,2,8),true,(69579/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[109, 112, 19, 51, 35, 48, 114],⟨areaIndex (4,7,8),true,(118031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[107, 51, 138, 12, 42, 24],⟨areaIndex (1,5,8),true,(54323/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[107, 3, 11, 143, 146, 133, 32],⟨areaIndex (2,7,9),true,(57803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[108, 21, 1, 14, 147, 134, 33],⟨areaIndex (2,8,9),true,(164671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 3, 24, 141, 166, 157, 38],⟨areaIndex (0,5,8),true,(62971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[8, 48, 25, 3, 47, 128, 7],⟨areaIndex (3,4,8),true,(481/2500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[109, 118, 23, 4, 16, 54, 120],⟨areaIndex (4,7,8),true,(59801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[73, 8, 51, 140, 172, 46, 169],⟨areaIndex (0,1,7),true,(185749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[108, 122, 127, 10, 34, 20, 152],⟨areaIndex (1,2,7),true,(25123/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(25123/200000)⟩, ⟨areaIndex (0,1,7),true,(185749/1000000)⟩, ⟨areaIndex (4,7,8),true,(59801/500000)⟩,
   ⟨areaIndex (3,4,8),true,(481/2500)⟩, ⟨areaIndex (0,5,8),true,(62971/500000)⟩, ⟨areaIndex (2,8,9),true,(164671/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(57803/500000)⟩, ⟨areaIndex (1,5,8),true,(54323/500000)⟩, ⟨areaIndex (4,7,8),true,(118031/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(69579/500000)⟩, ⟨areaIndex (3,5,7),true,(7741/50000)⟩, ⟨areaIndex (3,4,7),true,(157801/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[109, 123, 128, 11, 49, 139, 39],⟨areaIndex (2,5,7),true,(21727/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[110, 124, 129, 12, 28, 126, 122],⟨areaIndex (5,7,8),true,(25057/250000)⟩⟩,
   .regular ⟨.polynomial 33,[131, 4],⟨areaIndex (1,3,4),true,(179863/250000)⟩⟩, .regular ⟨.polynomial 34,[132, 1],⟨areaIndex (1,3,5),true,(350039/500000)⟩⟩,
   .regular ⟨.polynomial 35,[133, 2],⟨areaIndex (2,3,5),true,(350039/500000)⟩⟩, .regular ⟨.polynomial 36,[6, 170, 155],⟨areaIndex (0,1,3),true,(371749/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[170, 166, 9],⟨areaIndex (0,3,4),true,(473/1250)⟩⟩, .regular ⟨.polynomial 39,[171, 11, 34],⟨areaIndex (0,3,5),true,(182943/500000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 164, 6],⟨areaIndex (0,5,7),true,(31917/100000)⟩⟩, .regular ⟨.polynomial 42,[18, 155, 147],⟨areaIndex (1,2,4),true,(162579/500000)⟩⟩,
   .regular ⟨.polynomial 43,[156, 39, 12],⟨areaIndex (1,4,7),true,(160727/500000)⟩⟩, .regular ⟨.polynomial 45,[147, 16, 132],⟨areaIndex (2,5,9),true,(350671/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(350671/1000000)⟩, ⟨areaIndex (1,4,7),true,(160727/500000)⟩, ⟨areaIndex (1,2,4),true,(162579/500000)⟩,
   ⟨areaIndex (0,5,7),true,(31917/100000)⟩, ⟨areaIndex (0,3,5),true,(182943/500000)⟩, ⟨areaIndex (0,3,4),true,(473/1250)⟩,
   ⟨areaIndex (0,1,3),true,(371749/1000000)⟩, ⟨areaIndex (2,3,5),true,(350039/500000)⟩, ⟨areaIndex (1,3,5),true,(350039/500000)⟩,
   ⟨areaIndex (1,3,4),true,(179863/250000)⟩, ⟨areaIndex (5,7,8),true,(25057/250000)⟩, ⟨areaIndex (2,5,7),true,(21727/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 46,[23, 140, 135],⟨areaIndex (3,4,9),true,(343801/1000000)⟩⟩, .regular ⟨.polynomial 47,[23, 141, 37],⟨areaIndex (3,5,9),true,(77647/200000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 46, 185, 11, 128],⟨areaIndex (0,1,4),true,(108593/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 48, 168, 12, 128],⟨areaIndex (1,2,3),true,(31631/250000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 166, 181, 12, 33],⟨areaIndex (3,5,7),true,(77961/500000)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 14, 157, 90],⟨areaIndex (1,3,9),true,(153131/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[3, 150, 180, 15, 34],⟨areaIndex (1,4,5),true,(469/4000)⟩⟩, .regular ⟨.polynomial 51,[9, 183, 157, 13, 165, 42, 35],⟨areaIndex (1,2,8),true,(14871/100000)⟩⟩,
   .regular ⟨.polynomial 52,[1, 184, 145, 14, 166, 12, 36],⟨areaIndex (1,5,8),true,(121051/1000000)⟩⟩, .regular ⟨.polynomial 53,[10, 185, 23, 15, 167, 186, 37],⟨areaIndex (1,7,8),true,(126383/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 168, 20, 19, 151, 3, 35],⟨areaIndex (3,5,8),true,(157989/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 3, 11, 43, 163, 2, 98],⟨areaIndex (1,8,9),true,(11879/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(11879/62500)⟩, ⟨areaIndex (3,5,8),true,(157989/1000000)⟩, ⟨areaIndex (1,7,8),true,(126383/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(121051/1000000)⟩, ⟨areaIndex (1,2,8),true,(14871/100000)⟩, ⟨areaIndex (1,4,5),true,(469/4000)⟩,
   ⟨areaIndex (1,3,9),true,(153131/1000000)⟩, ⟨areaIndex (3,5,7),true,(77961/500000)⟩, ⟨areaIndex (1,2,3),true,(31631/250000)⟩,
   ⟨areaIndex (0,1,4),true,(108593/1000000)⟩, ⟨areaIndex (3,5,9),true,(77647/200000)⟩, ⟨areaIndex (3,4,9),true,(343801/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 56,[18, 23, 16, 24, 195, 166, 138],⟨areaIndex (0,2,7),true,(92833/500000)⟩⟩, .regular ⟨.polynomial 16,[157, 31, 164, 153, 20, 148, 98],⟨areaIndex (5,7,9),true,(353/2500)⟩⟩,
   .regular ⟨.polynomial 19,[1, 191, 168],⟨areaIndex (0,2,3),true,(185833/500000)⟩⟩, .regular ⟨.polynomial 21,[191, 31, 4],⟨areaIndex (0,3,5),true,(376931/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 174, 166],⟨areaIndex (1,2,4),true,(33471/100000)⟩⟩, .regular ⟨.polynomial 57,[179, 7, 158],⟨areaIndex (1,3,8),true,(312383/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[176, 8, 32],⟨areaIndex (1,4,7),true,(67797/200000)⟩⟩, .regular ⟨.polynomial 25,[10, 9, 29],⟨areaIndex (1,5,7),true,(173831/500000)⟩⟩,
   .regular ⟨.polynomial 28,[25],⟨areaIndex (0,1,3),false,(777/1250)⟩⟩, .regular ⟨.polynomial 28,[27],⟨areaIndex (0,3,4),false,(628251/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[19],⟨areaIndex (1,3,4),false,(891407/1000000)⟩⟩, .support 30 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [6, 48] ⟨areaIndex (1,2,7),true,(26553/200000)⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(26553/200000)⟩, ⟨areaIndex (1,3,4),false,(891407/1000000)⟩, ⟨areaIndex (0,3,4),false,(628251/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(777/1250)⟩, ⟨areaIndex (1,5,7),true,(173831/500000)⟩, ⟨areaIndex (1,4,7),true,(67797/200000)⟩,
   ⟨areaIndex (1,3,8),true,(312383/1000000)⟩, ⟨areaIndex (1,2,4),true,(33471/100000)⟩, ⟨areaIndex (0,3,5),true,(376931/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(185833/500000)⟩, ⟨areaIndex (5,7,9),true,(353/2500)⟩, ⟨areaIndex (0,2,7),true,(92833/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 186, 201, 37, 21, 1],⟨areaIndex (1,4,7),false,(608427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 187, 202, 38, 208, 151],⟨areaIndex (1,5,7),false,(67997/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 188, 203, 39, 31, 35],⟨areaIndex (3,4,7),true,(164253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 189, 204, 40, 11, 35],⟨areaIndex (3,5,7),true,(32227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[154, 0, 8, 190, 193, 180, 28],⟨areaIndex (2,7,9),true,(117201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[155, 18, 20, 11, 194, 181, 29],⟨areaIndex (2,8,9),true,(174291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 44, 20, 188, 213, 204, 33],⟨areaIndex (0,5,8),true,(12757/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 41, 21, 22, 40, 175, 4],⟨areaIndex (3,4,8),true,(24753/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[156, 165, 20, 23, 13, 101, 167],⟨areaIndex (4,7,8),true,(61277/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[120, 5, 44, 187, 219, 39, 216],⟨areaIndex (0,1,7),true,(99919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[155, 169, 174, 7, 41, 185, 34],⟨areaIndex (2,5,7),true,(352389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[156, 170, 175, 8, 24, 172, 168],⟨areaIndex (5,7,8),true,(25427/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(25427/250000)⟩, ⟨areaIndex (2,5,7),true,(352389/1000000)⟩, ⟨areaIndex (0,1,7),true,(99919/500000)⟩,
   ⟨areaIndex (4,7,8),true,(61277/500000)⟩, ⟨areaIndex (3,4,8),true,(24753/125000)⟩, ⟨areaIndex (0,5,8),true,(12757/100000)⟩,
   ⟨areaIndex (2,8,9),true,(174291/1000000)⟩, ⟨areaIndex (2,7,9),true,(117201/1000000)⟩, ⟨areaIndex (3,5,7),true,(32227/200000)⟩,
   ⟨areaIndex (3,4,7),true,(164253/1000000)⟩, ⟨areaIndex (1,5,7),false,(67997/100000)⟩, ⟨areaIndex (1,4,7),false,(608427/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[177, 3],⟨areaIndex (1,3,4),true,(180601/250000)⟩⟩, .regular ⟨.polynomial 34,[178, 1],⟨areaIndex (1,3,5),true,(350779/500000)⟩⟩,
   .regular ⟨.polynomial 35,[179, 2],⟨areaIndex (2,3,5),true,(350779/500000)⟩⟩, .regular ⟨.polynomial 36,[5, 216, 201],⟨areaIndex (0,1,3),true,(192919/500000)⟩⟩,
   .regular ⟨.polynomial 38,[216, 212, 8],⟨areaIndex (0,3,4),true,(48003/125000)⟩⟩, .regular ⟨.polynomial 39,[217, 10, 30],⟨areaIndex (0,3,5),true,(378559/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 210, 6],⟨areaIndex (0,5,7),true,(161139/500000)⟩⟩, .regular ⟨.polynomial 43,[201, 33, 10],⟨areaIndex (1,4,7),true,(341937/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[192, 14, 177],⟨areaIndex (2,5,9),true,(360291/1000000)⟩⟩, .regular ⟨.polynomial 46,[18, 185, 180],⟨areaIndex (3,4,9),true,(350253/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[18, 186, 32],⟨areaIndex (3,5,9),true,(79067/200000)⟩⟩, .regular ⟨.polynomial 59,[7, 40, 230, 10, 173],⟨areaIndex (0,1,4),true,(113539/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(113539/1000000)⟩, ⟨areaIndex (3,5,9),true,(79067/200000)⟩, ⟨areaIndex (3,4,9),true,(350253/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(360291/1000000)⟩, ⟨areaIndex (1,4,7),true,(341937/1000000)⟩, ⟨areaIndex (0,5,7),true,(161139/500000)⟩,
   ⟨areaIndex (0,3,5),true,(378559/1000000)⟩, ⟨areaIndex (0,3,4),true,(48003/125000)⟩, ⟨areaIndex (0,1,3),true,(192919/500000)⟩,
   ⟨areaIndex (2,3,5),true,(350779/500000)⟩, ⟨areaIndex (1,3,5),true,(350779/500000)⟩, ⟨areaIndex (1,3,4),true,(180601/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 1,[31, 42, 213, 11, 173],⟨areaIndex (1,2,3),true,(26487/200000)⟩⟩, .regular ⟨.polynomial 49,[7, 211, 226, 11, 28],⟨areaIndex (3,5,7),true,(101/625)⟩⟩,
   .regular ⟨.polynomial 4,[1, 4, 13, 202, 135],⟨areaIndex (1,3,9),true,(39379/250000)⟩⟩, .regular ⟨.polynomial 50,[3, 195, 225, 14, 29],⟨areaIndex (1,4,5),true,(3867/31250)⟩⟩,
   .regular ⟨.polynomial 51,[35, 228, 202, 12, 210, 37, 30],⟨areaIndex (1,2,8),true,(2021/12500)⟩⟩, .regular ⟨.polynomial 52,[1, 229, 190, 13, 211, 11, 31],⟨areaIndex (1,5,8),true,(131471/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 230, 21, 14, 212, 231, 32],⟨areaIndex (1,7,8),true,(139649/1000000)⟩⟩, .regular ⟨.polynomial 55,[5, 213, 19, 18, 196, 3, 30],⟨areaIndex (3,5,8),true,(20547/125000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 3, 11, 38, 208, 2, 143],⟨areaIndex (1,8,9),true,(208041/1000000)⟩⟩, .regular ⟨.polynomial 56,[17, 22, 15, 33, 240, 211, 183],⟨areaIndex (0,2,7),true,(24601/125000)⟩⟩,
   .regular ⟨.polynomial 16,[202, 29, 209, 198, 19, 193, 143],⟨areaIndex (5,7,9),true,(141597/1000000)⟩⟩, .regular ⟨.polynomial 19,[1, 236, 213],⟨areaIndex (0,2,3),true,(47851/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(47851/125000)⟩, ⟨areaIndex (5,7,9),true,(141597/1000000)⟩, ⟨areaIndex (0,2,7),true,(24601/125000)⟩,
   ⟨areaIndex (1,8,9),true,(208041/1000000)⟩, ⟨areaIndex (3,5,8),true,(20547/125000)⟩, ⟨areaIndex (1,7,8),true,(139649/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(131471/1000000)⟩, ⟨areaIndex (1,2,8),true,(2021/12500)⟩, ⟨areaIndex (1,4,5),true,(3867/31250)⟩,
   ⟨areaIndex (1,3,9),true,(39379/250000)⟩, ⟨areaIndex (3,5,7),true,(101/625)⟩, ⟨areaIndex (1,2,3),true,(26487/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 21,[236, 29, 4],⟨areaIndex (0,3,5),true,(192473/500000)⟩⟩, .regular ⟨.polynomial 22,[8, 219, 211],⟨areaIndex (1,2,4),true,(2173/6250)⟩⟩,
   .regular ⟨.polynomial 57,[224, 7, 203],⟨areaIndex (1,3,8),true,(325649/1000000)⟩⟩, .regular ⟨.polynomial 58,[221, 8, 30],⟨areaIndex (1,4,7),true,(355203/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 9, 28],⟨areaIndex (1,5,7),true,(93207/250000)⟩⟩, .regular ⟨.polynomial 28,[24],⟨areaIndex (0,1,3),false,(76997/125000)⟩⟩,
   .regular ⟨.polynomial 28,[26],⟨areaIndex (0,3,4),false,(307081/500000)⟩⟩, .regular ⟨.polynomial 29,[19],⟨areaIndex (1,3,4),false,(886461/1000000)⟩⟩,
   .support 30 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [6, 43] ⟨areaIndex (1,2,7),true,(70449/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 231, 246, 35, 21, 1],⟨areaIndex (1,4,7),false,(150411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 232, 247, 36, 253, 196],⟨areaIndex (1,5,7),false,(338569/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 233, 248, 37, 30, 34],⟨areaIndex (3,4,7),true,(20881/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(20881/125000)⟩, ⟨areaIndex (1,5,7),false,(338569/500000)⟩, ⟨areaIndex (1,4,7),false,(150411/250000)⟩,
   ⟨areaIndex (1,2,7),true,(70449/500000)⟩, ⟨areaIndex (1,3,4),false,(886461/1000000)⟩, ⟨areaIndex (0,3,4),false,(307081/500000)⟩,
   ⟨areaIndex (0,1,3),false,(76997/125000)⟩, ⟨areaIndex (1,5,7),true,(93207/250000)⟩, ⟨areaIndex (1,4,7),true,(355203/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(325649/1000000)⟩, ⟨areaIndex (1,2,4),true,(2173/6250)⟩, ⟨areaIndex (0,3,5),true,(192473/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 234, 249, 38, 11, 34],⟨areaIndex (3,5,7),true,(4101/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[199, 0, 8, 235, 238, 225, 28],⟨areaIndex (2,7,9),true,(14763/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[200, 18, 20, 11, 239, 226, 29],⟨areaIndex (2,8,9),true,(180907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 42, 20, 233, 258, 249, 32],⟨areaIndex (0,5,8),true,(3211/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 40, 21, 22, 39, 220, 4],⟨areaIndex (3,4,8),true,(40383/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[201, 210, 20, 23, 13, 146, 212],⟨areaIndex (4,7,8),true,(124659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[165, 5, 43, 232, 264, 38, 261],⟨areaIndex (0,1,7),true,(206773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[200, 214, 219, 7, 40, 230, 34],⟨areaIndex (2,5,7),true,(44399/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[201, 215, 220, 8, 24, 217, 213],⟨areaIndex (5,7,8),true,(25641/250000)⟩⟩, .regular ⟨.polynomial 33,[222, 3],⟨areaIndex (1,3,4),true,(724509/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[223, 1],⟨areaIndex (1,3,5),true,(351207/500000)⟩⟩, .regular ⟨.polynomial 35,[224, 2],⟨areaIndex (2,3,5),true,(351207/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(351207/500000)⟩, ⟨areaIndex (1,3,5),true,(351207/500000)⟩, ⟨areaIndex (1,3,4),true,(724509/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(25641/250000)⟩, ⟨areaIndex (2,5,7),true,(44399/125000)⟩, ⟨areaIndex (0,1,7),true,(206773/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(124659/1000000)⟩, ⟨areaIndex (3,4,8),true,(40383/200000)⟩, ⟨areaIndex (0,5,8),true,(3211/25000)⟩,
   ⟨areaIndex (2,8,9),true,(180907/1000000)⟩, ⟨areaIndex (2,7,9),true,(14763/125000)⟩, ⟨areaIndex (3,5,7),true,(4101/25000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 36,[5, 261, 246],⟨areaIndex (0,1,3),true,(392773/1000000)⟩⟩, .regular ⟨.polynomial 38,[261, 257, 8],⟨areaIndex (0,3,4),true,(77583/200000)⟩⟩,
   .regular ⟨.polynomial 39,[262, 10, 30],⟨areaIndex (0,3,5),true,(48227/125000)⟩⟩, .regular ⟨.polynomial 41,[11, 255, 6],⟨areaIndex (0,5,7),true,(81001/250000)⟩⟩,
   .regular ⟨.polynomial 43,[246, 33, 10],⟨areaIndex (1,4,7),true,(89327/250000)⟩⟩, .regular ⟨.polynomial 45,[237, 14, 222],⟨areaIndex (2,5,9),true,(366907/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[18, 230, 225],⟨areaIndex (3,4,9),true,(44131/125000)⟩⟩, .regular ⟨.polynomial 47,[18, 231, 32],⟨areaIndex (3,5,9),true,(398637/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 40, 275, 10, 218],⟨areaIndex (0,1,4),true,(58567/500000)⟩⟩, .regular ⟨.polynomial 1,[31, 42, 258, 11, 218],⟨areaIndex (1,2,3),true,(6829/50000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 256, 271, 11, 28],⟨areaIndex (3,5,7),true,(1643/10000)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 13, 247, 180],⟨areaIndex (1,3,9),true,(16033/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(16033/100000)⟩, ⟨areaIndex (3,5,7),true,(1643/10000)⟩, ⟨areaIndex (1,2,3),true,(6829/50000)⟩,
   ⟨areaIndex (0,1,4),true,(58567/500000)⟩, ⟨areaIndex (3,5,9),true,(398637/1000000)⟩, ⟨areaIndex (3,4,9),true,(44131/125000)⟩,
   ⟨areaIndex (2,5,9),true,(366907/1000000)⟩, ⟨areaIndex (1,4,7),true,(89327/250000)⟩, ⟨areaIndex (0,5,7),true,(81001/250000)⟩,
   ⟨areaIndex (0,3,5),true,(48227/125000)⟩, ⟨areaIndex (0,3,4),true,(77583/200000)⟩, ⟨areaIndex (0,1,3),true,(392773/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 50,[3, 240, 270, 14, 29],⟨areaIndex (1,4,5),true,(63723/500000)⟩⟩, .regular ⟨.polynomial 51,[35, 273, 247, 12, 255, 37, 30],⟨areaIndex (1,2,8),true,(17009/100000)⟩⟩,
   .regular ⟨.polynomial 52,[1, 274, 235, 13, 256, 11, 31],⟨areaIndex (1,5,8),true,(137197/1000000)⟩⟩, .regular ⟨.polynomial 53,[10, 275, 21, 14, 257, 276, 32],⟨areaIndex (1,7,8),true,(147911/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 258, 19, 18, 241, 3, 30],⟨areaIndex (3,5,8),true,(84303/500000)⟩⟩, .regular ⟨.polynomial 10,[9, 3, 11, 38, 253, 2, 188],⟨areaIndex (1,8,9),true,(110279/500000)⟩⟩,
   .regular ⟨.polynomial 56,[17, 22, 15, 33, 285, 256, 228],⟨areaIndex (0,2,7),true,(204529/1000000)⟩⟩, .regular ⟨.polynomial 16,[247, 29, 254, 243, 19, 238, 188],⟨areaIndex (5,7,9),true,(2216/15625)⟩⟩,
   .regular ⟨.polynomial 19,[1, 281, 258],⟨areaIndex (0,2,3),true,(390529/1000000)⟩⟩, .regular ⟨.polynomial 21,[281, 29, 4],⟨areaIndex (0,3,5),true,(195023/500000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 264, 256],⟨areaIndex (1,2,4),true,(35609/100000)⟩⟩, .regular ⟨.polynomial 57,[269, 7, 248],⟨areaIndex (1,3,8),true,(333911/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(333911/1000000)⟩, ⟨areaIndex (1,2,4),true,(35609/100000)⟩, ⟨areaIndex (0,3,5),true,(195023/500000)⟩,
   ⟨areaIndex (0,2,3),true,(390529/1000000)⟩, ⟨areaIndex (5,7,9),true,(2216/15625)⟩, ⟨areaIndex (0,2,7),true,(204529/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(110279/500000)⟩, ⟨areaIndex (3,5,8),true,(84303/500000)⟩, ⟨areaIndex (1,7,8),true,(147911/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(137197/1000000)⟩, ⟨areaIndex (1,2,8),true,(17009/100000)⟩, ⟨areaIndex (1,4,5),true,(63723/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 58,[266, 8, 30],⟨areaIndex (1,4,7),true,(36557/100000)⟩⟩, .regular ⟨.polynomial 25,[10, 9, 28],⟨areaIndex (1,5,7),true,(48459/125000)⟩⟩,
   .regular ⟨.polynomial 28,[24],⟨areaIndex (0,1,3),false,(122417/200000)⟩⟩, .regular ⟨.polynomial 28,[26],⟨areaIndex (0,3,4),false,(607227/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[19],⟨areaIndex (1,3,4),false,(441433/500000)⟩⟩, .support 30 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [6, 43] ⟨areaIndex (1,2,7),true,(146667/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 276, 291, 35, 21, 1],⟨areaIndex (1,4,7),false,(37299/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 277, 292, 36, 298, 241],⟨areaIndex (1,5,7),false,(168787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 278, 293, 37, 30, 34],⟨areaIndex (3,4,7),true,(169021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 279, 294, 38, 11, 34],⟨areaIndex (3,5,7),true,(41497/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[244, 0, 8, 280, 283, 270, 28],⟨areaIndex (2,7,9),true,(59363/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[245, 18, 20, 11, 284, 271, 29],⟨areaIndex (2,8,9),true,(23171/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(23171/125000)⟩, ⟨areaIndex (2,7,9),true,(59363/500000)⟩, ⟨areaIndex (3,5,7),true,(41497/250000)⟩,
   ⟨areaIndex (3,4,7),true,(169021/1000000)⟩, ⟨areaIndex (1,5,7),false,(168787/250000)⟩, ⟨areaIndex (1,4,7),false,(37299/62500)⟩,
   ⟨areaIndex (1,2,7),true,(146667/1000000)⟩, ⟨areaIndex (1,3,4),false,(441433/500000)⟩, ⟨areaIndex (0,3,4),false,(607227/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(122417/200000)⟩, ⟨areaIndex (1,5,7),true,(48459/125000)⟩, ⟨areaIndex (1,4,7),true,(36557/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 42, 20, 278, 303, 294, 32],⟨areaIndex (0,5,8),true,(64499/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 40, 21, 22, 39, 265, 4],⟨areaIndex (3,4,8),true,(102191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[246, 255, 20, 23, 13, 191, 257],⟨areaIndex (4,7,8),true,(25207/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[210, 5, 43, 277, 309, 38, 306],⟨areaIndex (0,1,7),true,(105197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[245, 259, 264, 7, 40, 275, 34],⟨areaIndex (2,5,7),true,(357149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[246, 260, 265, 8, 24, 262, 258],⟨areaIndex (5,7,8),true,(103131/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[267, 3],⟨areaIndex (1,3,4),true,(145177/200000)⟩⟩, .regular ⟨.polynomial 34,[268, 1],⟨areaIndex (1,3,5),true,(702981/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[269, 2],⟨areaIndex (2,3,5),true,(702981/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 306, 291],⟨areaIndex (0,1,3),true,(198197/500000)⟩⟩,
   .regular ⟨.polynomial 39,[306, 9, 29],⟨areaIndex (0,3,5),true,(97651/250000)⟩⟩, .regular ⟨.polynomial 41,[10, 299, 5],⟨areaIndex (0,5,7),true,(325129/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(325129/1000000)⟩, ⟨areaIndex (0,3,5),true,(97651/250000)⟩, ⟨areaIndex (0,1,3),true,(198197/500000)⟩,
   ⟨areaIndex (2,3,5),true,(702981/1000000)⟩, ⟨areaIndex (1,3,5),true,(702981/1000000)⟩, ⟨areaIndex (1,3,4),true,(145177/200000)⟩,
   ⟨areaIndex (5,7,8),true,(103131/1000000)⟩, ⟨areaIndex (2,5,7),true,(357149/1000000)⟩, ⟨areaIndex (0,1,7),true,(105197/500000)⟩,
   ⟨areaIndex (4,7,8),true,(25207/200000)⟩, ⟨areaIndex (3,4,8),true,(102191/500000)⟩, ⟨areaIndex (0,5,8),true,(64499/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 43,[290, 32, 9],⟨areaIndex (1,4,7),true,(183473/500000)⟩⟩, .regular ⟨.polynomial 45,[281, 13, 266],⟨areaIndex (2,5,9),true,(46421/125000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 274, 269],⟨areaIndex (3,4,9),true,(355021/1000000)⟩⟩, .regular ⟨.polynomial 47,[17, 275, 31],⟨areaIndex (3,5,9),true,(100203/250000)⟩⟩,
   .regular ⟨.polynomial 59,[6, 39, 319, 9, 262],⟨areaIndex (0,1,4),true,(119197/1000000)⟩⟩, .regular ⟨.polynomial 1,[30, 41, 302, 10, 262],⟨areaIndex (1,2,3),true,(5573/40000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 300, 315, 10, 27],⟨areaIndex (3,5,7),true,(83079/500000)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 12, 291, 224],⟨areaIndex (1,3,9),true,(162233/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[3, 284, 314, 13, 28],⟨areaIndex (1,4,5),true,(32357/250000)⟩⟩, .regular ⟨.polynomial 51,[34, 317, 291, 11, 299, 36, 29],⟨areaIndex (1,2,8),true,(87529/500000)⟩⟩,
   .regular ⟨.polynomial 52,[1, 318, 279, 12, 300, 11, 30],⟨areaIndex (1,5,8),true,(28071/200000)⟩⟩, .regular ⟨.polynomial 53,[10, 319, 20, 13, 301, 320, 31],⟨areaIndex (1,7,8),true,(76359/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(76359/500000)⟩, ⟨areaIndex (1,5,8),true,(28071/200000)⟩, ⟨areaIndex (1,2,8),true,(87529/500000)⟩,
   ⟨areaIndex (1,4,5),true,(32357/250000)⟩, ⟨areaIndex (1,3,9),true,(162233/1000000)⟩, ⟨areaIndex (3,5,7),true,(83079/500000)⟩,
   ⟨areaIndex (1,2,3),true,(5573/40000)⟩, ⟨areaIndex (0,1,4),true,(119197/1000000)⟩, ⟨areaIndex (3,5,9),true,(100203/250000)⟩,
   ⟨areaIndex (3,4,9),true,(355021/1000000)⟩, ⟨areaIndex (2,5,9),true,(46421/125000)⟩, ⟨areaIndex (1,4,7),true,(183473/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 55,[5, 302, 18, 17, 285, 3, 29],⟨areaIndex (3,5,8),true,(171503/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 3, 11, 37, 297, 2, 232],⟨areaIndex (1,8,9),true,(228469/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[16, 21, 15, 32, 329, 300, 272],⟨areaIndex (0,2,7),true,(209569/1000000)⟩⟩, .regular ⟨.polynomial 60,[17, 284, 16, 305, 330, 25, 273],⟨areaIndex (0,4,8),true,(93113/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[292, 29, 299, 288, 19, 283, 233],⟨areaIndex (5,7,9),true,(141977/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 326, 303],⟨areaIndex (0,2,3),true,(395569/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[326, 2, 28],⟨areaIndex (0,3,4),true,(78099/200000)⟩⟩, .regular ⟨.polynomial 21,[327, 30, 6],⟨areaIndex (0,3,5),true,(393501/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 310, 302],⟨areaIndex (1,2,4),true,(180529/500000)⟩⟩, .regular ⟨.polynomial 57,[315, 9, 294],⟨areaIndex (1,3,8),true,(169359/500000)⟩⟩,
   .regular ⟨.polynomial 58,[312, 10, 31],⟨areaIndex (1,4,7),true,(371753/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 11, 29],⟨areaIndex (1,5,7),true,(99051/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(99051/250000)⟩, ⟨areaIndex (1,4,7),true,(371753/1000000)⟩, ⟨areaIndex (1,3,8),true,(169359/500000)⟩,
   ⟨areaIndex (1,2,4),true,(180529/500000)⟩, ⟨areaIndex (0,3,5),true,(393501/1000000)⟩, ⟨areaIndex (0,3,4),true,(78099/200000)⟩,
   ⟨areaIndex (0,2,3),true,(395569/1000000)⟩, ⟨areaIndex (5,7,9),true,(141977/1000000)⟩, ⟨areaIndex (0,4,8),true,(93113/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(209569/1000000)⟩, ⟨areaIndex (1,8,9),true,(228469/1000000)⟩, ⟨areaIndex (3,5,8),true,(171503/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 28,[5],⟨areaIndex (0,1,3),false,(121901/200000)⟩⟩, .regular ⟨.polynomial 28,[27],⟨areaIndex (0,3,4),false,(301803/500000)⟩⟩,
   .regular ⟨.polynomial 29,[21],⟨areaIndex (1,3,4),false,(880803/1000000)⟩⟩, .support 30 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [6, 44] ⟨areaIndex (1,2,7),true,(37607/250000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 322, 337, 36, 23, 1],⟨areaIndex (1,4,7),false,(23753/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 323, 338, 37, 344, 287],⟨areaIndex (1,5,7),false,(134763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 324, 339, 38, 11, 35],⟨areaIndex (3,4,7),true,(8517/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 325, 340, 39, 11, 35],⟨areaIndex (3,5,7),true,(20913/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[290, 0, 8, 326, 329, 316, 30],⟨areaIndex (2,7,9),true,(23829/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[291, 20, 22, 11, 330, 317, 31],⟨areaIndex (2,8,9),true,(2941/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 43, 22, 324, 349, 340, 34],⟨areaIndex (0,5,8),true,(64677/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 41, 23, 24, 40, 311, 4],⟨areaIndex (3,4,8),true,(25747/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(25747/125000)⟩, ⟨areaIndex (0,5,8),true,(64677/500000)⟩, ⟨areaIndex (2,8,9),true,(2941/15625)⟩,
   ⟨areaIndex (2,7,9),true,(23829/200000)⟩, ⟨areaIndex (3,5,7),true,(20913/125000)⟩, ⟨areaIndex (3,4,7),true,(8517/50000)⟩,
   ⟨areaIndex (1,5,7),false,(134763/200000)⟩, ⟨areaIndex (1,4,7),false,(23753/40000)⟩, ⟨areaIndex (1,2,7),true,(37607/250000)⟩,
   ⟨areaIndex (1,3,4),false,(880803/1000000)⟩, ⟨areaIndex (0,3,4),false,(301803/500000)⟩, ⟨areaIndex (0,1,3),false,(121901/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[292, 301, 22, 25, 13, 237, 303],⟨areaIndex (4,7,8),true,(31717/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[256, 5, 44, 323, 355, 39, 352],⟨areaIndex (0,1,7),true,(212467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[291, 305, 310, 7, 41, 321, 36],⟨areaIndex (2,5,7),true,(358487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[292, 306, 311, 8, 26, 308, 304],⟨areaIndex (5,7,8),true,(103519/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[313, 3],⟨areaIndex (1,3,4),true,(363359/500000)⟩⟩, .regular ⟨.polynomial 34,[314, 1],⟨areaIndex (1,3,5),true,(703369/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[315, 2],⟨areaIndex (2,3,5),true,(703369/1000000)⟩⟩, .regular ⟨.polynomial 36,[5, 352, 337],⟨areaIndex (0,1,3),true,(398467/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[352, 9, 31],⟨areaIndex (0,3,5),true,(393857/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 345, 5],⟨areaIndex (0,5,7),true,(325873/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[336, 34, 9],⟨areaIndex (1,4,7),true,(186293/500000)⟩⟩, .regular ⟨.polynomial 45,[327, 13, 312],⟨areaIndex (2,5,9),true,(23389/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(23389/62500)⟩, ⟨areaIndex (1,4,7),true,(186293/500000)⟩, ⟨areaIndex (0,5,7),true,(325873/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(393857/1000000)⟩, ⟨areaIndex (0,1,3),true,(398467/1000000)⟩, ⟨areaIndex (2,3,5),true,(703369/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(703369/1000000)⟩, ⟨areaIndex (1,3,4),true,(363359/500000)⟩, ⟨areaIndex (5,7,8),true,(103519/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(358487/1000000)⟩, ⟨areaIndex (0,1,7),true,(212467/1000000)⟩, ⟨areaIndex (4,7,8),true,(31717/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 46,[17, 320, 315],⟨areaIndex (3,4,9),true,(17817/50000)⟩⟩, .regular ⟨.polynomial 47,[17, 321, 32],⟨areaIndex (3,5,9),true,(402281/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[6, 41, 365, 9, 308],⟨areaIndex (0,1,4),true,(6017/50000)⟩⟩, .regular ⟨.polynomial 1,[30, 43, 348, 10, 308],⟨areaIndex (1,2,3),true,(14107/100000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 346, 361, 10, 27],⟨areaIndex (3,5,7),true,(167417/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 12, 337, 270],⟨areaIndex (1,3,9),true,(81729/500000)⟩⟩,
   .regular ⟨.polynomial 50,[3, 330, 360, 13, 28],⟨areaIndex (1,4,5),true,(130509/1000000)⟩⟩, .regular ⟨.polynomial 51,[34, 363, 337, 11, 345, 37, 29],⟨areaIndex (1,2,8),true,(177969/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[1, 364, 325, 12, 346, 11, 30],⟨areaIndex (1,5,8),true,(17773/125000)⟩⟩, .regular ⟨.polynomial 53,[10, 365, 20, 13, 347, 366, 31],⟨areaIndex (1,7,8),true,(31097/200000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 348, 18, 17, 331, 3, 29],⟨areaIndex (3,5,8),true,(5417/31250)⟩⟩, .regular ⟨.polynomial 10,[9, 3, 11, 37, 343, 2, 278],⟨areaIndex (1,8,9),true,(116633/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(116633/500000)⟩, ⟨areaIndex (3,5,8),true,(5417/31250)⟩, ⟨areaIndex (1,7,8),true,(31097/200000)⟩,
   ⟨areaIndex (1,5,8),true,(17773/125000)⟩, ⟨areaIndex (1,2,8),true,(177969/1000000)⟩, ⟨areaIndex (1,4,5),true,(130509/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(81729/500000)⟩, ⟨areaIndex (3,5,7),true,(167417/1000000)⟩, ⟨areaIndex (1,2,3),true,(14107/100000)⟩,
   ⟨areaIndex (0,1,4),true,(6017/50000)⟩, ⟨areaIndex (3,5,9),true,(402281/1000000)⟩, ⟨areaIndex (3,4,9),true,(17817/50000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 56,[16, 21, 15, 32, 375, 346, 318],⟨areaIndex (0,2,7),true,(212833/1000000)⟩⟩, .regular ⟨.polynomial 60,[17, 330, 16, 351, 376, 25, 319],⟨areaIndex (0,4,8),true,(93763/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[338, 29, 345, 334, 19, 329, 279],⟨areaIndex (5,7,9),true,(142081/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 372, 349],⟨areaIndex (0,2,3),true,(398833/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[372, 2, 28],⟨areaIndex (0,3,4),true,(392739/1000000)⟩⟩, .regular ⟨.polynomial 21,[373, 30, 6],⟨areaIndex (0,3,5),true,(197849/500000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 356, 348],⟨areaIndex (1,2,4),true,(363969/1000000)⟩⟩, .regular ⟨.polynomial 57,[361, 9, 340],⟨areaIndex (1,3,8),true,(68297/200000)⟩⟩,
   .regular ⟨.polynomial 58,[358, 10, 31],⟨areaIndex (1,4,7),true,(375353/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 11, 29],⟨areaIndex (1,5,7),true,(100297/250000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (0,1,3),false,(607261/1000000)⟩⟩, .regular ⟨.polynomial 28,[27],⟨areaIndex (0,3,4),false,(601533/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(601533/1000000)⟩, ⟨areaIndex (0,1,3),false,(607261/1000000)⟩, ⟨areaIndex (1,5,7),true,(100297/250000)⟩,
   ⟨areaIndex (1,4,7),true,(375353/1000000)⟩, ⟨areaIndex (1,3,8),true,(68297/200000)⟩, ⟨areaIndex (1,2,4),true,(363969/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(197849/500000)⟩, ⟨areaIndex (0,3,4),true,(392739/1000000)⟩, ⟨areaIndex (0,2,3),true,(398833/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(142081/1000000)⟩, ⟨areaIndex (0,4,8),true,(93763/1000000)⟩, ⟨areaIndex (0,2,7),true,(212833/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 29,[21],⟨areaIndex (1,3,4),false,(43983/50000)⟩⟩, .support 30 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [6, 44] ⟨areaIndex (1,2,7),true,(76347/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 368, 383, 36, 23, 1],⟨areaIndex (1,4,7),false,(591797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 369, 384, 37, 390, 333],⟨areaIndex (1,5,7),false,(336323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 370, 385, 38, 11, 35],⟨areaIndex (3,4,7),true,(171441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 371, 386, 39, 11, 35],⟨areaIndex (3,5,7),true,(84159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[336, 0, 8, 372, 375, 362, 30],⟨areaIndex (2,7,9),true,(119413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[337, 20, 22, 11, 376, 363, 31],⟨areaIndex (2,8,9),true,(189987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 43, 22, 370, 395, 386, 34],⟨areaIndex (0,5,8),true,(25919/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 41, 23, 24, 40, 357, 4],⟨areaIndex (3,4,8),true,(51777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[338, 347, 22, 25, 13, 283, 349],⟨areaIndex (4,7,8),true,(127359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[302, 5, 44, 369, 401, 39, 398],⟨areaIndex (0,1,7),true,(106867/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(106867/500000)⟩, ⟨areaIndex (4,7,8),true,(127359/1000000)⟩, ⟨areaIndex (3,4,8),true,(51777/250000)⟩,
   ⟨areaIndex (0,5,8),true,(25919/200000)⟩, ⟨areaIndex (2,8,9),true,(189987/1000000)⟩, ⟨areaIndex (2,7,9),true,(119413/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(84159/500000)⟩, ⟨areaIndex (3,4,7),true,(171441/1000000)⟩, ⟨areaIndex (1,5,7),false,(336323/500000)⟩,
   ⟨areaIndex (1,4,7),false,(591797/1000000)⟩, ⟨areaIndex (1,2,7),true,(76347/500000)⟩, ⟨areaIndex (1,3,4),false,(43983/50000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[337, 351, 356, 7, 41, 367, 36],⟨areaIndex (2,5,7),true,(359391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[338, 352, 357, 8, 26, 354, 350],⟨areaIndex (5,7,8),true,(51883/500000)⟩⟩,
   .regular ⟨.polynomial 33,[359, 3],⟨areaIndex (1,3,4),true,(727209/1000000)⟩⟩, .regular ⟨.polynomial 34,[360, 1],⟨areaIndex (1,3,5),true,(10994/15625)⟩⟩,
   .regular ⟨.polynomial 35,[361, 2],⟨areaIndex (2,3,5),true,(10994/15625)⟩⟩, .regular ⟨.polynomial 36,[5, 398, 383],⟨areaIndex (0,1,3),true,(199867/500000)⟩⟩,
   .regular ⟨.polynomial 39,[398, 9, 31],⟨areaIndex (0,3,5),true,(395939/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 391, 5],⟨areaIndex (0,5,7),true,(326361/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[382, 34, 9],⟨areaIndex (1,4,7),true,(93961/250000)⟩⟩, .regular ⟨.polynomial 45,[373, 13, 358],⟨areaIndex (2,5,9),true,(375987/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 366, 361],⟨areaIndex (3,4,9),true,(357441/1000000)⟩⟩, .regular ⟨.polynomial 47,[17, 367, 32],⟨areaIndex (3,5,9),true,(403399/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(403399/1000000)⟩, ⟨areaIndex (3,4,9),true,(357441/1000000)⟩, ⟨areaIndex (2,5,9),true,(375987/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(93961/250000)⟩, ⟨areaIndex (0,5,7),true,(326361/1000000)⟩, ⟨areaIndex (0,3,5),true,(395939/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(199867/500000)⟩, ⟨areaIndex (2,3,5),true,(10994/15625)⟩, ⟨areaIndex (1,3,5),true,(10994/15625)⟩,
   ⟨areaIndex (1,3,4),true,(727209/1000000)⟩, ⟨areaIndex (5,7,8),true,(51883/500000)⟩, ⟨areaIndex (2,5,7),true,(359391/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 59,[6, 41, 411, 9, 354],⟨areaIndex (0,1,4),true,(30247/250000)⟩⟩, .regular ⟨.polynomial 1,[30, 43, 394, 10, 354],⟨areaIndex (1,2,3),true,(35537/250000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 392, 407, 10, 27],⟨areaIndex (3,5,7),true,(168393/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 12, 383, 316],⟨areaIndex (1,3,9),true,(164271/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[3, 376, 406, 13, 28],⟨areaIndex (1,4,5),true,(26227/200000)⟩⟩, .regular ⟨.polynomial 51,[34, 409, 383, 11, 391, 37, 29],⟨areaIndex (1,2,8),true,(179733/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[1, 410, 371, 12, 392, 11, 30],⟨areaIndex (1,5,8),true,(143289/1000000)⟩⟩, .regular ⟨.polynomial 53,[10, 411, 20, 13, 393, 412, 31],⟨areaIndex (1,7,8),true,(78559/500000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 394, 18, 17, 377, 3, 29],⟨areaIndex (3,5,8),true,(174579/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 3, 11, 37, 389, 2, 324],⟨areaIndex (1,8,9),true,(236189/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[16, 21, 15, 32, 421, 392, 364],⟨areaIndex (0,2,7),true,(214879/1000000)⟩⟩, .regular ⟨.polynomial 60,[17, 376, 16, 397, 422, 25, 365],⟨areaIndex (0,4,8),true,(11773/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(11773/125000)⟩, ⟨areaIndex (0,2,7),true,(214879/1000000)⟩, ⟨areaIndex (1,8,9),true,(236189/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(174579/1000000)⟩, ⟨areaIndex (1,7,8),true,(78559/500000)⟩, ⟨areaIndex (1,5,8),true,(143289/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(179733/1000000)⟩, ⟨areaIndex (1,4,5),true,(26227/200000)⟩, ⟨areaIndex (1,3,9),true,(164271/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(168393/1000000)⟩, ⟨areaIndex (1,2,3),true,(35537/250000)⟩, ⟨areaIndex (0,1,4),true,(30247/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 16,[384, 29, 391, 380, 19, 375, 325],⟨areaIndex (5,7,9),true,(142147/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 418, 395],⟨areaIndex (0,2,3),true,(400879/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[418, 2, 28],⟨areaIndex (0,3,4),true,(98573/250000)⟩⟩, .regular ⟨.polynomial 21,[419, 30, 6],⟨areaIndex (0,3,5),true,(198587/500000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 402, 394],⟨areaIndex (1,2,4),true,(365733/1000000)⟩⟩, .regular ⟨.polynomial 57,[407, 9, 386],⟨areaIndex (1,3,8),true,(171559/500000)⟩⟩,
   .regular ⟨.polynomial 58,[404, 10, 31],⟨areaIndex (1,4,7),true,(377477/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (0,1,3),false,(151427/250000)⟩⟩,
   .regular ⟨.polynomial 28,[26],⟨areaIndex (0,3,4),false,(300133/500000)⟩⟩, .regular ⟨.polynomial 29,[20],⟨areaIndex (1,3,4),false,(219753/250000)⟩⟩,
   .support 30 ⟨areaIndex (1,2,4), areaIndex (1,4,7), areaIndex (1,2,7), (1023/1000)⟩ [5, 43] ⟨areaIndex (1,2,7),true,(154159/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 413, 428, 35, 22, 1],⟨areaIndex (1,4,7),false,(59051/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(59051/100000)⟩, ⟨areaIndex (1,2,7),true,(154159/1000000)⟩, ⟨areaIndex (1,3,4),false,(219753/250000)⟩,
   ⟨areaIndex (0,3,4),false,(300133/500000)⟩, ⟨areaIndex (0,1,3),false,(151427/250000)⟩, ⟨areaIndex (1,4,7),true,(377477/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(171559/500000)⟩, ⟨areaIndex (1,2,4),true,(365733/1000000)⟩, ⟨areaIndex (0,3,5),true,(198587/500000)⟩,
   ⟨areaIndex (0,3,4),true,(98573/250000)⟩, ⟨areaIndex (0,2,3),true,(400879/1000000)⟩, ⟨areaIndex (5,7,9),true,(142147/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 414, 429, 36, 435, 378],⟨areaIndex (1,5,7),false,(83979/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 415, 430, 37, 10, 34],⟨areaIndex (3,4,7),true,(86097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 416, 431, 38, 10, 34],⟨areaIndex (3,5,7),true,(84507/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[381, 18, 20, 9, 420, 407, 29],⟨areaIndex (2,8,9),true,(191061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 41, 20, 414, 439, 430, 32],⟨areaIndex (0,5,8),true,(16219/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[4, 39, 21, 22, 38, 401, 3],⟨areaIndex (3,4,8),true,(41569/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[382, 391, 20, 23, 11, 327, 393],⟨areaIndex (4,7,8),true,(127651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[346, 4, 42, 413, 445, 37, 442],⟨areaIndex (0,1,7),true,(10727/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[381, 395, 400, 6, 39, 411, 34],⟨areaIndex (2,5,7),true,(71993/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[382, 396, 401, 7, 24, 398, 394],⟨areaIndex (5,7,8),true,(25983/250000)⟩⟩,
   .regular ⟨.polynomial 33,[403, 3],⟨areaIndex (1,3,4),true,(727501/1000000)⟩⟩, .regular ⟨.polynomial 34,[404, 1],⟨areaIndex (1,3,5),true,(351891/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(351891/500000)⟩, ⟨areaIndex (1,3,4),true,(727501/1000000)⟩, ⟨areaIndex (5,7,8),true,(25983/250000)⟩,
   ⟨areaIndex (2,5,7),true,(71993/200000)⟩, ⟨areaIndex (0,1,7),true,(10727/50000)⟩, ⟨areaIndex (4,7,8),true,(127651/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(41569/200000)⟩, ⟨areaIndex (0,5,8),true,(16219/125000)⟩, ⟨areaIndex (2,8,9),true,(191061/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(84507/500000)⟩, ⟨areaIndex (3,4,7),true,(86097/500000)⟩, ⟨areaIndex (1,5,7),false,(83979/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 36,[4, 441, 426],⟨areaIndex (0,1,3),true,(20027/50000)⟩⟩, .regular ⟨.polynomial 39,[441, 8, 28],⟨areaIndex (0,3,5),true,(397331/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 434, 4],⟨areaIndex (0,5,7),true,(81671/250000)⟩⟩, .regular ⟨.polynomial 43,[425, 31, 8],⟨areaIndex (1,4,7),true,(377769/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[416, 12, 401],⟨areaIndex (2,5,9),true,(377061/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 409, 404],⟨areaIndex (3,4,9),true,(179097/500000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 410, 29],⟨areaIndex (3,5,9),true,(404161/1000000)⟩⟩, .regular ⟨.polynomial 59,[6, 38, 454, 8, 397],⟨areaIndex (0,1,4),true,(971/8000)⟩⟩,
   .regular ⟨.polynomial 1,[27, 40, 437, 9, 397],⟨areaIndex (1,2,3),true,(142833/1000000)⟩⟩, .regular ⟨.polynomial 49,[7, 435, 450, 9, 25],⟨areaIndex (3,5,7),true,(21133/125000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 4, 11, 426, 359],⟨areaIndex (1,3,9),true,(82399/500000)⟩⟩, .regular ⟨.polynomial 50,[3, 419, 449, 12, 26],⟨areaIndex (1,4,5),true,(131517/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(131517/1000000)⟩, ⟨areaIndex (1,3,9),true,(82399/500000)⟩, ⟨areaIndex (3,5,7),true,(21133/125000)⟩,
   ⟨areaIndex (1,2,3),true,(142833/1000000)⟩, ⟨areaIndex (0,1,4),true,(971/8000)⟩, ⟨areaIndex (3,5,9),true,(404161/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(179097/500000)⟩, ⟨areaIndex (2,5,9),true,(377061/1000000)⟩, ⟨areaIndex (1,4,7),true,(377769/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(81671/250000)⟩, ⟨areaIndex (0,3,5),true,(397331/1000000)⟩, ⟨areaIndex (0,1,3),true,(20027/50000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 51,[31, 452, 426, 11, 434, 34, 27],⟨areaIndex (1,2,8),true,(45207/250000)⟩⟩, .regular ⟨.polynomial 52,[1, 453, 414, 12, 435, 11, 28],⟨areaIndex (1,5,8),true,(143991/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 454, 19, 13, 436, 455, 29],⟨areaIndex (1,7,8),true,(79057/500000)⟩⟩, .regular ⟨.polynomial 55,[5, 437, 17, 16, 420, 3, 27],⟨areaIndex (3,5,8),true,(175381/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 3, 11, 34, 432, 2, 367],⟨areaIndex (1,8,9),true,(237983/1000000)⟩⟩, .regular ⟨.polynomial 56,[16, 20, 15, 30, 464, 435, 407],⟨areaIndex (0,2,7),true,(108103/500000)⟩⟩,
   .regular ⟨.polynomial 60,[17, 419, 16, 440, 465, 24, 408],⟨areaIndex (0,4,8),true,(4723/50000)⟩⟩, .regular ⟨.polynomial 19,[1, 460, 437],⟨areaIndex (0,2,3),true,(201103/500000)⟩⟩,
   .regular ⟨.polynomial 20,[460, 1, 26],⟨areaIndex (0,3,4),true,(79061/200000)⟩⟩, .regular ⟨.polynomial 21,[461, 28, 5],⟨areaIndex (0,3,5),true,(398133/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 444, 436],⟨areaIndex (1,2,4),true,(91707/250000)⟩⟩, .regular ⟨.polynomial 58,[445, 8, 28],⟨areaIndex (1,4,7),true,(75753/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(75753/200000)⟩, ⟨areaIndex (1,2,4),true,(91707/250000)⟩, ⟨areaIndex (0,3,5),true,(398133/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(79061/200000)⟩, ⟨areaIndex (0,2,3),true,(201103/500000)⟩, ⟨areaIndex (0,4,8),true,(4723/50000)⟩,
   ⟨areaIndex (0,2,7),true,(108103/500000)⟩, ⟨areaIndex (1,8,9),true,(237983/1000000)⟩, ⟨areaIndex (3,5,8),true,(175381/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(79057/500000)⟩, ⟨areaIndex (1,5,8),true,(143991/1000000)⟩, ⟨areaIndex (1,2,8),true,(45207/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 25,[10, 9, 26],⟨areaIndex (1,5,7),true,(406037/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (0,1,3),false,(120939/200000)⟩⟩,
   .regular ⟨.polynomial 28,[25],⟨areaIndex (0,3,4),false,(29973/50000)⟩⟩, .regular ⟨.polynomial 29,[19],⟨areaIndex (1,3,4),false,(7029/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[2, 454, 469, 32, 20, 0],⟨areaIndex (1,4,7),false,(589699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[3, 455, 470, 33, 476, 419],⟨areaIndex (1,5,7),false,(335649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[4, 456, 471, 34, 9, 31],⟨areaIndex (3,4,7),true,(172683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 457, 472, 35, 9, 31],⟨areaIndex (3,5,7),true,(16947/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[422, 0, 7, 458, 461, 448, 27],⟨areaIndex (2,7,9),true,(119679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 38, 18, 455, 480, 471, 30],⟨areaIndex (0,5,8),true,(129853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[4, 36, 19, 20, 35, 442, 3],⟨areaIndex (3,4,8),true,(104163/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[423, 432, 18, 21, 11, 368, 434],⟨areaIndex (4,7,8),true,(127829/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(127829/1000000)⟩, ⟨areaIndex (3,4,8),true,(104163/500000)⟩, ⟨areaIndex (0,5,8),true,(129853/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(119679/1000000)⟩, ⟨areaIndex (3,5,7),true,(16947/100000)⟩, ⟨areaIndex (3,4,7),true,(172683/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(335649/500000)⟩, ⟨areaIndex (1,4,7),false,(589699/1000000)⟩, ⟨areaIndex (1,3,4),false,(7029/8000)⟩,
   ⟨areaIndex (0,3,4),false,(29973/50000)⟩, ⟨areaIndex (0,1,3),false,(120939/200000)⟩, ⟨areaIndex (1,5,7),true,(406037/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[387, 4, 39, 454, 486, 35, 483],⟨areaIndex (0,1,7),true,(107527/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[422, 436, 441, 6, 21, 438, 434],⟨areaIndex (5,7,8),true,(104039/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[443, 2],⟨areaIndex (1,3,4),true,(727679/1000000)⟩⟩, .regular ⟨.polynomial 34,[444, 1],⟨areaIndex (1,3,5),true,(703889/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[445, 2],⟨areaIndex (2,3,5),true,(703889/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 482, 467],⟨areaIndex (0,1,3),true,(200527/500000)⟩⟩,
   .regular ⟨.polynomial 39,[482, 8, 26],⟨areaIndex (0,3,5),true,(199117/500000)⟩⟩, .regular ⟨.polynomial 43,[465, 28, 7],⟨areaIndex (1,4,7),true,(378943/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[2, 32, 491, 5, 434],⟨areaIndex (0,1,4),true,(60807/500000)⟩⟩, .regular ⟨.polynomial 1,[22, 34, 474, 6, 434],⟨areaIndex (1,2,3),true,(143269/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 472, 487, 6, 20],⟨areaIndex (3,5,7),true,(84751/500000)⟩⟩, .regular ⟨.polynomial 50,[2, 455, 485, 8, 20],⟨areaIndex (1,4,5),true,(65879/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(65879/500000)⟩, ⟨areaIndex (3,5,7),true,(84751/500000)⟩, ⟨areaIndex (1,2,3),true,(143269/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(60807/500000)⟩, ⟨areaIndex (1,4,7),true,(378943/1000000)⟩, ⟨areaIndex (0,3,5),true,(199117/500000)⟩,
   ⟨areaIndex (0,1,3),true,(200527/500000)⟩, ⟨areaIndex (2,3,5),true,(703889/1000000)⟩, ⟨areaIndex (1,3,5),true,(703889/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(727679/1000000)⟩, ⟨areaIndex (5,7,8),true,(104039/1000000)⟩, ⟨areaIndex (0,1,7),true,(107527/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 51,[25, 488, 462, 6, 470, 28, 21],⟨areaIndex (1,2,8),true,(181527/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 489, 13, 7, 471, 490, 22],⟨areaIndex (1,7,8),true,(158737/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[3, 472, 12, 11, 455, 2, 21],⟨areaIndex (3,5,8),true,(175893/1000000)⟩⟩, .regular ⟨.polynomial 60,[9, 452, 8, 473, 498, 16, 441],⟨areaIndex (0,4,8),true,(47319/500000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 451, 13, 19, 29, 456, 401],⟨areaIndex (1,7,9),true,(186583/1000000)⟩⟩, .regular ⟨.polynomial 16,[461, 20, 468, 457, 12, 452, 402],⟨areaIndex (5,7,9),true,(142217/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[494, 2, 19],⟨areaIndex (0,3,4),true,(98991/250000)⟩⟩, .regular ⟨.polynomial 21,[495, 21, 4],⟨areaIndex (0,3,5),true,(199373/500000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 478, 470],⟨areaIndex (1,2,4),true,(367527/1000000)⟩⟩, .regular ⟨.polynomial 58,[479, 7, 21],⟨areaIndex (1,4,7),true,(189783/500000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 462, 4],⟨areaIndex (3,5,9),true,(404719/1000000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (0,1,3),false,(151009/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(151009/250000)⟩, ⟨areaIndex (3,5,9),true,(404719/1000000)⟩, ⟨areaIndex (1,4,7),true,(189783/500000)⟩,
   ⟨areaIndex (1,2,4),true,(367527/1000000)⟩, ⟨areaIndex (0,3,5),true,(199373/500000)⟩, ⟨areaIndex (0,3,4),true,(98991/250000)⟩,
   ⟨areaIndex (5,7,9),true,(142217/1000000)⟩, ⟨areaIndex (1,7,9),true,(186583/1000000)⟩, ⟨areaIndex (0,4,8),true,(47319/500000)⟩,
   ⟨areaIndex (3,5,8),true,(175893/1000000)⟩, ⟨areaIndex (1,7,8),true,(158737/1000000)⟩, ⟨areaIndex (1,2,8),true,(181527/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[0, 486, 501, 23, 5, 21],⟨areaIndex (3,4,7),true,(173/1000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(173/1000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(199373/500000)⟩, ⟨areaIndex (1,2,4),true,(367527/1000000)⟩, ⟨areaIndex (1,3,4),true,(727679/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(189783/500000)⟩, ⟨areaIndex (1,7,9),true,(186583/1000000)⟩, ⟨areaIndex (3,4,7),true,(173/1000)⟩,
   ⟨areaIndex (3,5,8),true,(175893/1000000)⟩, ⟨areaIndex (3,5,9),true,(404719/1000000)⟩]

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
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmmpStage1
