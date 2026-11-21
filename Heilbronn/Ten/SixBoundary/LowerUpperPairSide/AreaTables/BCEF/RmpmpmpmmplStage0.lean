module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmpmmpL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmplStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(79841/125000)), ((21139/200000),(201211/500000)), ((102461/200000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(135963/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(74563/100000)), ((212863/1000000),(136257/250000)), ((9187/31250),(150123/250000)), ((476859/1000000),(879663/1000000)), ((71/100),(1)), ((119863/1000000),(262031/500000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,8),false,(302568006183/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(190471127/200000000)⟩, ⟨areaIndex (2,3,4),false,(85649027/100000000)⟩, ⟨areaIndex (1,5,9),false,(94969573309/100000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(428696600697/500000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(30515228201/200000000000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(47585531699/500000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(345982549/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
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
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (302568006183/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (190471127/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (85649027/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (94969573309/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (428696600697/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (30515228201/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (47585531699/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (345982549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 0 9 1 3 4 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 0 9 1 3 5 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 3 0 2 4 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 0 5 7 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 2 4 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 5 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 1 3 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 0 4 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 7 2 3 5 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 8 1 3 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 8 2 3 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 8 9 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,2,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,5,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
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

def relation30 : Relation := .fan (0,2,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,3,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,4,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (0,8,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,3,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (1,8,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (3,4,7) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (3,5,7) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 4 0 3 5 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 5 1 3 4 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,3,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,2,3) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 4 8 1 2 3 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,3,4,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hbox hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[40, 39, 13],⟨areaIndex (1,5,9),true,(281171/1000000)⟩⟩, .regular ⟨.polynomial 1,[37, 33, 24],⟨areaIndex (2,3,4),true,(21161/62500)⟩⟩,
   .regular ⟨.polynomial 2,[39, 30, 38, 33, 4],⟨areaIndex (2,3,7),true,(26021/200000)⟩⟩, .regular ⟨.polynomial 3,[48, 52, 27, 63, 46, 55, 12],⟨areaIndex (1,4,7),true,(21361/200000)⟩⟩,
   .regular ⟨.polynomial 4,[48, 53, 25, 64, 47, 54, 13],⟨areaIndex (1,5,7),true,(137533/1000000)⟩⟩, .regular ⟨.polynomial 5,[64, 48, 38, 70, 63, 50, 13],⟨areaIndex (0,4,7),true,(106699/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[19, 71, 55, 50, 56, 49, 12],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩, .regular ⟨.polynomial 7,[41, 50, 38, 52, 40, 51, 15],⟨areaIndex (4,5,7),true,(82483/500000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 50, 36, 52, 38, 51, 16],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩, .regular ⟨.polynomial 9,[74, 42, 52, 68, 71, 7, 16],⟨areaIndex (0,3,7),true,(94551/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[24, 65, 58, 35, 62, 30, 10],⟨areaIndex (0,4,8),true,(19123/200000)⟩⟩, .regular ⟨.polynomial 11,[30, 44, 40, 35, 46, 3, 14],⟨areaIndex (4,7,9),true,(125089/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(125089/1000000)⟩, ⟨areaIndex (0,4,8),true,(19123/200000)⟩, ⟨areaIndex (0,3,7),true,(94551/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(26213/200000)⟩, ⟨areaIndex (4,5,7),true,(82483/500000)⟩, ⟨areaIndex (0,5,7),true,(139553/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(106699/1000000)⟩, ⟨areaIndex (1,5,7),true,(137533/1000000)⟩, ⟨areaIndex (1,4,7),true,(21361/200000)⟩,
   ⟨areaIndex (2,3,7),true,(26021/200000)⟩, ⟨areaIndex (2,3,4),true,(21161/62500)⟩, ⟨areaIndex (1,5,9),true,(281171/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 26, 11, 35, 53, 27, 12],⟨areaIndex (1,4,8),true,(5329/40000)⟩⟩, .regular ⟨.polynomial 13,[50, 27, 42, 36, 48, 28, 13],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 40, 48, 30, 51, 28, 18],⟨areaIndex (5,8,9),true,(115749/1000000)⟩⟩, .regular ⟨.polynomial 15,[73, 9, 48],⟨areaIndex (0,2,4),true,(292699/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 5, 39],⟨areaIndex (0,3,4),true,(56323/200000)⟩⟩, .regular ⟨.polynomial 17,[7, 66, 34],⟨areaIndex (0,3,9),true,(280551/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 67, 31],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩, .regular ⟨.polynomial 19,[66, 62, 16],⟨areaIndex (1,2,3),true,(63221/200000)⟩⟩,
   .regular ⟨.polynomial 20,[56, 6, 43],⟨areaIndex (2,3,4),true,(367351/1000000)⟩⟩, .regular ⟨.polynomial 21,[54, 52, 13],⟨areaIndex (2,4,5),true,(175483/500000)⟩⟩,
   .regular ⟨.polynomial 22,[53, 50, 13],⟨areaIndex (2,5,8),true,(63413/200000)⟩⟩, .regular ⟨.polynomial 23,[43, 41, 14],⟨areaIndex (3,5,7),true,(63413/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(63413/200000)⟩, ⟨areaIndex (2,5,8),true,(63413/200000)⟩, ⟨areaIndex (2,4,5),true,(175483/500000)⟩,
   ⟨areaIndex (2,3,4),true,(367351/1000000)⟩, ⟨areaIndex (1,2,3),true,(63221/200000)⟩, ⟨areaIndex (0,5,9),true,(325553/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(280551/1000000)⟩, ⟨areaIndex (0,3,4),true,(56323/200000)⟩, ⟨areaIndex (0,2,4),true,(292699/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(115749/1000000)⟩, ⟨areaIndex (2,4,8),true,(4871/40000)⟩, ⟨areaIndex (1,4,8),true,(5329/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[44, 40, 9],⟨areaIndex (3,5,9),true,(301749/1000000)⟩⟩, .regular ⟨.polynomial 25,[50],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (1,2,5),true,(63221/200000)⟩⟩, .regular ⟨.polynomial 27,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 28,[7],⟨areaIndex (2,4,5),false,(632649/1000000)⟩⟩, .regular ⟨.polynomial 28,[7],⟨areaIndex (2,3,4),false,(324517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[42, 63, 24, 88, 12, 65, 52],⟨areaIndex (3,7,9),true,(66759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[41, 51, 82, 85, 93, 74, 26],⟨areaIndex (1,7,8),true,(19541/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[42, 52, 83, 86, 88, 67, 61],⟨areaIndex (2,8,9),true,(112653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[42, 2, 82, 23, 99, 13, 79],⟨areaIndex (1,2,7),true,(119359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[42, 31, 77, 0, 98, 18, 17],⟨areaIndex (0,4,7),true,(16101/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[43, 32, 78, 1, 96, 92, 89],⟨areaIndex (0,7,8),true,(4717/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(4717/40000)⟩, ⟨areaIndex (0,4,7),true,(16101/100000)⟩, ⟨areaIndex (1,2,7),true,(119359/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(112653/1000000)⟩, ⟨areaIndex (1,7,8),true,(19541/200000)⟩, ⟨areaIndex (3,7,9),true,(66759/500000)⟩,
   ⟨areaIndex (2,3,4),false,(324517/500000)⟩, ⟨areaIndex (2,4,5),false,(632649/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(63221/200000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,5,9),true,(301749/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,1,5, true⟩,[44, 33, 79, 2, 9, 80],⟨areaIndex (1,5,7),true,(73297/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[44, 70, 33, 3, 75, 4, 51],⟨areaIndex (7,8,9),true,(117999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[43, 51, 77, 1, 25, 53, 52],⟨areaIndex (4,7,8),true,(96939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 15, 70, 36, 105, 104, 102],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[12, 16, 71, 37, 13, 84],⟨areaIndex (1,5,7),true,(34529/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[13, 61, 18, 77, 107, 106, 104],⟨areaIndex (0,1,8),true,(60177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[13, 34, 73, 75, 21, 79],⟨areaIndex (2,3,7),true,(156019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 35, 74, 76, 15, 68],⟨areaIndex (3,5,7),false,(62667/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 36, 75, 77, 79, 66, 19],⟨areaIndex (3,7,9),true,(37757/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[46, 59, 61, 68, 100, 98, 26],⟨areaIndex (0,5,8),true,(4659/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[47, 60, 62, 69, 83, 24, 75],⟨areaIndex (2,5,8),true,(5379/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[48, 61, 63, 70, 4, 80, 74],⟨areaIndex (2,7,8),true,(25361/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(25361/250000)⟩, ⟨areaIndex (2,5,8),true,(5379/15625)⟩, ⟨areaIndex (0,5,8),true,(4659/31250)⟩,
   ⟨areaIndex (3,7,9),true,(37757/250000)⟩, ⟨areaIndex (3,5,7),false,(62667/100000)⟩, ⟨areaIndex (2,3,7),true,(156019/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(60177/500000)⟩, ⟨areaIndex (1,5,7),true,(34529/200000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(96939/1000000)⟩, ⟨areaIndex (7,8,9),true,(117999/1000000)⟩, ⟨areaIndex (1,5,7),true,(73297/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[49, 62, 64, 71, 24, 40, 61],⟨areaIndex (5,7,8),true,(132669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 0, 67, 69, 84, 78, 76],⟨areaIndex (2,8,9),true,(120603/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 68],⟨areaIndex (2,3,5),true,(350647/500000)⟩⟩, .regular ⟨.polynomial 30,[109, 16, 84],⟨areaIndex (0,2,4),true,(34701/100000)⟩⟩,
   .regular ⟨.polynomial 31,[106, 6, 72],⟨areaIndex (0,3,5),true,(20943/62500)⟩⟩, .regular ⟨.polynomial 32,[18, 102, 41],⟨areaIndex (0,4,9),true,(379099/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 103, 16],⟨areaIndex (0,8,9),true,(82231/250000)⟩⟩, .regular ⟨.polynomial 34,[98, 94, 10],⟨areaIndex (1,3,9),true,(84257/250000)⟩⟩,
   .regular ⟨.polynomial 0,[15, 95, 69],⟨areaIndex (1,5,9),true,(71729/200000)⟩⟩, .regular ⟨.polynomial 35,[25, 96, 19],⟨areaIndex (1,8,9),true,(9647/31250)⟩⟩,
   .regular ⟨.polynomial 36,[81, 76, 19],⟨areaIndex (3,4,7),true,(282939/1000000)⟩⟩, .regular ⟨.polynomial 37,[79, 77, 10],⟨areaIndex (3,5,7),true,(318669/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(318669/1000000)⟩, ⟨areaIndex (3,4,7),true,(282939/1000000)⟩, ⟨areaIndex (1,8,9),true,(9647/31250)⟩,
   ⟨areaIndex (1,5,9),true,(71729/200000)⟩, ⟨areaIndex (1,3,9),true,(84257/250000)⟩, ⟨areaIndex (0,8,9),true,(82231/250000)⟩,
   ⟨areaIndex (0,4,9),true,(379099/1000000)⟩, ⟨areaIndex (0,3,5),true,(20943/62500)⟩, ⟨areaIndex (0,2,4),true,(34701/100000)⟩,
   ⟨areaIndex (2,3,5),true,(350647/500000)⟩, ⟨areaIndex (2,8,9),true,(120603/1000000)⟩, ⟨areaIndex (5,7,8),true,(132669/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[39, 91, 9, 93, 31],⟨areaIndex (2,3,7),true,(157091/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 83, 96, 86, 31],⟨areaIndex (3,5,9),true,(31479/100000)⟩⟩,
   .regular ⟨.polynomial 40,[35, 2, 106, 93, 34],⟨areaIndex (1,5,7),true,(43301/250000)⟩⟩, .regular ⟨.polynomial 7,[41, 106, 94, 108, 96, 107, 71],⟨areaIndex (4,5,7),true,(17461/100000)⟩⟩,
   .regular ⟨.polynomial 8,[95, 106, 16, 108, 17, 107, 72],⟨areaIndex (5,7,8),true,(9199/62500)⟩⟩, .regular ⟨.polynomial 9,[130, 98, 108, 13, 25, 44, 72],⟨areaIndex (0,3,7),true,(109951/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 52, 86, 14, 120, 44, 36],⟨areaIndex (0,5,8),true,(162883/1000000)⟩⟩, .regular ⟨.polynomial 42,[112, 98, 8, 40, 110, 45, 39],⟨areaIndex (1,4,7),true,(170071/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[82, 15, 13, 93, 14, 88, 42],⟨areaIndex (0,4,8),true,(123243/1000000)⟩⟩, .regular ⟨.polynomial 11,[7, 102, 98, 10, 104, 5, 41],⟨areaIndex (4,7,9),true,(27443/200000)⟩⟩,
   .regular ⟨.polynomial 12,[114, 84, 13, 93, 14, 85, 44],⟨areaIndex (1,4,8),true,(153799/1000000)⟩⟩, .regular ⟨.polynomial 13,[20, 85, 100, 94, 106, 86, 45],⟨areaIndex (2,4,8),true,(126809/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(126809/1000000)⟩, ⟨areaIndex (1,4,8),true,(153799/1000000)⟩, ⟨areaIndex (4,7,9),true,(27443/200000)⟩,
   ⟨areaIndex (0,4,8),true,(123243/1000000)⟩, ⟨areaIndex (1,4,7),true,(170071/1000000)⟩, ⟨areaIndex (0,5,8),true,(162883/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(109951/1000000)⟩, ⟨areaIndex (5,7,8),true,(9199/62500)⟩, ⟨areaIndex (4,5,7),true,(17461/100000)⟩,
   ⟨areaIndex (1,5,7),true,(43301/250000)⟩, ⟨areaIndex (3,5,9),true,(31479/100000)⟩, ⟨areaIndex (2,3,7),true,(157091/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[97, 22, 50, 88, 21, 86, 42],⟨areaIndex (5,8,9),true,(168059/1000000)⟩⟩, .regular ⟨.polynomial 16,[127, 4, 96],⟨areaIndex (0,3,4),true,(309243/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[128, 7, 94],⟨areaIndex (0,3,5),true,(348883/1000000)⟩⟩, .regular ⟨.polynomial 19,[41, 118, 14],⟨areaIndex (1,2,3),true,(7389/20000)⟩⟩,
   .regular ⟨.polynomial 20,[112, 4, 99],⟨areaIndex (2,3,4),true,(74477/200000)⟩⟩, .regular ⟨.polynomial 21,[110, 108, 13],⟨areaIndex (2,4,5),true,(36061/100000)⟩⟩,
   .regular ⟨.polynomial 23,[98, 96, 13],⟨areaIndex (3,5,7),true,(5206/15625)⟩⟩, .regular ⟨.polynomial 24,[99, 95, 6],⟨areaIndex (3,5,9),true,(354059/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(7389/20000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,5),false,(125523/200000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,4),false,(63939/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[94, 106, 14, 137, 43, 126, 15],⟨areaIndex (1,7,8),true,(102549/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(102549/1000000)⟩, ⟨areaIndex (2,3,4),false,(63939/100000)⟩, ⟨areaIndex (2,4,5),false,(125523/200000)⟩,
   ⟨areaIndex (1,2,5),true,(7389/20000)⟩, ⟨areaIndex (3,5,9),true,(354059/1000000)⟩, ⟨areaIndex (3,5,7),true,(5206/15625)⟩,
   ⟨areaIndex (2,4,5),true,(36061/100000)⟩, ⟨areaIndex (2,3,4),true,(74477/200000)⟩, ⟨areaIndex (1,2,3),true,(7389/20000)⟩,
   ⟨areaIndex (0,3,5),true,(348883/1000000)⟩, ⟨areaIndex (0,3,4),true,(309243/1000000)⟩, ⟨areaIndex (5,8,9),true,(168059/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[93, 39, 133, 18, 150, 8, 130],⟨areaIndex (1,2,7),true,(62831/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[93, 24, 128, 0, 149, 33, 11],⟨areaIndex (0,4,7),true,(21861/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[93, 119, 18, 1, 30, 121, 108],⟨areaIndex (3,7,9),true,(76187/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[94, 120, 19, 2, 29, 37, 101],⟨areaIndex (7,8,9),true,(24981/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[94, 1, 127, 131, 46, 142, 33],⟨areaIndex (0,7,8),true,(130089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[94, 102, 128, 26, 18, 104, 103],⟨areaIndex (4,7,8),true,(98953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[62, 11, 121, 29, 9, 134],⟨areaIndex (1,5,7),true,(197859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[63, 111, 44, 127, 157, 156, 154],⟨areaIndex (0,1,8),true,(1227/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 28, 123, 125, 15, 41],⟨areaIndex (2,3,7),true,(159097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 29, 124, 126, 65, 118],⟨areaIndex (3,5,7),false,(624421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 30, 125, 127, 129, 116, 14],⟨areaIndex (3,7,9),true,(31849/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[96, 109, 111, 118, 44, 17, 124],⟨areaIndex (2,5,8),true,(173263/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(173263/500000)⟩, ⟨areaIndex (3,7,9),true,(31849/200000)⟩, ⟨areaIndex (3,5,7),false,(624421/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(159097/1000000)⟩, ⟨areaIndex (0,1,8),true,(1227/10000)⟩, ⟨areaIndex (1,5,7),true,(197859/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(98953/1000000)⟩, ⟨areaIndex (0,7,8),true,(130089/1000000)⟩, ⟨areaIndex (7,8,9),true,(24981/200000)⟩,
   ⟨areaIndex (3,7,9),true,(76187/500000)⟩, ⟨areaIndex (0,4,7),true,(21861/125000)⟩, ⟨areaIndex (1,2,7),true,(62831/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[97, 110, 112, 119, 3, 129, 123],⟨areaIndex (2,7,8),true,(101857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 32, 115, 117, 132, 126, 124],⟨areaIndex (2,8,9),true,(60351/500000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 116],⟨areaIndex (2,3,5),true,(701707/1000000)⟩⟩, .regular ⟨.polynomial 30,[157, 13, 132],⟨areaIndex (0,2,4),true,(45111/125000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 149, 30],⟨areaIndex (0,4,9),true,(405103/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 150, 13],⟨areaIndex (0,8,9),true,(173997/500000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 145, 9],⟨areaIndex (1,2,3),true,(377759/1000000)⟩⟩, .regular ⟨.polynomial 35,[19, 142, 15],⟨areaIndex (1,8,9),true,(160227/500000)⟩⟩,
   .regular ⟨.polynomial 36,[127, 122, 14],⟨areaIndex (3,4,7),true,(284953/1000000)⟩⟩, .regular ⟨.polynomial 38,[28, 136, 6, 138, 23],⟨areaIndex (2,3,7),true,(79579/500000)⟩⟩,
   .regular ⟨.polynomial 7,[28, 149, 137, 151, 139, 150, 114],⟨areaIndex (4,5,7),true,(175903/1000000)⟩⟩, .regular ⟨.polynomial 8,[138, 149, 10, 151, 11, 150, 115],⟨areaIndex (5,7,8),true,(147849/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(147849/1000000)⟩, ⟨areaIndex (4,5,7),true,(175903/1000000)⟩, ⟨areaIndex (2,3,7),true,(79579/500000)⟩,
   ⟨areaIndex (3,4,7),true,(284953/1000000)⟩, ⟨areaIndex (1,8,9),true,(160227/500000)⟩, ⟨areaIndex (1,2,3),true,(377759/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(173997/500000)⟩, ⟨areaIndex (0,4,9),true,(405103/1000000)⟩, ⟨areaIndex (0,2,4),true,(45111/125000)⟩,
   ⟨areaIndex (2,3,5),true,(701707/1000000)⟩, ⟨areaIndex (2,8,9),true,(60351/500000)⟩, ⟨areaIndex (2,7,8),true,(101857/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 9,[173, 141, 151, 8, 68, 31, 115],⟨areaIndex (0,3,7),true,(11227/100000)⟩⟩, .regular ⟨.polynomial 41,[34, 37, 129, 9, 163, 31, 26],⟨areaIndex (0,5,8),true,(21767/125000)⟩⟩,
   .regular ⟨.polynomial 42,[155, 141, 5, 29, 153, 32, 82],⟨areaIndex (1,4,7),true,(188521/1000000)⟩⟩, .regular ⟨.polynomial 10,[125, 36, 9, 136, 10, 131, 85],⟨areaIndex (0,4,8),true,(65099/500000)⟩⟩,
   .regular ⟨.polynomial 11,[32, 145, 141, 7, 147, 5, 84],⟨areaIndex (4,7,9),true,(141993/1000000)⟩⟩, .regular ⟨.polynomial 45,[10, 128, 157, 41, 32, 136, 85],⟨areaIndex (1,4,8),true,(161349/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 128, 143, 137, 149, 129, 88],⟨areaIndex (2,4,8),true,(63429/500000)⟩⟩, .regular ⟨.polynomial 14,[140, 17, 37, 131, 16, 129, 32],⟨areaIndex (5,8,9),true,(172071/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[170, 4, 139],⟨areaIndex (0,3,4),true,(158099/500000)⟩⟩, .regular ⟨.polynomial 43,[171, 7, 137],⟨areaIndex (0,3,5),true,(45017/125000)⟩⟩,
   .regular ⟨.polynomial 19,[33, 161, 12],⟨areaIndex (1,2,3),true,(18891/50000)⟩⟩, .regular ⟨.polynomial 46,[161, 5, 142],⟨areaIndex (1,3,4),true,(347349/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(347349/1000000)⟩, ⟨areaIndex (1,2,3),true,(18891/50000)⟩, ⟨areaIndex (0,3,5),true,(45017/125000)⟩,
   ⟨areaIndex (0,3,4),true,(158099/500000)⟩, ⟨areaIndex (5,8,9),true,(172071/1000000)⟩, ⟨areaIndex (2,4,8),true,(63429/500000)⟩,
   ⟨areaIndex (1,4,8),true,(161349/1000000)⟩, ⟨areaIndex (4,7,9),true,(141993/1000000)⟩, ⟨areaIndex (0,4,8),true,(65099/500000)⟩,
   ⟨areaIndex (1,4,7),true,(188521/1000000)⟩, ⟨areaIndex (0,5,8),true,(21767/125000)⟩, ⟨areaIndex (0,3,7),true,(11227/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 20,[156, 5, 143],⟨areaIndex (2,3,4),true,(186217/500000)⟩⟩, .regular ⟨.polynomial 21,[154, 152, 14],⟨areaIndex (2,4,5),true,(361903/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[142, 140, 14],⟨areaIndex (3,5,7),true,(333849/1000000)⟩⟩, .regular ⟨.polynomial 24,[143, 139, 7],⟨areaIndex (3,5,9),true,(358071/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (1,2,5),true,(18891/50000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,5),false,(313783/500000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,4),false,(638097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[137, 147, 17, 181, 87, 170, 36],⟨areaIndex (1,7,8),true,(104927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[137, 33, 177, 19, 194, 9, 174],⟨areaIndex (1,2,7),true,(126651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[137, 23, 172, 0, 193, 29, 12],⟨areaIndex (0,4,7),true,(178307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[137, 163, 19, 1, 26, 32, 144],⟨areaIndex (7,8,9),true,(63497/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[137, 36, 170, 174, 39, 185, 29],⟨areaIndex (0,7,8),true,(66703/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(66703/500000)⟩, ⟨areaIndex (7,8,9),true,(63497/500000)⟩, ⟨areaIndex (0,4,7),true,(178307/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(126651/1000000)⟩, ⟨areaIndex (1,7,8),true,(104927/1000000)⟩, ⟨areaIndex (2,3,4),false,(638097/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(313783/500000)⟩, ⟨areaIndex (1,2,5),true,(18891/50000)⟩, ⟨areaIndex (3,5,9),true,(358071/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(333849/1000000)⟩, ⟨areaIndex (2,4,5),true,(361903/1000000)⟩, ⟨areaIndex (2,3,4),true,(186217/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[137, 145, 171, 41, 18, 147, 146],⟨areaIndex (4,7,8),true,(99693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[105, 10, 164, 27, 8, 177],⟨areaIndex (1,5,7),true,(201211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[106, 154, 38, 170, 200, 199, 197],⟨areaIndex (0,1,8),true,(7681/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 28, 166, 168, 14, 36],⟨areaIndex (2,3,7),true,(79589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 29, 167, 169, 108, 161],⟨areaIndex (3,5,7),false,(624399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 30, 168, 170, 172, 159, 13],⟨areaIndex (3,7,9),true,(39961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[139, 152, 154, 161, 39, 16, 167],⟨areaIndex (2,5,8),true,(173377/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[140, 153, 155, 162, 3, 172, 166],⟨areaIndex (2,7,8),true,(25467/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 32, 158, 160, 175, 169, 167],⟨areaIndex (2,8,9),true,(120703/1000000)⟩⟩, .regular ⟨.polynomial 29,[1, 159],⟨areaIndex (2,3,5),true,(350859/500000)⟩⟩,
   .regular ⟨.polynomial 30,[200, 12, 175],⟨areaIndex (0,2,4),true,(364307/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 192, 30],⟨areaIndex (0,4,9),true,(4133/10000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(4133/10000)⟩, ⟨areaIndex (0,2,4),true,(364307/1000000)⟩, ⟨areaIndex (2,3,5),true,(350859/500000)⟩,
   ⟨areaIndex (2,8,9),true,(120703/1000000)⟩, ⟨areaIndex (2,7,8),true,(25467/250000)⟩, ⟨areaIndex (2,5,8),true,(173377/500000)⟩,
   ⟨areaIndex (3,7,9),true,(39961/250000)⟩, ⟨areaIndex (3,5,7),false,(624399/1000000)⟩, ⟨areaIndex (2,3,7),true,(79589/500000)⟩,
   ⟨areaIndex (0,1,8),true,(7681/62500)⟩, ⟨areaIndex (1,5,7),true,(201211/1000000)⟩, ⟨areaIndex (4,7,8),true,(99693/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 33,[12, 193, 13],⟨areaIndex (0,8,9),true,(1767/5000)⟩⟩, .regular ⟨.polynomial 44,[16, 188, 9],⟨areaIndex (1,2,3),true,(378829/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 185, 15],⟨areaIndex (1,8,9),true,(324921/1000000)⟩⟩, .regular ⟨.polynomial 36,[170, 165, 14],⟨areaIndex (3,4,7),true,(285693/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[27, 179, 6, 181, 22],⟨areaIndex (2,3,7),true,(7959/50000)⟩⟩, .regular ⟨.polynomial 7,[27, 192, 180, 29, 182, 193, 157],⟨areaIndex (4,5,7),true,(176259/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[181, 192, 10, 194, 11, 193, 158],⟨areaIndex (5,7,8),true,(147889/1000000)⟩⟩, .regular ⟨.polynomial 9,[216, 184, 194, 8, 111, 30, 158],⟨areaIndex (0,3,7),true,(56343/500000)⟩⟩,
   .regular ⟨.polynomial 41,[34, 37, 172, 9, 206, 30, 25],⟨areaIndex (0,5,8),true,(177439/1000000)⟩⟩, .regular ⟨.polynomial 42,[33, 184, 5, 28, 196, 31, 125],⟨areaIndex (1,4,7),true,(47933/250000)⟩⟩,
   .regular ⟨.polynomial 10,[168, 36, 9, 179, 10, 174, 128],⟨areaIndex (0,4,8),true,(26627/200000)⟩⟩, .regular ⟨.polynomial 11,[31, 188, 184, 7, 190, 5, 127],⟨areaIndex (4,7,9),true,(142669/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(142669/1000000)⟩, ⟨areaIndex (0,4,8),true,(26627/200000)⟩, ⟨areaIndex (1,4,7),true,(47933/250000)⟩,
   ⟨areaIndex (0,5,8),true,(177439/1000000)⟩, ⟨areaIndex (0,3,7),true,(56343/500000)⟩, ⟨areaIndex (5,7,8),true,(147889/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(176259/1000000)⟩, ⟨areaIndex (2,3,7),true,(7959/50000)⟩, ⟨areaIndex (3,4,7),true,(285693/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(324921/1000000)⟩, ⟨areaIndex (1,2,3),true,(378829/1000000)⟩, ⟨areaIndex (0,8,9),true,(1767/5000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 45,[10, 171, 200, 41, 31, 179, 128],⟨areaIndex (1,4,8),true,(3247/20000)⟩⟩, .regular ⟨.polynomial 13,[15, 171, 186, 180, 192, 172, 131],⟨areaIndex (2,4,8),true,(126859/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[183, 17, 36, 174, 16, 172, 31],⟨areaIndex (5,8,9),true,(17261/100000)⟩⟩, .regular ⟨.polynomial 16,[213, 4, 182],⟨areaIndex (0,3,4),true,(63827/200000)⟩⟩,
   .regular ⟨.polynomial 43,[214, 7, 180],⟨areaIndex (0,3,5),true,(363439/1000000)⟩⟩, .regular ⟨.polynomial 19,[32, 204, 12],⟨areaIndex (1,2,3),true,(378831/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[204, 5, 185],⟨areaIndex (1,3,4),true,(6967/20000)⟩⟩, .regular ⟨.polynomial 20,[199, 5, 186],⟨areaIndex (2,3,4),true,(74487/200000)⟩⟩,
   .regular ⟨.polynomial 21,[197, 195, 14],⟨areaIndex (2,4,5),true,(362259/1000000)⟩⟩, .regular ⟨.polynomial 23,[185, 183, 14],⟨areaIndex (3,5,7),true,(333889/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[186, 182, 7],⟨areaIndex (3,5,9),true,(35861/100000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (1,2,5),true,(378831/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(378831/1000000)⟩, ⟨areaIndex (3,5,9),true,(35861/100000)⟩, ⟨areaIndex (3,5,7),true,(333889/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(362259/1000000)⟩, ⟨areaIndex (2,3,4),true,(74487/200000)⟩, ⟨areaIndex (1,3,4),true,(6967/20000)⟩,
   ⟨areaIndex (1,2,3),true,(378831/1000000)⟩, ⟨areaIndex (0,3,5),true,(363439/1000000)⟩, ⟨areaIndex (0,3,4),true,(63827/200000)⟩,
   ⟨areaIndex (5,8,9),true,(17261/100000)⟩, ⟨areaIndex (2,4,8),true,(126859/1000000)⟩, ⟨areaIndex (1,4,8),true,(3247/20000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,5),false,(125513/200000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (2,3,4),false,(637741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[180, 190, 17, 224, 130, 213, 36],⟨areaIndex (1,7,8),true,(105281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[180, 33, 220, 19, 237, 9, 217],⟨areaIndex (1,2,7),true,(12677/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[180, 23, 215, 0, 236, 29, 12],⟨areaIndex (0,4,7),true,(89669/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[180, 206, 19, 1, 26, 32, 187],⟨areaIndex (7,8,9),true,(31911/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[180, 36, 213, 217, 39, 228, 29],⟨areaIndex (0,7,8),true,(13419/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[180, 188, 214, 41, 18, 190, 189],⟨areaIndex (4,7,8),true,(99791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[148, 10, 207, 27, 8, 220],⟨areaIndex (1,5,7),true,(201599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[149, 197, 38, 213, 243, 242, 240],⟨areaIndex (0,1,8),true,(30729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 28, 209, 211, 213, 200, 11],⟨areaIndex (3,7,9),true,(39981/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[180, 193, 195, 202, 37, 14, 208],⟨areaIndex (2,5,8),true,(346803/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(346803/1000000)⟩, ⟨areaIndex (3,7,9),true,(39981/250000)⟩, ⟨areaIndex (0,1,8),true,(30729/250000)⟩,
   ⟨areaIndex (1,5,7),true,(201599/1000000)⟩, ⟨areaIndex (4,7,8),true,(99791/1000000)⟩, ⟨areaIndex (0,7,8),true,(13419/100000)⟩,
   ⟨areaIndex (7,8,9),true,(31911/250000)⟩, ⟨areaIndex (0,4,7),true,(89669/500000)⟩, ⟨areaIndex (1,2,7),true,(12677/100000)⟩,
   ⟨areaIndex (1,7,8),true,(105281/1000000)⟩, ⟨areaIndex (2,3,4),false,(637741/1000000)⟩, ⟨areaIndex (2,4,5),false,(125513/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 30,[238, 7, 213],⟨areaIndex (0,2,4),true,(182669/500000)⟩⟩, .regular ⟨.polynomial 32,[8, 230, 25],⟨areaIndex (0,4,9),true,(415007/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 231, 8],⟨areaIndex (0,8,9),true,(177417/500000)⟩⟩, .regular ⟨.polynomial 44,[11, 226, 34],⟨areaIndex (1,2,3),true,(7579/20000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 223, 10],⟨areaIndex (1,8,9),true,(13037/40000)⟩⟩, .regular ⟨.polynomial 36,[208, 203, 9],⟨areaIndex (3,4,7),true,(285791/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[21, 229, 217, 23, 219, 230, 194],⟨areaIndex (4,5,7),true,(176441/1000000)⟩⟩, .regular ⟨.polynomial 8,[218, 229, 47, 231, 7, 230, 195],⟨areaIndex (5,7,8),true,(18487/125000)⟩⟩,
   .regular ⟨.polynomial 9,[253, 221, 231, 7, 148, 24, 195],⟨areaIndex (0,3,7),true,(11281/100000)⟩⟩, .regular ⟨.polynomial 41,[28, 31, 209, 8, 243, 24, 19],⟨areaIndex (0,5,8),true,(89199/500000)⟩⟩,
   .regular ⟨.polynomial 42,[27, 221, 4, 22, 233, 25, 162],⟨areaIndex (1,4,7),true,(19223/100000)⟩⟩, .regular ⟨.polynomial 10,[205, 30, 8, 216, 9, 211, 165],⟨areaIndex (0,4,8),true,(16737/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(16737/125000)⟩, ⟨areaIndex (1,4,7),true,(19223/100000)⟩, ⟨areaIndex (0,5,8),true,(89199/500000)⟩,
   ⟨areaIndex (0,3,7),true,(11281/100000)⟩, ⟨areaIndex (5,7,8),true,(18487/125000)⟩, ⟨areaIndex (4,5,7),true,(176441/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(285791/1000000)⟩, ⟨areaIndex (1,8,9),true,(13037/40000)⟩, ⟨areaIndex (1,2,3),true,(7579/20000)⟩,
   ⟨areaIndex (0,8,9),true,(177417/500000)⟩, ⟨areaIndex (0,4,9),true,(415007/1000000)⟩, ⟨areaIndex (0,2,4),true,(182669/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 11,[25, 225, 221, 6, 227, 5, 164],⟨areaIndex (4,7,9),true,(142773/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 208, 237, 35, 25, 216, 165],⟨areaIndex (1,4,8),true,(162467/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[219, 53, 29, 210, 52, 208, 24],⟨areaIndex (5,8,9),true,(86379/500000)⟩⟩, .regular ⟨.polynomial 16,[249, 3, 218],⟨areaIndex (0,3,4),true,(39987/125000)⟩⟩,
   .regular ⟨.polynomial 43,[250, 6, 216],⟨areaIndex (0,3,5),true,(182199/500000)⟩⟩, .regular ⟨.polynomial 46,[239, 3, 220],⟨areaIndex (1,3,4),true,(348467/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[231, 229, 11],⟨areaIndex (2,4,5),true,(362441/1000000)⟩⟩, .regular ⟨.polynomial 23,[219, 217, 11],⟨areaIndex (3,5,7),true,(41737/125000)⟩⟩,
   .regular ⟨.polynomial 24,[220, 216, 5],⟨areaIndex (3,5,9),true,(179379/500000)⟩⟩, .regular ⟨.polynomial 26,[17],⟨areaIndex (1,2,5),true,(7579/20000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(637559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[213, 223, 13, 257, 163, 246, 26],⟨areaIndex (1,7,8),true,(52661/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(52661/500000)⟩, ⟨areaIndex (2,3,4),false,(637559/1000000)⟩, ⟨areaIndex (1,2,5),true,(7579/20000)⟩,
   ⟨areaIndex (3,5,9),true,(179379/500000)⟩, ⟨areaIndex (3,5,7),true,(41737/125000)⟩, ⟨areaIndex (2,4,5),true,(362441/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(348467/1000000)⟩, ⟨areaIndex (0,3,5),true,(182199/500000)⟩, ⟨areaIndex (0,3,4),true,(39987/125000)⟩,
   ⟨areaIndex (5,8,9),true,(86379/500000)⟩, ⟨areaIndex (1,4,8),true,(162467/1000000)⟩, ⟨areaIndex (4,7,9),true,(142773/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[213, 25, 253, 15, 270, 20, 250],⟨areaIndex (1,2,7),true,(1981/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[213, 56, 248, 0, 269, 24, 9],⟨areaIndex (0,4,7),true,(8981/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[213, 239, 15, 1, 21, 65, 220],⟨areaIndex (7,8,9),true,(63891/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[213, 28, 246, 250, 29, 261, 24],⟨areaIndex (0,7,8),true,(33597/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[213, 221, 247, 31, 14, 223, 222],⟨areaIndex (4,7,8),true,(49901/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[181, 9, 240, 60, 7, 253],⟨areaIndex (1,5,7),true,(100823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[182, 230, 30, 246, 276, 275, 273],⟨areaIndex (0,1,8),true,(3073/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[42, 24, 242, 244, 246, 233, 10],⟨areaIndex (3,7,9),true,(79973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[213, 226, 228, 235, 70, 13, 241],⟨areaIndex (2,5,8),true,(86707/250000)⟩⟩, .regular ⟨.polynomial 30,[271, 7, 246],⟨areaIndex (0,2,4),true,(18281/50000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 263, 21],⟨areaIndex (0,4,9),true,(415393/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 264, 8],⟨areaIndex (0,8,9),true,(35517/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(35517/100000)⟩, ⟨areaIndex (0,4,9),true,(415393/1000000)⟩, ⟨areaIndex (0,2,4),true,(18281/50000)⟩,
   ⟨areaIndex (2,5,8),true,(86707/250000)⟩, ⟨areaIndex (3,7,9),true,(79973/500000)⟩, ⟨areaIndex (0,1,8),true,(3073/25000)⟩,
   ⟨areaIndex (1,5,7),true,(100823/500000)⟩, ⟨areaIndex (4,7,8),true,(49901/500000)⟩, ⟨areaIndex (0,7,8),true,(33597/250000)⟩,
   ⟨areaIndex (7,8,9),true,(63891/500000)⟩, ⟨areaIndex (0,4,7),true,(8981/50000)⟩, ⟨areaIndex (1,2,7),true,(1981/15625)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 44,[11, 259, 67],⟨areaIndex (1,2,3),true,(94741/250000)⟩⟩, .regular ⟨.polynomial 35,[13, 256, 10],⟨areaIndex (1,8,9),true,(40763/125000)⟩⟩,
   .regular ⟨.polynomial 36,[241, 236, 9],⟨areaIndex (3,4,7),true,(142901/500000)⟩⟩, .regular ⟨.polynomial 7,[20, 262, 250, 21, 252, 263, 227],⟨areaIndex (4,5,7),true,(176481/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[251, 262, 80, 264, 7, 263, 228],⟨areaIndex (5,7,8),true,(147899/1000000)⟩⟩, .regular ⟨.polynomial 9,[286, 254, 264, 7, 181, 57, 228],⟨areaIndex (0,3,7),true,(112843/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[25, 64, 242, 8, 276, 23, 19],⟨areaIndex (0,5,8),true,(178707/1000000)⟩⟩, .regular ⟨.polynomial 42,[25, 254, 4, 21, 266, 24, 195],⟨areaIndex (1,4,7),true,(192303/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[238, 27, 8, 249, 9, 244, 198],⟨areaIndex (0,4,8),true,(26819/200000)⟩⟩, .regular ⟨.polynomial 11,[24, 258, 254, 6, 260, 5, 197],⟨areaIndex (4,7,9),true,(35699/250000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 241, 270, 68, 24, 249, 198],⟨areaIndex (1,4,8),true,(162481/1000000)⟩⟩, .regular ⟨.polynomial 14,[252, 86, 28, 243, 85, 241, 24],⟨areaIndex (5,8,9),true,(86417/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(86417/500000)⟩, ⟨areaIndex (1,4,8),true,(162481/1000000)⟩, ⟨areaIndex (4,7,9),true,(35699/250000)⟩,
   ⟨areaIndex (0,4,8),true,(26819/200000)⟩, ⟨areaIndex (1,4,7),true,(192303/1000000)⟩, ⟨areaIndex (0,5,8),true,(178707/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(112843/1000000)⟩, ⟨areaIndex (5,7,8),true,(147899/1000000)⟩, ⟨areaIndex (4,5,7),true,(176481/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(142901/500000)⟩, ⟨areaIndex (1,8,9),true,(40763/125000)⟩, ⟨areaIndex (1,2,3),true,(94741/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 16,[282, 3, 251],⟨areaIndex (0,3,4),true,(64019/200000)⟩⟩, .regular ⟨.polynomial 43,[283, 6, 249],⟨areaIndex (0,3,5),true,(364707/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[272, 3, 253],⟨areaIndex (1,3,4),true,(348481/1000000)⟩⟩, .regular ⟨.polynomial 21,[264, 262, 11],⟨areaIndex (2,4,5),true,(362481/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[252, 250, 11],⟨areaIndex (3,5,7),true,(333899/1000000)⟩⟩, .regular ⟨.polynomial 24,[253, 249, 5],⟨areaIndex (3,5,9),true,(179417/500000)⟩⟩,
   .regular ⟨.polynomial 26,[17],⟨areaIndex (1,2,5),true,(94741/250000)⟩⟩, .regular ⟨.polynomial 28,[3],⟨areaIndex (2,3,4),false,(637519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[246, 256, 13, 290, 196, 279, 26],⟨areaIndex (1,7,8),true,(105327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[246, 25, 286, 15, 303, 20, 283],⟨areaIndex (1,2,7),true,(63393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[246, 89, 281, 0, 302, 24, 9],⟨areaIndex (0,4,7),true,(89847/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[246, 272, 15, 1, 21, 98, 253],⟨areaIndex (7,8,9),true,(63903/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(63903/500000)⟩, ⟨areaIndex (0,4,7),true,(89847/500000)⟩, ⟨areaIndex (1,2,7),true,(63393/500000)⟩,
   ⟨areaIndex (1,7,8),true,(105327/1000000)⟩, ⟨areaIndex (2,3,4),false,(637519/1000000)⟩, ⟨areaIndex (1,2,5),true,(94741/250000)⟩,
   ⟨areaIndex (3,5,9),true,(179417/500000)⟩, ⟨areaIndex (3,5,7),true,(333899/1000000)⟩, ⟨areaIndex (2,4,5),true,(362481/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(348481/1000000)⟩, ⟨areaIndex (0,3,5),true,(364707/1000000)⟩, ⟨areaIndex (0,3,4),true,(64019/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[246, 28, 279, 283, 29, 294, 24],⟨areaIndex (0,7,8),true,(67217/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[246, 254, 280, 31, 14, 256, 255],⟨areaIndex (4,7,8),true,(24951/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[214, 9, 273, 93, 7, 286],⟨areaIndex (1,5,7),true,(201653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[215, 263, 30, 279, 309, 308, 306],⟨areaIndex (0,1,8),true,(61461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[75, 24, 275, 277, 279, 266, 10],⟨areaIndex (3,7,9),true,(79979/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[246, 259, 261, 268, 103, 13, 274],⟨areaIndex (2,5,8),true,(346833/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[304, 7, 279],⟨areaIndex (0,2,4),true,(182847/500000)⟩⟩, .regular ⟨.polynomial 32,[8, 296, 21],⟨areaIndex (0,4,9),true,(41549/100000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 297, 8],⟨areaIndex (0,8,9),true,(8881/25000)⟩⟩, .regular ⟨.polynomial 44,[11, 292, 100],⟨areaIndex (1,2,3),true,(189483/500000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 289, 10],⟨areaIndex (1,8,9),true,(326133/1000000)⟩⟩, .regular ⟨.polynomial 36,[274, 269, 9],⟨areaIndex (3,4,7),true,(71451/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(71451/250000)⟩, ⟨areaIndex (1,8,9),true,(326133/1000000)⟩, ⟨areaIndex (1,2,3),true,(189483/500000)⟩,
   ⟨areaIndex (0,8,9),true,(8881/25000)⟩, ⟨areaIndex (0,4,9),true,(41549/100000)⟩, ⟨areaIndex (0,2,4),true,(182847/500000)⟩,
   ⟨areaIndex (2,5,8),true,(346833/1000000)⟩, ⟨areaIndex (3,7,9),true,(79979/500000)⟩, ⟨areaIndex (0,1,8),true,(61461/500000)⟩,
   ⟨areaIndex (1,5,7),true,(201653/1000000)⟩, ⟨areaIndex (4,7,8),true,(24951/250000)⟩, ⟨areaIndex (0,7,8),true,(67217/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 7,[20, 295, 283, 21, 285, 296, 260],⟨areaIndex (4,5,7),true,(22061/125000)⟩⟩, .regular ⟨.polynomial 41,[23, 95, 273, 6, 307, 21, 17],⟨areaIndex (0,5,8),true,(178797/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[23, 285, 2, 19, 297, 22, 226],⟨areaIndex (1,4,7),true,(96157/500000)⟩⟩, .regular ⟨.polynomial 10,[269, 25, 6, 280, 7, 275, 229],⟨areaIndex (0,4,8),true,(134151/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[22, 289, 285, 4, 291, 3, 228],⟨areaIndex (4,7,9),true,(28561/200000)⟩⟩, .regular ⟨.polynomial 45,[7, 272, 301, 99, 22, 280, 229],⟨areaIndex (1,4,8),true,(81241/500000)⟩⟩,
   .regular ⟨.polynomial 14,[283, 117, 26, 274, 116, 272, 22],⟨areaIndex (5,8,9),true,(172851/1000000)⟩⟩, .regular ⟨.polynomial 16,[313, 3, 282],⟨areaIndex (0,3,4),true,(320151/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[314, 6, 280],⟨areaIndex (0,3,5),true,(364797/1000000)⟩⟩, .regular ⟨.polynomial 46,[303, 3, 284],⟨areaIndex (1,3,4),true,(174241/500000)⟩⟩,
   .regular ⟨.polynomial 21,[295, 293, 9],⟨areaIndex (2,4,5),true,(45311/125000)⟩⟩, .regular ⟨.polynomial 24,[283, 279, 4],⟨areaIndex (3,5,9),true,(358851/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(358851/1000000)⟩, ⟨areaIndex (2,4,5),true,(45311/125000)⟩, ⟨areaIndex (1,3,4),true,(174241/500000)⟩,
   ⟨areaIndex (0,3,5),true,(364797/1000000)⟩, ⟨areaIndex (0,3,4),true,(320151/1000000)⟩, ⟨areaIndex (5,8,9),true,(172851/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(81241/500000)⟩, ⟨areaIndex (4,7,9),true,(28561/200000)⟩, ⟨areaIndex (0,4,8),true,(134151/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(96157/500000)⟩, ⟨areaIndex (0,5,8),true,(178797/1000000)⟩, ⟨areaIndex (4,5,7),true,(22061/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 26,[14],⟨areaIndex (1,2,5),true,(189483/500000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,3,4),false,(79689/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[276, 286, 12, 320, 226, 309, 23],⟨areaIndex (1,7,8),true,(6583/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[275, 118, 310, 29, 331, 20, 7],⟨areaIndex (0,4,7),true,(35943/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[275, 301, 13, 30, 17, 127, 282],⟨areaIndex (7,8,9),true,(12781/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[275, 24, 308, 312, 25, 323, 20],⟨areaIndex (0,7,8),true,(33611/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[242, 290, 24, 306, 336, 335, 333],⟨areaIndex (0,1,8),true,(122923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[102, 18, 302, 304, 306, 293, 7],⟨areaIndex (3,7,9),true,(3999/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[273, 286, 288, 295, 130, 9, 301],⟨areaIndex (2,5,8),true,(173417/500000)⟩⟩, .regular ⟨.polynomial 30,[331, 5, 306],⟨areaIndex (0,2,4),true,(73143/200000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 323, 17],⟨areaIndex (0,4,9),true,(2597/6250)⟩⟩, .regular ⟨.polynomial 33,[5, 324, 6],⟨areaIndex (0,8,9),true,(177627/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(177627/500000)⟩, ⟨areaIndex (0,4,9),true,(2597/6250)⟩, ⟨areaIndex (0,2,4),true,(73143/200000)⟩,
   ⟨areaIndex (2,5,8),true,(173417/500000)⟩, ⟨areaIndex (3,7,9),true,(3999/25000)⟩, ⟨areaIndex (0,1,8),true,(122923/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(33611/250000)⟩, ⟨areaIndex (7,8,9),true,(12781/100000)⟩, ⟨areaIndex (0,4,7),true,(35943/200000)⟩,
   ⟨areaIndex (1,7,8),true,(6583/62500)⟩, ⟨areaIndex (2,3,4),false,(79689/125000)⟩, ⟨areaIndex (1,2,5),true,(189483/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 35,[9, 315, 7],⟨areaIndex (1,8,9),true,(163069/500000)⟩⟩, .regular ⟨.polynomial 7,[14, 320, 308, 15, 310, 321, 285],⟨areaIndex (4,5,7),true,(176489/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 120, 298, 4, 332, 15, 12],⟨areaIndex (0,5,8),true,(178821/1000000)⟩⟩, .regular ⟨.polynomial 42,[17, 310, 27, 14, 322, 16, 251],⟨areaIndex (1,4,7),true,(38463/200000)⟩⟩,
   .regular ⟨.polynomial 10,[294, 19, 4, 305, 5, 300, 254],⟨areaIndex (0,4,8),true,(134167/1000000)⟩⟩, .regular ⟨.polynomial 11,[17, 314, 310, 29, 316, 3, 253],⟨areaIndex (4,7,9),true,(71403/500000)⟩⟩,
   .regular ⟨.polynomial 14,[307, 141, 19, 298, 140, 296, 16],⟨areaIndex (5,8,9),true,(86427/500000)⟩⟩, .regular ⟨.polynomial 16,[337, 2, 306],⟨areaIndex (0,3,4),true,(320167/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[338, 5, 304],⟨areaIndex (0,3,5),true,(364821/1000000)⟩⟩, .regular ⟨.polynomial 21,[318, 316, 7],⟨areaIndex (2,4,5),true,(362489/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[306, 302, 3],⟨areaIndex (3,5,9),true,(179427/500000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (2,3,4),false,(637511/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(637511/1000000)⟩, ⟨areaIndex (3,5,9),true,(179427/500000)⟩, ⟨areaIndex (2,4,5),true,(362489/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(364821/1000000)⟩, ⟨areaIndex (0,3,4),true,(320167/1000000)⟩, ⟨areaIndex (5,8,9),true,(86427/500000)⟩,
   ⟨areaIndex (4,7,9),true,(71403/500000)⟩, ⟨areaIndex (0,4,8),true,(134167/1000000)⟩, ⟨areaIndex (1,4,7),true,(38463/200000)⟩,
   ⟨areaIndex (0,5,8),true,(178821/1000000)⟩, ⟨areaIndex (4,5,7),true,(176489/1000000)⟩, ⟨areaIndex (1,8,9),true,(163069/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[296, 139, 331, 50, 352, 14, 4],⟨areaIndex (0,4,7),true,(4493/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[296, 322, 9, 51, 12, 148, 303],⟨areaIndex (7,8,9),true,(127811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[296, 18, 329, 333, 19, 344, 14],⟨areaIndex (0,7,8),true,(67223/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[122, 13, 322, 324, 326, 313, 4],⟨areaIndex (3,7,9),true,(159961/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[350, 3, 325],⟨areaIndex (0,2,4),true,(9143/25000)⟩⟩, .regular ⟨.polynomial 32,[4, 342, 11],⟨areaIndex (0,4,9),true,(207763/500000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 343, 4],⟨areaIndex (0,8,9),true,(355257/1000000)⟩⟩, .regular ⟨.polynomial 34,[338, 334, 3],⟨areaIndex (1,3,9),true,(345961/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 138, 316, 3, 350, 10, 8],⟨areaIndex (0,5,8),true,(178827/1000000)⟩⟩, .regular ⟨.polynomial 10,[311, 12, 2, 322, 3, 317, 271],⟨areaIndex (0,4,8),true,(134171/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[352, 0, 321],⟨areaIndex (0,3,4),true,(320171/1000000)⟩⟩, .regular ⟨.polynomial 43,[353, 2, 319],⟨areaIndex (0,3,5),true,(364827/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(364827/1000000)⟩, ⟨areaIndex (0,3,4),true,(320171/1000000)⟩, ⟨areaIndex (0,4,8),true,(134171/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(178827/1000000)⟩, ⟨areaIndex (1,3,9),true,(345961/1000000)⟩, ⟨areaIndex (0,8,9),true,(355257/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(207763/500000)⟩, ⟨areaIndex (0,2,4),true,(9143/25000)⟩, ⟨areaIndex (3,7,9),true,(159961/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(67223/500000)⟩, ⟨areaIndex (7,8,9),true,(127811/1000000)⟩, ⟨areaIndex (0,4,7),true,(4493/25000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[308, 151, 343, 62, 364, 7, 1],⟨areaIndex (0,4,7),true,(89861/500000)⟩⟩, .regular ⟨.polynomial 30,[359, 0, 334],⟨areaIndex (0,2,4),true,(182861/500000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 144, 322, 0, 356, 16, 14],⟨areaIndex (0,5,8),true,(44707/250000)⟩⟩, .regular ⟨.polynomial 43,[357, 0, 323],⟨areaIndex (0,3,5),true,(91207/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(91207/250000)⟩, ⟨areaIndex (0,5,8),true,(44707/250000)⟩, ⟨areaIndex (0,2,4),true,(182861/500000)⟩,
   ⟨areaIndex (0,4,7),true,(89861/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(91207/250000)⟩, ⟨areaIndex (1,2,3),true,(189483/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(345961/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(126859/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(173417/500000)⟩, ⟨areaIndex (2,7,8),true,(25467/250000)⟩, ⟨areaIndex (4,7,8),true,(24951/250000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmplStage0
