module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(162431/250000)), ((21139/200000),(201211/500000)), ((507027/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(135963/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(74563/100000)), ((212863/1000000),(136257/250000)), ((9187/31250),(907/1000)), ((95053/200000),(879663/1000000)), ((71/100),(1)), ((119863/1000000),(16451/31250))]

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
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,4,5),false,(379648460259/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(952846489/1000000000)⟩, ⟨areaIndex (2,3,4),false,(214245281/250000000)⟩, ⟨areaIndex (1,5,9),false,(5937163939/6250000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,4),false,(428696600697/500000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(47585531699/500000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(345982549/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(183189256673/500000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (379648460259/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (952846489/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (214245281/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (5937163939/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (183189256673/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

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

def relation9 : Relation := .six 3 5 0 4 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 4 7 2 3 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 8 1 3 5 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 8 2 3 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 8 9 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,2,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,5,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,2,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,4,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (0,8,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,2,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,3,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,8,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (2,3,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (3,4,7) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (3,5,7) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 4 0 1 3 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 4 0 3 5 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 5 1 3 4 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 4 8 1 2 3 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,3,5,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,2,4,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,2,4) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,2,8) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 3 5 1 2 4 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[39, 38, 14],⟨areaIndex (1,5,9),true,(281171/1000000)⟩⟩, .regular ⟨.polynomial 1,[37, 32, 36, 33, 3],⟨areaIndex (2,3,7),true,(59587/500000)⟩⟩,
   .regular ⟨.polynomial 2,[63, 22, 56, 37, 13],⟨areaIndex (2,3,8),true,(22409/200000)⟩⟩, .regular ⟨.polynomial 3,[47, 51, 27, 65, 45, 54, 13],⟨areaIndex (1,4,7),true,(21361/200000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 52, 25, 66, 46, 53, 14],⟨areaIndex (1,5,7),true,(137533/1000000)⟩⟩, .regular ⟨.polynomial 5,[65, 47, 37, 72, 64, 49, 13],⟨areaIndex (0,4,7),true,(106699/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[20, 73, 54, 49, 55, 48, 12],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩, .regular ⟨.polynomial 7,[40, 49, 38, 51, 39, 50, 15],⟨areaIndex (4,5,7),true,(82483/500000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 49, 36, 51, 38, 50, 16],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩, .regular ⟨.polynomial 9,[24, 65, 56, 34, 60, 29, 9],⟨areaIndex (0,4,8),true,(19123/200000)⟩⟩,
   .regular ⟨.polynomial 10,[29, 42, 39, 34, 44, 2, 13],⟨areaIndex (4,7,9),true,(5001/40000)⟩⟩, .regular ⟨.polynomial 11,[54, 26, 10, 34, 51, 27, 11],⟨areaIndex (1,4,8),true,(5329/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(5329/40000)⟩, ⟨areaIndex (4,7,9),true,(5001/40000)⟩, ⟨areaIndex (0,4,8),true,(19123/200000)⟩,
   ⟨areaIndex (5,7,8),true,(26213/200000)⟩, ⟨areaIndex (4,5,7),true,(82483/500000)⟩, ⟨areaIndex (0,5,7),true,(139553/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(106699/1000000)⟩, ⟨areaIndex (1,5,7),true,(137533/1000000)⟩, ⟨areaIndex (1,4,7),true,(21361/200000)⟩,
   ⟨areaIndex (2,3,8),true,(22409/200000)⟩, ⟨areaIndex (2,3,7),true,(59587/500000)⟩, ⟨areaIndex (1,5,9),true,(281171/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 27, 41, 35, 46, 28, 12],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 13,[38, 39, 46, 30, 48, 28, 17],⟨areaIndex (5,8,9),true,(57841/500000)⟩⟩,
   .regular ⟨.polynomial 14,[73, 8, 46],⟨areaIndex (0,2,4),true,(292699/1000000)⟩⟩, .regular ⟨.polynomial 15,[69, 5, 38],⟨areaIndex (0,3,4),true,(56323/200000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 64, 30],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩, .regular ⟨.polynomial 17,[63, 59, 15],⟨areaIndex (1,2,3),true,(152587/500000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 5, 41],⟨areaIndex (2,3,4),true,(16341/50000)⟩⟩, .regular ⟨.polynomial 19,[51, 50, 11],⟨areaIndex (2,4,5),true,(175483/500000)⟩⟩,
   .regular ⟨.polynomial 20,[51, 48, 11],⟨areaIndex (2,5,8),true,(63413/200000)⟩⟩, .regular ⟨.polynomial 21,[41, 39, 12],⟨areaIndex (3,5,7),true,(63413/200000)⟩⟩,
   .regular ⟨.polynomial 22,[42, 39, 8],⟨areaIndex (3,5,9),true,(150841/500000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(152587/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(152587/500000)⟩, ⟨areaIndex (3,5,9),true,(150841/500000)⟩, ⟨areaIndex (3,5,7),true,(63413/200000)⟩,
   ⟨areaIndex (2,5,8),true,(63413/200000)⟩, ⟨areaIndex (2,4,5),true,(175483/500000)⟩, ⟨areaIndex (2,3,4),true,(16341/50000)⟩,
   ⟨areaIndex (1,2,3),true,(152587/500000)⟩, ⟨areaIndex (0,5,9),true,(325553/1000000)⟩, ⟨areaIndex (0,3,4),true,(56323/200000)⟩,
   ⟨areaIndex (0,2,4),true,(292699/1000000)⟩, ⟨areaIndex (5,8,9),true,(57841/500000)⟩, ⟨areaIndex (2,4,8),true,(4871/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (2,4,5),false,(33659/50000)⟩⟩,
   .regular ⟨.polynomial 25,[6],⟨areaIndex (2,3,4),false,(324517/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[40, 59, 21, 86, 80, 61, 49],⟨areaIndex (3,7,9),true,(2667/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[39, 48, 78, 82, 92, 70, 23],⟨areaIndex (1,7,8),true,(19541/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[40, 49, 79, 83, 86, 63, 58],⟨areaIndex (2,8,9),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[40, 2, 78, 85, 98, 12, 75],⟨areaIndex (1,2,7),true,(29517/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[39, 29, 73, 0, 97, 16, 15],⟨areaIndex (0,4,7),true,(160683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[40, 30, 74, 1, 95, 90, 86],⟨areaIndex (0,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, true⟩,[41, 31, 75, 2, 9, 76],⟨areaIndex (1,5,7),true,(72001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[41, 66, 30, 3, 71, 4, 49],⟨areaIndex (7,8,9),true,(117999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[40, 49, 73, 1, 23, 51, 50],⟨areaIndex (4,7,8),true,(48469/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(48469/500000)⟩, ⟨areaIndex (7,8,9),true,(117999/1000000)⟩, ⟨areaIndex (1,5,7),true,(72001/500000)⟩,
   ⟨areaIndex (0,7,8),true,(4717/40000)⟩, ⟨areaIndex (0,4,7),true,(160683/1000000)⟩, ⟨areaIndex (1,2,7),true,(29517/250000)⟩,
   ⟨areaIndex (2,8,9),true,(112653/1000000)⟩, ⟨areaIndex (1,7,8),true,(19541/200000)⟩, ⟨areaIndex (3,7,9),true,(2667/20000)⟩,
   ⟨areaIndex (2,3,4),false,(324517/500000)⟩, ⟨areaIndex (2,4,5),false,(33659/50000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 14, 67, 34, 104, 103, 101],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 57, 16, 34, 105, 104, 102],⟨areaIndex (0,1,8),true,(60177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 30, 69, 70, 19, 73],⟨areaIndex (2,3,7),true,(70513/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 31, 70, 71, 14, 64],⟨areaIndex (3,5,7),false,(160887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 32, 71, 72, 74, 62, 17],⟨areaIndex (3,7,9),true,(5901/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[42, 56, 58, 64, 97, 93, 24],⟨areaIndex (0,5,8),true,(4659/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[43, 57, 59, 65, 77, 22, 71],⟨areaIndex (2,5,8),true,(5379/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[44, 58, 60, 66, 4, 75, 70],⟨areaIndex (2,7,8),true,(19887/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[45, 59, 61, 67, 22, 36, 58],⟨areaIndex (5,7,8),true,(132669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 63, 65, 80, 6],⟨areaIndex (2,3,8),true,(12067/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 64, 66, 80, 75, 73],⟨areaIndex (2,8,9),true,(119879/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 65],⟨areaIndex (2,3,5),true,(139857/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(139857/200000)⟩, ⟨areaIndex (2,8,9),true,(119879/1000000)⟩, ⟨areaIndex (2,3,8),true,(12067/100000)⟩,
   ⟨areaIndex (5,7,8),true,(132669/1000000)⟩, ⟨areaIndex (2,7,8),true,(19887/200000)⟩, ⟨areaIndex (2,5,8),true,(5379/15625)⟩,
   ⟨areaIndex (0,5,8),true,(4659/31250)⟩, ⟨areaIndex (3,7,9),true,(5901/40000)⟩, ⟨areaIndex (3,5,7),false,(160887/250000)⟩,
   ⟨areaIndex (2,3,7),true,(70513/500000)⟩, ⟨areaIndex (0,1,8),true,(60177/500000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[107, 16, 80],⟨areaIndex (0,2,4),true,(346683/1000000)⟩⟩, .regular ⟨.polynomial 28,[103, 7, 69],⟨areaIndex (0,3,5),true,(20943/62500)⟩⟩,
   .regular ⟨.polynomial 29,[18, 98, 39],⟨areaIndex (0,4,9),true,(94677/250000)⟩⟩, .regular ⟨.polynomial 30,[18, 99, 16],⟨areaIndex (0,8,9),true,(82231/250000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 94, 13],⟨areaIndex (1,2,3),true,(176047/500000)⟩⟩, .regular ⟨.polynomial 32,[95, 91, 12],⟨areaIndex (1,3,9),true,(13341/40000)⟩⟩,
   .regular ⟨.polynomial 33,[25, 92, 19],⟨areaIndex (1,8,9),true,(9647/31250)⟩⟩, .regular ⟨.polynomial 34,[9, 42, 78],⟨areaIndex (2,3,4),true,(67089/200000)⟩⟩,
   .regular ⟨.polynomial 35,[79, 74, 20],⟨areaIndex (3,4,7),true,(141469/500000)⟩⟩, .regular ⟨.polynomial 36,[77, 75, 12],⟨areaIndex (3,5,7),true,(318669/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 89, 10, 90, 32],⟨areaIndex (2,3,7),true,(35737/250000)⟩⟩, .regular ⟨.polynomial 37,[11, 81, 93, 84, 32],⟨areaIndex (3,5,9),true,(313927/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(313927/1000000)⟩, ⟨areaIndex (2,3,7),true,(35737/250000)⟩, ⟨areaIndex (3,5,7),true,(318669/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(141469/500000)⟩, ⟨areaIndex (2,3,4),true,(67089/200000)⟩, ⟨areaIndex (1,8,9),true,(9647/31250)⟩,
   ⟨areaIndex (1,3,9),true,(13341/40000)⟩, ⟨areaIndex (1,2,3),true,(176047/500000)⟩, ⟨areaIndex (0,8,9),true,(82231/250000)⟩,
   ⟨areaIndex (0,4,9),true,(94677/250000)⟩, ⟨areaIndex (0,3,5),true,(20943/62500)⟩, ⟨areaIndex (0,2,4),true,(346683/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[12, 78, 1, 80, 20],⟨areaIndex (2,3,8),true,(7607/62500)⟩⟩, .regular ⟨.polynomial 39,[37, 3, 104, 92, 36],⟨areaIndex (1,5,7),true,(42341/250000)⟩⟩,
   .regular ⟨.polynomial 7,[42, 104, 93, 106, 94, 105, 70],⟨areaIndex (4,5,7),true,(17461/100000)⟩⟩, .regular ⟨.polynomial 8,[94, 104, 19, 106, 20, 105, 71],⟨areaIndex (5,7,8),true,(14543/100000)⟩⟩,
   .regular ⟨.polynomial 40,[131, 96, 106, 15, 27, 8, 71],⟨areaIndex (0,3,7),true,(105757/1000000)⟩⟩, .regular ⟨.polynomial 41,[15, 52, 85, 16, 119, 45, 38],⟨areaIndex (0,5,8),true,(40709/250000)⟩⟩,
   .regular ⟨.polynomial 42,[110, 97, 9, 42, 108, 46, 41],⟨areaIndex (1,4,7),true,(166661/1000000)⟩⟩, .regular ⟨.polynomial 9,[82, 17, 15, 92, 16, 87, 67],⟨areaIndex (0,4,8),true,(23823/200000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 100, 97, 11, 102, 5, 43],⟨areaIndex (4,7,9),true,(68563/500000)⟩⟩, .regular ⟨.polynomial 43,[16, 85, 112, 56, 45, 92, 44],⟨areaIndex (1,4,8),true,(37191/250000)⟩⟩,
   .regular ⟨.polynomial 12,[22, 85, 99, 93, 104, 86, 70],⟨areaIndex (2,4,8),true,(61189/500000)⟩⟩, .regular ⟨.polynomial 13,[96, 24, 51, 88, 23, 86, 44],⟨areaIndex (5,8,9),true,(167667/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(167667/1000000)⟩, ⟨areaIndex (2,4,8),true,(61189/500000)⟩, ⟨areaIndex (1,4,8),true,(37191/250000)⟩,
   ⟨areaIndex (4,7,9),true,(68563/500000)⟩, ⟨areaIndex (0,4,8),true,(23823/200000)⟩, ⟨areaIndex (1,4,7),true,(166661/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(40709/250000)⟩, ⟨areaIndex (0,3,7),true,(105757/1000000)⟩, ⟨areaIndex (5,7,8),true,(14543/100000)⟩,
   ⟨areaIndex (4,5,7),true,(17461/100000)⟩, ⟨areaIndex (1,5,7),true,(42341/250000)⟩, ⟨areaIndex (2,3,8),true,(7607/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[126, 4, 95],⟨areaIndex (0,3,4),true,(61023/200000)⟩⟩, .regular ⟨.polynomial 44,[127, 7, 93],⟨areaIndex (0,3,5),true,(87209/250000)⟩⟩,
   .regular ⟨.polynomial 17,[43, 116, 15],⟨areaIndex (1,2,3),true,(11063/31250)⟩⟩, .regular ⟨.polynomial 18,[14, 4, 98],⟨areaIndex (2,3,4),true,(33709/100000)⟩⟩,
   .regular ⟨.polynomial 19,[108, 107, 13],⟨areaIndex (2,4,5),true,(36061/100000)⟩⟩, .regular ⟨.polynomial 21,[97, 95, 13],⟨areaIndex (3,5,7),true,(33143/100000)⟩⟩,
   .regular ⟨.polynomial 22,[98, 95, 6],⟨areaIndex (3,5,9),true,(353667/1000000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (1,2,5),true,(11063/31250)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(66291/100000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(63939/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[94, 105, 14, 136, 45, 124, 15],⟨areaIndex (1,7,8),true,(51083/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[93, 42, 131, 18, 151, 8, 128],⟨areaIndex (1,2,7),true,(61919/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(61919/500000)⟩, ⟨areaIndex (1,7,8),true,(51083/500000)⟩, ⟨areaIndex (2,3,4),false,(63939/100000)⟩,
   ⟨areaIndex (2,4,5),false,(66291/100000)⟩, ⟨areaIndex (1,2,5),true,(11063/31250)⟩, ⟨areaIndex (3,5,9),true,(353667/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(33143/100000)⟩, ⟨areaIndex (2,4,5),true,(36061/100000)⟩, ⟨areaIndex (2,3,4),true,(33709/100000)⟩,
   ⟨areaIndex (1,2,3),true,(11063/31250)⟩, ⟨areaIndex (0,3,5),true,(87209/250000)⟩, ⟨areaIndex (0,3,4),true,(61023/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[92, 25, 126, 0, 150, 35, 11],⟨areaIndex (0,4,7),true,(173573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[92, 117, 18, 1, 31, 119, 107],⟨areaIndex (3,7,9),true,(151517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[93, 118, 19, 2, 31, 39, 101],⟨areaIndex (7,8,9),true,(31157/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[93, 1, 125, 129, 49, 141, 35],⟨areaIndex (0,7,8),true,(16257/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[93, 102, 126, 26, 18, 104, 103],⟨areaIndex (4,7,8),true,(98459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[64, 11, 120, 30, 9, 132],⟨areaIndex (1,5,7),true,(38301/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[65, 110, 47, 29, 158, 157, 155],⟨areaIndex (0,1,8),true,(1227/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 28, 122, 123, 15, 43],⟨areaIndex (2,3,7),true,(145393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 29, 123, 124, 67, 117],⟨areaIndex (3,5,7),false,(319733/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 30, 124, 125, 127, 115, 14],⟨areaIndex (3,7,9),true,(155663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[95, 109, 111, 117, 46, 17, 123],⟨areaIndex (2,5,8),true,(21641/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[96, 110, 112, 118, 3, 127, 122],⟨areaIndex (2,7,8),true,(5001/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(5001/50000)⟩, ⟨areaIndex (2,5,8),true,(21641/62500)⟩, ⟨areaIndex (3,7,9),true,(155663/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(319733/500000)⟩, ⟨areaIndex (2,3,7),true,(145393/1000000)⟩, ⟨areaIndex (0,1,8),true,(1227/10000)⟩,
   ⟨areaIndex (1,5,7),true,(38301/200000)⟩, ⟨areaIndex (4,7,8),true,(98459/1000000)⟩, ⟨areaIndex (0,7,8),true,(16257/125000)⟩,
   ⟨areaIndex (7,8,9),true,(31157/250000)⟩, ⟨areaIndex (3,7,9),true,(151517/1000000)⟩, ⟨areaIndex (0,4,7),true,(173573/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 32, 114, 116, 48, 4],⟨areaIndex (2,3,8),true,(30711/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 33, 115, 117, 131, 126, 124],⟨areaIndex (2,8,9),true,(2401/20000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 116],⟨areaIndex (2,3,5),true,(69987/100000)⟩⟩, .regular ⟨.polynomial 27,[158, 14, 131],⟨areaIndex (0,2,4),true,(359573/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 148, 31],⟨areaIndex (0,4,9),true,(403699/1000000)⟩⟩, .regular ⟨.polynomial 30,[13, 149, 14],⟨areaIndex (0,8,9),true,(86921/250000)⟩⟩,
   .regular ⟨.polynomial 31,[18, 144, 10],⟨areaIndex (1,2,3),true,(362231/1000000)⟩⟩, .regular ⟨.polynomial 33,[20, 141, 16],⟨areaIndex (1,8,9),true,(159897/500000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 33, 127],⟨areaIndex (2,3,4),true,(169111/500000)⟩⟩, .regular ⟨.polynomial 35,[128, 123, 16],⟨areaIndex (3,4,7),true,(284459/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[1, 137, 7, 138, 25],⟨areaIndex (2,3,7),true,(72817/500000)⟩⟩, .regular ⟨.polynomial 38,[8, 125, 0, 127, 14],⟨areaIndex (2,3,8),true,(30741/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(30741/250000)⟩, ⟨areaIndex (2,3,7),true,(72817/500000)⟩, ⟨areaIndex (3,4,7),true,(284459/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(169111/500000)⟩, ⟨areaIndex (1,8,9),true,(159897/500000)⟩, ⟨areaIndex (1,2,3),true,(362231/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(86921/250000)⟩, ⟨areaIndex (0,4,9),true,(403699/1000000)⟩, ⟨areaIndex (0,2,4),true,(359573/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(69987/100000)⟩, ⟨areaIndex (2,8,9),true,(2401/20000)⟩, ⟨areaIndex (2,3,8),true,(30711/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 7,[31, 150, 139, 152, 140, 151, 116],⟨areaIndex (4,5,7),true,(175903/1000000)⟩⟩, .regular ⟨.polynomial 8,[140, 150, 13, 152, 14, 151, 117],⟨areaIndex (5,7,8),true,(4569/31250)⟩⟩,
   .regular ⟨.polynomial 41,[36, 39, 130, 10, 164, 33, 28],⟨areaIndex (0,5,8),true,(171517/1000000)⟩⟩, .regular ⟨.polynomial 42,[155, 142, 5, 31, 153, 34, 86],⟨areaIndex (1,4,7),true,(183479/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[127, 38, 10, 137, 11, 132, 112],⟨areaIndex (0,4,8),true,(31421/250000)⟩⟩, .regular ⟨.polynomial 10,[34, 145, 142, 7, 147, 4, 88],⟨areaIndex (4,7,9),true,(141801/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 130, 157, 43, 34, 137, 89],⟨areaIndex (1,4,8),true,(77607/500000)⟩⟩, .regular ⟨.polynomial 12,[16, 130, 144, 138, 149, 131, 115],⟨areaIndex (2,4,8),true,(24489/200000)⟩⟩,
   .regular ⟨.polynomial 13,[141, 18, 39, 133, 17, 131, 34],⟨areaIndex (5,8,9),true,(171709/1000000)⟩⟩, .regular ⟨.polynomial 15,[171, 4, 140],⟨areaIndex (0,3,4),true,(77921/250000)⟩⟩,
   .regular ⟨.polynomial 44,[172, 7, 138],⟨areaIndex (0,3,5),true,(357517/1000000)⟩⟩, .regular ⟨.polynomial 17,[35, 161, 12],⟨areaIndex (1,2,3),true,(45309/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(45309/125000)⟩, ⟨areaIndex (0,3,5),true,(357517/1000000)⟩, ⟨areaIndex (0,3,4),true,(77921/250000)⟩,
   ⟨areaIndex (5,8,9),true,(171709/1000000)⟩, ⟨areaIndex (2,4,8),true,(24489/200000)⟩, ⟨areaIndex (1,4,8),true,(77607/500000)⟩,
   ⟨areaIndex (4,7,9),true,(141801/1000000)⟩, ⟨areaIndex (0,4,8),true,(31421/250000)⟩, ⟨areaIndex (1,4,7),true,(183479/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(171517/1000000)⟩, ⟨areaIndex (5,7,8),true,(4569/31250)⟩, ⟨areaIndex (4,5,7),true,(175903/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[36, 8, 152],⟨areaIndex (1,2,4),true,(400317/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 5, 144],⟨areaIndex (2,3,4),true,(338409/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[154, 153, 13],⟨areaIndex (2,4,5),true,(361903/1000000)⟩⟩, .regular ⟨.polynomial 21,[143, 141, 13],⟨areaIndex (3,5,7),true,(20763/62500)⟩⟩,
   .regular ⟨.polynomial 22,[144, 141, 7],⟨areaIndex (3,5,9),true,(357709/1000000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(45309/125000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(661591/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(638097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[139, 148, 17, 182, 91, 170, 38],⟨areaIndex (1,7,8),true,(1629/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[138, 15, 177, 44, 197, 8, 174],⟨areaIndex (1,2,7),true,(3921/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[138, 23, 172, 0, 196, 30, 12],⟨areaIndex (0,4,7),true,(176957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[138, 163, 19, 1, 27, 33, 146],⟨areaIndex (7,8,9),true,(126581/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(126581/1000000)⟩, ⟨areaIndex (0,4,7),true,(176957/1000000)⟩, ⟨areaIndex (1,2,7),true,(3921/31250)⟩,
   ⟨areaIndex (1,7,8),true,(1629/15625)⟩, ⟨areaIndex (2,3,4),false,(638097/1000000)⟩, ⟨areaIndex (2,4,5),false,(661591/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(45309/125000)⟩, ⟨areaIndex (3,5,9),true,(357709/1000000)⟩, ⟨areaIndex (3,5,7),true,(20763/62500)⟩,
   ⟨areaIndex (2,4,5),true,(361903/1000000)⟩, ⟨areaIndex (2,3,4),true,(338409/1000000)⟩, ⟨areaIndex (1,2,4),true,(400317/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[138, 38, 170, 174, 41, 186, 30],⟨areaIndex (0,7,8),true,(66607/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[138, 147, 171, 43, 18, 149, 148],⟨areaIndex (4,7,8),true,(9909/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[109, 10, 165, 27, 8, 177],⟨areaIndex (1,5,7),true,(97453/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[110, 155, 40, 27, 203, 202, 200],⟨areaIndex (0,1,8),true,(122873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 27, 167, 168, 14, 37],⟨areaIndex (2,3,7),true,(145951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 28, 168, 169, 112, 162],⟨areaIndex (3,5,7),false,(638933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 29, 169, 170, 172, 160, 13],⟨areaIndex (3,7,9),true,(39089/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[140, 154, 156, 162, 40, 16, 168],⟨areaIndex (2,5,8),true,(86627/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[141, 155, 157, 163, 3, 172, 167],⟨areaIndex (2,7,8),true,(20019/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 31, 159, 161, 42, 4],⟨areaIndex (2,3,8),true,(123113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 32, 160, 162, 176, 171, 169],⟨areaIndex (2,8,9),true,(120073/1000000)⟩⟩, .regular ⟨.polynomial 26,[2, 161],⟨areaIndex (2,3,5),true,(139989/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(139989/200000)⟩, ⟨areaIndex (2,8,9),true,(120073/1000000)⟩, ⟨areaIndex (2,3,8),true,(123113/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(20019/200000)⟩, ⟨areaIndex (2,5,8),true,(86627/250000)⟩, ⟨areaIndex (3,7,9),true,(39089/250000)⟩,
   ⟨areaIndex (3,5,7),false,(638933/1000000)⟩, ⟨areaIndex (2,3,7),true,(145951/1000000)⟩, ⟨areaIndex (0,1,8),true,(122873/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(97453/500000)⟩, ⟨areaIndex (4,7,8),true,(9909/100000)⟩, ⟨areaIndex (0,7,8),true,(66607/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 27,[203, 13, 176],⟨areaIndex (0,2,4),true,(362957/1000000)⟩⟩, .regular ⟨.polynomial 29,[14, 193, 31],⟨areaIndex (0,4,9),true,(205879/500000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 194, 14],⟨areaIndex (0,8,9),true,(70559/200000)⟩⟩, .regular ⟨.polynomial 46,[17, 35, 179],⟨areaIndex (1,2,4),true,(401951/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[18, 19, 7],⟨areaIndex (1,2,8),true,(329823/1000000)⟩⟩, .regular ⟨.polynomial 33,[20, 187, 17],⟨areaIndex (1,8,9),true,(323837/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 34, 173],⟨areaIndex (2,3,4),true,(169279/500000)⟩⟩, .regular ⟨.polynomial 35,[174, 169, 17],⟨areaIndex (3,4,7),true,(28509/100000)⟩⟩,
   .regular ⟨.polynomial 1,[1, 183, 8, 184, 25],⟨areaIndex (2,3,7),true,(72991/500000)⟩⟩, .regular ⟨.polynomial 38,[9, 171, 0, 173, 15],⟨areaIndex (2,3,8),true,(123129/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[31, 196, 185, 198, 186, 197, 162],⟨areaIndex (4,5,7),true,(44019/250000)⟩⟩, .regular ⟨.polynomial 8,[186, 196, 14, 198, 15, 197, 163],⟨areaIndex (5,7,8),true,(36577/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(36577/250000)⟩, ⟨areaIndex (4,5,7),true,(44019/250000)⟩, ⟨areaIndex (2,3,8),true,(123129/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(72991/500000)⟩, ⟨areaIndex (3,4,7),true,(28509/100000)⟩, ⟨areaIndex (2,3,4),true,(169279/500000)⟩,
   ⟨areaIndex (1,8,9),true,(323837/1000000)⟩, ⟨areaIndex (1,2,8),true,(329823/1000000)⟩, ⟨areaIndex (1,2,4),true,(401951/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(70559/200000)⟩, ⟨areaIndex (0,4,9),true,(205879/500000)⟩, ⟨areaIndex (0,2,4),true,(362957/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 41,[37, 40, 176, 11, 210, 33, 28],⟨areaIndex (0,5,8),true,(174249/1000000)⟩⟩, .regular ⟨.polynomial 42,[201, 188, 5, 31, 199, 34, 132],⟨areaIndex (1,4,7),true,(46629/250000)⟩⟩,
   .regular ⟨.polynomial 9,[173, 39, 11, 183, 12, 178, 158],⟨areaIndex (0,4,8),true,(6409/50000)⟩⟩, .regular ⟨.polynomial 48,[11, 179, 43, 202, 10, 184, 134],⟨areaIndex (1,4,8),true,(156851/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 192, 189, 8, 194, 5, 135],⟨areaIndex (4,7,9),true,(142427/1000000)⟩⟩, .regular ⟨.polynomial 12,[17, 176, 190, 184, 195, 177, 161],⟨areaIndex (2,4,8),true,(61227/500000)⟩⟩,
   .regular ⟨.polynomial 13,[187, 19, 39, 179, 18, 177, 34],⟨areaIndex (5,8,9),true,(8613/50000)⟩⟩, .regular ⟨.polynomial 15,[217, 4, 186],⟨areaIndex (0,3,4),true,(15709/50000)⟩⟩,
   .regular ⟨.polynomial 44,[218, 7, 184],⟨areaIndex (0,3,5),true,(360249/1000000)⟩⟩, .regular ⟨.polynomial 17,[35, 207, 12],⟨areaIndex (1,2,3),true,(182227/500000)⟩⟩,
   .regular ⟨.polynomial 45,[36, 8, 198],⟨areaIndex (1,2,4),true,(101247/250000)⟩⟩, .regular ⟨.polynomial 18,[13, 5, 190],⟨areaIndex (2,3,4),true,(338583/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(338583/1000000)⟩, ⟨areaIndex (1,2,4),true,(101247/250000)⟩, ⟨areaIndex (1,2,3),true,(182227/500000)⟩,
   ⟨areaIndex (0,3,5),true,(360249/1000000)⟩, ⟨areaIndex (0,3,4),true,(15709/50000)⟩, ⟨areaIndex (5,8,9),true,(8613/50000)⟩,
   ⟨areaIndex (2,4,8),true,(61227/500000)⟩, ⟨areaIndex (4,7,9),true,(142427/1000000)⟩, ⟨areaIndex (1,4,8),true,(156851/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(6409/50000)⟩, ⟨areaIndex (1,4,7),true,(46629/250000)⟩, ⟨areaIndex (0,5,8),true,(174249/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 19,[200, 199, 13],⟨areaIndex (2,4,5),true,(90519/250000)⟩⟩, .regular ⟨.polynomial 21,[189, 187, 13],⟨areaIndex (3,5,7),true,(83077/250000)⟩⟩,
   .regular ⟨.polynomial 22,[190, 187, 7],⟨areaIndex (3,5,9),true,(17913/50000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(182227/500000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(661417/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(159481/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[185, 194, 17, 228, 137, 216, 39],⟨areaIndex (1,7,8),true,(20923/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[184, 14, 223, 44, 243, 8, 220],⟨areaIndex (1,2,7),true,(62983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[184, 23, 218, 0, 242, 31, 12],⟨areaIndex (0,4,7),true,(178011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[184, 209, 19, 1, 27, 34, 192],⟨areaIndex (7,8,9),true,(127177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[184, 39, 216, 220, 42, 232, 31],⟨areaIndex (0,7,8),true,(133957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[184, 193, 217, 44, 19, 195, 194],⟨areaIndex (4,7,8),true,(99251/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(99251/1000000)⟩, ⟨areaIndex (0,7,8),true,(133957/1000000)⟩, ⟨areaIndex (7,8,9),true,(127177/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(178011/1000000)⟩, ⟨areaIndex (1,2,7),true,(62983/500000)⟩, ⟨areaIndex (1,7,8),true,(20923/200000)⟩,
   ⟨areaIndex (2,3,4),false,(159481/250000)⟩, ⟨areaIndex (2,4,5),false,(661417/1000000)⟩, ⟨areaIndex (1,2,5),true,(182227/500000)⟩,
   ⟨areaIndex (3,5,9),true,(17913/50000)⟩, ⟨areaIndex (3,5,7),true,(83077/250000)⟩, ⟨areaIndex (2,4,5),true,(90519/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[155, 10, 211, 27, 8, 223],⟨areaIndex (1,5,7),true,(24459/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[156, 201, 41, 27, 249, 248, 246],⟨areaIndex (0,1,8),true,(24579/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 27, 213, 214, 14, 38],⟨areaIndex (2,3,7),true,(18253/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 28, 214, 215, 158, 208],⟨areaIndex (3,5,7),false,(638863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 29, 215, 216, 218, 206, 13],⟨areaIndex (3,7,9),true,(3129/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[186, 200, 202, 208, 41, 16, 214],⟨areaIndex (2,5,8),true,(346541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[187, 201, 203, 209, 3, 218, 213],⟨areaIndex (2,7,8),true,(20021/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 31, 205, 207, 43, 4],⟨areaIndex (2,3,8),true,(30787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 32, 206, 208, 222, 217, 215],⟨areaIndex (2,8,9),true,(30019/250000)⟩⟩, .regular ⟨.polynomial 26,[2, 207],⟨areaIndex (2,3,5),true,(139991/200000)⟩⟩,
   .regular ⟨.polynomial 27,[249, 13, 222],⟨areaIndex (0,2,4),true,(364011/1000000)⟩⟩, .regular ⟨.polynomial 29,[14, 239, 30],⟨areaIndex (0,4,9),true,(206719/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(206719/500000)⟩, ⟨areaIndex (0,2,4),true,(364011/1000000)⟩, ⟨areaIndex (2,3,5),true,(139991/200000)⟩,
   ⟨areaIndex (2,8,9),true,(30019/250000)⟩, ⟨areaIndex (2,3,8),true,(30787/250000)⟩, ⟨areaIndex (2,7,8),true,(20021/200000)⟩,
   ⟨areaIndex (2,5,8),true,(346541/1000000)⟩, ⟨areaIndex (3,7,9),true,(3129/20000)⟩, ⟨areaIndex (3,5,7),false,(638863/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(18253/125000)⟩, ⟨areaIndex (0,1,8),true,(24579/200000)⟩, ⟨areaIndex (1,5,7),true,(24459/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 30,[13, 240, 14],⟨areaIndex (0,8,9),true,(177067/500000)⟩⟩, .regular ⟨.polynomial 46,[17, 35, 225],⟨areaIndex (1,2,4),true,(202741/500000)⟩⟩,
   .regular ⟨.polynomial 47,[18, 19, 7],⟨areaIndex (1,2,8),true,(165343/500000)⟩⟩, .regular ⟨.polynomial 33,[20, 233, 17],⟨areaIndex (1,8,9),true,(40599/125000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 34, 219],⟨areaIndex (2,3,4),true,(169301/500000)⟩⟩, .regular ⟨.polynomial 35,[220, 215, 17],⟨areaIndex (3,4,7),true,(285251/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[1, 229, 8, 230, 25],⟨areaIndex (2,3,7),true,(36507/250000)⟩⟩, .regular ⟨.polynomial 38,[9, 217, 0, 219, 15],⟨areaIndex (2,3,8),true,(2463/20000)⟩⟩,
   .regular ⟨.polynomial 7,[31, 242, 231, 244, 232, 243, 208],⟨areaIndex (4,5,7),true,(176099/1000000)⟩⟩, .regular ⟨.polynomial 8,[232, 242, 14, 244, 15, 243, 209],⟨areaIndex (5,7,8),true,(146321/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[37, 40, 222, 11, 256, 33, 28],⟨areaIndex (0,5,8),true,(35001/200000)⟩⟩, .regular ⟨.polynomial 42,[247, 234, 5, 31, 245, 34, 178],⟨areaIndex (1,4,7),true,(187221/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(187221/1000000)⟩, ⟨areaIndex (0,5,8),true,(35001/200000)⟩, ⟨areaIndex (5,7,8),true,(146321/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(176099/1000000)⟩, ⟨areaIndex (2,3,8),true,(2463/20000)⟩, ⟨areaIndex (2,3,7),true,(36507/250000)⟩,
   ⟨areaIndex (3,4,7),true,(285251/1000000)⟩, ⟨areaIndex (2,3,4),true,(169301/500000)⟩, ⟨areaIndex (1,8,9),true,(40599/125000)⟩,
   ⟨areaIndex (1,2,8),true,(165343/500000)⟩, ⟨areaIndex (1,2,4),true,(202741/500000)⟩, ⟨areaIndex (0,8,9),true,(177067/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 9,[219, 39, 11, 229, 12, 224, 204],⟨areaIndex (0,4,8),true,(128837/1000000)⟩⟩, .regular ⟨.polynomial 48,[11, 225, 43, 248, 10, 230, 180],⟨areaIndex (1,4,8),true,(157307/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 238, 235, 8, 240, 5, 181],⟨areaIndex (4,7,9),true,(17817/125000)⟩⟩, .regular ⟨.polynomial 12,[17, 222, 236, 230, 241, 223, 207],⟨areaIndex (2,4,8),true,(24491/200000)⟩⟩,
   .regular ⟨.polynomial 13,[233, 19, 39, 225, 18, 223, 34],⟨areaIndex (5,8,9),true,(172333/1000000)⟩⟩, .regular ⟨.polynomial 15,[263, 4, 232],⟨areaIndex (0,3,4),true,(314837/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[264, 7, 230],⟨areaIndex (0,3,5),true,(72201/200000)⟩⟩, .regular ⟨.polynomial 17,[35, 253, 12],⟨areaIndex (1,2,3),true,(182497/500000)⟩⟩,
   .regular ⟨.polynomial 45,[36, 8, 244],⟨areaIndex (1,2,4),true,(406187/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 5, 236],⟨areaIndex (2,3,4),true,(67721/200000)⟩⟩,
   .regular ⟨.polynomial 19,[246, 245, 13],⟨areaIndex (2,4,5),true,(362099/1000000)⟩⟩, .regular ⟨.polynomial 21,[235, 233, 13],⟨areaIndex (3,5,7),true,(332321/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(332321/1000000)⟩, ⟨areaIndex (2,4,5),true,(362099/1000000)⟩, ⟨areaIndex (2,3,4),true,(67721/200000)⟩,
   ⟨areaIndex (1,2,4),true,(406187/1000000)⟩, ⟨areaIndex (1,2,3),true,(182497/500000)⟩, ⟨areaIndex (0,3,5),true,(72201/200000)⟩,
   ⟨areaIndex (0,3,4),true,(314837/1000000)⟩, ⟨areaIndex (5,8,9),true,(172333/1000000)⟩, ⟨areaIndex (2,4,8),true,(24491/200000)⟩,
   ⟨areaIndex (4,7,9),true,(17817/125000)⟩, ⟨areaIndex (1,4,8),true,(157307/1000000)⟩, ⟨areaIndex (0,4,8),true,(128837/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 22,[236, 233, 7],⟨areaIndex (3,5,9),true,(358333/1000000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(182497/500000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(132279/200000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(637901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[231, 240, 17, 274, 183, 262, 39],⟨areaIndex (1,7,8),true,(13087/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[230, 14, 269, 44, 289, 8, 266],⟨areaIndex (1,2,7),true,(126093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[230, 23, 264, 0, 288, 31, 12],⟨areaIndex (0,4,7),true,(178309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[230, 255, 19, 1, 27, 34, 238],⟨areaIndex (7,8,9),true,(31829/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[230, 39, 262, 266, 42, 278, 31],⟨areaIndex (0,7,8),true,(134143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[230, 239, 263, 44, 19, 241, 240],⟨areaIndex (4,7,8),true,(19859/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[201, 10, 257, 27, 8, 269],⟨areaIndex (1,5,7),true,(1567/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[202, 247, 41, 27, 295, 294, 292],⟨areaIndex (0,1,8),true,(122897/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(122897/1000000)⟩, ⟨areaIndex (1,5,7),true,(1567/8000)⟩, ⟨areaIndex (4,7,8),true,(19859/200000)⟩,
   ⟨areaIndex (0,7,8),true,(134143/1000000)⟩, ⟨areaIndex (7,8,9),true,(31829/250000)⟩, ⟨areaIndex (0,4,7),true,(178309/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(126093/1000000)⟩, ⟨areaIndex (1,7,8),true,(13087/125000)⟩, ⟨areaIndex (2,3,4),false,(637901/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(132279/200000)⟩, ⟨areaIndex (1,2,5),true,(182497/500000)⟩, ⟨areaIndex (3,5,9),true,(358333/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 27, 259, 260, 14, 38],⟨areaIndex (2,3,7),true,(146033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 28, 260, 261, 204, 254],⟨areaIndex (3,5,7),false,(319427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 29, 261, 262, 264, 252, 13],⟨areaIndex (3,7,9),true,(78231/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[232, 246, 248, 254, 41, 16, 260],⟨areaIndex (2,5,8),true,(173273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[233, 247, 249, 255, 3, 264, 259],⟨areaIndex (2,7,8),true,(50053/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 31, 251, 253, 43, 4],⟨areaIndex (2,3,8),true,(123153/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 252],⟨areaIndex (2,3,5),true,(174989/250000)⟩⟩, .regular ⟨.polynomial 27,[294, 12, 267],⟨areaIndex (0,2,4),true,(364309/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 284, 29],⟨areaIndex (0,4,9),true,(82769/200000)⟩⟩, .regular ⟨.polynomial 30,[12, 285, 13],⟨areaIndex (0,8,9),true,(354459/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 34, 270],⟨areaIndex (1,2,4),true,(203157/500000)⟩⟩, .regular ⟨.polynomial 47,[17, 18, 6],⟨areaIndex (1,2,8),true,(66179/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(66179/200000)⟩, ⟨areaIndex (1,2,4),true,(203157/500000)⟩, ⟨areaIndex (0,8,9),true,(354459/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(82769/200000)⟩, ⟨areaIndex (0,2,4),true,(364309/1000000)⟩, ⟨areaIndex (2,3,5),true,(174989/250000)⟩,
   ⟨areaIndex (2,3,8),true,(123153/1000000)⟩, ⟨areaIndex (2,7,8),true,(50053/500000)⟩, ⟨areaIndex (2,5,8),true,(173273/500000)⟩,
   ⟨areaIndex (3,7,9),true,(78231/500000)⟩, ⟨areaIndex (3,5,7),false,(319427/500000)⟩, ⟨areaIndex (2,3,7),true,(146033/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 33,[19, 278, 16],⟨areaIndex (1,8,9),true,(81253/250000)⟩⟩, .regular ⟨.polynomial 34,[7, 33, 264],⟨areaIndex (2,3,4),true,(21163/62500)⟩⟩,
   .regular ⟨.polynomial 35,[265, 260, 16],⟨areaIndex (3,4,7),true,(57059/200000)⟩⟩, .regular ⟨.polynomial 1,[1, 274, 8, 275, 24],⟨areaIndex (2,3,7),true,(73017/500000)⟩⟩,
   .regular ⟨.polynomial 7,[29, 286, 275, 288, 276, 287, 252],⟨areaIndex (4,5,7),true,(88051/500000)⟩⟩, .regular ⟨.polynomial 8,[276, 286, 12, 288, 13, 287, 253],⟨areaIndex (5,7,8),true,(73161/500000)⟩⟩,
   .regular ⟨.polynomial 41,[35, 38, 266, 10, 300, 31, 26],⟨areaIndex (0,5,8),true,(43801/250000)⟩⟩, .regular ⟨.polynomial 42,[291, 278, 4, 29, 289, 32, 222],⟨areaIndex (1,4,7),true,(187411/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[263, 37, 10, 273, 11, 268, 248],⟨areaIndex (0,4,8),true,(129007/1000000)⟩⟩, .regular ⟨.polynomial 48,[10, 269, 41, 292, 9, 274, 224],⟨areaIndex (1,4,8),true,(31483/200000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 282, 279, 7, 284, 5, 225],⟨areaIndex (4,7,9),true,(142557/1000000)⟩⟩, .regular ⟨.polynomial 13,[276, 62, 36, 268, 16, 266, 31],⟨areaIndex (5,8,9),true,(172343/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(172343/1000000)⟩, ⟨areaIndex (4,7,9),true,(142557/1000000)⟩, ⟨areaIndex (1,4,8),true,(31483/200000)⟩,
   ⟨areaIndex (0,4,8),true,(129007/1000000)⟩, ⟨areaIndex (1,4,7),true,(187411/1000000)⟩, ⟨areaIndex (0,5,8),true,(43801/250000)⟩,
   ⟨areaIndex (5,7,8),true,(73161/500000)⟩, ⟨areaIndex (4,5,7),true,(88051/500000)⟩, ⟨areaIndex (2,3,7),true,(73017/500000)⟩,
   ⟨areaIndex (3,4,7),true,(57059/200000)⟩, ⟨areaIndex (2,3,4),true,(21163/62500)⟩, ⟨areaIndex (1,8,9),true,(81253/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 15,[306, 3, 275],⟨areaIndex (0,3,4),true,(315007/1000000)⟩⟩, .regular ⟨.polynomial 44,[307, 6, 273],⟨areaIndex (0,3,5),true,(90301/250000)⟩⟩,
   .regular ⟨.polynomial 17,[32, 296, 10],⟨areaIndex (1,2,3),true,(365127/1000000)⟩⟩, .regular ⟨.polynomial 45,[33, 7, 287],⟨areaIndex (1,2,4),true,(50813/125000)⟩⟩,
   .regular ⟨.polynomial 19,[288, 287, 11],⟨areaIndex (2,4,5),true,(181051/500000)⟩⟩, .regular ⟨.polynomial 21,[277, 275, 11],⟨areaIndex (3,5,7),true,(166161/500000)⟩⟩,
   .regular ⟨.polynomial 22,[278, 275, 6],⟨areaIndex (3,5,9),true,(358343/1000000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (1,2,5),true,(365127/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[18],⟨areaIndex (2,4,5),false,(41337/62500)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(318949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[273, 282, 15, 316, 225, 304, 35],⟨areaIndex (1,7,8),true,(52359/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[272, 12, 311, 40, 331, 7, 308],⟨areaIndex (1,2,7),true,(63063/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(63063/500000)⟩, ⟨areaIndex (1,7,8),true,(52359/500000)⟩, ⟨areaIndex (2,3,4),false,(318949/500000)⟩,
   ⟨areaIndex (2,4,5),false,(41337/62500)⟩, ⟨areaIndex (1,2,5),true,(365127/1000000)⟩, ⟨areaIndex (3,5,9),true,(358343/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(166161/500000)⟩, ⟨areaIndex (2,4,5),true,(181051/500000)⟩, ⟨areaIndex (1,2,4),true,(50813/125000)⟩,
   ⟨areaIndex (1,2,3),true,(365127/1000000)⟩, ⟨areaIndex (0,3,5),true,(90301/250000)⟩, ⟨areaIndex (0,3,4),true,(315007/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[272, 20, 306, 0, 330, 28, 11],⟨areaIndex (0,4,7),true,(17839/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[272, 297, 17, 1, 24, 76, 280],⟨areaIndex (7,8,9),true,(127349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[272, 35, 304, 308, 38, 320, 28],⟨areaIndex (0,7,8),true,(134187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[272, 281, 305, 40, 17, 283, 282],⟨areaIndex (4,7,8),true,(49653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[243, 10, 299, 24, 8, 311],⟨areaIndex (1,5,7),true,(48981/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[244, 289, 37, 35, 337, 336, 334],⟨areaIndex (0,1,8),true,(61449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 25, 301, 302, 28, 35],⟨areaIndex (2,3,7),true,(29207/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 26, 302, 303, 305, 293, 12],⟨areaIndex (3,7,9),true,(9779/62500)⟩⟩,
   .regular ⟨.polynomial 27,[331, 7, 304],⟨areaIndex (0,2,4),true,(36439/100000)⟩⟩, .regular ⟨.polynomial 29,[8, 321, 22],⟨areaIndex (0,4,9),true,(413947/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 322, 8],⟨areaIndex (0,8,9),true,(44317/125000)⟩⟩, .regular ⟨.polynomial 31,[11, 317, 4],⟨areaIndex (1,2,3),true,(365161/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(365161/1000000)⟩, ⟨areaIndex (0,8,9),true,(44317/125000)⟩, ⟨areaIndex (0,4,9),true,(413947/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(36439/100000)⟩, ⟨areaIndex (3,7,9),true,(9779/62500)⟩, ⟨areaIndex (2,3,7),true,(29207/200000)⟩,
   ⟨areaIndex (0,1,8),true,(61449/500000)⟩, ⟨areaIndex (1,5,7),true,(48981/250000)⟩, ⟨areaIndex (4,7,8),true,(49653/500000)⟩,
   ⟨areaIndex (0,7,8),true,(134187/1000000)⟩, ⟨areaIndex (7,8,9),true,(127349/1000000)⟩, ⟨areaIndex (0,4,7),true,(17839/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 46,[12, 28, 308],⟨areaIndex (1,2,4),true,(406537/1000000)⟩⟩, .regular ⟨.polynomial 47,[13, 14, 44],⟨areaIndex (1,2,8),true,(6619/20000)⟩⟩,
   .regular ⟨.polynomial 32,[320, 316, 6],⟨areaIndex (1,3,9),true,(5351/15625)⟩⟩, .regular ⟨.polynomial 33,[16, 317, 13],⟨areaIndex (1,8,9),true,(325067/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[303, 298, 12],⟨areaIndex (3,4,7),true,(142653/500000)⟩⟩, .regular ⟨.polynomial 7,[24, 323, 312, 325, 313, 324, 289],⟨areaIndex (4,5,7),true,(176103/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[28, 74, 302, 9, 336, 25, 20],⟨areaIndex (0,5,8),true,(35051/200000)⟩⟩, .regular ⟨.polynomial 42,[327, 314, 2, 23, 325, 26, 258],⟨areaIndex (1,4,7),true,(93729/500000)⟩⟩,
   .regular ⟨.polynomial 9,[299, 30, 9, 309, 10, 304, 284],⟨areaIndex (0,4,8),true,(2581/20000)⟩⟩, .regular ⟨.polynomial 48,[8, 305, 77, 328, 7, 310, 260],⟨areaIndex (1,4,8),true,(157443/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 318, 315, 5, 320, 4, 261],⟨areaIndex (4,7,9),true,(71281/500000)⟩⟩, .regular ⟨.polynomial 15,[341, 2, 310],⟨areaIndex (0,3,4),true,(6301/20000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(6301/20000)⟩, ⟨areaIndex (4,7,9),true,(71281/500000)⟩, ⟨areaIndex (1,4,8),true,(157443/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(2581/20000)⟩, ⟨areaIndex (1,4,7),true,(93729/500000)⟩, ⟨areaIndex (0,5,8),true,(35051/200000)⟩,
   ⟨areaIndex (4,5,7),true,(176103/1000000)⟩, ⟨areaIndex (3,4,7),true,(142653/500000)⟩, ⟨areaIndex (1,8,9),true,(325067/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(5351/15625)⟩, ⟨areaIndex (1,2,8),true,(6619/20000)⟩, ⟨areaIndex (1,2,4),true,(406537/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 44,[342, 5, 308],⟨areaIndex (0,3,5),true,(72251/200000)⟩⟩, .regular ⟨.polynomial 45,[25, 5, 321],⟨areaIndex (1,2,4),true,(50823/125000)⟩⟩,
   .regular ⟨.polynomial 19,[322, 321, 8],⟨areaIndex (2,4,5),true,(362103/1000000)⟩⟩, .regular ⟨.polynomial 23,[15],⟨areaIndex (1,2,5),true,(365161/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (2,3,4),false,(637897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[304, 313, 10, 347, 256, 335, 24],⟨areaIndex (1,7,8),true,(104723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[303, 7, 342, 29, 362, 4, 339],⟨areaIndex (1,2,7),true,(63067/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[303, 24, 337, 0, 361, 22, 7],⟨areaIndex (0,4,7),true,(178411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[303, 328, 12, 1, 16, 107, 311],⟨areaIndex (7,8,9),true,(63679/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[303, 25, 335, 339, 27, 351, 22],⟨areaIndex (0,7,8),true,(134197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[303, 312, 336, 29, 12, 314, 313],⟨areaIndex (4,7,8),true,(24827/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[274, 41, 330, 28, 7, 342],⟨areaIndex (1,5,7),true,(6123/31250)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(6123/31250)⟩, ⟨areaIndex (4,7,8),true,(24827/250000)⟩, ⟨areaIndex (0,7,8),true,(134197/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(63679/500000)⟩, ⟨areaIndex (0,4,7),true,(178411/1000000)⟩, ⟨areaIndex (1,2,7),true,(63067/500000)⟩,
   ⟨areaIndex (1,7,8),true,(104723/1000000)⟩, ⟨areaIndex (2,3,4),false,(637897/1000000)⟩, ⟨areaIndex (1,2,5),true,(365161/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(362103/1000000)⟩, ⟨areaIndex (1,2,4),true,(50823/125000)⟩, ⟨areaIndex (0,3,5),true,(72251/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 27,[359, 4, 332],⟨areaIndex (0,2,4),true,(364411/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 349, 14],⟨areaIndex (0,4,9),true,(413973/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 350, 5],⟨areaIndex (0,8,9),true,(70911/200000)⟩⟩, .regular ⟨.polynomial 46,[8, 19, 335],⟨areaIndex (1,2,4),true,(6353/15625)⟩⟩,
   .regular ⟨.polynomial 47,[9, 10, 71],⟨areaIndex (1,2,8),true,(330963/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 343, 8],⟨areaIndex (1,8,9),true,(325081/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[329, 324, 7],⟨areaIndex (3,4,7),true,(71327/250000)⟩⟩, .regular ⟨.polynomial 41,[18, 99, 327, 6, 361, 16, 14],⟨areaIndex (0,5,8),true,(43817/250000)⟩⟩,
   .regular ⟨.polynomial 42,[352, 339, 1, 16, 350, 17, 283],⟨areaIndex (1,4,7),true,(18747/100000)⟩⟩, .regular ⟨.polynomial 9,[324, 20, 6, 334, 7, 329, 309],⟨areaIndex (0,4,8),true,(129061/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 330, 102, 353, 5, 335, 285],⟨areaIndex (1,4,8),true,(3149/20000)⟩⟩, .regular ⟨.polynomial 15,[365, 1, 334],⟨areaIndex (0,3,4),true,(315061/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(315061/1000000)⟩, ⟨areaIndex (1,4,8),true,(3149/20000)⟩, ⟨areaIndex (0,4,8),true,(129061/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(18747/100000)⟩, ⟨areaIndex (0,5,8),true,(43817/250000)⟩, ⟨areaIndex (3,4,7),true,(71327/250000)⟩,
   ⟨areaIndex (1,8,9),true,(325081/1000000)⟩, ⟨areaIndex (1,2,8),true,(330963/1000000)⟩, ⟨areaIndex (1,2,4),true,(6353/15625)⟩,
   ⟨areaIndex (0,8,9),true,(70911/200000)⟩, ⟨areaIndex (0,4,9),true,(413973/1000000)⟩, ⟨areaIndex (0,2,4),true,(364411/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 44,[366, 4, 332],⟨areaIndex (0,3,5),true,(90317/250000)⟩⟩, .regular ⟨.polynomial 45,[18, 4, 345],⟨areaIndex (1,2,4),true,(101651/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[325, 334, 6, 368, 277, 356, 14],⟨areaIndex (1,7,8),true,(26181/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[324, 28, 363, 19, 383, 1, 360],⟨areaIndex (1,2,7),true,(126137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[324, 45, 358, 0, 382, 15, 4],⟨areaIndex (0,4,7),true,(178417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[324, 349, 8, 1, 11, 128, 332],⟨areaIndex (7,8,9),true,(398/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[324, 46, 356, 360, 48, 372, 15],⟨areaIndex (0,7,8),true,(671/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[324, 333, 357, 19, 8, 335, 334],⟨areaIndex (4,7,8),true,(99309/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[379, 3, 352],⟨areaIndex (0,2,4),true,(364417/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 369, 34],⟨areaIndex (0,4,9),true,(413979/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 370, 4],⟨areaIndex (0,8,9),true,(1108/3125)⟩⟩, .regular ⟨.polynomial 31,[7, 365, 52],⟨areaIndex (1,2,3),true,(91293/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(91293/250000)⟩, ⟨areaIndex (0,8,9),true,(1108/3125)⟩, ⟨areaIndex (0,4,9),true,(413979/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(364417/1000000)⟩, ⟨areaIndex (4,7,8),true,(99309/1000000)⟩, ⟨areaIndex (0,7,8),true,(671/5000)⟩,
   ⟨areaIndex (7,8,9),true,(398/3125)⟩, ⟨areaIndex (0,4,7),true,(178417/1000000)⟩, ⟨areaIndex (1,2,7),true,(126137/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(26181/250000)⟩, ⟨areaIndex (1,2,4),true,(101651/250000)⟩, ⟨areaIndex (0,3,5),true,(90317/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 35,[347, 342, 4],⟨areaIndex (3,4,7),true,(285309/1000000)⟩⟩, .regular ⟨.polynomial 41,[12, 117, 345, 4, 379, 34, 32],⟨areaIndex (0,5,8),true,(175271/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[341, 13, 3, 351, 4, 346, 326],⟨areaIndex (0,4,8),true,(16133/125000)⟩⟩, .regular ⟨.polynomial 15,[381, 0, 350],⟨areaIndex (0,3,4),true,(39383/125000)⟩⟩,
   .regular ⟨.polynomial 44,[382, 2, 348],⟨areaIndex (0,3,5),true,(361271/1000000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(91293/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[338, 59, 372, 14, 396, 9, 2],⟨areaIndex (0,4,7),true,(89209/500000)⟩⟩, .regular ⟨.polynomial 27,[390, 0, 363],⟨areaIndex (0,2,4),true,(182209/500000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 124, 352, 0, 386, 41, 39],⟨areaIndex (0,5,8),true,(21909/125000)⟩⟩, .regular ⟨.polynomial 42,[377, 364, 8, 3, 375, 42, 308],⟨areaIndex (1,4,7),true,(187473/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[388, 1, 354],⟨areaIndex (0,3,5),true,(45159/125000)⟩⟩, .regular ⟨.polynomial 45,[19, 1, 367],⟨areaIndex (1,2,4),true,(40661/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(40661/100000)⟩, ⟨areaIndex (0,3,5),true,(45159/125000)⟩, ⟨areaIndex (1,4,7),true,(187473/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(21909/125000)⟩, ⟨areaIndex (0,2,4),true,(182209/500000)⟩, ⟨areaIndex (0,4,7),true,(89209/500000)⟩,
   ⟨areaIndex (1,2,5),true,(91293/250000)⟩, ⟨areaIndex (0,3,5),true,(361271/1000000)⟩, ⟨areaIndex (0,3,4),true,(39383/125000)⟩,
   ⟨areaIndex (0,4,8),true,(16133/125000)⟩, ⟨areaIndex (0,5,8),true,(175271/1000000)⟩, ⟨areaIndex (3,4,7),true,(285309/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(45159/125000)⟩, ⟨areaIndex (1,2,3),true,(91293/250000)⟩, ⟨areaIndex (1,2,4),true,(40661/100000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,3,9),true,(5351/15625)⟩, ⟨areaIndex (1,7,8),true,(26181/250000)⟩,
   ⟨areaIndex (2,7,8),true,(50053/500000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmpStage0
