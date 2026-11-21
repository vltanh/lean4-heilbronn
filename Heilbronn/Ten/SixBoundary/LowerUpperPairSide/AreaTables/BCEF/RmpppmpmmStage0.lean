module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpppmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(57397/100000)), ((206651/500000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((11329/50000),(7533/10000)), ((119863/1000000),(667273/1000000)), ((30113/125000),(907/1000)), ((35959/100000),(907/1000)), ((593371/1000000),(1)), ((119863/1000000),(374243/500000))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(824953497/1000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(480781457/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(865697549/1000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,8),false,(351862487/500000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (824953497/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480781457/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865697549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 11]), ((-1),[1, 11])] (351862487/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 7 2 3 5 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 0 4 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 3 5 1 4 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 4 8 2 3 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,4,8,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def terms18 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-20164/15625),[(1,3,4)]), ((-20164/15625),[(1,4,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 1)
        (c := 2) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,3,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,8,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (1,2,4) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,2,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,8,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,4,5) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,5,8) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (3,4,9) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 4 1 3 5 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 4 1 3 7 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 2 4 1 5 7 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 2 7 1 3 5 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 8 9 2 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,3,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,5,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (3,5,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def terms40 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation42 : Relation := .fan (1,4,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,3,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,5,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,1,5,8,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,2,4,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,3,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hs,
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 38, 24],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 0,[7, 42, 25],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 43, 23],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 31, 24],⟨areaIndex (2,3,8),false,(589563/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[53, 44, 49, 48, 8],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 4,[49, 41, 47, 43, 4],⟨areaIndex (1,4,7),true,(25833/250000)⟩⟩,
   .regular ⟨.polynomial 5,[54, 38, 51, 39, 15],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 6,[2, 30, 51, 39, 10],⟨areaIndex (1,3,9),true,(26791/250000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 29, 49, 41, 13],⟨areaIndex (2,3,8),true,(205051/1000000)⟩⟩, .regular ⟨.polynomial 8,[57, 30, 52, 37, 11],⟨areaIndex (1,5,8),true,(5259/25000)⟩⟩,
   .regular ⟨.polynomial 9,[51, 26, 44, 34, 8],⟨areaIndex (3,8,9),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 10,[44, 47, 32, 58, 39, 53, 7],⟨areaIndex (1,5,7),true,(33631/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(33631/200000)⟩, ⟨areaIndex (3,8,9),true,(19871/200000)⟩, ⟨areaIndex (1,5,8),true,(5259/25000)⟩,
   ⟨areaIndex (2,3,8),true,(205051/1000000)⟩, ⟨areaIndex (1,3,9),true,(26791/250000)⟩, ⟨areaIndex (2,5,9),true,(52731/500000)⟩,
   ⟨areaIndex (1,4,7),true,(25833/250000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (2,3,8),false,(589563/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (1,4,8),false,(104461/200000)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[28, 71, 62, 37, 66, 33, 12],⟨areaIndex (0,4,8),true,(47179/500000)⟩⟩, .regular ⟨.polynomial 12,[29, 56, 47, 38, 50, 34, 13],⟨areaIndex (1,4,8),true,(70571/500000)⟩⟩,
   .regular ⟨.polynomial 13,[47, 30, 7, 38, 46, 33, 14],⟨areaIndex (2,4,8),true,(10061/100000)⟩⟩, .regular ⟨.polynomial 14,[72, 2, 39],⟨areaIndex (0,3,4),true,(140179/500000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 2, 40],⟨areaIndex (1,3,8),false,(660163/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 2, 41],⟨areaIndex (2,3,4),true,(398661/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[42, 7, 34],⟨areaIndex (3,4,9),true,(57071/200000)⟩⟩, .regular ⟨.polynomial 18,[14],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 19,[54],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(601339/1000000)⟩⟩, .regular ⟨.polynomial 20,[54],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(601339/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (3,4,9),true,(57071/200000)⟩,
   ⟨areaIndex (2,3,4),true,(398661/1000000)⟩, ⟨areaIndex (1,3,8),false,(660163/1000000)⟩, ⟨areaIndex (0,3,4),true,(140179/500000)⟩,
   ⟨areaIndex (2,4,8),true,(10061/100000)⟩, ⟨areaIndex (1,4,8),true,(70571/500000)⟩, ⟨areaIndex (0,4,8),true,(47179/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[38, 54, 79, 85, 74, 50, 40],⟨areaIndex (7,8,9),true,(113439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, true⟩,[38, 49, 12, 82, 36, 35],⟨areaIndex (0,8,9),false,(773371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[38, 47, 79, 83, 86, 58, 19],⟨areaIndex (2,8,9),true,(23579/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[1, 2, 78, 79, 91, 73, 72],⟨areaIndex (1,2,7),true,(115367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[36, 58, 22, 0, 62, 1, 44],⟨areaIndex (7,8,9),true,(115469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[36, 56, 65, 1, 68, 60, 48],⟨areaIndex (4,5,7),true,(59629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[36, 54, 16, 71, 92, 89, 86],⟨areaIndex (0,5,8),true,(24471/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[37, 55, 17, 72, 23, 12],⟨areaIndex (3,8,9),true,(100167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[37, 54, 20, 74, 77, 64, 25],⟨areaIndex (2,7,9),true,(9417/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[38, 54, 23, 74, 13, 12],⟨areaIndex (2,5,8),false,(69593/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[39, 55, 24, 75, 79, 66, 27],⟨areaIndex (2,8,9),true,(96511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[18, 55, 71, 77, 98, 19, 22],⟨areaIndex (0,4,7),true,(122157/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(122157/1000000)⟩, ⟨areaIndex (2,8,9),true,(96511/1000000)⟩, ⟨areaIndex (2,5,8),false,(69593/125000)⟩,
   ⟨areaIndex (2,7,9),true,(9417/100000)⟩, ⟨areaIndex (3,8,9),true,(100167/1000000)⟩, ⟨areaIndex (0,5,8),true,(24471/200000)⟩,
   ⟨areaIndex (4,5,7),true,(59629/500000)⟩, ⟨areaIndex (7,8,9),true,(115469/1000000)⟩, ⟨areaIndex (1,2,7),true,(115367/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(23579/250000)⟩, ⟨areaIndex (0,8,9),false,(773371/1000000)⟩, ⟨areaIndex (7,8,9),true,(113439/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[19, 56, 72, 78, 98, 95, 5],⟨areaIndex (0,5,7),true,(123337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[20, 57, 73, 79, 81, 23],⟨areaIndex (1,4,7),true,(2353/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[14, 62, 23, 29, 98, 49, 48],⟨areaIndex (0,8,9),false,(370819/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[15, 63, 24, 30, 48, 47],⟨areaIndex (1,2,8),false,(664377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[19, 61, 68, 31, 35, 45],⟨areaIndex (1,3,8),false,(143421/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[18, 11, 70, 71, 23, 74],⟨areaIndex (2,3,7),true,(33797/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[19, 12, 71, 72, 18, 20],⟨areaIndex (3,4,7),false,(545313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 61, 63, 67, 102, 99, 6],⟨areaIndex (0,5,8),true,(25979/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[45, 60, 12, 68, 20, 76],⟨areaIndex (2,3,8),false,(257651/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[46, 61, 13, 69, 3, 75, 12],⟨areaIndex (2,7,8),true,(103339/1000000)⟩⟩,
   .support 21 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [90, 47] ⟨areaIndex (1,4,9),true,(160391/500000)⟩, .regular ⟨.polynomial 22,[1, 67],⟨areaIndex (2,3,5),true,(703189/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(703189/1000000)⟩, ⟨areaIndex (1,4,9),true,(160391/500000)⟩, ⟨areaIndex (2,7,8),true,(103339/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(257651/500000)⟩, ⟨areaIndex (0,5,8),true,(25979/200000)⟩, ⟨areaIndex (3,4,7),false,(545313/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(33797/200000)⟩, ⟨areaIndex (1,3,8),false,(143421/250000)⟩, ⟨areaIndex (1,2,8),false,(664377/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(370819/500000)⟩, ⟨areaIndex (1,4,7),true,(2353/20000)⟩, ⟨areaIndex (0,5,7),true,(123337/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 23,[105, 4, 69],⟨areaIndex (0,3,5),true,(63179/200000)⟩⟩, .regular ⟨.polynomial 24,[101, 100, 20],⟨areaIndex (0,8,9),true,(301469/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 12, 80],⟨areaIndex (1,2,4),true,(326017/1000000)⟩⟩, .regular ⟨.polynomial 26,[23, 87, 5],⟨areaIndex (1,2,8),true,(155853/500000)⟩⟩,
   .regular ⟨.polynomial 27,[88, 87, 23],⟨areaIndex (1,8,9),true,(301469/1000000)⟩⟩, .regular ⟨.polynomial 28,[83, 82, 23],⟨areaIndex (2,4,5),true,(152629/500000)⟩⟩,
   .regular ⟨.polynomial 29,[83, 8, 69],⟨areaIndex (2,5,8),true,(289339/1000000)⟩⟩, .regular ⟨.polynomial 30,[79, 23, 71],⟨areaIndex (3,4,9),true,(286167/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 48, 101, 100, 60],⟨areaIndex (1,2,3),true,(27809/250000)⟩⟩, .regular ⟨.polynomial 4,[101, 93, 99, 43, 16],⟨areaIndex (1,4,7),true,(16923/125000)⟩⟩,
   .regular ⟨.polynomial 5,[38, 90, 103, 10, 67],⟨areaIndex (2,5,9),true,(10779/100000)⟩⟩, .regular ⟨.polynomial 6,[2, 3, 103, 91, 35],⟨areaIndex (1,3,9),true,(133667/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(133667/1000000)⟩, ⟨areaIndex (2,5,9),true,(10779/100000)⟩, ⟨areaIndex (1,4,7),true,(16923/125000)⟩,
   ⟨areaIndex (1,2,3),true,(27809/250000)⟩, ⟨areaIndex (3,4,9),true,(286167/1000000)⟩, ⟨areaIndex (2,5,8),true,(289339/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(152629/500000)⟩, ⟨areaIndex (1,8,9),true,(301469/1000000)⟩, ⟨areaIndex (1,2,8),true,(155853/500000)⟩,
   ⟨areaIndex (1,2,4),true,(326017/1000000)⟩, ⟨areaIndex (0,8,9),true,(301469/1000000)⟩, ⟨areaIndex (0,3,5),true,(63179/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 7,[3, 81, 101, 12, 65],⟨areaIndex (2,3,8),true,(26073/125000)⟩⟩, .regular ⟨.polynomial 9,[102, 77, 8, 85, 59],⟨areaIndex (3,8,9),true,(25839/250000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 98, 83, 34, 7, 104, 17],⟨areaIndex (1,5,7),true,(199949/1000000)⟩⟩, .regular ⟨.polynomial 31,[106, 48, 84, 12, 104, 9, 39],⟨areaIndex (1,5,8),true,(257017/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[106, 49, 100, 46, 105, 94, 72],⟨areaIndex (3,7,8),true,(46643/500000)⟩⟩, .regular ⟨.polynomial 33,[2, 50, 101, 11, 1, 95, 73],⟨areaIndex (5,7,8),true,(23331/250000)⟩⟩,
   .regular ⟨.polynomial 34,[109, 20, 87, 38, 107, 95, 63],⟨areaIndex (2,3,7),true,(35069/200000)⟩⟩, .regular ⟨.polynomial 12,[83, 110, 14, 92, 20, 88, 67],⟨areaIndex (1,4,8),true,(29677/200000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 84, 9, 92, 100, 87, 68],⟨areaIndex (2,4,8),true,(25477/250000)⟩⟩, .regular ⟨.polynomial 35,[94, 34, 15, 7, 21, 85, 45],⟨areaIndex (5,8,9),true,(14691/100000)⟩⟩,
   .regular ⟨.polynomial 36,[112, 106, 5],⟨areaIndex (1,3,8),true,(139643/500000)⟩⟩, .regular ⟨.polynomial 16,[10, 2, 95],⟨areaIndex (2,3,4),true,(100873/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(100873/250000)⟩, ⟨areaIndex (1,3,8),true,(139643/500000)⟩, ⟨areaIndex (5,8,9),true,(14691/100000)⟩,
   ⟨areaIndex (2,4,8),true,(25477/250000)⟩, ⟨areaIndex (1,4,8),true,(29677/200000)⟩, ⟨areaIndex (2,3,7),true,(35069/200000)⟩,
   ⟨areaIndex (5,7,8),true,(23331/250000)⟩, ⟨areaIndex (3,7,8),true,(46643/500000)⟩, ⟨areaIndex (1,5,8),true,(257017/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(199949/1000000)⟩, ⟨areaIndex (3,8,9),true,(25839/250000)⟩, ⟨areaIndex (2,3,8),true,(26073/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 37,[101, 26, 6],⟨areaIndex (2,5,8),true,(289663/1000000)⟩⟩, .regular ⟨.polynomial 38,[94, 8, 7],⟨areaIndex (3,5,7),true,(27961/100000)⟩⟩,
   .regular ⟨.polynomial 39,[95, 12, 4],⟨areaIndex (3,5,9),true,(171633/500000)⟩⟩, .support 40 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [23, 41] ⟨areaIndex (1,2,5),true,(142067/1000000)⟩,
   .support 41 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [24, 35] ⟨areaIndex (1,2,3),true,(27381/200000)⟩, .regular ⟨.polynomial 19,[29],⟨areaIndex (3,4,5),false,(296811/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6],⟨areaIndex (2,4,5),false,(149127/250000)⟩⟩, .regular ⟨.polynomial 20,[25],⟨areaIndex (2,3,4),false,(347371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[94, 110, 44, 141, 30, 45, 96],⟨areaIndex (7,8,9),true,(23283/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[42, 0, 132, 133, 145, 29, 126],⟨areaIndex (1,2,7),true,(4817/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[90, 112, 24, 0, 29, 47, 98],⟨areaIndex (7,8,9),true,(593/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[43, 37, 119, 1, 122, 29, 102],⟨areaIndex (4,5,7),true,(62343/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(62343/500000)⟩, ⟨areaIndex (7,8,9),true,(593/5000)⟩, ⟨areaIndex (1,2,7),true,(4817/40000)⟩,
   ⟨areaIndex (7,8,9),true,(23283/200000)⟩, ⟨areaIndex (2,3,4),false,(347371/500000)⟩, ⟨areaIndex (2,4,5),false,(149127/250000)⟩,
   ⟨areaIndex (3,4,5),false,(296811/1000000)⟩, ⟨areaIndex (1,2,3),true,(27381/200000)⟩, ⟨areaIndex (1,2,5),true,(142067/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(171633/500000)⟩, ⟨areaIndex (3,5,7),true,(27961/100000)⟩, ⟨areaIndex (2,5,8),true,(289663/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[90, 108, 16, 13, 146, 35, 140],⟨areaIndex (0,5,8),true,(129983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[90, 11, 22, 127, 130, 117, 26],⟨areaIndex (2,7,9),true,(94389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[91, 107, 22, 15, 91],⟨areaIndex (1,5,8),false,(123577/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[92, 108, 23, 16, 10, 39],⟨areaIndex (2,3,8),true,(211199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[93, 109, 24, 17, 133, 120, 29],⟨areaIndex (2,8,9),true,(97171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[94, 110, 25, 18, 29, 14],⟨areaIndex (3,8,9),true,(7/64)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[49, 25, 126, 132, 152, 41, 5],⟨areaIndex (0,5,7),true,(16891/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[50, 26, 127, 133, 135, 23],⟨areaIndex (1,4,7),true,(136559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[12, 116, 23, 4, 152, 103, 102],⟨areaIndex (0,8,9),false,(736229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[13, 117, 24, 5, 102, 101],⟨areaIndex (1,2,8),false,(66001/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[73, 115, 21, 6, 17, 99],⟨areaIndex (1,3,8),false,(558381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 11, 124, 125, 15, 17],⟨areaIndex (3,4,7),false,(524387/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(524387/1000000)⟩, ⟨areaIndex (1,3,8),false,(558381/1000000)⟩, ⟨areaIndex (1,2,8),false,(66001/100000)⟩,
   ⟨areaIndex (0,8,9),false,(736229/1000000)⟩, ⟨areaIndex (1,4,7),true,(136559/1000000)⟩, ⟨areaIndex (0,5,7),true,(16891/125000)⟩,
   ⟨areaIndex (3,8,9),true,(7/64)⟩, ⟨areaIndex (2,8,9),true,(97171/1000000)⟩, ⟨areaIndex (2,3,8),true,(211199/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(123577/200000)⟩, ⟨areaIndex (2,7,9),true,(94389/1000000)⟩, ⟨areaIndex (0,5,8),true,(129983/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 114, 31, 120, 47, 152, 5],⟨areaIndex (0,5,8),true,(140001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[98, 113, 7, 121, 17, 129],⟨areaIndex (2,3,8),false,(496081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[99, 114, 8, 122, 31, 128, 12],⟨areaIndex (2,7,8),true,(5211/50000)⟩⟩, .regular ⟨.polynomial 22,[0, 34],⟨areaIndex (2,3,5),true,(176089/250000)⟩⟩,
   .regular ⟨.polynomial 23,[157, 3, 121],⟨areaIndex (0,3,5),true,(326001/1000000)⟩⟩, .regular ⟨.polynomial 25,[19, 9, 131],⟨areaIndex (1,2,4),true,(10937/31250)⟩⟩,
   .regular ⟨.polynomial 26,[20, 138, 3],⟨areaIndex (1,2,8),true,(63529/200000)⟩⟩, .regular ⟨.polynomial 42,[11, 138, 120],⟨areaIndex (1,4,9),true,(322559/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[140, 139, 21],⟨areaIndex (1,8,9),true,(1523/5000)⟩⟩, .regular ⟨.polynomial 43,[17, 36, 129],⟨areaIndex (2,3,4),true,(406107/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[136, 135, 22],⟨areaIndex (2,4,5),true,(155343/500000)⟩⟩, .regular ⟨.polynomial 29,[136, 8, 41],⟨areaIndex (2,5,8),true,(18159/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(18159/62500)⟩, ⟨areaIndex (2,4,5),true,(155343/500000)⟩, ⟨areaIndex (2,3,4),true,(406107/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(1523/5000)⟩, ⟨areaIndex (1,4,9),true,(322559/1000000)⟩, ⟨areaIndex (1,2,8),true,(63529/200000)⟩,
   ⟨areaIndex (1,2,4),true,(10937/31250)⟩, ⟨areaIndex (0,3,5),true,(326001/1000000)⟩, ⟨areaIndex (2,3,5),true,(176089/250000)⟩,
   ⟨areaIndex (2,7,8),true,(5211/50000)⟩, ⟨areaIndex (2,3,8),false,(496081/1000000)⟩, ⟨areaIndex (0,5,8),true,(140001/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[132, 18, 124],⟨areaIndex (3,4,9),true,(2363/8000)⟩⟩, .regular ⟨.polynomial 44,[130, 19, 39],⟨areaIndex (3,5,9),true,(69857/200000)⟩⟩,
   .regular ⟨.polynomial 4,[154, 146, 152, 42, 15],⟨areaIndex (1,4,7),true,(140301/1000000)⟩⟩, .regular ⟨.polynomial 5,[35, 143, 156, 11, 120],⟨areaIndex (2,5,9),true,(4537/40000)⟩⟩,
   .regular ⟨.polynomial 6,[35, 3, 156, 144, 32],⟨areaIndex (1,3,9),true,(75553/500000)⟩⟩, .regular ⟨.polynomial 7,[36, 134, 42, 13, 118],⟨areaIndex (2,3,8),true,(26441/125000)⟩⟩,
   .regular ⟨.polynomial 45,[43, 4, 1, 135, 119],⟨areaIndex (3,8,9),true,(112711/1000000)⟩⟩, .regular ⟨.polynomial 10,[15, 151, 136, 33, 7, 157, 17],⟨areaIndex (1,5,7),true,(209089/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[159, 47, 137, 14, 45, 9, 36],⟨areaIndex (1,5,8),true,(34193/125000)⟩⟩, .regular ⟨.polynomial 32,[159, 48, 153, 11, 46, 147, 125],⟨areaIndex (3,7,8),true,(2949/31250)⟩⟩,
   .regular ⟨.polynomial 33,[2, 49, 154, 11, 1, 148, 126],⟨areaIndex (5,7,8),true,(9749/100000)⟩⟩, .regular ⟨.polynomial 34,[162, 20, 140, 37, 48, 148, 32],⟨areaIndex (2,3,7),true,(8861/50000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(8861/50000)⟩, ⟨areaIndex (5,7,8),true,(9749/100000)⟩, ⟨areaIndex (3,7,8),true,(2949/31250)⟩,
   ⟨areaIndex (1,5,8),true,(34193/125000)⟩, ⟨areaIndex (1,5,7),true,(209089/1000000)⟩, ⟨areaIndex (3,8,9),true,(112711/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(26441/125000)⟩, ⟨areaIndex (1,3,9),true,(75553/500000)⟩, ⟨areaIndex (2,5,9),true,(4537/40000)⟩,
   ⟨areaIndex (1,4,7),true,(140301/1000000)⟩, ⟨areaIndex (3,5,9),true,(69857/200000)⟩, ⟨areaIndex (3,4,9),true,(2363/8000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 12,[136, 163, 15, 145, 16, 141, 120],⟨areaIndex (1,4,8),true,(148939/1000000)⟩⟩, .regular ⟨.polynomial 13,[21, 137, 9, 145, 153, 140, 121],⟨areaIndex (2,4,8),true,(4107/40000)⟩⟩,
   .regular ⟨.polynomial 35,[147, 33, 15, 7, 22, 138, 42],⟨areaIndex (5,8,9),true,(78849/500000)⟩⟩, .regular ⟨.polynomial 46,[41, 12, 153],⟨areaIndex (1,2,4),true,(176863/500000)⟩⟩,
   .regular ⟨.polynomial 36,[166, 160, 6],⟨areaIndex (1,3,8),true,(17523/62500)⟩⟩, .regular ⟨.polynomial 16,[11, 3, 149],⟨areaIndex (2,3,4),true,(407203/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[155, 27, 7],⟨areaIndex (2,5,8),true,(29471/100000)⟩⟩, .regular ⟨.polynomial 38,[148, 9, 8],⟨areaIndex (3,5,7),true,(142429/500000)⟩⟩,
   .regular ⟨.polynomial 39,[149, 13, 5],⟨areaIndex (3,5,9),true,(363409/1000000)⟩⟩, .support 47 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 50] ⟨areaIndex (1,2,5),true,(147469/1000000)⟩,
   .support 41 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [27, 35] ⟨areaIndex (1,2,3),true,(28853/200000)⟩, .regular ⟨.polynomial 19,[31],⟨areaIndex (3,4,5),false,(73911/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(73911/250000)⟩, ⟨areaIndex (1,2,3),true,(28853/200000)⟩, ⟨areaIndex (1,2,5),true,(147469/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(363409/1000000)⟩, ⟨areaIndex (3,5,7),true,(142429/500000)⟩, ⟨areaIndex (2,5,8),true,(29471/100000)⟩,
   ⟨areaIndex (2,3,4),true,(407203/1000000)⟩, ⟨areaIndex (1,3,8),true,(17523/62500)⟩, ⟨areaIndex (1,2,4),true,(176863/500000)⟩,
   ⟨areaIndex (5,8,9),true,(78849/500000)⟩, ⟨areaIndex (2,4,8),true,(4107/40000)⟩, ⟨areaIndex (1,4,8),true,(148939/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 20,[6],⟨areaIndex (2,4,5),false,(592797/1000000)⟩⟩, .regular ⟨.polynomial 20,[26],⟨areaIndex (2,3,4),false,(344657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[41, 51, 185, 186, 198, 31, 179],⟨areaIndex (1,2,7),true,(121377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[143, 165, 24, 0, 30, 46, 151],⟨areaIndex (7,8,9),true,(119117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[42, 37, 172, 1, 175, 29, 155],⟨areaIndex (4,5,7),true,(62839/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[142, 9, 21, 179, 182, 169, 25],⟨areaIndex (2,7,9),true,(47459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[143, 159, 21, 13, 143],⟨areaIndex (1,5,8),false,(616803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[144, 160, 22, 14, 8, 39],⟨areaIndex (2,3,8),true,(212989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[145, 161, 23, 15, 185, 172, 28],⟨areaIndex (2,8,9),true,(98783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[146, 162, 24, 16, 28, 12],⟨areaIndex (3,8,9),true,(29273/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[47, 24, 178, 184, 204, 41, 45],⟨areaIndex (0,5,7),true,(27927/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[48, 25, 179, 185, 187, 22],⟨areaIndex (1,4,7),true,(140393/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(140393/1000000)⟩, ⟨areaIndex (0,5,7),true,(27927/200000)⟩, ⟨areaIndex (3,8,9),true,(29273/250000)⟩,
   ⟨areaIndex (2,8,9),true,(98783/1000000)⟩, ⟨areaIndex (2,3,8),true,(212989/1000000)⟩, ⟨areaIndex (1,5,8),false,(616803/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(47459/500000)⟩, ⟨areaIndex (4,5,7),true,(62839/500000)⟩, ⟨areaIndex (7,8,9),true,(119117/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(121377/1000000)⟩, ⟨areaIndex (2,3,4),false,(344657/500000)⟩, ⟨areaIndex (2,4,5),false,(592797/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[10, 168, 22, 4, 204, 155, 154],⟨areaIndex (0,8,9),false,(45937/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 169, 23, 5, 154, 153],⟨areaIndex (1,2,8),false,(659007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[12, 170, 24, 6, 22, 190],⟨areaIndex (1,4,8),true,(18887/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[126, 168, 20, 7, 16, 152],⟨areaIndex (1,3,8),false,(138029/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 11, 177, 178, 14, 16],⟨areaIndex (3,4,7),false,(129853/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 167, 31, 173, 48, 205, 6],⟨areaIndex (0,5,8),true,(35767/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[151, 166, 8, 174, 16, 182],⟨areaIndex (2,3,8),false,(123027/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[152, 167, 9, 175, 31, 181, 13],⟨areaIndex (2,7,8),true,(52271/500000)⟩⟩,
   .regular ⟨.polynomial 48,[188, 33],⟨areaIndex (1,3,5),true,(34867/50000)⟩⟩, .regular ⟨.polynomial 22,[1, 35],⟨areaIndex (2,3,5),true,(4411/6250)⟩⟩,
   .regular ⟨.polynomial 23,[211, 4, 175],⟨areaIndex (0,3,5),true,(82267/250000)⟩⟩, .regular ⟨.polynomial 25,[20, 11, 185],⟨areaIndex (1,2,4),true,(35477/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(35477/100000)⟩, ⟨areaIndex (0,3,5),true,(82267/250000)⟩, ⟨areaIndex (2,3,5),true,(4411/6250)⟩,
   ⟨areaIndex (1,3,5),true,(34867/50000)⟩, ⟨areaIndex (2,7,8),true,(52271/500000)⟩, ⟨areaIndex (2,3,8),false,(123027/250000)⟩,
   ⟨areaIndex (0,5,8),true,(35767/250000)⟩, ⟨areaIndex (3,4,7),false,(129853/250000)⟩, ⟨areaIndex (1,3,8),false,(138029/250000)⟩,
   ⟨areaIndex (1,4,8),true,(18887/125000)⟩, ⟨areaIndex (1,2,8),false,(659007/1000000)⟩, ⟨areaIndex (0,8,9),false,(45937/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[21, 192, 4],⟨areaIndex (1,2,8),true,(318919/1000000)⟩⟩, .regular ⟨.polynomial 27,[193, 192, 21],⟨areaIndex (1,8,9),true,(305117/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[18, 36, 182],⟨areaIndex (2,3,4),true,(51083/125000)⟩⟩, .regular ⟨.polynomial 28,[189, 188, 22],⟨areaIndex (2,4,5),true,(155839/500000)⟩⟩,
   .regular ⟨.polynomial 29,[189, 8, 41],⟨areaIndex (2,5,8),true,(36879/125000)⟩⟩, .regular ⟨.polynomial 30,[185, 19, 177],⟨areaIndex (3,4,9),true,(75773/250000)⟩⟩,
   .regular ⟨.polynomial 44,[183, 20, 39],⟨areaIndex (3,5,9),true,(36779/100000)⟩⟩, .regular ⟨.polynomial 4,[207, 199, 205, 16, 15],⟨areaIndex (1,4,7),true,(2847/20000)⟩⟩,
   .regular ⟨.polynomial 5,[34, 196, 209, 10, 173],⟨areaIndex (2,5,9),true,(114337/1000000)⟩⟩, .regular ⟨.polynomial 6,[34, 3, 209, 197, 31],⟨areaIndex (1,3,9),true,(31413/200000)⟩⟩,
   .regular ⟨.polynomial 7,[35, 187, 41, 12, 171],⟨areaIndex (2,3,8),true,(106693/500000)⟩⟩, .regular ⟨.polynomial 45,[42, 4, 1, 188, 172],⟨areaIndex (3,8,9),true,(29723/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(29723/250000)⟩, ⟨areaIndex (2,3,8),true,(106693/500000)⟩, ⟨areaIndex (1,3,9),true,(31413/200000)⟩,
   ⟨areaIndex (2,5,9),true,(114337/1000000)⟩, ⟨areaIndex (1,4,7),true,(2847/20000)⟩, ⟨areaIndex (3,5,9),true,(36779/100000)⟩,
   ⟨areaIndex (3,4,9),true,(75773/250000)⟩, ⟨areaIndex (2,5,8),true,(36879/125000)⟩, ⟨areaIndex (2,4,5),true,(155839/500000)⟩,
   ⟨areaIndex (2,3,4),true,(51083/125000)⟩, ⟨areaIndex (1,8,9),true,(305117/1000000)⟩, ⟨areaIndex (1,2,8),true,(318919/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 49,[12, 192, 212, 46, 34],⟨areaIndex (1,4,8),true,(151237/1000000)⟩⟩, .regular ⟨.polynomial 10,[15, 205, 190, 34, 8, 211, 18],⟨areaIndex (1,5,7),true,(21207/100000)⟩⟩,
   .regular ⟨.polynomial 31,[17, 48, 191, 14, 45, 10, 36],⟨areaIndex (1,5,8),true,(55701/200000)⟩⟩, .regular ⟨.polynomial 32,[213, 49, 207, 12, 46, 201, 179],⟨areaIndex (3,7,8),true,(5931/62500)⟩⟩,
   .regular ⟨.polynomial 33,[2, 50, 208, 12, 1, 202, 180],⟨areaIndex (5,7,8),true,(19761/200000)⟩⟩, .regular ⟨.polynomial 34,[20, 21, 194, 38, 48, 202, 34],⟨areaIndex (2,3,7),true,(89383/500000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 190, 9, 198, 206, 193, 174],⟨areaIndex (2,4,8),true,(12867/125000)⟩⟩, .regular ⟨.polynomial 35,[200, 34, 15, 7, 21, 191, 41],⟨areaIndex (5,8,9),true,(2536/15625)⟩⟩,
   .regular ⟨.polynomial 46,[41, 12, 206],⟨areaIndex (1,2,4),true,(356727/1000000)⟩⟩, .regular ⟨.polynomial 36,[219, 213, 5],⟨areaIndex (1,3,8),true,(4389/15625)⟩⟩,
   .regular ⟨.polynomial 16,[11, 3, 202],⟨areaIndex (2,3,4),true,(204661/500000)⟩⟩, .regular ⟨.polynomial 37,[208, 27, 6],⟨areaIndex (2,5,8),true,(296347/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(296347/1000000)⟩, ⟨areaIndex (2,3,4),true,(204661/500000)⟩, ⟨areaIndex (1,3,8),true,(4389/15625)⟩,
   ⟨areaIndex (1,2,4),true,(356727/1000000)⟩, ⟨areaIndex (5,8,9),true,(2536/15625)⟩, ⟨areaIndex (2,4,8),true,(12867/125000)⟩,
   ⟨areaIndex (2,3,7),true,(89383/500000)⟩, ⟨areaIndex (5,7,8),true,(19761/200000)⟩, ⟨areaIndex (3,7,8),true,(5931/62500)⟩,
   ⟨areaIndex (1,5,8),true,(55701/200000)⟩, ⟨areaIndex (1,5,7),true,(21207/100000)⟩, ⟨areaIndex (1,4,8),true,(151237/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[201, 8, 7],⟨areaIndex (3,5,7),true,(286701/1000000)⟩⟩, .regular ⟨.polynomial 39,[202, 13, 5],⟨areaIndex (3,5,9),true,(93549/250000)⟩⟩,
   .support 47 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 49] ⟨areaIndex (1,2,5),true,(75007/500000)⟩, .support 41 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [26, 35] ⟨areaIndex (1,2,3),true,(146797/1000000)⟩,
   .regular ⟨.polynomial 19,[30],⟨areaIndex (3,4,5),false,(1839/6250)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (2,4,5),false,(295339/500000)⟩⟩,
   .regular ⟨.polynomial 20,[26],⟨areaIndex (2,3,4),false,(344161/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[42, 51, 238, 239, 251, 30, 232],⟨areaIndex (1,2,7),true,(24317/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[196, 218, 24, 0, 30, 47, 204],⟨areaIndex (7,8,9),true,(59743/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[43, 37, 225, 1, 228, 29, 208],⟨areaIndex (4,5,7),true,(62937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[195, 9, 20, 232, 235, 222, 25],⟨areaIndex (2,7,9),true,(23751/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[196, 212, 20, 13, 196],⟨areaIndex (1,5,8),false,(24651/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(24651/40000)⟩, ⟨areaIndex (2,7,9),true,(23751/250000)⟩, ⟨areaIndex (4,5,7),true,(62937/500000)⟩,
   ⟨areaIndex (7,8,9),true,(59743/500000)⟩, ⟨areaIndex (1,2,7),true,(24317/200000)⟩, ⟨areaIndex (2,3,4),false,(344161/500000)⟩,
   ⟨areaIndex (2,4,5),false,(295339/500000)⟩, ⟨areaIndex (3,4,5),false,(1839/6250)⟩, ⟨areaIndex (1,2,3),true,(146797/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(75007/500000)⟩, ⟨areaIndex (3,5,9),true,(93549/250000)⟩, ⟨areaIndex (3,5,7),true,(286701/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[197, 213, 21, 14, 8, 38],⟨areaIndex (2,3,8),true,(107/500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[198, 214, 22, 15, 238, 225, 28],⟨areaIndex (2,8,9),true,(24763/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[199, 215, 23, 16, 28, 12],⟨areaIndex (3,8,9),true,(24181/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[47, 23, 231, 237, 257, 40, 45],⟨areaIndex (0,5,7),true,(141197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[48, 24, 232, 238, 240, 27],⟨areaIndex (1,4,7),true,(71187/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[10, 221, 22, 4, 257, 208, 207],⟨areaIndex (0,8,9),false,(183687/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 222, 23, 5, 207, 206],⟨areaIndex (1,2,8),false,(658807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[12, 223, 24, 6, 22, 243],⟨areaIndex (1,4,8),true,(75991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[179, 221, 20, 7, 16, 205],⟨areaIndex (1,3,8),false,(550069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 11, 230, 231, 14, 16],⟨areaIndex (3,4,7),false,(258951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 220, 30, 226, 47, 258, 6],⟨areaIndex (0,5,8),true,(28809/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[204, 219, 8, 227, 16, 235],⟨areaIndex (2,3,8),false,(245691/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(245691/500000)⟩, ⟨areaIndex (0,5,8),true,(28809/200000)⟩, ⟨areaIndex (3,4,7),false,(258951/500000)⟩,
   ⟨areaIndex (1,3,8),false,(550069/1000000)⟩, ⟨areaIndex (1,4,8),true,(75991/500000)⟩, ⟨areaIndex (1,2,8),false,(658807/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(183687/250000)⟩, ⟨areaIndex (1,4,7),true,(71187/500000)⟩, ⟨areaIndex (0,5,7),true,(141197/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(24181/200000)⟩, ⟨areaIndex (2,8,9),true,(24763/250000)⟩, ⟨areaIndex (2,3,8),true,(107/500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[205, 220, 9, 228, 30, 234, 13],⟨areaIndex (2,7,8),true,(104761/1000000)⟩⟩, .regular ⟨.polynomial 48,[241, 32],⟨areaIndex (1,3,5),true,(139731/200000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 34],⟨areaIndex (2,3,5),true,(706507/1000000)⟩⟩, .regular ⟨.polynomial 23,[264, 4, 228],⟨areaIndex (0,3,5),true,(66009/200000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 11, 238],⟨areaIndex (1,2,4),true,(356959/1000000)⟩⟩, .regular ⟨.polynomial 26,[21, 245, 4],⟨areaIndex (1,2,8),true,(159673/500000)⟩⟩,
   .regular ⟨.polynomial 27,[246, 245, 21],⟨areaIndex (1,8,9),true,(152743/500000)⟩⟩, .regular ⟨.polynomial 43,[18, 36, 235],⟨areaIndex (2,3,4),true,(25621/62500)⟩⟩,
   .regular ⟨.polynomial 28,[242, 241, 22],⟨areaIndex (2,4,5),true,(155937/500000)⟩⟩, .regular ⟨.polynomial 29,[242, 8, 40],⟨areaIndex (2,5,8),true,(148283/500000)⟩⟩,
   .regular ⟨.polynomial 30,[238, 19, 230],⟨areaIndex (3,4,9),true,(61381/200000)⟩⟩, .regular ⟨.polynomial 44,[236, 20, 39],⟨areaIndex (3,5,9),true,(376209/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(376209/1000000)⟩, ⟨areaIndex (3,4,9),true,(61381/200000)⟩, ⟨areaIndex (2,5,8),true,(148283/500000)⟩,
   ⟨areaIndex (2,4,5),true,(155937/500000)⟩, ⟨areaIndex (2,3,4),true,(25621/62500)⟩, ⟨areaIndex (1,8,9),true,(152743/500000)⟩,
   ⟨areaIndex (1,2,8),true,(159673/500000)⟩, ⟨areaIndex (1,2,4),true,(356959/1000000)⟩, ⟨areaIndex (0,3,5),true,(66009/200000)⟩,
   ⟨areaIndex (2,3,5),true,(706507/1000000)⟩, ⟨areaIndex (1,3,5),true,(139731/200000)⟩, ⟨areaIndex (2,7,8),true,(104761/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 4,[260, 252, 258, 16, 15],⟨areaIndex (1,4,7),true,(143029/1000000)⟩⟩, .regular ⟨.polynomial 5,[34, 249, 262, 10, 226],⟨areaIndex (2,5,9),true,(57389/500000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 3, 262, 250, 31],⟨areaIndex (1,3,9),true,(7961/50000)⟩⟩, .regular ⟨.polynomial 7,[35, 240, 41, 12, 224],⟨areaIndex (2,3,8),true,(53553/250000)⟩⟩,
   .regular ⟨.polynomial 45,[42, 4, 1, 241, 225],⟨areaIndex (3,8,9),true,(121679/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 245, 265, 46, 34],⟨areaIndex (1,4,8),true,(76007/500000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 258, 243, 34, 8, 264, 18],⟨areaIndex (1,5,7),true,(42571/200000)⟩⟩, .regular ⟨.polynomial 31,[17, 48, 244, 14, 45, 10, 36],⟨areaIndex (1,5,8),true,(139991/500000)⟩⟩,
   .regular ⟨.polynomial 32,[266, 49, 260, 12, 46, 254, 232],⟨areaIndex (3,7,8),true,(95143/1000000)⟩⟩, .regular ⟨.polynomial 33,[2, 50, 261, 12, 1, 255, 233],⟨areaIndex (5,7,8),true,(99181/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 21, 247, 38, 48, 255, 34],⟨areaIndex (2,3,7),true,(179501/1000000)⟩⟩, .regular ⟨.polynomial 13,[20, 243, 9, 251, 259, 246, 227],⟨areaIndex (2,4,8),true,(10307/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(10307/100000)⟩, ⟨areaIndex (2,3,7),true,(179501/1000000)⟩, ⟨areaIndex (5,7,8),true,(99181/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(95143/1000000)⟩, ⟨areaIndex (1,5,8),true,(139991/500000)⟩, ⟨areaIndex (1,5,7),true,(42571/200000)⟩,
   ⟨areaIndex (1,4,8),true,(76007/500000)⟩, ⟨areaIndex (3,8,9),true,(121679/1000000)⟩, ⟨areaIndex (2,3,8),true,(53553/250000)⟩,
   ⟨areaIndex (1,3,9),true,(7961/50000)⟩, ⟨areaIndex (2,5,9),true,(57389/500000)⟩, ⟨areaIndex (1,4,7),true,(143029/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 35,[253, 34, 15, 7, 21, 244, 41],⟨areaIndex (5,8,9),true,(163971/1000000)⟩⟩, .regular ⟨.polynomial 46,[41, 12, 259],⟨areaIndex (1,2,4),true,(178807/500000)⟩⟩,
   .regular ⟨.polynomial 36,[272, 266, 5],⟨areaIndex (1,3,8),true,(281143/1000000)⟩⟩, .regular ⟨.polynomial 16,[11, 3, 255],⟨areaIndex (2,3,4),true,(205141/500000)⟩⟩,
   .regular ⟨.polynomial 37,[261, 27, 6],⟨areaIndex (2,5,8),true,(148471/500000)⟩⟩, .regular ⟨.polynomial 38,[254, 8, 7],⟨areaIndex (3,5,7),true,(71831/250000)⟩⟩,
   .regular ⟨.polynomial 39,[255, 13, 5],⟨areaIndex (3,5,9),true,(7573/20000)⟩⟩, .support 47 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 49] ⟨areaIndex (1,2,5),true,(18891/125000)⟩,
   .support 41 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [26, 35] ⟨areaIndex (1,2,3),true,(147633/1000000)⟩, .regular ⟨.polynomial 19,[30],⟨areaIndex (3,4,5),false,(293493/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6],⟨areaIndex (2,4,5),false,(294859/500000)⟩⟩, .regular ⟨.polynomial 20,[26],⟨areaIndex (2,3,4),false,(344063/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(344063/500000)⟩, ⟨areaIndex (2,4,5),false,(294859/500000)⟩, ⟨areaIndex (3,4,5),false,(293493/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(147633/1000000)⟩, ⟨areaIndex (1,2,5),true,(18891/125000)⟩, ⟨areaIndex (3,5,9),true,(7573/20000)⟩,
   ⟨areaIndex (3,5,7),true,(71831/250000)⟩, ⟨areaIndex (2,5,8),true,(148471/500000)⟩, ⟨areaIndex (2,3,4),true,(205141/500000)⟩,
   ⟨areaIndex (1,3,8),true,(281143/1000000)⟩, ⟨areaIndex (1,2,4),true,(178807/500000)⟩, ⟨areaIndex (5,8,9),true,(163971/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[42, 51, 291, 292, 304, 30, 285],⟨areaIndex (1,2,7),true,(121649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[249, 271, 24, 0, 30, 47, 257],⟨areaIndex (7,8,9),true,(3737/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[43, 37, 278, 1, 281, 29, 261],⟨areaIndex (4,5,7),true,(25183/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[248, 9, 20, 285, 288, 275, 25],⟨areaIndex (2,7,9),true,(19009/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[249, 265, 20, 13, 249],⟨areaIndex (1,5,8),false,(154007/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[250, 266, 21, 14, 8, 38],⟨areaIndex (2,3,8),true,(214467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[251, 267, 22, 15, 291, 278, 28],⟨areaIndex (2,8,9),true,(99183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[252, 268, 23, 16, 28, 12],⟨areaIndex (3,8,9),true,(61233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[47, 23, 284, 290, 310, 40, 45],⟨areaIndex (0,5,7),true,(141707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[48, 24, 285, 291, 293, 27],⟨areaIndex (1,4,7),true,(28607/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[10, 274, 22, 4, 310, 261, 260],⟨areaIndex (0,8,9),false,(22959/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 275, 23, 5, 260, 259],⟨areaIndex (1,2,8),false,(329379/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(329379/500000)⟩, ⟨areaIndex (0,8,9),false,(22959/31250)⟩, ⟨areaIndex (1,4,7),true,(28607/200000)⟩,
   ⟨areaIndex (0,5,7),true,(141707/1000000)⟩, ⟨areaIndex (3,8,9),true,(61233/500000)⟩, ⟨areaIndex (2,8,9),true,(99183/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(214467/1000000)⟩, ⟨areaIndex (1,5,8),false,(154007/250000)⟩, ⟨areaIndex (2,7,9),true,(19009/200000)⟩,
   ⟨areaIndex (4,5,7),true,(25183/200000)⟩, ⟨areaIndex (7,8,9),true,(3737/31250)⟩, ⟨areaIndex (1,2,7),true,(121649/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[12, 276, 24, 6, 22, 296],⟨areaIndex (1,4,8),true,(152281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[232, 274, 20, 7, 16, 258],⟨areaIndex (1,3,8),false,(274667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 11, 283, 284, 14, 16],⟨areaIndex (3,4,7),false,(517373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 273, 30, 279, 47, 311, 6],⟨areaIndex (0,5,8),true,(28873/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[257, 272, 8, 280, 16, 288],⟨areaIndex (2,3,8),false,(245619/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[258, 273, 9, 281, 30, 287, 13],⟨areaIndex (2,7,8),true,(20973/200000)⟩⟩,
   .regular ⟨.polynomial 48,[294, 32],⟨areaIndex (1,3,5),true,(699031/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 34],⟨areaIndex (2,3,5),true,(353429/500000)⟩⟩,
   .regular ⟨.polynomial 23,[317, 4, 281],⟨areaIndex (0,3,5),true,(66073/200000)⟩⟩, .regular ⟨.polynomial 25,[20, 11, 291],⟨areaIndex (1,2,4),true,(89421/250000)⟩⟩,
   .regular ⟨.polynomial 26,[21, 298, 4],⟨areaIndex (1,2,8),true,(159757/500000)⟩⟩, .regular ⟨.polynomial 27,[299, 298, 21],⟨areaIndex (1,8,9),true,(19099/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(19099/62500)⟩, ⟨areaIndex (1,2,8),true,(159757/500000)⟩, ⟨areaIndex (1,2,4),true,(89421/250000)⟩,
   ⟨areaIndex (0,3,5),true,(66073/200000)⟩, ⟨areaIndex (2,3,5),true,(353429/500000)⟩, ⟨areaIndex (1,3,5),true,(699031/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(20973/200000)⟩, ⟨areaIndex (2,3,8),false,(245619/500000)⟩, ⟨areaIndex (0,5,8),true,(28873/200000)⟩,
   ⟨areaIndex (3,4,7),false,(517373/1000000)⟩, ⟨areaIndex (1,3,8),false,(274667/500000)⟩, ⟨areaIndex (1,4,8),true,(152281/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 43,[18, 36, 288],⟨areaIndex (2,3,4),true,(410537/1000000)⟩⟩, .regular ⟨.polynomial 28,[295, 294, 22],⟨areaIndex (2,4,5),true,(62383/200000)⟩⟩,
   .regular ⟨.polynomial 29,[295, 8, 40],⟨areaIndex (2,5,8),true,(148523/500000)⟩⟩, .regular ⟨.polynomial 30,[291, 19, 283],⟨areaIndex (3,4,9),true,(154233/500000)⟩⟩,
   .regular ⟨.polynomial 44,[289, 20, 39],⟨areaIndex (3,5,9),true,(379437/1000000)⟩⟩, .regular ⟨.polynomial 4,[313, 305, 311, 16, 15],⟨areaIndex (1,4,7),true,(143271/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[34, 302, 315, 10, 279],⟨areaIndex (2,5,9),true,(4599/40000)⟩⟩, .regular ⟨.polynomial 6,[34, 3, 315, 303, 31],⟨areaIndex (1,3,9),true,(159973/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[35, 293, 41, 12, 277],⟨areaIndex (2,3,8),true,(214567/1000000)⟩⟩, .regular ⟨.polynomial 45,[42, 4, 1, 294, 278],⟨areaIndex (3,8,9),true,(3069/25000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 298, 318, 46, 34],⟨areaIndex (1,4,8),true,(15229/100000)⟩⟩, .regular ⟨.polynomial 10,[15, 311, 296, 34, 8, 317, 18],⟨areaIndex (1,5,7),true,(106543/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(106543/500000)⟩, ⟨areaIndex (1,4,8),true,(15229/100000)⟩, ⟨areaIndex (3,8,9),true,(3069/25000)⟩,
   ⟨areaIndex (2,3,8),true,(214567/1000000)⟩, ⟨areaIndex (1,3,9),true,(159973/1000000)⟩, ⟨areaIndex (2,5,9),true,(4599/40000)⟩,
   ⟨areaIndex (1,4,7),true,(143271/1000000)⟩, ⟨areaIndex (3,5,9),true,(379437/1000000)⟩, ⟨areaIndex (3,4,9),true,(154233/500000)⟩,
   ⟨areaIndex (2,5,8),true,(148523/500000)⟩, ⟨areaIndex (2,4,5),true,(62383/200000)⟩, ⟨areaIndex (2,3,4),true,(410537/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 31,[17, 48, 297, 14, 45, 10, 36],⟨areaIndex (1,5,8),true,(280481/1000000)⟩⟩, .regular ⟨.polynomial 32,[319, 49, 313, 12, 46, 307, 285],⟨areaIndex (3,7,8),true,(95261/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 50, 314, 12, 1, 308, 286],⟨areaIndex (5,7,8),true,(99313/1000000)⟩⟩, .regular ⟨.polynomial 34,[20, 21, 300, 38, 48, 308, 34],⟨areaIndex (2,3,7),true,(89901/500000)⟩⟩,
   .regular ⟨.polynomial 13,[20, 296, 9, 304, 312, 299, 280],⟨areaIndex (2,4,8),true,(25783/250000)⟩⟩, .regular ⟨.polynomial 35,[306, 34, 15, 7, 21, 297, 41],⟨areaIndex (5,8,9),true,(164581/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[41, 12, 312],⟨areaIndex (1,2,4),true,(2237/6250)⟩⟩, .regular ⟨.polynomial 36,[325, 319, 5],⟨areaIndex (1,3,8),true,(281261/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 3, 308],⟨areaIndex (2,3,4),true,(410699/1000000)⟩⟩, .regular ⟨.polynomial 37,[314, 27, 6],⟨areaIndex (2,5,8),true,(148589/500000)⟩⟩,
   .regular ⟨.polynomial 38,[307, 8, 7],⟨areaIndex (3,5,7),true,(143787/500000)⟩⟩, .regular ⟨.polynomial 39,[308, 13, 5],⟨areaIndex (3,5,9),true,(380341/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(380341/1000000)⟩, ⟨areaIndex (3,5,7),true,(143787/500000)⟩, ⟨areaIndex (2,5,8),true,(148589/500000)⟩,
   ⟨areaIndex (2,3,4),true,(410699/1000000)⟩, ⟨areaIndex (1,3,8),true,(281261/1000000)⟩, ⟨areaIndex (1,2,4),true,(2237/6250)⟩,
   ⟨areaIndex (5,8,9),true,(164581/1000000)⟩, ⟨areaIndex (2,4,8),true,(25783/250000)⟩, ⟨areaIndex (2,3,7),true,(89901/500000)⟩,
   ⟨areaIndex (5,7,8),true,(99313/1000000)⟩, ⟨areaIndex (3,7,8),true,(95261/1000000)⟩, ⟨areaIndex (1,5,8),true,(280481/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.support 47 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 49] ⟨areaIndex (1,2,5),true,(151593/1000000)⟩, .support 41 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [26, 35] ⟨areaIndex (1,2,3),true,(7397/50000)⟩,
   .regular ⟨.polynomial 19,[30],⟨areaIndex (3,4,5),false,(146571/500000)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (2,4,5),false,(589301/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[26],⟨areaIndex (2,3,4),false,(137617/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[42, 51, 344, 345, 357, 30, 338],⟨areaIndex (1,2,7),true,(121673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[302, 324, 24, 0, 30, 47, 310],⟨areaIndex (7,8,9),true,(59811/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[43, 37, 331, 1, 334, 29, 314],⟨areaIndex (4,5,7),true,(62963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[301, 9, 20, 338, 341, 328, 25],⟨areaIndex (2,7,9),true,(95063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[302, 318, 20, 13, 302],⟨areaIndex (1,5,8),false,(61591/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[303, 319, 21, 14, 8, 38],⟨areaIndex (2,3,8),true,(5367/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[304, 320, 22, 15, 344, 331, 28],⟨areaIndex (2,8,9),true,(49621/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(49621/500000)⟩, ⟨areaIndex (2,3,8),true,(5367/25000)⟩, ⟨areaIndex (1,5,8),false,(61591/100000)⟩,
   ⟨areaIndex (2,7,9),true,(95063/1000000)⟩, ⟨areaIndex (4,5,7),true,(62963/500000)⟩, ⟨areaIndex (7,8,9),true,(59811/500000)⟩,
   ⟨areaIndex (1,2,7),true,(121673/1000000)⟩, ⟨areaIndex (2,3,4),false,(137617/200000)⟩, ⟨areaIndex (2,4,5),false,(589301/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(146571/500000)⟩, ⟨areaIndex (1,2,3),true,(7397/50000)⟩, ⟨areaIndex (1,2,5),true,(151593/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[305, 321, 23, 16, 28, 12],⟨areaIndex (3,8,9),true,(61531/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[47, 23, 337, 343, 363, 40, 45],⟨areaIndex (0,5,7),true,(3547/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[48, 24, 338, 344, 346, 27],⟨areaIndex (1,4,7),true,(143273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[10, 327, 22, 4, 363, 314, 313],⟨areaIndex (0,8,9),false,(734671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 328, 23, 5, 313, 312],⟨areaIndex (1,2,8),false,(658743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[12, 329, 24, 6, 22, 349],⟨areaIndex (1,4,8),true,(76197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[285, 327, 20, 7, 16, 311],⟨areaIndex (1,3,8),false,(109809/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 11, 336, 337, 14, 16],⟨areaIndex (3,4,7),false,(32323/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 326, 30, 332, 47, 364, 6],⟨areaIndex (0,5,8),true,(72237/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[310, 325, 8, 333, 16, 341],⟨areaIndex (2,3,8),false,(61401/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[311, 326, 9, 334, 30, 340, 13],⟨areaIndex (2,7,8),true,(26227/250000)⟩⟩, .regular ⟨.polynomial 48,[347, 32],⟨areaIndex (1,3,5),true,(699163/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(699163/1000000)⟩, ⟨areaIndex (2,7,8),true,(26227/250000)⟩, ⟨areaIndex (2,3,8),false,(61401/125000)⟩,
   ⟨areaIndex (0,5,8),true,(72237/500000)⟩, ⟨areaIndex (3,4,7),false,(32323/62500)⟩, ⟨areaIndex (1,3,8),false,(109809/200000)⟩,
   ⟨areaIndex (1,4,8),true,(76197/500000)⟩, ⟨areaIndex (1,2,8),false,(658743/1000000)⟩, ⟨areaIndex (0,8,9),false,(734671/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(143273/1000000)⟩, ⟨areaIndex (0,5,7),true,(3547/25000)⟩, ⟨areaIndex (3,8,9),true,(61531/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 22,[1, 34],⟨areaIndex (2,3,5),true,(707019/1000000)⟩⟩, .regular ⟨.polynomial 23,[370, 4, 334],⟨areaIndex (0,3,5),true,(165237/500000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 11, 344],⟨areaIndex (1,2,4),true,(178973/500000)⟩⟩, .regular ⟨.polynomial 26,[21, 351, 4],⟨areaIndex (1,2,8),true,(319581/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[352, 351, 21],⟨areaIndex (1,8,9),true,(152811/500000)⟩⟩, .regular ⟨.polynomial 43,[18, 36, 341],⟨areaIndex (2,3,4),true,(102703/250000)⟩⟩,
   .regular ⟨.polynomial 28,[348, 347, 22],⟨areaIndex (2,4,5),true,(155963/500000)⟩⟩, .regular ⟨.polynomial 29,[348, 8, 40],⟨areaIndex (2,5,8),true,(297221/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[344, 19, 336],⟨areaIndex (3,4,9),true,(154531/500000)⟩⟩, .regular ⟨.polynomial 44,[342, 20, 39],⟨areaIndex (3,5,9),true,(380643/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[366, 358, 364, 16, 15],⟨areaIndex (1,4,7),true,(71683/500000)⟩⟩, .regular ⟨.polynomial 5,[34, 355, 368, 10, 332],⟨areaIndex (2,5,9),true,(57529/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(57529/500000)⟩, ⟨areaIndex (1,4,7),true,(71683/500000)⟩, ⟨areaIndex (3,5,9),true,(380643/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(154531/500000)⟩, ⟨areaIndex (2,5,8),true,(297221/1000000)⟩, ⟨areaIndex (2,4,5),true,(155963/500000)⟩,
   ⟨areaIndex (2,3,4),true,(102703/250000)⟩, ⟨areaIndex (1,8,9),true,(152811/500000)⟩, ⟨areaIndex (1,2,8),true,(319581/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(178973/500000)⟩, ⟨areaIndex (0,3,5),true,(165237/500000)⟩, ⟨areaIndex (2,3,5),true,(707019/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 6,[34, 3, 368, 356, 31],⟨areaIndex (1,3,9),true,(20031/125000)⟩⟩, .regular ⟨.polynomial 7,[35, 346, 41, 12, 330],⟨areaIndex (2,3,8),true,(8589/40000)⟩⟩,
   .regular ⟨.polynomial 45,[42, 4, 1, 347, 331],⟨areaIndex (3,8,9),true,(123173/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 363, 348, 33, 7, 369, 17],⟨areaIndex (1,5,7),true,(13323/62500)⟩⟩,
   .regular ⟨.polynomial 31,[16, 47, 349, 13, 44, 9, 35],⟨areaIndex (1,5,8),true,(140337/500000)⟩⟩, .regular ⟨.polynomial 32,[371, 48, 365, 11, 45, 359, 337],⟨areaIndex (3,7,8),true,(23829/250000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 49, 366, 11, 1, 360, 338],⟨areaIndex (5,7,8),true,(19873/200000)⟩⟩, .regular ⟨.polynomial 34,[19, 20, 352, 37, 47, 360, 33],⟨areaIndex (2,3,7),true,(179929/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[19, 348, 8, 356, 364, 351, 332],⟨areaIndex (2,4,8),true,(103159/1000000)⟩⟩, .regular ⟨.polynomial 35,[358, 33, 14, 6, 20, 349, 40],⟨areaIndex (5,8,9),true,(164809/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[40, 11, 364],⟨areaIndex (1,2,4),true,(358039/1000000)⟩⟩, .regular ⟨.polynomial 36,[377, 371, 5],⟨areaIndex (1,3,8),true,(70329/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(70329/250000)⟩, ⟨areaIndex (1,2,4),true,(358039/1000000)⟩, ⟨areaIndex (5,8,9),true,(164809/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(103159/1000000)⟩, ⟨areaIndex (2,3,7),true,(179929/1000000)⟩, ⟨areaIndex (5,7,8),true,(19873/200000)⟩,
   ⟨areaIndex (3,7,8),true,(23829/250000)⟩, ⟨areaIndex (1,5,8),true,(140337/500000)⟩, ⟨areaIndex (1,5,7),true,(13323/62500)⟩,
   ⟨areaIndex (3,8,9),true,(123173/1000000)⟩, ⟨areaIndex (2,3,8),true,(8589/40000)⟩, ⟨areaIndex (1,3,9),true,(20031/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 16,[10, 3, 360],⟨areaIndex (2,3,4),true,(102721/250000)⟩⟩, .regular ⟨.polynomial 37,[366, 26, 6],⟨areaIndex (2,5,8),true,(297273/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[359, 8, 7],⟨areaIndex (3,5,7),true,(287681/1000000)⟩⟩, .regular ⟨.polynomial 39,[360, 12, 5],⟨areaIndex (3,5,9),true,(190491/500000)⟩⟩,
   .support 47 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 48] ⟨areaIndex (1,2,5),true,(151789/1000000)⟩, .support 41 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [25, 34] ⟨areaIndex (1,2,3),true,(148061/1000000)⟩,
   .regular ⟨.polynomial 19,[29],⟨areaIndex (3,4,5),false,(292981/1000000)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (2,4,5),false,(147279/250000)⟩⟩,
   .regular ⟨.polynomial 20,[25],⟨areaIndex (2,3,4),false,(344037/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[41, 50, 396, 397, 409, 29, 390],⟨areaIndex (1,2,7),true,(60841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[354, 376, 23, 0, 29, 46, 362],⟨areaIndex (7,8,9),true,(119639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[42, 36, 383, 1, 386, 28, 366],⟨areaIndex (4,5,7),true,(125929/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(125929/1000000)⟩, ⟨areaIndex (7,8,9),true,(119639/1000000)⟩, ⟨areaIndex (1,2,7),true,(60841/500000)⟩,
   ⟨areaIndex (2,3,4),false,(344037/500000)⟩, ⟨areaIndex (2,4,5),false,(147279/250000)⟩, ⟨areaIndex (3,4,5),false,(292981/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(148061/1000000)⟩, ⟨areaIndex (1,2,5),true,(151789/1000000)⟩, ⟨areaIndex (3,5,9),true,(190491/500000)⟩,
   ⟨areaIndex (3,5,7),true,(287681/1000000)⟩, ⟨areaIndex (2,5,8),true,(297273/1000000)⟩, ⟨areaIndex (2,3,4),true,(102721/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[353, 9, 20, 390, 393, 380, 24],⟨areaIndex (2,7,9),true,(95071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[354, 370, 20, 13, 354],⟨areaIndex (1,5,8),false,(123171/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[355, 371, 21, 14, 8, 37],⟨areaIndex (2,3,8),true,(26847/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[356, 372, 22, 15, 396, 383, 27],⟨areaIndex (2,8,9),true,(49633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[357, 373, 23, 16, 27, 12],⟨areaIndex (3,8,9),true,(123291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[46, 23, 389, 395, 415, 39, 44],⟨areaIndex (0,5,7),true,(141943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[9, 378, 21, 3, 414, 365, 364],⟨areaIndex (0,8,9),false,(146933/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[10, 379, 22, 4, 364, 363],⟨areaIndex (1,2,8),false,(329369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[11, 380, 23, 5, 21, 400],⟨areaIndex (1,4,8),true,(152439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[336, 378, 19, 6, 15, 362],⟨areaIndex (1,3,8),false,(548929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 10, 387, 388, 13, 15],⟨areaIndex (3,4,7),false,(258541/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 377, 29, 383, 45, 415, 5],⟨areaIndex (0,5,8),true,(144513/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(144513/1000000)⟩, ⟨areaIndex (3,4,7),false,(258541/500000)⟩, ⟨areaIndex (1,3,8),false,(548929/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(152439/1000000)⟩, ⟨areaIndex (1,2,8),false,(329369/500000)⟩, ⟨areaIndex (0,8,9),false,(146933/200000)⟩,
   ⟨areaIndex (0,5,7),true,(141943/1000000)⟩, ⟨areaIndex (3,8,9),true,(123291/1000000)⟩, ⟨areaIndex (2,8,9),true,(49633/500000)⟩,
   ⟨areaIndex (2,3,8),true,(26847/125000)⟩, ⟨areaIndex (1,5,8),false,(123171/200000)⟩, ⟨areaIndex (2,7,9),true,(95071/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[361, 376, 7, 384, 15, 392],⟨areaIndex (2,3,8),false,(307/625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[362, 377, 8, 385, 29, 391, 12],⟨areaIndex (2,7,8),true,(52463/500000)⟩⟩,
   .regular ⟨.polynomial 48,[398, 31],⟨areaIndex (1,3,5),true,(139843/200000)⟩⟩, .regular ⟨.polynomial 22,[1, 33],⟨areaIndex (2,3,5),true,(176773/250000)⟩⟩,
   .regular ⟨.polynomial 23,[421, 4, 385],⟨areaIndex (0,3,5),true,(330513/1000000)⟩⟩, .regular ⟨.polynomial 25,[19, 42, 395],⟨areaIndex (1,2,4),true,(11189/31250)⟩⟩,
   .regular ⟨.polynomial 26,[20, 402, 4],⟨areaIndex (1,2,8),true,(39951/125000)⟩⟩, .regular ⟨.polynomial 27,[403, 402, 20],⟨areaIndex (1,8,9),true,(305639/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[17, 35, 392],⟨areaIndex (2,3,4),true,(82187/200000)⟩⟩, .regular ⟨.polynomial 28,[399, 398, 21],⟨areaIndex (2,4,5),true,(311929/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[399, 8, 39],⟨areaIndex (2,5,8),true,(297291/1000000)⟩⟩, .regular ⟨.polynomial 30,[395, 18, 387],⟨areaIndex (3,4,9),true,(309291/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(309291/1000000)⟩, ⟨areaIndex (2,5,8),true,(297291/1000000)⟩, ⟨areaIndex (2,4,5),true,(311929/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(82187/200000)⟩, ⟨areaIndex (1,8,9),true,(305639/1000000)⟩, ⟨areaIndex (1,2,8),true,(39951/125000)⟩,
   ⟨areaIndex (1,2,4),true,(11189/31250)⟩, ⟨areaIndex (0,3,5),true,(330513/1000000)⟩, ⟨areaIndex (2,3,5),true,(176773/250000)⟩,
   ⟨areaIndex (1,3,5),true,(139843/200000)⟩, ⟨areaIndex (2,7,8),true,(52463/500000)⟩, ⟨areaIndex (2,3,8),false,(307/625)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 44,[393, 19, 38],⟨areaIndex (3,5,9),true,(3811/10000)⟩⟩, .regular ⟨.polynomial 4,[417, 409, 415, 16, 15],⟨areaIndex (1,4,7),true,(35851/250000)⟩⟩,
   .regular ⟨.polynomial 5,[33, 406, 419, 10, 383],⟨areaIndex (2,5,9),true,(23019/200000)⟩⟩, .regular ⟨.polynomial 6,[33, 3, 419, 407, 30],⟨areaIndex (1,3,9),true,(80177/500000)⟩⟩,
   .regular ⟨.polynomial 7,[34, 397, 40, 12, 381],⟨areaIndex (2,3,8),true,(214797/1000000)⟩⟩, .regular ⟨.polynomial 45,[41, 4, 1, 398, 382],⟨areaIndex (3,8,9),true,(61667/500000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 414, 399, 32, 7, 420, 17],⟨areaIndex (1,5,7),true,(533/2500)⟩⟩, .regular ⟨.polynomial 31,[16, 46, 400, 13, 43, 9, 34],⟨areaIndex (1,5,8),true,(280753/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[422, 47, 416, 11, 44, 410, 388],⟨areaIndex (3,7,8),true,(4767/50000)⟩⟩, .regular ⟨.polynomial 33,[2, 48, 417, 11, 1, 411, 389],⟨areaIndex (5,7,8),true,(99387/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 20, 403, 36, 46, 411, 32],⟨areaIndex (2,3,7),true,(11249/62500)⟩⟩, .regular ⟨.polynomial 13,[19, 399, 8, 407, 415, 402, 383],⟨areaIndex (2,4,8),true,(25793/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(25793/250000)⟩, ⟨areaIndex (2,3,7),true,(11249/62500)⟩, ⟨areaIndex (5,7,8),true,(99387/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(4767/50000)⟩, ⟨areaIndex (1,5,8),true,(280753/1000000)⟩, ⟨areaIndex (1,5,7),true,(533/2500)⟩,
   ⟨areaIndex (3,8,9),true,(61667/500000)⟩, ⟨areaIndex (2,3,8),true,(214797/1000000)⟩, ⟨areaIndex (1,3,9),true,(80177/500000)⟩,
   ⟨areaIndex (2,5,9),true,(23019/200000)⟩, ⟨areaIndex (1,4,7),true,(35851/250000)⟩, ⟨areaIndex (3,5,9),true,(3811/10000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 35,[409, 32, 14, 6, 20, 400, 39],⟨areaIndex (5,8,9),true,(164899/1000000)⟩⟩, .regular ⟨.polynomial 46,[39, 11, 415],⟨areaIndex (1,2,4),true,(179043/500000)⟩⟩,
   .regular ⟨.polynomial 36,[428, 422, 5],⟨areaIndex (1,3,8),true,(14067/50000)⟩⟩, .regular ⟨.polynomial 16,[10, 3, 411],⟨areaIndex (2,3,4),true,(410969/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[417, 26, 6],⟨areaIndex (2,5,8),true,(297313/1000000)⟩⟩, .regular ⟨.polynomial 38,[410, 8, 7],⟨areaIndex (3,5,7),true,(287727/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[411, 12, 5],⟨areaIndex (3,5,9),true,(381233/1000000)⟩⟩, .support 47 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 47] ⟨areaIndex (1,2,5),true,(75937/500000)⟩,
   .support 41 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [25, 34] ⟨areaIndex (1,2,3),true,(14811/100000)⟩, .regular ⟨.polynomial 19,[29],⟨areaIndex (3,4,5),false,(73227/250000)⟩⟩,
   .regular ⟨.polynomial 20,[6],⟨areaIndex (2,4,5),false,(589031/1000000)⟩⟩, .regular ⟨.polynomial 20,[25],⟨areaIndex (2,3,4),false,(688071/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(688071/1000000)⟩, ⟨areaIndex (2,4,5),false,(589031/1000000)⟩, ⟨areaIndex (3,4,5),false,(73227/250000)⟩,
   ⟨areaIndex (1,2,3),true,(14811/100000)⟩, ⟨areaIndex (1,2,5),true,(75937/500000)⟩, ⟨areaIndex (3,5,9),true,(381233/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(287727/1000000)⟩, ⟨areaIndex (2,5,8),true,(297313/1000000)⟩, ⟨areaIndex (2,3,4),true,(410969/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(14067/50000)⟩, ⟨areaIndex (1,2,4),true,(179043/500000)⟩, ⟨areaIndex (5,8,9),true,(164899/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[41, 49, 447, 448, 460, 29, 441],⟨areaIndex (1,2,7),true,(24337/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[405, 427, 23, 0, 29, 45, 413],⟨areaIndex (7,8,9),true,(23929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[42, 36, 434, 1, 437, 28, 417],⟨areaIndex (4,5,7),true,(12593/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[404, 9, 20, 441, 444, 431, 24],⟨areaIndex (2,7,9),true,(3803/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[405, 421, 20, 13, 405],⟨areaIndex (1,5,8),false,(615831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[406, 422, 21, 14, 8, 37],⟨areaIndex (2,3,8),true,(214819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[407, 423, 22, 15, 447, 434, 27],⟨areaIndex (2,8,9),true,(99277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[408, 424, 23, 16, 27, 12],⟨areaIndex (3,8,9),true,(123381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[46, 23, 440, 446, 466, 39, 44],⟨areaIndex (0,5,7),true,(141967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[9, 429, 21, 3, 465, 416, 415],⟨areaIndex (0,8,9),false,(734663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[10, 430, 22, 4, 20, 450],⟨areaIndex (1,4,8),true,(7623/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[386, 428, 18, 5, 14, 412],⟨areaIndex (1,3,8),false,(6861/12500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(6861/12500)⟩, ⟨areaIndex (1,4,8),true,(7623/50000)⟩, ⟨areaIndex (0,8,9),false,(734663/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(141967/1000000)⟩, ⟨areaIndex (3,8,9),true,(123381/1000000)⟩, ⟨areaIndex (2,8,9),true,(99277/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(214819/1000000)⟩, ⟨areaIndex (1,5,8),false,(615831/1000000)⟩, ⟨areaIndex (2,7,9),true,(3803/40000)⟩,
   ⟨areaIndex (4,5,7),true,(12593/100000)⟩, ⟨areaIndex (7,8,9),true,(23929/200000)⟩, ⟨areaIndex (1,2,7),true,(24337/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 9, 437, 438, 12, 14],⟨areaIndex (3,4,7),false,(129261/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 427, 28, 433, 44, 465, 4],⟨areaIndex (0,5,8),true,(9033/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[411, 426, 6, 434, 14, 442],⟨areaIndex (2,3,8),false,(245599/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[412, 427, 7, 435, 28, 441, 11],⟨areaIndex (2,7,8),true,(52467/500000)⟩⟩,
   .regular ⟨.polynomial 48,[448, 30],⟨areaIndex (1,3,5),true,(699237/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 32],⟨areaIndex (2,3,5),true,(176781/250000)⟩⟩,
   .regular ⟨.polynomial 23,[471, 4, 435],⟨areaIndex (0,3,5),true,(10329/31250)⟩⟩, .regular ⟨.polynomial 25,[18, 41, 445],⟨areaIndex (1,2,4),true,(358089/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[19, 452, 4],⟨areaIndex (1,2,8),true,(319619/1000000)⟩⟩, .regular ⟨.polynomial 27,[453, 452, 19],⟨areaIndex (1,8,9),true,(61129/200000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 34, 442],⟨areaIndex (2,3,4),true,(410991/1000000)⟩⟩, .regular ⟨.polynomial 28,[449, 448, 20],⟨areaIndex (2,4,5),true,(31193/100000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(31193/100000)⟩, ⟨areaIndex (2,3,4),true,(410991/1000000)⟩, ⟨areaIndex (1,8,9),true,(61129/200000)⟩,
   ⟨areaIndex (1,2,8),true,(319619/1000000)⟩, ⟨areaIndex (1,2,4),true,(358089/1000000)⟩, ⟨areaIndex (0,3,5),true,(10329/31250)⟩,
   ⟨areaIndex (2,3,5),true,(176781/250000)⟩, ⟨areaIndex (1,3,5),true,(699237/1000000)⟩, ⟨areaIndex (2,7,8),true,(52467/500000)⟩,
   ⟨areaIndex (2,3,8),false,(245599/500000)⟩, ⟨areaIndex (0,5,8),true,(9033/62500)⟩, ⟨areaIndex (3,4,7),false,(129261/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 29,[449, 8, 38],⟨areaIndex (2,5,8),true,(297321/1000000)⟩⟩, .regular ⟨.polynomial 30,[445, 17, 437],⟨areaIndex (3,4,9),true,(309381/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[443, 18, 37],⟨areaIndex (3,5,9),true,(2383/6250)⟩⟩, .regular ⟨.polynomial 4,[467, 459, 465, 16, 15],⟨areaIndex (1,4,7),true,(7171/50000)⟩⟩,
   .regular ⟨.polynomial 5,[32, 456, 469, 10, 433],⟨areaIndex (2,5,9),true,(11511/100000)⟩⟩, .regular ⟨.polynomial 6,[32, 3, 469, 457, 29],⟨areaIndex (1,3,9),true,(40099/250000)⟩⟩,
   .regular ⟨.polynomial 7,[33, 447, 39, 12, 431],⟨areaIndex (2,3,8),true,(53707/250000)⟩⟩, .regular ⟨.polynomial 45,[40, 4, 1, 448, 432],⟨areaIndex (3,8,9),true,(123399/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 464, 449, 31, 7, 470, 17],⟨areaIndex (1,5,7),true,(213213/1000000)⟩⟩, .regular ⟨.polynomial 31,[16, 45, 450, 13, 42, 9, 33],⟨areaIndex (1,5,8),true,(70197/250000)⟩⟩,
   .regular ⟨.polynomial 32,[472, 46, 466, 11, 43, 460, 438],⟨areaIndex (3,7,8),true,(95351/1000000)⟩⟩, .regular ⟨.polynomial 33,[2, 47, 467, 11, 1, 461, 439],⟨areaIndex (5,7,8),true,(99397/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(99397/1000000)⟩, ⟨areaIndex (3,7,8),true,(95351/1000000)⟩, ⟨areaIndex (1,5,8),true,(70197/250000)⟩,
   ⟨areaIndex (1,5,7),true,(213213/1000000)⟩, ⟨areaIndex (3,8,9),true,(123399/1000000)⟩, ⟨areaIndex (2,3,8),true,(53707/250000)⟩,
   ⟨areaIndex (1,3,9),true,(40099/250000)⟩, ⟨areaIndex (2,5,9),true,(11511/100000)⟩, ⟨areaIndex (1,4,7),true,(7171/50000)⟩,
   ⟨areaIndex (3,5,9),true,(2383/6250)⟩, ⟨areaIndex (3,4,9),true,(309381/1000000)⟩, ⟨areaIndex (2,5,8),true,(297321/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 34,[19, 20, 453, 35, 45, 461, 31],⟨areaIndex (2,3,7),true,(22501/125000)⟩⟩, .regular ⟨.polynomial 13,[19, 449, 8, 457, 465, 452, 433],⟨areaIndex (2,4,8),true,(103177/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[459, 31, 14, 6, 20, 450, 38],⟨areaIndex (5,8,9),true,(32987/200000)⟩⟩, .regular ⟨.polynomial 46,[38, 11, 465],⟨areaIndex (1,2,4),true,(71621/200000)⟩⟩,
   .regular ⟨.polynomial 36,[478, 472, 5],⟨areaIndex (1,3,8),true,(281351/1000000)⟩⟩, .regular ⟨.polynomial 16,[10, 3, 461],⟨areaIndex (2,3,4),true,(82201/200000)⟩⟩,
   .regular ⟨.polynomial 37,[467, 26, 6],⟨areaIndex (2,5,8),true,(297331/1000000)⟩⟩, .regular ⟨.polynomial 17,[463, 11, 455],⟨areaIndex (3,4,9),true,(309399/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[461, 9, 8],⟨areaIndex (3,5,7),true,(71937/250000)⟩⟩, .regular ⟨.polynomial 39,[462, 13, 6],⟨areaIndex (3,5,9),true,(190667/500000)⟩⟩,
   .support 47 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [6, 47] ⟨areaIndex (1,2,5),true,(18989/125000)⟩, .support 41 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [26, 35] ⟨areaIndex (1,2,3),true,(14813/100000)⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(14813/100000)⟩, ⟨areaIndex (1,2,5),true,(18989/125000)⟩, ⟨areaIndex (3,5,9),true,(190667/500000)⟩,
   ⟨areaIndex (3,5,7),true,(71937/250000)⟩, ⟨areaIndex (3,4,9),true,(309399/1000000)⟩, ⟨areaIndex (2,5,8),true,(297331/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(82201/200000)⟩, ⟨areaIndex (1,3,8),true,(281351/1000000)⟩, ⟨areaIndex (1,2,4),true,(71621/200000)⟩,
   ⟨areaIndex (5,8,9),true,(32987/200000)⟩, ⟨areaIndex (2,4,8),true,(103177/1000000)⟩, ⟨areaIndex (2,3,7),true,(22501/125000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 19,[30],⟨areaIndex (3,4,5),false,(73219/250000)⟩⟩, .regular ⟨.polynomial 20,[7],⟨areaIndex (2,4,5),false,(117799/200000)⟩⟩,
   .regular ⟨.polynomial 20,[26],⟨areaIndex (2,3,4),false,(68807/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[41, 49, 498, 499, 511, 30, 492],⟨areaIndex (1,2,7),true,(121687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[456, 478, 24, 0, 30, 45, 464],⟨areaIndex (7,8,9),true,(3739/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[454, 8, 20, 491, 494, 481, 24],⟨areaIndex (2,7,9),true,(23769/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[455, 471, 20, 13, 455],⟨areaIndex (1,5,8),false,(30791/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[456, 472, 21, 14, 7, 37],⟨areaIndex (2,3,8),true,(214837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[457, 473, 22, 15, 497, 484, 27],⟨areaIndex (2,8,9),true,(49641/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[458, 474, 23, 16, 27, 11],⟨areaIndex (3,8,9),true,(61709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[46, 23, 490, 496, 516, 39, 44],⟨areaIndex (0,5,7),true,(17747/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[8, 479, 21, 3, 515, 466, 465],⟨areaIndex (0,8,9),false,(367331/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(367331/500000)⟩, ⟨areaIndex (0,5,7),true,(17747/125000)⟩, ⟨areaIndex (3,8,9),true,(61709/500000)⟩,
   ⟨areaIndex (2,8,9),true,(49641/500000)⟩, ⟨areaIndex (2,3,8),true,(214837/1000000)⟩, ⟨areaIndex (1,5,8),false,(30791/50000)⟩,
   ⟨areaIndex (2,7,9),true,(23769/250000)⟩, ⟨areaIndex (7,8,9),true,(3739/31250)⟩, ⟨areaIndex (1,2,7),true,(121687/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(68807/100000)⟩, ⟨areaIndex (2,4,5),false,(117799/200000)⟩, ⟨areaIndex (3,4,5),false,(73219/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[9, 480, 22, 4, 20, 500],⟨areaIndex (1,4,8),true,(152467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[436, 478, 18, 5, 13, 462],⟨areaIndex (1,3,8),false,(548859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 59, 487, 488, 11, 13],⟨areaIndex (3,4,7),false,(517027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 60, 488, 489, 491, 19, 17],⟨areaIndex (3,7,9),true,(34539/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 478, 29, 484, 45, 516, 5],⟨areaIndex (0,5,8),true,(72267/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[462, 477, 7, 485, 14, 493],⟨areaIndex (2,3,8),false,(491197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[463, 478, 8, 486, 29, 492, 12],⟨areaIndex (2,7,8),true,(104937/1000000)⟩⟩, .regular ⟨.polynomial 48,[499, 31],⟨areaIndex (1,3,5),true,(699247/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 33],⟨areaIndex (2,3,5),true,(353569/500000)⟩⟩, .regular ⟨.polynomial 23,[522, 4, 486],⟨areaIndex (0,3,5),true,(165267/500000)⟩⟩,
   .regular ⟨.polynomial 50,[524, 517, 6],⟨areaIndex (0,3,9),true,(71739/200000)⟩⟩, .regular ⟨.polynomial 25,[19, 43, 497],⟨areaIndex (1,2,4),true,(358107/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(358107/1000000)⟩, ⟨areaIndex (0,3,9),true,(71739/200000)⟩, ⟨areaIndex (0,3,5),true,(165267/500000)⟩,
   ⟨areaIndex (2,3,5),true,(353569/500000)⟩, ⟨areaIndex (1,3,5),true,(699247/1000000)⟩, ⟨areaIndex (2,7,8),true,(104937/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(491197/1000000)⟩, ⟨areaIndex (0,5,8),true,(72267/500000)⟩, ⟨areaIndex (3,7,9),true,(34539/200000)⟩,
   ⟨areaIndex (3,4,7),false,(517027/1000000)⟩, ⟨areaIndex (1,3,8),false,(548859/1000000)⟩, ⟨areaIndex (1,4,8),true,(152467/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 26,[20, 504, 5],⟨areaIndex (1,2,8),true,(39953/125000)⟩⟩, .regular ⟨.polynomial 43,[17, 35, 493],⟨areaIndex (2,3,4),true,(205507/500000)⟩⟩,
   .regular ⟨.polynomial 29,[499, 7, 38],⟨areaIndex (2,5,8),true,(148667/500000)⟩⟩, .regular ⟨.polynomial 30,[495, 17, 487],⟨areaIndex (3,4,9),true,(154709/500000)⟩⟩,
   .regular ⟨.polynomial 44,[493, 18, 37],⟨areaIndex (3,5,9),true,(381353/1000000)⟩⟩, .regular ⟨.polynomial 4,[517, 509, 515, 16, 15],⟨areaIndex (1,4,7),true,(143427/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[31, 506, 519, 9, 483],⟨areaIndex (2,5,9),true,(115117/1000000)⟩⟩, .regular ⟨.polynomial 6,[31, 3, 519, 507, 28],⟨areaIndex (1,3,9),true,(80207/500000)⟩⟩,
   .regular ⟨.polynomial 45,[39, 3, 0, 497, 481],⟨areaIndex (3,8,9),true,(4937/40000)⟩⟩, .regular ⟨.polynomial 10,[12, 513, 498, 29, 6, 519, 15],⟨areaIndex (1,5,7),true,(213219/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 44, 499, 10, 41, 58, 31],⟨areaIndex (1,5,8),true,(140401/500000)⟩⟩, .regular ⟨.polynomial 32,[521, 45, 515, 9, 42, 509, 487],⟨areaIndex (3,7,8),true,(23839/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(23839/250000)⟩, ⟨areaIndex (1,5,8),true,(140401/500000)⟩, ⟨areaIndex (1,5,7),true,(213219/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(4937/40000)⟩, ⟨areaIndex (1,3,9),true,(80207/500000)⟩, ⟨areaIndex (2,5,9),true,(115117/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(143427/1000000)⟩, ⟨areaIndex (3,5,9),true,(381353/1000000)⟩, ⟨areaIndex (3,4,9),true,(154709/500000)⟩,
   ⟨areaIndex (2,5,8),true,(148667/500000)⟩, ⟨areaIndex (2,3,4),true,(205507/500000)⟩, ⟨areaIndex (1,2,8),true,(39953/125000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 33,[2, 46, 516, 60, 1, 510, 488],⟨areaIndex (5,7,8),true,(497/5000)⟩⟩, .regular ⟨.polynomial 34,[17, 18, 502, 33, 44, 510, 30],⟨areaIndex (2,3,7),true,(180019/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[17, 498, 7, 506, 514, 501, 482],⟨areaIndex (2,4,8),true,(5159/50000)⟩⟩, .regular ⟨.polynomial 35,[508, 30, 63, 6, 18, 499, 36],⟨areaIndex (5,8,9),true,(164949/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[36, 10, 514],⟨areaIndex (1,2,4),true,(179057/500000)⟩⟩, .regular ⟨.polynomial 36,[527, 521, 5],⟨areaIndex (1,3,8),true,(70339/250000)⟩⟩,
   .regular ⟨.polynomial 38,[507, 6, 5],⟨areaIndex (3,5,7),true,(71939/250000)⟩⟩, .regular ⟨.polynomial 39,[508, 10, 3],⟨areaIndex (3,5,9),true,(190687/500000)⟩⟩,
   .support 41 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [19, 30] ⟨areaIndex (1,2,3),true,(148139/1000000)⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[33, 40, 540, 541, 553, 20, 534],⟨areaIndex (1,2,7),true,(15211/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[495, 3, 12, 532, 535, 522, 15],⟨areaIndex (2,7,9),true,(95077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[496, 512, 12, 5, 2, 26],⟨areaIndex (2,3,8),true,(107423/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(107423/500000)⟩, ⟨areaIndex (2,7,9),true,(95077/1000000)⟩, ⟨areaIndex (1,2,7),true,(15211/125000)⟩,
   ⟨areaIndex (1,2,3),true,(148139/1000000)⟩, ⟨areaIndex (3,5,9),true,(190687/500000)⟩, ⟨areaIndex (3,5,7),true,(71939/250000)⟩,
   ⟨areaIndex (1,3,8),true,(70339/250000)⟩, ⟨areaIndex (1,2,4),true,(179057/500000)⟩, ⟨areaIndex (5,8,9),true,(164949/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(5159/50000)⟩, ⟨areaIndex (2,3,7),true,(180019/1000000)⟩, ⟨areaIndex (5,7,8),true,(497/5000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[497, 513, 13, 6, 16, 4],⟨areaIndex (3,8,9),true,(123433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[46, 517, 10, 1, 8, 537],⟨areaIndex (1,4,8),true,(19059/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[495, 510, 1, 518, 12, 524, 3],⟨areaIndex (2,7,8),true,(104939/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(104939/1000000)⟩, ⟨areaIndex (1,4,8),true,(19059/125000)⟩, ⟨areaIndex (3,8,9),true,(123433/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(165267/500000)⟩, ⟨areaIndex (0,3,9),true,(71739/200000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(179057/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(15211/125000)⟩,
   ⟨areaIndex (1,2,8),true,(39953/125000)⟩, ⟨areaIndex (1,3,5),true,(699247/1000000)⟩, ⟨areaIndex (1,4,7),true,(143427/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(19059/125000)⟩, ⟨areaIndex (1,5,7),true,(213219/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(104939/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmmStage0
