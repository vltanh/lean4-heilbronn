module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((226167/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(117717/200000)), ((117341/500000),(907/1000)), ((370533/1000000),(907/1000)), ((125449/200000),(1)), ((119863/1000000),(737189/1000000))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(164360643/200000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(862067573/1000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(84946721533/250000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (164360643/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (862067573/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (84946721533/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 9 1 3 4 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 9 1 3 5 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 0 2 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 4 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 0 4 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 1 4 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 8 2 3 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 8 9 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,2,4,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,5,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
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

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,2,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,4,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (0,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,3,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,8,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (2,3,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,5,8) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 4 0 1 3 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 4 0 3 5 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 5 1 3 4 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 4 7 1 2 3 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,3,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,2,4,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,2,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,2,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,3,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[67, 33, 58, 44, 12],⟨areaIndex (1,2,5),true,(101599/1000000)⟩⟩, .regular ⟨.polynomial 1,[0, 33, 43, 34, 8],⟨areaIndex (2,5,9),true,(53307/500000)⟩⟩,
   .regular ⟨.polynomial 2,[36, 31, 35, 32, 4],⟨areaIndex (2,3,7),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 3,[63, 22, 55, 36, 13],⟨areaIndex (2,3,8),true,(21847/200000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 37, 58, 3, 9],⟨areaIndex (0,2,5),true,(9381/100000)⟩⟩, .regular ⟨.polynomial 5,[46, 51, 28, 66, 44, 54, 14],⟨areaIndex (1,4,7),true,(98891/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 52, 26, 67, 45, 53, 15],⟨areaIndex (1,5,7),true,(115557/1000000)⟩⟩, .regular ⟨.polynomial 7,[66, 46, 37, 73, 64, 48, 14],⟨areaIndex (0,4,7),true,(97723/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 47, 37, 49, 38, 48, 15],⟨areaIndex (4,5,7),true,(15599/100000)⟩⟩, .regular ⟨.polynomial 9,[38, 47, 36, 49, 37, 48, 16],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 64, 55, 34, 59, 29, 10],⟨areaIndex (0,4,8),true,(94719/1000000)⟩⟩, .regular ⟨.polynomial 11,[24, 51, 46, 35, 48, 30, 11],⟨areaIndex (1,4,8),true,(131731/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(131731/1000000)⟩, ⟨areaIndex (0,4,8),true,(94719/1000000)⟩, ⟨areaIndex (5,7,8),true,(26213/200000)⟩,
   ⟨areaIndex (4,5,7),true,(15599/100000)⟩, ⟨areaIndex (0,4,7),true,(97723/1000000)⟩, ⟨areaIndex (1,5,7),true,(115557/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(98891/1000000)⟩, ⟨areaIndex (0,2,5),true,(9381/100000)⟩, ⟨areaIndex (2,3,8),true,(21847/200000)⟩,
   ⟨areaIndex (2,3,7),true,(25661/250000)⟩, ⟨areaIndex (2,5,9),true,(53307/500000)⟩, ⟨areaIndex (1,2,5),true,(101599/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45, 25, 10, 34, 44, 28, 12],⟨areaIndex (2,4,8),true,(50563/500000)⟩⟩, .regular ⟨.polynomial 13,[37, 38, 44, 30, 46, 26, 16],⟨areaIndex (5,8,9),true,(23/200)⟩⟩,
   .regular ⟨.polynomial 14,[71, 6, 44],⟨areaIndex (0,2,4),true,(283723/1000000)⟩⟩, .regular ⟨.polynomial 15,[67, 4, 37],⟨areaIndex (0,3,4),true,(280719/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[59, 55, 13],⟨areaIndex (1,2,3),true,(72161/250000)⟩⟩, .regular ⟨.polynomial 17,[55, 5, 39],⟨areaIndex (1,3,4),true,(317731/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 54, 32],⟨areaIndex (1,4,9),true,(284891/1000000)⟩⟩, .regular ⟨.polynomial 19,[15, 6, 41],⟨areaIndex (2,3,4),true,(303361/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[50, 49, 11],⟨areaIndex (2,4,5),true,(34199/100000)⟩⟩, .regular ⟨.polynomial 21,[50, 48, 11],⟨areaIndex (2,5,8),true,(63413/200000)⟩⟩,
   .regular ⟨.polynomial 22,[41, 40, 12],⟨areaIndex (3,5,7),true,(63413/200000)⟩⟩, .regular ⟨.polynomial 23,[42, 40, 9],⟨areaIndex (3,5,9),true,(301/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(301/1000)⟩, ⟨areaIndex (3,5,7),true,(63413/200000)⟩, ⟨areaIndex (2,5,8),true,(63413/200000)⟩,
   ⟨areaIndex (2,4,5),true,(34199/100000)⟩, ⟨areaIndex (2,3,4),true,(303361/1000000)⟩, ⟨areaIndex (1,4,9),true,(284891/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(317731/1000000)⟩, ⟨areaIndex (1,2,3),true,(72161/250000)⟩, ⟨areaIndex (0,3,4),true,(280719/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(283723/1000000)⟩, ⟨areaIndex (5,8,9),true,(23/200)⟩, ⟨areaIndex (2,4,8),true,(50563/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[7],⟨areaIndex (1,2,5),true,(72161/250000)⟩⟩, .regular ⟨.polynomial 25,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 25,[59],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 26,[7],⟨areaIndex (2,4,5),false,(696639/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7],⟨areaIndex (2,3,4),false,(65801/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[40, 59, 21, 86, 80, 61, 50],⟨areaIndex (3,7,9),true,(132243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[40, 49, 78, 82, 93, 69, 23],⟨areaIndex (1,7,8),true,(95383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[41, 50, 79, 83, 86, 63, 29],⟨areaIndex (2,8,9),true,(47219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[41, 2, 78, 85, 99, 15, 74],⟨areaIndex (1,2,7),true,(23223/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[40, 30, 72, 0, 98, 18, 17],⟨areaIndex (0,4,7),true,(31767/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[41, 31, 73, 1, 98, 29, 88],⟨areaIndex (0,5,7),true,(31057/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[42, 32, 74, 2, 97, 91, 87],⟨areaIndex (0,7,8),true,(4717/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(4717/40000)⟩, ⟨areaIndex (0,5,7),true,(31057/250000)⟩, ⟨areaIndex (0,4,7),true,(31767/200000)⟩,
   ⟨areaIndex (1,2,7),true,(23223/200000)⟩, ⟨areaIndex (2,8,9),true,(47219/500000)⟩, ⟨areaIndex (1,7,8),true,(95383/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(132243/1000000)⟩, ⟨areaIndex (2,3,4),false,(65801/100000)⟩, ⟨areaIndex (2,4,5),false,(696639/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(72161/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[42, 66, 30, 3, 71, 4, 49],⟨areaIndex (7,8,9),true,(115477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 14, 66, 34, 104, 103, 101],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[12, 15, 67, 35, 13, 78],⟨areaIndex (1,5,7),true,(32609/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[13, 58, 17, 35, 106, 105, 103],⟨areaIndex (0,1,8),true,(60177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 31, 69, 70, 20, 73],⟨areaIndex (2,3,7),true,(26629/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 32, 70, 71, 12, 14],⟨areaIndex (3,4,7),false,(20927/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 33, 71, 72, 16, 66],⟨areaIndex (3,5,7),false,(32621/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 34, 72, 73, 75, 64, 19],⟨areaIndex (3,7,9),true,(72799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 59, 62, 66, 98, 94, 9],⟨areaIndex (0,5,8),true,(65807/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[46, 58, 62, 67, 4, 75, 71],⟨areaIndex (2,7,8),true,(98379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 36, 64, 65, 79, 5],⟨areaIndex (2,3,8),true,(58953/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 37, 65, 66, 79, 45, 73],⟨areaIndex (2,8,9),true,(4747/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(4747/50000)⟩, ⟨areaIndex (2,3,8),true,(58953/500000)⟩, ⟨areaIndex (2,7,8),true,(98379/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(65807/500000)⟩, ⟨areaIndex (3,7,9),true,(72799/500000)⟩, ⟨areaIndex (3,5,7),false,(32621/50000)⟩,
   ⟨areaIndex (3,4,7),false,(20927/40000)⟩, ⟨areaIndex (2,3,7),true,(26629/200000)⟩, ⟨areaIndex (0,1,8),true,(60177/500000)⟩,
   ⟨areaIndex (1,5,7),true,(32609/200000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩, ⟨areaIndex (7,8,9),true,(115477/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[2, 66],⟨areaIndex (2,3,5),true,(698229/1000000)⟩⟩, .regular ⟨.polynomial 28,[106, 15, 79],⟨areaIndex (0,2,4),true,(68967/200000)⟩⟩,
   .regular ⟨.polynomial 29,[102, 5, 69],⟨areaIndex (0,3,5),true,(158807/500000)⟩⟩, .regular ⟨.polynomial 30,[17, 97, 65],⟨areaIndex (0,4,9),true,(68967/200000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 98, 15],⟨areaIndex (0,8,9),true,(163201/500000)⟩⟩, .regular ⟨.polynomial 32,[92, 89, 9],⟨areaIndex (1,3,9),true,(165799/500000)⟩⟩,
   .regular ⟨.polynomial 33,[23, 90, 17],⟨areaIndex (1,8,9),true,(15193/50000)⟩⟩, .regular ⟨.polynomial 34,[8, 42, 77],⟨areaIndex (2,3,4),true,(9751/31250)⟩⟩,
   .regular ⟨.polynomial 35,[85, 10, 46],⟨areaIndex (2,5,8),true,(80611/250000)⟩⟩, .regular ⟨.polynomial 1,[32, 89, 99, 8, 64],⟨areaIndex (2,5,9),true,(66123/500000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 87, 9, 88, 30],⟨areaIndex (2,3,7),true,(134867/1000000)⟩⟩, .regular ⟨.polynomial 36,[10, 77, 0, 78, 16],⟨areaIndex (2,3,8),true,(59377/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(59377/500000)⟩, ⟨areaIndex (2,3,7),true,(134867/1000000)⟩, ⟨areaIndex (2,5,9),true,(66123/500000)⟩,
   ⟨areaIndex (2,5,8),true,(80611/250000)⟩, ⟨areaIndex (2,3,4),true,(9751/31250)⟩, ⟨areaIndex (1,8,9),true,(15193/50000)⟩,
   ⟨areaIndex (1,3,9),true,(165799/500000)⟩, ⟨areaIndex (0,8,9),true,(163201/500000)⟩, ⟨areaIndex (0,4,9),true,(68967/200000)⟩,
   ⟨areaIndex (0,3,5),true,(158807/500000)⟩, ⟨areaIndex (0,2,4),true,(68967/200000)⟩, ⟨areaIndex (2,3,5),true,(698229/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[39, 99, 89, 42, 90, 100, 67],⟨areaIndex (4,5,7),true,(84811/500000)⟩⟩, .regular ⟨.polynomial 9,[90, 99, 15, 101, 4, 100, 68],⟨areaIndex (5,7,8),true,(8849/62500)⟩⟩,
   .regular ⟨.polynomial 37,[128, 92, 101, 12, 24, 6, 68],⟨areaIndex (0,3,7),true,(102487/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 50, 82, 13, 115, 42, 34],⟨areaIndex (0,5,8),true,(36471/250000)⟩⟩,
   .regular ⟨.polynomial 39,[46, 93, 87, 39, 103, 43, 38],⟨areaIndex (1,4,7),true,(78217/500000)⟩⟩, .regular ⟨.polynomial 10,[78, 14, 12, 89, 13, 84, 65],⟨areaIndex (0,4,8),true,(3497/31250)⟩⟩,
   .regular ⟨.polynomial 11,[79, 106, 11, 90, 47, 85, 66],⟨areaIndex (1,4,8),true,(135211/1000000)⟩⟩, .regular ⟨.polynomial 40,[99, 2, 13, 97, 109, 90, 74],⟨areaIndex (4,7,9),true,(51393/500000)⟩⟩,
   .regular ⟨.polynomial 12,[19, 81, 10, 90, 100, 84, 68],⟨areaIndex (2,4,8),true,(20901/200000)⟩⟩, .regular ⟨.polynomial 13,[93, 21, 48, 86, 20, 82, 40],⟨areaIndex (5,8,9),true,(160437/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[122, 4, 92],⟨areaIndex (0,3,4),true,(18619/62500)⟩⟩, .regular ⟨.polynomial 41,[123, 7, 90],⟨areaIndex (0,3,5),true,(82971/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(82971/250000)⟩, ⟨areaIndex (0,3,4),true,(18619/62500)⟩, ⟨areaIndex (5,8,9),true,(160437/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(20901/200000)⟩, ⟨areaIndex (4,7,9),true,(51393/500000)⟩, ⟨areaIndex (1,4,8),true,(135211/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(3497/31250)⟩, ⟨areaIndex (1,4,7),true,(78217/500000)⟩, ⟨areaIndex (0,5,8),true,(36471/250000)⟩,
   ⟨areaIndex (0,3,7),true,(102487/1000000)⟩, ⟨areaIndex (5,7,8),true,(8849/62500)⟩, ⟨areaIndex (4,5,7),true,(84811/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[39, 111, 13],⟨areaIndex (1,2,3),true,(171991/500000)⟩⟩, .regular ⟨.polynomial 17,[111, 6, 95],⟨areaIndex (1,3,4),true,(321211/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 110, 6],⟨areaIndex (1,4,9),true,(17611/50000)⟩⟩, .regular ⟨.polynomial 19,[15, 6, 97],⟨areaIndex (2,3,4),true,(316259/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[106, 105, 15],⟨areaIndex (2,4,5),true,(177811/500000)⟩⟩, .regular ⟨.polynomial 21,[106, 31, 15],⟨areaIndex (2,5,8),true,(332963/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[97, 96, 16],⟨areaIndex (3,5,7),true,(10237/31250)⟩⟩, .regular ⟨.polynomial 23,[98, 96, 9],⟨areaIndex (3,5,9),true,(346437/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (1,2,5),true,(171991/500000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,5),false,(683741/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,3,4),false,(322189/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[93, 102, 19, 135, 45, 122, 44],⟨areaIndex (1,7,8),true,(101249/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(101249/1000000)⟩, ⟨areaIndex (2,3,4),false,(322189/500000)⟩, ⟨areaIndex (2,4,5),false,(683741/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(171991/500000)⟩, ⟨areaIndex (3,5,9),true,(346437/1000000)⟩, ⟨areaIndex (3,5,7),true,(10237/31250)⟩,
   ⟨areaIndex (2,5,8),true,(332963/1000000)⟩, ⟨areaIndex (2,4,5),true,(177811/500000)⟩, ⟨areaIndex (2,3,4),true,(316259/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(17611/50000)⟩, ⟨areaIndex (1,3,4),true,(321211/1000000)⟩, ⟨areaIndex (1,2,3),true,(171991/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[94, 103, 20, 136, 139, 116, 26],⟨areaIndex (2,8,9),true,(48573/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[94, 41, 131, 22, 152, 12, 127],⟨areaIndex (1,2,7),true,(122653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[93, 27, 125, 0, 151, 36, 15],⟨areaIndex (0,4,7),true,(17171/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[93, 117, 22, 1, 33, 119, 108],⟨areaIndex (3,7,9),true,(75501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[94, 118, 23, 2, 33, 3, 101],⟨areaIndex (7,8,9),true,(11911/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[93, 1, 125, 128, 49, 141, 36],⟨areaIndex (0,7,8),true,(129703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[64, 11, 119, 31, 9, 130],⟨areaIndex (1,5,7),true,(9319/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[65, 110, 13, 31, 158, 157, 155],⟨areaIndex (0,1,8),true,(60863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 31, 121, 122, 16, 43],⟨areaIndex (2,3,7),true,(137987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 32, 122, 123, 67, 117],⟨areaIndex (3,5,7),false,(647617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 33, 123, 124, 126, 115, 14],⟨areaIndex (3,7,9),true,(15277/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[96, 108, 112, 117, 2, 125, 121],⟨areaIndex (2,7,8),true,(24757/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(24757/250000)⟩, ⟨areaIndex (3,7,9),true,(15277/100000)⟩, ⟨areaIndex (3,5,7),false,(647617/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(137987/1000000)⟩, ⟨areaIndex (0,1,8),true,(60863/500000)⟩, ⟨areaIndex (1,5,7),true,(9319/50000)⟩,
   ⟨areaIndex (0,7,8),true,(129703/1000000)⟩, ⟨areaIndex (7,8,9),true,(11911/100000)⟩, ⟨areaIndex (3,7,9),true,(75501/500000)⟩,
   ⟨areaIndex (0,4,7),true,(17171/100000)⟩, ⟨areaIndex (1,2,7),true,(122653/1000000)⟩, ⟨areaIndex (2,8,9),true,(48573/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 34, 114, 115, 47, 3],⟨areaIndex (2,3,8),true,(120083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 35, 115, 116, 129, 39, 123],⟨areaIndex (2,8,9),true,(19727/200000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 116],⟨areaIndex (2,3,5),true,(349439/500000)⟩⟩, .regular ⟨.polynomial 28,[156, 12, 129],⟨areaIndex (0,2,4),true,(35771/100000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 146, 32],⟨areaIndex (0,4,9),true,(45937/125000)⟩⟩, .regular ⟨.polynomial 31,[11, 147, 12],⟨areaIndex (0,8,9),true,(341813/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[141, 138, 7],⟨areaIndex (1,3,9),true,(33877/100000)⟩⟩, .regular ⟨.polynomial 33,[19, 139, 14],⟨areaIndex (1,8,9),true,(313359/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 35, 126],⟨areaIndex (2,3,4),true,(79397/250000)⟩⟩, .regular ⟨.polynomial 35,[134, 9, 43],⟨areaIndex (2,5,8),true,(83403/250000)⟩⟩,
   .regular ⟨.polynomial 1,[25, 138, 148, 7, 113],⟨areaIndex (2,5,9),true,(139749/1000000)⟩⟩, .regular ⟨.polynomial 2,[2, 136, 8, 137, 25],⟨areaIndex (2,3,7),true,(8641/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(8641/62500)⟩, ⟨areaIndex (2,5,9),true,(139749/1000000)⟩, ⟨areaIndex (2,5,8),true,(83403/250000)⟩,
   ⟨areaIndex (2,3,4),true,(79397/250000)⟩, ⟨areaIndex (1,8,9),true,(313359/1000000)⟩, ⟨areaIndex (1,3,9),true,(33877/100000)⟩,
   ⟨areaIndex (0,8,9),true,(341813/1000000)⟩, ⟨areaIndex (0,4,9),true,(45937/125000)⟩, ⟨areaIndex (0,2,4),true,(35771/100000)⟩,
   ⟨areaIndex (2,3,5),true,(349439/500000)⟩, ⟨areaIndex (2,8,9),true,(19727/200000)⟩, ⟨areaIndex (2,3,8),true,(120083/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[9, 126, 0, 127, 14],⟨areaIndex (2,3,8),true,(24043/200000)⟩⟩, .regular ⟨.polynomial 8,[32, 148, 138, 35, 139, 149, 116],⟨areaIndex (4,5,7),true,(34383/200000)⟩⟩,
   .regular ⟨.polynomial 9,[139, 148, 14, 150, 4, 149, 117],⟨areaIndex (5,7,8),true,(4489/31250)⟩⟩, .regular ⟨.polynomial 38,[39, 42, 130, 11, 163, 34, 28],⟨areaIndex (0,5,8),true,(19597/125000)⟩⟩,
   .regular ⟨.polynomial 39,[38, 141, 135, 31, 151, 35, 86],⟨areaIndex (1,4,7),true,(175211/1000000)⟩⟩, .regular ⟨.polynomial 10,[126, 41, 11, 137, 12, 132, 113],⟨areaIndex (0,4,8),true,(117827/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[127, 154, 10, 138, 39, 133, 114],⟨areaIndex (1,4,8),true,(71953/500000)⟩⟩, .regular ⟨.polynomial 40,[147, 2, 12, 145, 157, 138, 122],⟨areaIndex (4,7,9),true,(13283/125000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 129, 9, 138, 148, 132, 116],⟨areaIndex (2,4,8),true,(26357/250000)⟩⟩, .regular ⟨.polynomial 13,[141, 19, 40, 134, 18, 130, 34],⟨areaIndex (5,8,9),true,(83213/500000)⟩⟩,
   .regular ⟨.polynomial 15,[170, 4, 140],⟨areaIndex (0,3,4),true,(303827/1000000)⟩⟩, .regular ⟨.polynomial 41,[171, 7, 138],⟨areaIndex (0,3,5),true,(42847/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(42847/125000)⟩, ⟨areaIndex (0,3,4),true,(303827/1000000)⟩, ⟨areaIndex (5,8,9),true,(83213/500000)⟩,
   ⟨areaIndex (2,4,8),true,(26357/250000)⟩, ⟨areaIndex (4,7,9),true,(13283/125000)⟩, ⟨areaIndex (1,4,8),true,(71953/500000)⟩,
   ⟨areaIndex (0,4,8),true,(117827/1000000)⟩, ⟨areaIndex (1,4,7),true,(175211/1000000)⟩, ⟨areaIndex (0,5,8),true,(19597/125000)⟩,
   ⟨areaIndex (5,7,8),true,(4489/31250)⟩, ⟨areaIndex (4,5,7),true,(34383/200000)⟩, ⟨areaIndex (2,3,8),true,(24043/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 16,[34, 159, 12],⟨areaIndex (1,2,3),true,(353909/1000000)⟩⟩, .regular ⟨.polynomial 42,[35, 8, 151],⟨areaIndex (1,2,4),true,(24429/62500)⟩⟩,
   .regular ⟨.polynomial 17,[160, 7, 144],⟨areaIndex (1,3,4),true,(164953/500000)⟩⟩, .regular ⟨.polynomial 18,[10, 159, 7],⟨areaIndex (1,4,9),true,(14979/40000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 7, 146],⟨areaIndex (2,3,4),true,(318643/1000000)⟩⟩, .regular ⟨.polynomial 20,[155, 154, 15],⟨areaIndex (2,4,5),true,(71583/200000)⟩⟩,
   .regular ⟨.polynomial 21,[155, 30, 15],⟨areaIndex (2,5,8),true,(83919/250000)⟩⟩, .regular ⟨.polynomial 22,[146, 145, 16],⟨areaIndex (3,5,7),true,(20603/62500)⟩⟩,
   .regular ⟨.polynomial 23,[147, 145, 10],⟨areaIndex (3,5,9),true,(176213/500000)⟩⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (1,2,5),true,(353909/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,5),false,(681357/1000000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (2,3,4),false,(128417/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(128417/200000)⟩, ⟨areaIndex (2,4,5),false,(681357/1000000)⟩, ⟨areaIndex (1,2,5),true,(353909/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(176213/500000)⟩, ⟨areaIndex (3,5,7),true,(20603/62500)⟩, ⟨areaIndex (2,5,8),true,(83919/250000)⟩,
   ⟨areaIndex (2,4,5),true,(71583/200000)⟩, ⟨areaIndex (2,3,4),true,(318643/1000000)⟩, ⟨areaIndex (1,4,9),true,(14979/40000)⟩,
   ⟨areaIndex (1,3,4),true,(164953/500000)⟩, ⟨areaIndex (1,2,4),true,(24429/62500)⟩, ⟨areaIndex (1,2,3),true,(353909/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[142, 151, 20, 184, 94, 171, 41],⟨areaIndex (1,7,8),true,(51857/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[141, 17, 179, 46, 200, 11, 175],⟨areaIndex (1,2,7),true,(124473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[141, 26, 173, 0, 199, 34, 15],⟨areaIndex (0,4,7),true,(87501/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[141, 165, 22, 1, 31, 37, 148],⟨areaIndex (7,8,9),true,(24137/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[140, 41, 172, 175, 44, 188, 34],⟨areaIndex (0,7,8),true,(26421/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[111, 9, 166, 29, 7, 177],⟨areaIndex (1,5,7),true,(19077/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[112, 157, 11, 29, 205, 204, 202],⟨areaIndex (0,1,8),true,(3049/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 29, 168, 169, 14, 40],⟨areaIndex (2,3,7),true,(138883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 30, 169, 170, 114, 164],⟨areaIndex (3,5,7),false,(64671/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 31, 170, 171, 173, 162, 12],⟨areaIndex (3,7,9),true,(153797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[143, 155, 159, 164, 2, 172, 168],⟨areaIndex (2,7,8),true,(24787/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 32, 161, 162, 44, 3],⟨areaIndex (2,3,8),true,(60237/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(60237/500000)⟩, ⟨areaIndex (2,7,8),true,(24787/250000)⟩, ⟨areaIndex (3,7,9),true,(153797/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(64671/100000)⟩, ⟨areaIndex (2,3,7),true,(138883/1000000)⟩, ⟨areaIndex (0,1,8),true,(3049/25000)⟩,
   ⟨areaIndex (1,5,7),true,(19077/100000)⟩, ⟨areaIndex (0,7,8),true,(26421/200000)⟩, ⟨areaIndex (7,8,9),true,(24137/200000)⟩,
   ⟨areaIndex (0,4,7),true,(87501/500000)⟩, ⟨areaIndex (1,2,7),true,(124473/1000000)⟩, ⟨areaIndex (1,7,8),true,(51857/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 33, 162, 163, 176, 37, 170],⟨areaIndex (2,8,9),true,(49861/500000)⟩⟩, .regular ⟨.polynomial 27,[2, 163],⟨areaIndex (2,3,5),true,(349499/500000)⟩⟩,
   .regular ⟨.polynomial 28,[203, 11, 176],⟨areaIndex (0,2,4),true,(180501/500000)⟩⟩, .regular ⟨.polynomial 30,[12, 193, 31],⟨areaIndex (0,4,9),true,(187133/500000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 194, 12],⟨areaIndex (0,8,9),true,(34579/100000)⟩⟩, .regular ⟨.polynomial 32,[188, 185, 7],⟨areaIndex (1,3,9),true,(339797/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[17, 186, 14],⟨areaIndex (1,8,9),true,(317399/1000000)⟩⟩, .regular ⟨.polynomial 34,[7, 34, 173],⟨areaIndex (2,3,4),true,(159451/500000)⟩⟩,
   .regular ⟨.polynomial 35,[181, 9, 41],⟨areaIndex (2,5,8),true,(83949/250000)⟩⟩, .regular ⟨.polynomial 1,[23, 185, 195, 7, 160],⟨areaIndex (2,5,9),true,(28219/200000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 183, 8, 184, 23],⟨areaIndex (2,3,7),true,(27787/200000)⟩⟩, .regular ⟨.polynomial 36,[9, 173, 0, 174, 14],⟨areaIndex (2,3,8),true,(60249/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(60249/500000)⟩, ⟨areaIndex (2,3,7),true,(27787/200000)⟩, ⟨areaIndex (2,5,9),true,(28219/200000)⟩,
   ⟨areaIndex (2,5,8),true,(83949/250000)⟩, ⟨areaIndex (2,3,4),true,(159451/500000)⟩, ⟨areaIndex (1,8,9),true,(317399/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(339797/1000000)⟩, ⟨areaIndex (0,8,9),true,(34579/100000)⟩, ⟨areaIndex (0,4,9),true,(187133/500000)⟩,
   ⟨areaIndex (0,2,4),true,(180501/500000)⟩, ⟨areaIndex (2,3,5),true,(349499/500000)⟩, ⟨areaIndex (2,8,9),true,(49861/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 8,[30, 195, 185, 33, 186, 196, 163],⟨areaIndex (4,5,7),true,(173387/1000000)⟩⟩, .regular ⟨.polynomial 9,[186, 195, 14, 197, 4, 196, 164],⟨areaIndex (5,7,8),true,(28809/200000)⟩⟩,
   .regular ⟨.polynomial 38,[38, 41, 177, 11, 210, 32, 26],⟨areaIndex (0,5,8),true,(16041/100000)⟩⟩, .regular ⟨.polynomial 39,[36, 188, 182, 29, 198, 33, 133],⟨areaIndex (1,4,7),true,(179391/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[173, 40, 11, 184, 12, 179, 160],⟨areaIndex (0,4,8),true,(30069/250000)⟩⟩, .regular ⟨.polynomial 11,[174, 201, 10, 185, 37, 180, 161],⟨areaIndex (1,4,8),true,(146881/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[194, 2, 12, 192, 204, 185, 169],⟨areaIndex (4,7,9),true,(106961/1000000)⟩⟩, .regular ⟨.polynomial 12,[17, 176, 9, 185, 195, 179, 163],⟨areaIndex (2,4,8),true,(52797/500000)⟩⟩,
   .regular ⟨.polynomial 13,[188, 19, 38, 181, 18, 177, 32],⟨areaIndex (5,8,9),true,(167527/1000000)⟩⟩, .regular ⟨.polynomial 15,[217, 4, 187],⟨areaIndex (0,3,4),true,(76569/250000)⟩⟩,
   .regular ⟨.polynomial 41,[218, 7, 185],⟨areaIndex (0,3,5),true,(34641/100000)⟩⟩, .regular ⟨.polynomial 16,[33, 206, 12],⟨areaIndex (1,2,3),true,(44551/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(44551/125000)⟩, ⟨areaIndex (0,3,5),true,(34641/100000)⟩, ⟨areaIndex (0,3,4),true,(76569/250000)⟩,
   ⟨areaIndex (5,8,9),true,(167527/1000000)⟩, ⟨areaIndex (2,4,8),true,(52797/500000)⟩, ⟨areaIndex (4,7,9),true,(106961/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(146881/1000000)⟩, ⟨areaIndex (0,4,8),true,(30069/250000)⟩, ⟨areaIndex (1,4,7),true,(179391/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(16041/100000)⟩, ⟨areaIndex (5,7,8),true,(28809/200000)⟩, ⟨areaIndex (4,5,7),true,(173387/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 42,[34, 8, 198],⟨areaIndex (1,2,4),true,(6201/15625)⟩⟩, .regular ⟨.polynomial 17,[207, 7, 191],⟨areaIndex (1,3,4),true,(332881/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 206, 7],⟨areaIndex (1,4,9),true,(47419/125000)⟩⟩, .regular ⟨.polynomial 19,[15, 7, 193],⟨areaIndex (2,3,4),true,(79773/250000)⟩⟩,
   .regular ⟨.polynomial 20,[202, 201, 15],⟨areaIndex (2,4,5),true,(359387/1000000)⟩⟩, .regular ⟨.polynomial 21,[202, 30, 15],⟨areaIndex (2,5,8),true,(336193/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[193, 192, 16],⟨areaIndex (3,5,7),true,(66009/200000)⟩⟩, .regular ⟨.polynomial 23,[194, 192, 10],⟨areaIndex (3,5,9),true,(353527/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[8],⟨areaIndex (1,2,5),true,(44551/125000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,5),false,(170227/250000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,3,4),false,(640613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[189, 198, 20, 231, 141, 218, 41],⟨areaIndex (1,7,8),true,(52089/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(52089/500000)⟩, ⟨areaIndex (2,3,4),false,(640613/1000000)⟩, ⟨areaIndex (2,4,5),false,(170227/250000)⟩,
   ⟨areaIndex (1,2,5),true,(44551/125000)⟩, ⟨areaIndex (3,5,9),true,(353527/1000000)⟩, ⟨areaIndex (3,5,7),true,(66009/200000)⟩,
   ⟨areaIndex (2,5,8),true,(336193/1000000)⟩, ⟨areaIndex (2,4,5),true,(359387/1000000)⟩, ⟨areaIndex (2,3,4),true,(79773/250000)⟩,
   ⟨areaIndex (1,4,9),true,(47419/125000)⟩, ⟨areaIndex (1,3,4),true,(332881/1000000)⟩, ⟨areaIndex (1,2,4),true,(6201/15625)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[188, 17, 226, 45, 247, 11, 222],⟨areaIndex (1,2,7),true,(125107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[188, 26, 220, 0, 246, 34, 15],⟨areaIndex (0,4,7),true,(88033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[188, 212, 22, 1, 31, 37, 195],⟨areaIndex (7,8,9),true,(121451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[187, 41, 219, 222, 44, 235, 34],⟨areaIndex (0,7,8),true,(33181/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[158, 9, 213, 29, 7, 224],⟨areaIndex (1,5,7),true,(38367/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[159, 204, 11, 29, 252, 251, 249],⟨areaIndex (0,1,8),true,(24401/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 29, 215, 216, 14, 40],⟨areaIndex (2,3,7),true,(139053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 30, 216, 217, 161, 211],⟨areaIndex (3,5,7),false,(323269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 31, 217, 218, 220, 209, 12],⟨areaIndex (3,7,9),true,(153987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[190, 202, 206, 211, 2, 219, 215],⟨areaIndex (2,7,8),true,(99171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 32, 208, 209, 44, 3],⟨areaIndex (2,3,8),true,(120547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 33, 209, 210, 223, 37, 217],⟨areaIndex (2,8,9),true,(49959/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(49959/500000)⟩, ⟨areaIndex (2,3,8),true,(120547/1000000)⟩, ⟨areaIndex (2,7,8),true,(99171/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(153987/1000000)⟩, ⟨areaIndex (3,5,7),false,(323269/500000)⟩, ⟨areaIndex (2,3,7),true,(139053/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(24401/200000)⟩, ⟨areaIndex (1,5,7),true,(38367/200000)⟩, ⟨areaIndex (0,7,8),true,(33181/250000)⟩,
   ⟨areaIndex (7,8,9),true,(121451/1000000)⟩, ⟨areaIndex (0,4,7),true,(88033/500000)⟩, ⟨areaIndex (1,2,7),true,(125107/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 27,[2, 210],⟨areaIndex (2,3,5),true,(699021/1000000)⟩⟩, .regular ⟨.polynomial 28,[250, 11, 223],⟨areaIndex (0,2,4),true,(181033/500000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 240, 31],⟨areaIndex (0,4,9),true,(376027/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 241, 12],⟨areaIndex (0,8,9),true,(13887/40000)⟩⟩,
   .regular ⟨.polynomial 32,[235, 232, 7],⟨areaIndex (1,3,9),true,(339987/1000000)⟩⟩, .regular ⟨.polynomial 33,[17, 233, 14],⟨areaIndex (1,8,9),true,(318629/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 34, 220],⟨areaIndex (2,3,4),true,(319141/1000000)⟩⟩, .regular ⟨.polynomial 35,[228, 9, 41],⟨areaIndex (2,5,8),true,(42027/125000)⟩⟩,
   .regular ⟨.polynomial 1,[23, 232, 242, 7, 207],⟨areaIndex (2,5,9),true,(141433/1000000)⟩⟩, .regular ⟨.polynomial 2,[2, 230, 8, 231, 23],⟨areaIndex (2,3,7),true,(69531/500000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 220, 0, 221, 14],⟨areaIndex (2,3,8),true,(15069/125000)⟩⟩, .regular ⟨.polynomial 8,[30, 242, 232, 33, 233, 243, 210],⟨areaIndex (4,5,7),true,(173983/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(173983/1000000)⟩, ⟨areaIndex (2,3,8),true,(15069/125000)⟩, ⟨areaIndex (2,3,7),true,(69531/500000)⟩,
   ⟨areaIndex (2,5,9),true,(141433/1000000)⟩, ⟨areaIndex (2,5,8),true,(42027/125000)⟩, ⟨areaIndex (2,3,4),true,(319141/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(318629/1000000)⟩, ⟨areaIndex (1,3,9),true,(339987/1000000)⟩, ⟨areaIndex (0,8,9),true,(13887/40000)⟩,
   ⟨areaIndex (0,4,9),true,(376027/1000000)⟩, ⟨areaIndex (0,2,4),true,(181033/500000)⟩, ⟨areaIndex (2,3,5),true,(699021/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 9,[233, 242, 14, 244, 4, 243, 211],⟨areaIndex (5,7,8),true,(72061/500000)⟩⟩, .regular ⟨.polynomial 38,[38, 41, 224, 11, 257, 32, 26],⟨areaIndex (0,5,8),true,(32367/200000)⟩⟩,
   .regular ⟨.polynomial 39,[36, 235, 229, 29, 245, 33, 180],⟨areaIndex (1,4,7),true,(22577/125000)⟩⟩, .regular ⟨.polynomial 10,[220, 40, 11, 231, 12, 226, 207],⟨areaIndex (0,4,8),true,(121043/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[221, 248, 10, 232, 37, 227, 208],⟨areaIndex (1,4,8),true,(36893/250000)⟩⟩, .regular ⟨.polynomial 40,[241, 2, 12, 239, 251, 232, 216],⟨areaIndex (4,7,9),true,(107151/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 223, 9, 232, 242, 226, 210],⟨areaIndex (2,4,8),true,(21127/200000)⟩⟩, .regular ⟨.polynomial 13,[235, 19, 38, 228, 18, 224, 32],⟨areaIndex (5,8,9),true,(84079/500000)⟩⟩,
   .regular ⟨.polynomial 15,[264, 4, 234],⟨areaIndex (0,3,4),true,(307043/1000000)⟩⟩, .regular ⟨.polynomial 41,[265, 7, 232],⟨areaIndex (0,3,5),true,(69567/200000)⟩⟩,
   .regular ⟨.polynomial 16,[33, 253, 12],⟨areaIndex (1,2,3),true,(357169/1000000)⟩⟩, .regular ⟨.polynomial 42,[34, 8, 245],⟨areaIndex (1,2,4),true,(398723/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(398723/1000000)⟩, ⟨areaIndex (1,2,3),true,(357169/1000000)⟩, ⟨areaIndex (0,3,5),true,(69567/200000)⟩,
   ⟨areaIndex (0,3,4),true,(307043/1000000)⟩, ⟨areaIndex (5,8,9),true,(84079/500000)⟩, ⟨areaIndex (2,4,8),true,(21127/200000)⟩,
   ⟨areaIndex (4,7,9),true,(107151/1000000)⟩, ⟨areaIndex (1,4,8),true,(36893/250000)⟩, ⟨areaIndex (0,4,8),true,(121043/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(22577/125000)⟩, ⟨areaIndex (0,5,8),true,(32367/200000)⟩, ⟨areaIndex (5,7,8),true,(72061/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 17,[254, 7, 238],⟨areaIndex (1,3,4),true,(83393/250000)⟩⟩, .regular ⟨.polynomial 18,[10, 253, 7],⟨areaIndex (1,4,9),true,(380767/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[15, 7, 240],⟨areaIndex (2,3,4),true,(319187/1000000)⟩⟩, .regular ⟨.polynomial 20,[249, 248, 15],⟨areaIndex (2,4,5),true,(359983/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[249, 30, 15],⟨areaIndex (2,5,8),true,(336293/1000000)⟩⟩, .regular ⟨.polynomial 22,[240, 239, 16],⟨areaIndex (3,5,7),true,(165061/500000)⟩⟩,
   .regular ⟨.polynomial 23,[241, 239, 10],⟨areaIndex (3,5,9),true,(177079/500000)⟩⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (1,2,5),true,(357169/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,5),false,(680813/1000000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (2,3,4),false,(640017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[236, 245, 20, 278, 188, 265, 41],⟨areaIndex (1,7,8),true,(104291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[235, 17, 273, 45, 294, 11, 269],⟨areaIndex (1,2,7),true,(15663/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(15663/125000)⟩, ⟨areaIndex (1,7,8),true,(104291/1000000)⟩, ⟨areaIndex (2,3,4),false,(640017/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(680813/1000000)⟩, ⟨areaIndex (1,2,5),true,(357169/1000000)⟩, ⟨areaIndex (3,5,9),true,(177079/500000)⟩,
   ⟨areaIndex (3,5,7),true,(165061/500000)⟩, ⟨areaIndex (2,5,8),true,(336293/1000000)⟩, ⟨areaIndex (2,4,5),true,(359983/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(319187/1000000)⟩, ⟨areaIndex (1,4,9),true,(380767/1000000)⟩, ⟨areaIndex (1,3,4),true,(83393/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[235, 26, 267, 0, 293, 34, 15],⟨areaIndex (0,4,7),true,(44101/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[235, 259, 22, 1, 31, 37, 242],⟨areaIndex (7,8,9),true,(24331/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[234, 41, 266, 269, 44, 282, 34],⟨areaIndex (0,7,8),true,(33231/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[205, 9, 260, 29, 7, 271],⟨areaIndex (1,5,7),true,(96071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[206, 251, 11, 29, 299, 298, 296],⟨areaIndex (0,1,8),true,(122013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 29, 262, 263, 14, 40],⟨areaIndex (2,3,7),true,(8693/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 30, 263, 264, 208, 258],⟨areaIndex (3,5,7),false,(323251/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 31, 264, 265, 267, 256, 12],⟨areaIndex (3,7,9),true,(77041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[237, 249, 253, 258, 2, 266, 262],⟨areaIndex (2,7,8),true,(12397/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 32, 255, 256, 44, 3],⟨areaIndex (2,3,8),true,(60281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 33, 256, 257, 270, 37, 264],⟨areaIndex (2,8,9),true,(99967/1000000)⟩⟩, .regular ⟨.polynomial 27,[2, 257],⟨areaIndex (2,3,5),true,(349513/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(349513/500000)⟩, ⟨areaIndex (2,8,9),true,(99967/1000000)⟩, ⟨areaIndex (2,3,8),true,(60281/500000)⟩,
   ⟨areaIndex (2,7,8),true,(12397/125000)⟩, ⟨areaIndex (3,7,9),true,(77041/500000)⟩, ⟨areaIndex (3,5,7),false,(323251/500000)⟩,
   ⟨areaIndex (2,3,7),true,(8693/62500)⟩, ⟨areaIndex (0,1,8),true,(122013/1000000)⟩, ⟨areaIndex (1,5,7),true,(96071/500000)⟩,
   ⟨areaIndex (0,7,8),true,(33231/250000)⟩, ⟨areaIndex (7,8,9),true,(24331/200000)⟩, ⟨areaIndex (0,4,7),true,(44101/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 28,[297, 11, 270],⟨areaIndex (0,2,4),true,(90601/250000)⟩⟩, .regular ⟨.polynomial 30,[12, 287, 31],⟨areaIndex (0,4,9),true,(75311/200000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 288, 12],⟨areaIndex (0,8,9),true,(347579/1000000)⟩⟩, .regular ⟨.polynomial 32,[282, 279, 7],⟨areaIndex (1,3,9),true,(170041/500000)⟩⟩,
   .regular ⟨.polynomial 33,[17, 280, 14],⟨areaIndex (1,8,9),true,(159473/500000)⟩⟩, .regular ⟨.polynomial 34,[7, 34, 267],⟨areaIndex (2,3,4),true,(319197/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[275, 9, 41],⟨areaIndex (2,5,8),true,(168149/500000)⟩⟩, .regular ⟨.polynomial 1,[23, 279, 289, 7, 254],⟨areaIndex (2,5,9),true,(4423/31250)⟩⟩,
   .regular ⟨.polynomial 2,[2, 277, 8, 278, 23],⟨areaIndex (2,3,7),true,(13909/100000)⟩⟩, .regular ⟨.polynomial 36,[9, 267, 0, 268, 14],⟨areaIndex (2,3,8),true,(120563/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[30, 289, 279, 33, 280, 290, 257],⟨areaIndex (4,5,7),true,(43539/250000)⟩⟩, .regular ⟨.polynomial 9,[280, 289, 14, 291, 4, 290, 258],⟨areaIndex (5,7,8),true,(144137/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(144137/1000000)⟩, ⟨areaIndex (4,5,7),true,(43539/250000)⟩, ⟨areaIndex (2,3,8),true,(120563/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(13909/100000)⟩, ⟨areaIndex (2,5,9),true,(4423/31250)⟩, ⟨areaIndex (2,5,8),true,(168149/500000)⟩,
   ⟨areaIndex (2,3,4),true,(319197/1000000)⟩, ⟨areaIndex (1,8,9),true,(159473/500000)⟩, ⟨areaIndex (1,3,9),true,(170041/500000)⟩,
   ⟨areaIndex (0,8,9),true,(347579/1000000)⟩, ⟨areaIndex (0,4,9),true,(75311/200000)⟩, ⟨areaIndex (0,2,4),true,(90601/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 38,[38, 41, 271, 11, 304, 32, 26],⟨areaIndex (0,5,8),true,(162379/1000000)⟩⟩, .regular ⟨.polynomial 39,[36, 282, 276, 29, 292, 33, 227],⟨areaIndex (1,4,7),true,(90491/500000)⟩⟩,
   .regular ⟨.polynomial 10,[267, 40, 11, 278, 12, 273, 254],⟨areaIndex (0,4,8),true,(12131/100000)⟩⟩, .regular ⟨.polynomial 11,[268, 295, 10, 279, 37, 274, 255],⟨areaIndex (1,4,8),true,(18471/125000)⟩⟩,
   .regular ⟨.polynomial 40,[288, 2, 12, 286, 298, 279, 263],⟨areaIndex (4,7,9),true,(107213/1000000)⟩⟩, .regular ⟨.polynomial 12,[17, 270, 9, 279, 289, 273, 257],⟨areaIndex (2,4,8),true,(105647/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[282, 19, 38, 275, 18, 271, 32],⟨areaIndex (5,8,9),true,(168409/1000000)⟩⟩, .regular ⟨.polynomial 15,[311, 4, 281],⟨areaIndex (0,3,4),true,(30731/100000)⟩⟩,
   .regular ⟨.polynomial 41,[312, 7, 279],⟨areaIndex (0,3,5),true,(348379/1000000)⟩⟩, .regular ⟨.polynomial 16,[33, 300, 12],⟨areaIndex (1,2,3),true,(178697/500000)⟩⟩,
   .regular ⟨.polynomial 42,[34, 8, 292],⟨areaIndex (1,2,4),true,(199643/500000)⟩⟩, .regular ⟨.polynomial 17,[301, 7, 285],⟨areaIndex (1,3,4),true,(41721/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(41721/125000)⟩, ⟨areaIndex (1,2,4),true,(199643/500000)⟩, ⟨areaIndex (1,2,3),true,(178697/500000)⟩,
   ⟨areaIndex (0,3,5),true,(348379/1000000)⟩, ⟨areaIndex (0,3,4),true,(30731/100000)⟩, ⟨areaIndex (5,8,9),true,(168409/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(105647/1000000)⟩, ⟨areaIndex (4,7,9),true,(107213/1000000)⟩, ⟨areaIndex (1,4,8),true,(18471/125000)⟩,
   ⟨areaIndex (0,4,8),true,(12131/100000)⟩, ⟨areaIndex (1,4,7),true,(90491/500000)⟩, ⟨areaIndex (0,5,8),true,(162379/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 18,[10, 300, 7],⟨areaIndex (1,4,9),true,(76239/200000)⟩⟩, .regular ⟨.polynomial 19,[15, 7, 287],⟨areaIndex (2,3,4),true,(31921/100000)⟩⟩,
   .regular ⟨.polynomial 20,[296, 295, 15],⟨areaIndex (2,4,5),true,(90039/250000)⟩⟩, .regular ⟨.polynomial 21,[296, 30, 15],⟨areaIndex (2,5,8),true,(336313/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[287, 286, 16],⟨areaIndex (3,5,7),true,(330137/1000000)⟩⟩, .regular ⟨.polynomial 23,[288, 286, 10],⟨areaIndex (3,5,9),true,(354409/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[8],⟨areaIndex (1,2,5),true,(178697/500000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (2,4,5),false,(68079/100000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,3,4),false,(159961/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[283, 292, 20, 325, 235, 312, 41],⟨areaIndex (1,7,8),true,(104323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[282, 17, 320, 45, 341, 11, 316],⟨areaIndex (1,2,7),true,(125363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[282, 26, 314, 0, 340, 34, 15],⟨areaIndex (0,4,7),true,(88257/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(88257/500000)⟩, ⟨areaIndex (1,2,7),true,(125363/1000000)⟩, ⟨areaIndex (1,7,8),true,(104323/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(159961/250000)⟩, ⟨areaIndex (2,4,5),false,(68079/100000)⟩, ⟨areaIndex (1,2,5),true,(178697/500000)⟩,
   ⟨areaIndex (3,5,9),true,(354409/1000000)⟩, ⟨areaIndex (3,5,7),true,(330137/1000000)⟩, ⟨areaIndex (2,5,8),true,(336313/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(90039/250000)⟩, ⟨areaIndex (2,3,4),true,(31921/100000)⟩, ⟨areaIndex (1,4,9),true,(76239/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[282, 306, 22, 1, 31, 37, 289],⟨areaIndex (7,8,9),true,(121707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[281, 41, 313, 316, 44, 329, 34],⟨areaIndex (0,7,8),true,(132983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[252, 9, 307, 29, 7, 318],⟨areaIndex (1,5,7),true,(19223/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[253, 298, 11, 29, 346, 345, 343],⟨areaIndex (0,1,8),true,(24403/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 29, 309, 310, 14, 40],⟨areaIndex (2,3,7),true,(139097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 30, 310, 311, 255, 305],⟨areaIndex (3,5,7),false,(646493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 31, 311, 312, 314, 303, 12],⟨areaIndex (3,7,9),true,(77059/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[284, 296, 300, 305, 2, 313, 309],⟨areaIndex (2,7,8),true,(99177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 32, 302, 303, 44, 3],⟨areaIndex (2,3,8),true,(60283/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 33, 303, 304, 317, 37, 311],⟨areaIndex (2,8,9),true,(49991/500000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 304],⟨areaIndex (2,3,5),true,(699027/1000000)⟩⟩, .regular ⟨.polynomial 28,[344, 11, 317],⟨areaIndex (0,2,4),true,(181257/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(181257/500000)⟩, ⟨areaIndex (2,3,5),true,(699027/1000000)⟩, ⟨areaIndex (2,8,9),true,(49991/500000)⟩,
   ⟨areaIndex (2,3,8),true,(60283/500000)⟩, ⟨areaIndex (2,7,8),true,(99177/1000000)⟩, ⟨areaIndex (3,7,9),true,(77059/500000)⟩,
   ⟨areaIndex (3,5,7),false,(646493/1000000)⟩, ⟨areaIndex (2,3,7),true,(139097/1000000)⟩, ⟨areaIndex (0,1,8),true,(24403/200000)⟩,
   ⟨areaIndex (1,5,7),true,(19223/100000)⟩, ⟨areaIndex (0,7,8),true,(132983/1000000)⟩, ⟨areaIndex (7,8,9),true,(121707/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 30,[12, 334, 31],⟨areaIndex (0,4,9),true,(376727/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 335, 12],⟨areaIndex (0,8,9),true,(34769/100000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 329, 9],⟨areaIndex (1,2,3),true,(17873/50000)⟩⟩, .regular ⟨.polynomial 32,[330, 327, 8],⟨areaIndex (1,3,9),true,(170059/500000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 328, 15],⟨areaIndex (1,8,9),true,(31903/100000)⟩⟩, .regular ⟨.polynomial 35,[322, 9, 41],⟨areaIndex (2,5,8),true,(168157/500000)⟩⟩,
   .regular ⟨.polynomial 1,[23, 326, 336, 7, 301],⟨areaIndex (2,5,9),true,(70783/500000)⟩⟩, .regular ⟨.polynomial 8,[28, 334, 324, 31, 325, 335, 302],⟨areaIndex (4,5,7),true,(34841/200000)⟩⟩,
   .regular ⟨.polynomial 9,[325, 334, 12, 336, 2, 335, 303],⟨areaIndex (5,7,8),true,(7207/50000)⟩⟩, .regular ⟨.polynomial 38,[36, 39, 316, 9, 349, 30, 24],⟨areaIndex (0,5,8),true,(508/3125)⟩⟩,
   .regular ⟨.polynomial 39,[34, 327, 321, 27, 337, 31, 272],⟨areaIndex (1,4,7),true,(181089/1000000)⟩⟩, .regular ⟨.polynomial 10,[312, 38, 9, 323, 10, 318, 299],⟨areaIndex (0,4,8),true,(121403/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(121403/1000000)⟩, ⟨areaIndex (1,4,7),true,(181089/1000000)⟩, ⟨areaIndex (0,5,8),true,(508/3125)⟩,
   ⟨areaIndex (5,7,8),true,(7207/50000)⟩, ⟨areaIndex (4,5,7),true,(34841/200000)⟩, ⟨areaIndex (2,5,9),true,(70783/500000)⟩,
   ⟨areaIndex (2,5,8),true,(168157/500000)⟩, ⟨areaIndex (1,8,9),true,(31903/100000)⟩, ⟨areaIndex (1,3,9),true,(170059/500000)⟩,
   ⟨areaIndex (1,2,3),true,(17873/50000)⟩, ⟨areaIndex (0,8,9),true,(34769/100000)⟩, ⟨areaIndex (0,4,9),true,(376727/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 11,[313, 340, 7, 324, 35, 319, 300],⟨areaIndex (1,4,8),true,(73913/500000)⟩⟩, .regular ⟨.polynomial 40,[333, 2, 9, 331, 343, 324, 308],⟨areaIndex (4,7,9),true,(3351/31250)⟩⟩,
   .regular ⟨.polynomial 12,[15, 315, 7, 324, 334, 318, 302],⟨areaIndex (2,4,8),true,(2113/20000)⟩⟩, .regular ⟨.polynomial 13,[327, 17, 36, 320, 16, 316, 30],⟨areaIndex (5,8,9),true,(84241/500000)⟩⟩,
   .regular ⟨.polynomial 15,[356, 4, 326],⟨areaIndex (0,3,4),true,(307403/1000000)⟩⟩, .regular ⟨.polynomial 41,[357, 7, 324],⟨areaIndex (0,3,5),true,(4357/12500)⟩⟩,
   .regular ⟨.polynomial 42,[31, 7, 336],⟨areaIndex (1,2,4),true,(99863/250000)⟩⟩, .regular ⟨.polynomial 17,[345, 6, 329],⟨areaIndex (1,3,4),true,(166913/500000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 344, 6],⟨areaIndex (1,4,9),true,(381321/1000000)⟩⟩, .regular ⟨.polynomial 19,[24, 6, 331],⟨areaIndex (2,3,4),true,(19951/62500)⟩⟩,
   .regular ⟨.polynomial 20,[340, 339, 14],⟨areaIndex (2,4,5),true,(72041/200000)⟩⟩, .regular ⟨.polynomial 22,[330, 329, 14],⟨areaIndex (3,5,7),true,(16507/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(16507/50000)⟩, ⟨areaIndex (2,4,5),true,(72041/200000)⟩, ⟨areaIndex (2,3,4),true,(19951/62500)⟩,
   ⟨areaIndex (1,4,9),true,(381321/1000000)⟩, ⟨areaIndex (1,3,4),true,(166913/500000)⟩, ⟨areaIndex (1,2,4),true,(99863/250000)⟩,
   ⟨areaIndex (0,3,5),true,(4357/12500)⟩, ⟨areaIndex (0,3,4),true,(307403/1000000)⟩, ⟨areaIndex (5,8,9),true,(84241/500000)⟩,
   ⟨areaIndex (2,4,8),true,(2113/20000)⟩, ⟨areaIndex (4,7,9),true,(3351/31250)⟩, ⟨areaIndex (1,4,8),true,(73913/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 23,[331, 329, 8],⟨areaIndex (3,5,9),true,(177241/500000)⟩⟩, .regular ⟨.polynomial 24,[22],⟨areaIndex (1,2,5),true,(17873/50000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (2,4,5),false,(42549/62500)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,4),false,(127959/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[326, 335, 18, 368, 278, 355, 37],⟨areaIndex (1,7,8),true,(26083/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[325, 15, 363, 41, 384, 10, 359],⟨areaIndex (1,2,7),true,(125381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[325, 37, 357, 0, 383, 30, 13],⟨areaIndex (0,4,7),true,(176551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[325, 349, 20, 1, 26, 33, 332],⟨areaIndex (7,8,9),true,(60861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[324, 37, 356, 359, 40, 372, 30],⟨areaIndex (0,7,8),true,(133/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[295, 9, 350, 40, 7, 361],⟨areaIndex (1,5,7),true,(38451/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 26, 351, 352, 12, 35],⟨areaIndex (2,3,7),true,(139099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[8, 27, 352, 353, 297, 347],⟨areaIndex (3,5,7),false,(646491/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(646491/1000000)⟩, ⟨areaIndex (2,3,7),true,(139099/1000000)⟩, ⟨areaIndex (1,5,7),true,(38451/200000)⟩,
   ⟨areaIndex (0,7,8),true,(133/1000)⟩, ⟨areaIndex (7,8,9),true,(60861/500000)⟩, ⟨areaIndex (0,4,7),true,(176551/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(125381/1000000)⟩, ⟨areaIndex (1,7,8),true,(26083/250000)⟩, ⟨areaIndex (2,3,4),false,(127959/200000)⟩,
   ⟨areaIndex (2,4,5),false,(42549/62500)⟩, ⟨areaIndex (1,2,5),true,(17873/50000)⟩, ⟨areaIndex (3,5,9),true,(177241/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 28, 353, 354, 356, 345, 11],⟨areaIndex (3,7,9),true,(154129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 28, 343, 344, 38, 2],⟨areaIndex (2,3,8),true,(120567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[2, 29, 344, 345, 358, 31, 352],⟨areaIndex (2,8,9),true,(49993/500000)⟩⟩, .regular ⟨.polynomial 28,[384, 8, 357],⟨areaIndex (0,2,4),true,(362551/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 374, 26],⟨areaIndex (0,4,9),true,(376783/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 375, 9],⟨areaIndex (0,8,9),true,(173861/500000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 369, 7],⟨areaIndex (1,2,3),true,(8937/25000)⟩⟩, .regular ⟨.polynomial 32,[370, 367, 6],⟨areaIndex (1,3,9),true,(340129/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 368, 12],⟨areaIndex (1,8,9),true,(159527/500000)⟩⟩, .regular ⟨.polynomial 1,[19, 365, 375, 46, 340],⟨areaIndex (2,5,9),true,(5663/40000)⟩⟩,
   .regular ⟨.polynomial 8,[23, 373, 363, 26, 364, 374, 341],⟨areaIndex (4,5,7),true,(174219/1000000)⟩⟩, .regular ⟨.polynomial 38,[29, 32, 354, 7, 387, 24, 19],⟨areaIndex (0,5,8),true,(162617/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(162617/1000000)⟩, ⟨areaIndex (4,5,7),true,(174219/1000000)⟩, ⟨areaIndex (2,5,9),true,(5663/40000)⟩,
   ⟨areaIndex (1,8,9),true,(159527/500000)⟩, ⟨areaIndex (1,3,9),true,(340129/1000000)⟩, ⟨areaIndex (1,2,3),true,(8937/25000)⟩,
   ⟨areaIndex (0,8,9),true,(173861/500000)⟩, ⟨areaIndex (0,4,9),true,(376783/1000000)⟩, ⟨areaIndex (0,2,4),true,(362551/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(49993/500000)⟩, ⟨areaIndex (2,3,8),true,(120567/1000000)⟩, ⟨areaIndex (3,7,9),true,(154129/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 39,[28, 365, 359, 22, 375, 25, 310],⟨areaIndex (1,4,7),true,(566/3125)⟩⟩, .regular ⟨.polynomial 10,[350, 31, 7, 361, 8, 356, 337],⟨areaIndex (0,4,8),true,(60717/500000)⟩⟩,
   .regular ⟨.polynomial 11,[351, 378, 5, 362, 29, 357, 338],⟨areaIndex (1,4,8),true,(147843/1000000)⟩⟩, .regular ⟨.polynomial 40,[371, 2, 7, 369, 381, 362, 346],⟨areaIndex (4,7,9),true,(107237/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[53, 353, 6, 362, 372, 356, 340],⟨areaIndex (2,4,8),true,(105651/1000000)⟩⟩, .regular ⟨.polynomial 13,[365, 14, 30, 358, 54, 354, 25],⟨areaIndex (5,8,9),true,(84251/500000)⟩⟩,
   .regular ⟨.polynomial 15,[394, 4, 364],⟨areaIndex (0,3,4),true,(153717/500000)⟩⟩, .regular ⟨.polynomial 41,[395, 7, 362],⟨areaIndex (0,3,5),true,(348617/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[26, 7, 374],⟨areaIndex (1,2,4),true,(399501/1000000)⟩⟩, .regular ⟨.polynomial 17,[383, 6, 367],⟨areaIndex (1,3,4),true,(333843/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 382, 6],⟨areaIndex (1,4,9),true,(381357/1000000)⟩⟩, .regular ⟨.polynomial 19,[21, 6, 369],⟨areaIndex (2,3,4),true,(159609/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(159609/500000)⟩, ⟨areaIndex (1,4,9),true,(381357/1000000)⟩, ⟨areaIndex (1,3,4),true,(333843/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(399501/1000000)⟩, ⟨areaIndex (0,3,5),true,(348617/1000000)⟩, ⟨areaIndex (0,3,4),true,(153717/500000)⟩,
   ⟨areaIndex (5,8,9),true,(84251/500000)⟩, ⟨areaIndex (2,4,8),true,(105651/1000000)⟩, ⟨areaIndex (4,7,9),true,(107237/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(147843/1000000)⟩, ⟨areaIndex (0,4,8),true,(60717/500000)⟩, ⟨areaIndex (1,4,7),true,(566/3125)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 20,[378, 377, 13],⟨areaIndex (2,4,5),true,(360219/1000000)⟩⟩, .regular ⟨.polynomial 23,[368, 366, 7],⟨areaIndex (3,5,9),true,(177251/500000)⟩⟩,
   .regular ⟨.polynomial 24,[19],⟨areaIndex (1,2,5),true,(8937/25000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (2,4,5),false,(340391/500000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (2,3,4),false,(639781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[363, 372, 17, 405, 315, 392, 31],⟨areaIndex (1,7,8),true,(20867/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[362, 14, 400, 35, 421, 9, 396],⟨areaIndex (1,2,7),true,(62693/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[362, 32, 394, 0, 420, 27, 12],⟨areaIndex (0,4,7),true,(176563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[362, 386, 19, 1, 23, 29, 369],⟨areaIndex (7,8,9),true,(60863/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[361, 32, 393, 396, 77, 409, 27],⟨areaIndex (0,7,8),true,(26601/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[332, 46, 387, 35, 7, 398],⟨areaIndex (1,5,7),true,(96131/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 24, 388, 389, 11, 72],⟨areaIndex (2,3,7),true,(1391/10000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(1391/10000)⟩, ⟨areaIndex (1,5,7),true,(96131/500000)⟩, ⟨areaIndex (0,7,8),true,(26601/200000)⟩,
   ⟨areaIndex (7,8,9),true,(60863/500000)⟩, ⟨areaIndex (0,4,7),true,(176563/1000000)⟩, ⟨areaIndex (1,2,7),true,(62693/500000)⟩,
   ⟨areaIndex (1,7,8),true,(20867/200000)⟩, ⟨areaIndex (2,3,4),false,(639781/1000000)⟩, ⟨areaIndex (2,4,5),false,(340391/500000)⟩,
   ⟨areaIndex (1,2,5),true,(8937/25000)⟩, ⟨areaIndex (3,5,9),true,(177251/500000)⟩, ⟨areaIndex (2,4,5),true,(360219/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[8, 25, 389, 390, 334, 384],⟨areaIndex (3,5,7),false,(64649/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 26, 390, 391, 393, 382, 11],⟨areaIndex (3,7,9),true,(38533/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[1, 65, 380, 381, 394, 28, 388],⟨areaIndex (2,8,9),true,(99987/1000000)⟩⟩, .regular ⟨.polynomial 28,[420, 7, 393],⟨areaIndex (0,2,4),true,(362563/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 410, 24],⟨areaIndex (0,4,9),true,(471/1250)⟩⟩, .regular ⟨.polynomial 31,[7, 411, 8],⟨areaIndex (0,8,9),true,(347731/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 405, 6],⟨areaIndex (1,2,3),true,(178743/500000)⟩⟩, .regular ⟨.polynomial 32,[406, 403, 5],⟨areaIndex (1,3,9),true,(85033/250000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 404, 11],⟨areaIndex (1,8,9),true,(319061/1000000)⟩⟩, .regular ⟨.polynomial 1,[18, 401, 411, 82, 376],⟨areaIndex (2,5,9),true,(70789/500000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 409, 399, 24, 400, 410, 377],⟨areaIndex (4,5,7),true,(174223/1000000)⟩⟩, .regular ⟨.polynomial 38,[27, 30, 390, 7, 423, 22, 18],⟨areaIndex (0,5,8),true,(81317/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(81317/500000)⟩, ⟨areaIndex (4,5,7),true,(174223/1000000)⟩, ⟨areaIndex (2,5,9),true,(70789/500000)⟩,
   ⟨areaIndex (1,8,9),true,(319061/1000000)⟩, ⟨areaIndex (1,3,9),true,(85033/250000)⟩, ⟨areaIndex (1,2,3),true,(178743/500000)⟩,
   ⟨areaIndex (0,8,9),true,(347731/1000000)⟩, ⟨areaIndex (0,4,9),true,(471/1250)⟩, ⟨areaIndex (0,2,4),true,(362563/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(99987/1000000)⟩, ⟨areaIndex (3,7,9),true,(38533/250000)⟩, ⟨areaIndex (3,5,7),false,(64649/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 39,[26, 401, 395, 21, 411, 23, 346],⟨areaIndex (1,4,7),true,(181129/1000000)⟩⟩, .regular ⟨.polynomial 10,[386, 29, 7, 397, 8, 392, 373],⟨areaIndex (0,4,8),true,(121443/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[387, 414, 5, 398, 27, 393, 374],⟨areaIndex (1,4,8),true,(18481/125000)⟩⟩, .regular ⟨.polynomial 40,[407, 2, 7, 405, 417, 398, 382],⟨areaIndex (4,7,9),true,(107239/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[89, 389, 6, 398, 408, 392, 376],⟨areaIndex (2,4,8),true,(26413/250000)⟩⟩, .regular ⟨.polynomial 13,[401, 14, 28, 394, 90, 390, 24],⟨areaIndex (5,8,9),true,(42127/250000)⟩⟩,
   .regular ⟨.polynomial 15,[430, 4, 400],⟨areaIndex (0,3,4),true,(307443/1000000)⟩⟩, .regular ⟨.polynomial 41,[431, 7, 398],⟨areaIndex (0,3,5),true,(174317/500000)⟩⟩,
   .regular ⟨.polynomial 42,[25, 7, 410],⟨areaIndex (1,2,4),true,(79903/200000)⟩⟩, .regular ⟨.polynomial 17,[419, 6, 403],⟨areaIndex (1,3,4),true,(41731/125000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 418, 6],⟨areaIndex (1,4,9),true,(47671/125000)⟩⟩, .regular ⟨.polynomial 19,[57, 6, 405],⟨areaIndex (2,3,4),true,(319219/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(319219/1000000)⟩, ⟨areaIndex (1,4,9),true,(47671/125000)⟩, ⟨areaIndex (1,3,4),true,(41731/125000)⟩,
   ⟨areaIndex (1,2,4),true,(79903/200000)⟩, ⟨areaIndex (0,3,5),true,(174317/500000)⟩, ⟨areaIndex (0,3,4),true,(307443/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(42127/250000)⟩, ⟨areaIndex (2,4,8),true,(26413/250000)⟩, ⟨areaIndex (4,7,9),true,(107239/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(18481/125000)⟩, ⟨areaIndex (0,4,8),true,(121443/1000000)⟩, ⟨areaIndex (1,4,7),true,(181129/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 20,[414, 413, 13],⟨areaIndex (2,4,5),true,(360223/1000000)⟩⟩, .regular ⟨.polynomial 23,[404, 402, 7],⟨areaIndex (3,5,9),true,(88627/250000)⟩⟩,
   .regular ⟨.polynomial 24,[19],⟨areaIndex (1,2,5),true,(178743/500000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (2,4,5),false,(680781/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (2,3,4),false,(639777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[399, 408, 17, 441, 351, 428, 30],⟨areaIndex (1,7,8),true,(6521/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[398, 14, 436, 34, 457, 9, 432],⟨areaIndex (1,2,7),true,(31347/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[398, 31, 430, 0, 456, 27, 12],⟨areaIndex (0,4,7),true,(176567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[398, 422, 19, 1, 23, 29, 405],⟨areaIndex (7,8,9),true,(121727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[397, 31, 429, 432, 113, 445, 27],⟨areaIndex (0,7,8),true,(66503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 23, 423, 424, 426, 415, 8],⟨areaIndex (3,7,9),true,(154133/1000000)⟩⟩, .regular ⟨.polynomial 28,[452, 3, 425],⟨areaIndex (0,2,4),true,(362567/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(362567/1000000)⟩, ⟨areaIndex (3,7,9),true,(154133/1000000)⟩, ⟨areaIndex (0,7,8),true,(66503/500000)⟩,
   ⟨areaIndex (7,8,9),true,(121727/1000000)⟩, ⟨areaIndex (0,4,7),true,(176567/1000000)⟩, ⟨areaIndex (1,2,7),true,(31347/250000)⟩,
   ⟨areaIndex (1,7,8),true,(6521/62500)⟩, ⟨areaIndex (2,3,4),false,(639777/1000000)⟩, ⟨areaIndex (2,4,5),false,(680781/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(178743/500000)⟩, ⟨areaIndex (3,5,9),true,(88627/250000)⟩, ⟨areaIndex (2,4,5),true,(360223/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 31,[2, 442, 3],⟨areaIndex (0,8,9),true,(347733/1000000)⟩⟩, .regular ⟨.polynomial 43,[6, 436, 37],⟨areaIndex (1,2,3),true,(22343/62500)⟩⟩,
   .regular ⟨.polynomial 44,[7, 8, 114],⟨areaIndex (1,2,8),true,(328901/1000000)⟩⟩, .regular ⟨.polynomial 32,[438, 435, 4],⟨areaIndex (1,3,9),true,(340133/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 436, 7],⟨areaIndex (1,8,9),true,(319063/1000000)⟩⟩, .regular ⟨.polynomial 37,[467, 431, 440, 5, 363, 17, 407],⟨areaIndex (0,3,7),true,(105549/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[22, 25, 421, 6, 454, 17, 13],⟨areaIndex (0,5,8),true,(2033/12500)⟩⟩, .regular ⟨.polynomial 39,[21, 432, 426, 16, 442, 18, 377],⟨areaIndex (1,4,7),true,(45283/250000)⟩⟩,
   .regular ⟨.polynomial 11,[417, 444, 3, 428, 21, 423, 404],⟨areaIndex (1,4,8),true,(2957/20000)⟩⟩, .regular ⟨.polynomial 41,[457, 2, 424],⟨areaIndex (0,3,5),true,(2179/6250)⟩⟩,
   .regular ⟨.polynomial 45,[4, 452, 11],⟨areaIndex (0,3,9),true,(176341/500000)⟩⟩, .regular ⟨.polynomial 42,[16, 3, 437],⟨areaIndex (1,2,4),true,(2497/6250)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(2497/6250)⟩, ⟨areaIndex (0,3,9),true,(176341/500000)⟩, ⟨areaIndex (0,3,5),true,(2179/6250)⟩,
   ⟨areaIndex (1,4,8),true,(2957/20000)⟩, ⟨areaIndex (1,4,7),true,(45283/250000)⟩, ⟨areaIndex (0,5,8),true,(2033/12500)⟩,
   ⟨areaIndex (0,3,7),true,(105549/1000000)⟩, ⟨areaIndex (1,8,9),true,(319063/1000000)⟩, ⟨areaIndex (1,3,9),true,(340133/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(328901/1000000)⟩, ⟨areaIndex (1,2,3),true,(22343/62500)⟩, ⟨areaIndex (0,8,9),true,(347733/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(2179/6250)⟩, ⟨areaIndex (0,3,9),true,(176341/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(347733/1000000)⟩, ⟨areaIndex (1,2,3),true,(22343/62500)⟩, ⟨areaIndex (1,2,4),true,(2497/6250)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(31347/250000)⟩, ⟨areaIndex (1,2,8),true,(328901/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(340133/1000000)⟩, ⟨areaIndex (1,4,8),true,(2957/20000)⟩,
   ⟨areaIndex (1,7,8),true,(6521/62500)⟩, ⟨areaIndex (2,3,4),true,(319219/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(99177/1000000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmStage0
