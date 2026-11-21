module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmpmmpH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(79841/125000)), ((21139/200000),(201211/500000)), ((102461/200000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(135963/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(74563/100000)), ((212863/1000000),(136257/250000)), ((150123/250000),(907/1000)), ((476859/1000000),(879663/1000000)), ((71/100),(1)), ((119863/1000000),(262031/500000))]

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
  [⟨areaIndex (3,8,9),false,(78616882149/250000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (2,4,5),false,(379648460259/500000000000)⟩, ⟨areaIndex (2,3,8),false,(187780272689/500000000000)⟩, ⟨areaIndex (2,3,4),false,(85649027/100000000)⟩,
   ⟨areaIndex (1,5,9),false,(94969573309/100000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,4),false,(428696600697/500000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(47585531699/500000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(345982549/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(36894466639/100000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(6856841551/62500000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (78616882149/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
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
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (187780272689/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (36894466639/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (6856841551/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation3 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 9 1 3 4 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 9 1 3 5 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 0 2 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 0 5 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 2 4 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 2 5 7 8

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

def relation16 : Relation := .affine (0,3,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,5,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,3,7)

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

def terms24 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,2,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,8,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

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

def relation37 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 4 0 1 3 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 4 0 3 5 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 5 1 3 4 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,2,3) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 4 7 2 3 5 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 4 8 1 2 3 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,2,4,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,4,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (1,2,4) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,2,8) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 3 5 0 4 8 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 3 5 1 2 4 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (1,3,4,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[39, 38, 15],⟨areaIndex (1,5,9),true,(281171/1000000)⟩⟩, .regular ⟨.polynomial 1,[37, 32, 36, 33, 4],⟨areaIndex (2,3,7),true,(59587/500000)⟩⟩,
   .regular ⟨.polynomial 2,[61, 22, 55, 37, 14],⟨areaIndex (2,3,8),true,(28079/250000)⟩⟩, .regular ⟨.polynomial 3,[59, 23, 56, 33, 7],⟨areaIndex (0,5,8),true,(138177/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 20, 51, 27, 4],⟨areaIndex (0,4,8),true,(55007/500000)⟩⟩, .regular ⟨.polynomial 5,[49, 53, 29, 65, 47, 55, 16],⟨areaIndex (1,4,7),true,(21361/200000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 54, 27, 66, 48, 55, 17],⟨areaIndex (1,5,7),true,(137533/1000000)⟩⟩, .regular ⟨.polynomial 7,[65, 49, 39, 72, 64, 51, 16],⟨areaIndex (0,4,7),true,(106699/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[23, 73, 56, 51, 57, 50, 15],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩, .regular ⟨.polynomial 9,[42, 51, 40, 53, 41, 52, 18],⟨areaIndex (4,5,7),true,(82483/500000)⟩⟩,
   .regular ⟨.polynomial 10,[41, 51, 38, 53, 40, 52, 19],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩, .regular ⟨.polynomial 11,[54, 27, 10, 34, 51, 28, 12],⟨areaIndex (1,4,8),true,(5329/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(5329/40000)⟩, ⟨areaIndex (5,7,8),true,(26213/200000)⟩, ⟨areaIndex (4,5,7),true,(82483/500000)⟩,
   ⟨areaIndex (0,5,7),true,(139553/1000000)⟩, ⟨areaIndex (0,4,7),true,(106699/1000000)⟩, ⟨areaIndex (1,5,7),true,(137533/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(21361/200000)⟩, ⟨areaIndex (0,4,8),true,(55007/500000)⟩, ⟨areaIndex (0,5,8),true,(138177/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(28079/250000)⟩, ⟨areaIndex (2,3,7),true,(59587/500000)⟩, ⟨areaIndex (1,5,9),true,(281171/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 28, 41, 35, 46, 29, 13],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 13,[38, 39, 46, 31, 48, 29, 18],⟨areaIndex (5,8,9),true,(115749/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[71, 6, 46],⟨areaIndex (0,2,4),true,(292699/1000000)⟩⟩, .regular ⟨.polynomial 15,[68, 10, 38],⟨areaIndex (0,3,4),true,(148007/500000)⟩⟩,
   .regular ⟨.polynomial 16,[69, 12, 36],⟨areaIndex (0,3,5),true,(324177/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 65, 32],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[64, 60, 16],⟨areaIndex (1,2,3),true,(152587/500000)⟩⟩, .regular ⟨.polynomial 19,[16, 6, 42],⟨areaIndex (2,3,4),true,(327091/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[52, 51, 10],⟨areaIndex (2,4,5),true,(175483/500000)⟩⟩, .regular ⟨.polynomial 21,[52, 49, 10],⟨areaIndex (2,5,8),true,(63413/200000)⟩⟩,
   .regular ⟨.polynomial 22,[42, 41, 11],⟨areaIndex (3,5,7),true,(63413/200000)⟩⟩, .regular ⟨.polynomial 23,[43, 41, 9],⟨areaIndex (3,5,9),true,(301749/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(301749/1000000)⟩, ⟨areaIndex (3,5,7),true,(63413/200000)⟩, ⟨areaIndex (2,5,8),true,(63413/200000)⟩,
   ⟨areaIndex (2,4,5),true,(175483/500000)⟩, ⟨areaIndex (2,3,4),true,(327091/1000000)⟩, ⟨areaIndex (1,2,3),true,(152587/500000)⟩,
   ⟨areaIndex (0,5,9),true,(325553/1000000)⟩, ⟨areaIndex (0,3,5),true,(324177/1000000)⟩, ⟨areaIndex (0,3,4),true,(148007/500000)⟩,
   ⟨areaIndex (0,2,4),true,(292699/1000000)⟩, ⟨areaIndex (5,8,9),true,(115749/1000000)⟩, ⟨areaIndex (2,4,8),true,(4871/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[49],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (1,2,5),true,(152587/500000)⟩⟩,
   .regular ⟨.polynomial 26,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 27,[7],⟨areaIndex (2,4,5),false,(672909/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7],⟨areaIndex (2,3,4),false,(324517/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[43, 61, 21, 86, 81, 63, 51],⟨areaIndex (3,7,9),true,(2667/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[42, 50, 26, 83, 92, 72, 23],⟨areaIndex (1,7,8),true,(19541/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[43, 51, 27, 84, 86, 65, 60],⟨areaIndex (2,8,9),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[43, 2, 80, 86, 98, 13, 77],⟨areaIndex (1,2,7),true,(29517/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[42, 31, 75, 0, 97, 18, 17],⟨areaIndex (0,4,7),true,(40783/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, true⟩,[43, 32, 76, 1, 8, 77],⟨areaIndex (1,5,7),true,(72001/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[43, 67, 29, 2, 75, 69, 57],⟨areaIndex (3,7,9),true,(71799/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(71799/500000)⟩, ⟨areaIndex (1,5,7),true,(72001/500000)⟩, ⟨areaIndex (0,4,7),true,(40783/250000)⟩,
   ⟨areaIndex (1,2,7),true,(29517/250000)⟩, ⟨areaIndex (2,8,9),true,(112653/1000000)⟩, ⟨areaIndex (1,7,8),true,(19541/200000)⟩,
   ⟨areaIndex (3,7,9),true,(2667/20000)⟩, ⟨areaIndex (2,3,4),false,(324517/500000)⟩, ⟨areaIndex (2,4,5),false,(672909/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(152587/500000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[44, 68, 30, 3, 73, 4, 52],⟨areaIndex (7,8,9),true,(117999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[44, 1, 75, 79, 98, 90, 84],⟨areaIndex (0,7,8),true,(120981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[44, 53, 76, 3, 26, 55, 54],⟨areaIndex (4,7,8),true,(96939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 16, 70, 37, 105, 104, 102],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[13, 17, 71, 38, 14, 83],⟨areaIndex (1,5,7),true,(21103/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 61, 19, 38, 107, 106, 104],⟨areaIndex (0,1,8),true,(60177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[14, 32, 73, 74, 22, 77],⟨areaIndex (2,3,7),true,(441/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 33, 74, 75, 16, 68],⟨areaIndex (3,5,7),false,(321721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 34, 75, 76, 78, 66, 20],⟨areaIndex (3,7,9),true,(36889/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[47, 61, 63, 68, 28, 96, 27],⟨areaIndex (0,5,8),true,(77571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[48, 62, 64, 69, 81, 25, 75],⟨areaIndex (2,5,8),true,(5379/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[49, 63, 65, 70, 4, 79, 74],⟨areaIndex (2,7,8),true,(12431/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(12431/125000)⟩, ⟨areaIndex (2,5,8),true,(5379/15625)⟩, ⟨areaIndex (0,5,8),true,(77571/500000)⟩,
   ⟨areaIndex (3,7,9),true,(36889/250000)⟩, ⟨areaIndex (3,5,7),false,(321721/500000)⟩, ⟨areaIndex (2,3,7),true,(441/3125)⟩,
   ⟨areaIndex (0,1,8),true,(60177/500000)⟩, ⟨areaIndex (1,5,7),true,(21103/125000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(96939/1000000)⟩, ⟨areaIndex (0,7,8),true,(120981/1000000)⟩, ⟨areaIndex (7,8,9),true,(117999/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[50, 64, 66, 71, 25, 38, 63],⟨areaIndex (5,7,8),true,(132669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 68, 69, 84, 6],⟨areaIndex (2,3,8),true,(1886/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 69, 70, 84, 79, 77],⟨areaIndex (2,8,9),true,(119883/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 70],⟨areaIndex (2,3,5),true,(349649/500000)⟩⟩,
   .regular ⟨.polynomial 29,[109, 18, 84],⟨areaIndex (0,2,4),true,(87283/250000)⟩⟩, .regular ⟨.polynomial 30,[106, 7, 73],⟨areaIndex (0,3,5),true,(170571/500000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 102, 17],⟨areaIndex (0,8,9),true,(16599/50000)⟩⟩, .regular ⟨.polynomial 32,[97, 93, 10],⟨areaIndex (1,3,9),true,(83389/250000)⟩⟩,
   .regular ⟨.polynomial 0,[15, 94, 71],⟨areaIndex (1,5,9),true,(44353/125000)⟩⟩, .regular ⟨.polynomial 33,[26, 95, 20],⟨areaIndex (1,8,9),true,(9647/31250)⟩⟩,
   .regular ⟨.polynomial 34,[8, 45, 81],⟨areaIndex (2,3,4),true,(335479/1000000)⟩⟩, .regular ⟨.polynomial 35,[82, 78, 20],⟨areaIndex (3,4,7),true,(282939/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(282939/1000000)⟩, ⟨areaIndex (2,3,4),true,(335479/1000000)⟩, ⟨areaIndex (1,8,9),true,(9647/31250)⟩,
   ⟨areaIndex (1,5,9),true,(44353/125000)⟩, ⟨areaIndex (1,3,9),true,(83389/250000)⟩, ⟨areaIndex (0,8,9),true,(16599/50000)⟩,
   ⟨areaIndex (0,3,5),true,(170571/500000)⟩, ⟨areaIndex (0,2,4),true,(87283/250000)⟩, ⟨areaIndex (2,3,5),true,(349649/500000)⟩,
   ⟨areaIndex (2,8,9),true,(119883/1000000)⟩, ⟨areaIndex (2,3,8),true,(1886/15625)⟩, ⟨areaIndex (5,7,8),true,(132669/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[80, 79, 11],⟨areaIndex (3,5,7),true,(318669/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 92, 9, 93, 33],⟨areaIndex (2,3,7),true,(35753/250000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 81, 0, 82, 18],⟨areaIndex (2,3,8),true,(121743/1000000)⟩⟩, .regular ⟨.polynomial 38,[37, 2, 106, 94, 36],⟨areaIndex (1,5,7),true,(42341/250000)⟩⟩,
   .regular ⟨.polynomial 4,[117, 80, 9, 87, 64],⟨areaIndex (0,4,8),true,(62841/500000)⟩⟩, .regular ⟨.polynomial 9,[44, 107, 96, 109, 97, 108, 74],⟨areaIndex (4,5,7),true,(17461/100000)⟩⟩,
   .regular ⟨.polynomial 10,[97, 107, 18, 109, 19, 108, 75],⟨areaIndex (5,7,8),true,(145441/1000000)⟩⟩, .regular ⟨.polynomial 39,[132, 99, 109, 14, 27, 8, 75],⟨areaIndex (0,3,7),true,(21211/200000)⟩⟩,
   .regular ⟨.polynomial 40,[14, 55, 88, 15, 121, 47, 39],⟨areaIndex (0,5,8),true,(164323/1000000)⟩⟩, .regular ⟨.polynomial 41,[113, 100, 9, 43, 111, 48, 42],⟨areaIndex (1,4,7),true,(166661/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[113, 86, 13, 93, 14, 87, 45],⟨areaIndex (1,4,8),true,(152937/1000000)⟩⟩, .regular ⟨.polynomial 12,[19, 87, 100, 94, 105, 88, 46],⟨areaIndex (2,4,8),true,(126573/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(126573/1000000)⟩, ⟨areaIndex (1,4,8),true,(152937/1000000)⟩, ⟨areaIndex (1,4,7),true,(166661/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(164323/1000000)⟩, ⟨areaIndex (0,3,7),true,(21211/200000)⟩, ⟨areaIndex (5,7,8),true,(145441/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(17461/100000)⟩, ⟨areaIndex (0,4,8),true,(62841/500000)⟩, ⟨areaIndex (1,5,7),true,(42341/250000)⟩,
   ⟨areaIndex (2,3,8),true,(121743/1000000)⟩, ⟨areaIndex (2,3,7),true,(35753/250000)⟩, ⟨areaIndex (3,5,7),true,(318669/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 13,[97, 21, 51, 90, 20, 88, 43],⟨areaIndex (5,8,9),true,(16767/100000)⟩⟩, .regular ⟨.polynomial 15,[126, 8, 96],⟨areaIndex (0,3,4),true,(155841/500000)⟩⟩,
   .regular ⟨.polynomial 16,[127, 5, 94],⟨areaIndex (0,3,5),true,(350323/1000000)⟩⟩, .regular ⟨.polynomial 18,[42, 117, 13],⟨areaIndex (1,2,3),true,(2213/6250)⟩⟩,
   .regular ⟨.polynomial 19,[13, 4, 99],⟨areaIndex (2,3,4),true,(85329/250000)⟩⟩, .regular ⟨.polynomial 20,[109, 108, 11],⟨areaIndex (2,4,5),true,(36061/100000)⟩⟩,
   .regular ⟨.polynomial 22,[98, 97, 11],⟨areaIndex (3,5,7),true,(331441/1000000)⟩⟩, .regular ⟨.polynomial 23,[99, 97, 6],⟨areaIndex (3,5,9),true,(35367/100000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (1,2,5),true,(2213/6250)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(164671/250000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,3,4),false,(63939/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[96, 106, 18, 136, 43, 125, 13],⟨areaIndex (1,7,8),true,(51083/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(51083/500000)⟩, ⟨areaIndex (2,3,4),false,(63939/100000)⟩, ⟨areaIndex (2,4,5),false,(164671/250000)⟩,
   ⟨areaIndex (1,2,5),true,(2213/6250)⟩, ⟨areaIndex (3,5,9),true,(35367/100000)⟩, ⟨areaIndex (3,5,7),true,(331441/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(36061/100000)⟩, ⟨areaIndex (2,3,4),true,(85329/250000)⟩, ⟨areaIndex (1,2,3),true,(2213/6250)⟩,
   ⟨areaIndex (0,3,5),true,(350323/1000000)⟩, ⟨areaIndex (0,3,4),true,(155841/500000)⟩, ⟨areaIndex (5,8,9),true,(16767/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[95, 39, 132, 16, 150, 8, 129],⟨areaIndex (1,2,7),true,(61923/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[94, 23, 127, 0, 149, 32, 11],⟨areaIndex (0,4,7),true,(7003/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[94, 118, 16, 1, 30, 120, 108],⟨areaIndex (3,7,9),true,(151523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[95, 119, 17, 2, 29, 36, 103],⟨areaIndex (7,8,9),true,(124629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[95, 1, 126, 130, 46, 141, 33],⟨areaIndex (0,7,8),true,(6523/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[95, 104, 127, 25, 18, 106, 105],⟨areaIndex (4,7,8),true,(98869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[63, 11, 121, 28, 9, 133],⟨areaIndex (1,5,7),true,(47883/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[64, 111, 44, 28, 157, 156, 154],⟨areaIndex (0,1,8),true,(1227/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 26, 123, 124, 15, 40],⟨areaIndex (2,3,7),true,(36731/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 27, 124, 125, 66, 118],⟨areaIndex (3,5,7),false,(2551/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 28, 125, 126, 128, 116, 14],⟨areaIndex (3,7,9),true,(31213/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[97, 111, 113, 118, 43, 17, 124],⟨areaIndex (2,5,8),true,(173129/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(173129/500000)⟩, ⟨areaIndex (3,7,9),true,(31213/200000)⟩, ⟨areaIndex (3,5,7),false,(2551/4000)⟩,
   ⟨areaIndex (2,3,7),true,(36731/250000)⟩, ⟨areaIndex (0,1,8),true,(1227/10000)⟩, ⟨areaIndex (1,5,7),true,(47883/250000)⟩,
   ⟨areaIndex (4,7,8),true,(98869/1000000)⟩, ⟨areaIndex (0,7,8),true,(6523/50000)⟩, ⟨areaIndex (7,8,9),true,(124629/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(151523/1000000)⟩, ⟨areaIndex (0,4,7),true,(7003/40000)⟩, ⟨areaIndex (1,2,7),true,(61923/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[98, 112, 114, 119, 3, 128, 123],⟨areaIndex (2,7,8),true,(50113/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 30, 116, 117, 45, 4],⟨areaIndex (2,3,8),true,(617/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 31, 117, 118, 132, 127, 125],⟨areaIndex (2,8,9),true,(120123/1000000)⟩⟩, .regular ⟨.polynomial 28,[2, 118],⟨areaIndex (2,3,5),true,(175019/250000)⟩⟩,
   .regular ⟨.polynomial 29,[157, 14, 132],⟨areaIndex (0,2,4),true,(14443/40000)⟩⟩, .regular ⟨.polynomial 31,[12, 149, 13],⟨areaIndex (0,8,9),true,(348089/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 144, 9],⟨areaIndex (1,2,3),true,(36377/100000)⟩⟩, .regular ⟨.polynomial 33,[19, 141, 15],⟨areaIndex (1,8,9),true,(63959/200000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 32, 127],⟨areaIndex (2,3,4),true,(342973/1000000)⟩⟩, .regular ⟨.polynomial 35,[128, 124, 15],⟨areaIndex (3,4,7),true,(284869/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[1, 137, 6, 138, 24],⟨areaIndex (2,3,7),true,(36817/250000)⟩⟩, .regular ⟨.polynomial 37,[7, 126, 0, 127, 13],⟨areaIndex (2,3,8),true,(30891/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(30891/250000)⟩, ⟨areaIndex (2,3,7),true,(36817/250000)⟩, ⟨areaIndex (3,4,7),true,(284869/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(342973/1000000)⟩, ⟨areaIndex (1,8,9),true,(63959/200000)⟩, ⟨areaIndex (1,2,3),true,(36377/100000)⟩,
   ⟨areaIndex (0,8,9),true,(348089/1000000)⟩, ⟨areaIndex (0,2,4),true,(14443/40000)⟩, ⟨areaIndex (2,3,5),true,(175019/250000)⟩,
   ⟨areaIndex (2,8,9),true,(120123/1000000)⟩, ⟨areaIndex (2,3,8),true,(617/5000)⟩, ⟨areaIndex (2,7,8),true,(50113/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 4,[161, 124, 6, 131, 108],⟨areaIndex (0,4,8),true,(65223/500000)⟩⟩, .regular ⟨.polynomial 9,[31, 151, 140, 153, 141, 152, 118],⟨areaIndex (4,5,7),true,(175903/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[141, 151, 13, 153, 14, 152, 119],⟨areaIndex (5,7,8),true,(146389/1000000)⟩⟩, .regular ⟨.polynomial 40,[36, 39, 131, 10, 164, 33, 28],⟨areaIndex (0,5,8),true,(174319/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[156, 143, 6, 31, 154, 34, 85],⟨areaIndex (1,4,7),true,(183659/1000000)⟩⟩, .regular ⟨.polynomial 43,[33, 145, 142, 7, 147, 3, 86],⟨areaIndex (4,7,9),true,(17741/125000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 131, 157, 42, 33, 137, 87],⟨areaIndex (1,4,8),true,(158181/1000000)⟩⟩, .regular ⟨.polynomial 12,[15, 131, 144, 138, 149, 132, 90],⟨areaIndex (2,4,8),true,(25333/200000)⟩⟩,
   .regular ⟨.polynomial 13,[141, 17, 38, 134, 16, 132, 33],⟨areaIndex (5,8,9),true,(687/4000)⟩⟩, .regular ⟨.polynomial 15,[170, 8, 140],⟨areaIndex (0,3,4),true,(158223/500000)⟩⟩,
   .regular ⟨.polynomial 16,[171, 6, 138],⟨areaIndex (0,3,5),true,(360319/1000000)⟩⟩, .regular ⟨.polynomial 18,[34, 161, 12],⟨areaIndex (1,2,3),true,(182057/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(182057/500000)⟩, ⟨areaIndex (0,3,5),true,(360319/1000000)⟩, ⟨areaIndex (0,3,4),true,(158223/500000)⟩,
   ⟨areaIndex (5,8,9),true,(687/4000)⟩, ⟨areaIndex (2,4,8),true,(25333/200000)⟩, ⟨areaIndex (1,4,8),true,(158181/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(17741/125000)⟩, ⟨areaIndex (1,4,7),true,(183659/1000000)⟩, ⟨areaIndex (0,5,8),true,(174319/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(146389/1000000)⟩, ⟨areaIndex (4,5,7),true,(175903/1000000)⟩, ⟨areaIndex (0,4,8),true,(65223/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[35, 7, 152],⟨areaIndex (1,2,4),true,(80101/200000)⟩⟩, .regular ⟨.polynomial 19,[13, 5, 144],⟨areaIndex (2,3,4),true,(343229/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[154, 153, 12],⟨areaIndex (2,4,5),true,(361903/1000000)⟩⟩, .regular ⟨.polynomial 22,[143, 142, 12],⟨areaIndex (3,5,7),true,(332389/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[144, 142, 7],⟨areaIndex (3,5,9),true,(1431/4000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (1,2,5),true,(182057/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(656771/1000000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,3,4),false,(638097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[140, 148, 16, 181, 88, 170, 37],⟨areaIndex (1,7,8),true,(104259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[139, 15, 177, 43, 195, 8, 174],⟨areaIndex (1,2,7),true,(31373/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[139, 23, 172, 0, 194, 29, 12],⟨areaIndex (0,4,7),true,(89013/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[139, 163, 18, 1, 27, 32, 147],⟨areaIndex (7,8,9),true,(31651/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(31651/250000)⟩, ⟨areaIndex (0,4,7),true,(89013/500000)⟩, ⟨areaIndex (1,2,7),true,(31373/250000)⟩,
   ⟨areaIndex (1,7,8),true,(104259/1000000)⟩, ⟨areaIndex (2,3,4),false,(638097/1000000)⟩, ⟨areaIndex (2,4,5),false,(656771/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(182057/500000)⟩, ⟨areaIndex (3,5,9),true,(1431/4000)⟩, ⟨areaIndex (3,5,7),true,(332389/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(361903/1000000)⟩, ⟨areaIndex (2,3,4),true,(343229/1000000)⟩, ⟨areaIndex (1,2,4),true,(80101/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[139, 37, 170, 174, 40, 185, 30],⟨areaIndex (0,7,8),true,(26657/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[139, 148, 171, 42, 18, 150, 149],⟨areaIndex (4,7,8),true,(49691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[107, 10, 165, 27, 8, 177],⟨areaIndex (1,5,7),true,(9779/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[108, 155, 39, 27, 201, 200, 198],⟨areaIndex (0,1,8),true,(122873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 26, 167, 168, 14, 36],⟨areaIndex (2,3,7),true,(147733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 27, 168, 169, 110, 162],⟨areaIndex (3,5,7),false,(318483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 28, 169, 170, 172, 160, 13],⟨areaIndex (3,7,9),true,(156827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[141, 155, 157, 162, 39, 16, 168],⟨areaIndex (2,5,8),true,(43317/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[142, 156, 158, 163, 3, 172, 167],⟨areaIndex (2,7,8),true,(50167/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 30, 160, 161, 41, 4],⟨areaIndex (2,3,8),true,(15473/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 31, 161, 162, 176, 171, 169],⟨areaIndex (2,8,9),true,(30039/250000)⟩⟩, .regular ⟨.polynomial 28,[2, 162],⟨areaIndex (2,3,5),true,(87523/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(87523/125000)⟩, ⟨areaIndex (2,8,9),true,(30039/250000)⟩, ⟨areaIndex (2,3,8),true,(15473/125000)⟩,
   ⟨areaIndex (2,7,8),true,(50167/500000)⟩, ⟨areaIndex (2,5,8),true,(43317/125000)⟩, ⟨areaIndex (3,7,9),true,(156827/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(318483/500000)⟩, ⟨areaIndex (2,3,7),true,(147733/1000000)⟩, ⟨areaIndex (0,1,8),true,(122873/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(9779/50000)⟩, ⟨areaIndex (4,7,8),true,(49691/500000)⟩, ⟨areaIndex (0,7,8),true,(26657/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[201, 13, 176],⟨areaIndex (0,2,4),true,(182013/500000)⟩⟩, .regular ⟨.polynomial 46,[14, 193, 31],⟨areaIndex (0,4,9),true,(206477/500000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 194, 14],⟨areaIndex (0,8,9),true,(352889/1000000)⟩⟩, .regular ⟨.polynomial 47,[17, 34, 179],⟨areaIndex (1,2,4),true,(402151/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 19, 7],⟨areaIndex (1,2,8),true,(66017/200000)⟩⟩, .regular ⟨.polynomial 33,[20, 187, 17],⟨areaIndex (1,8,9),true,(323863/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 34, 173],⟨areaIndex (2,3,4),true,(343449/1000000)⟩⟩, .regular ⟨.polynomial 35,[174, 170, 17],⟨areaIndex (3,4,7),true,(142691/500000)⟩⟩,
   .regular ⟨.polynomial 1,[1, 183, 8, 184, 25],⟨areaIndex (2,3,7),true,(7389/50000)⟩⟩, .regular ⟨.polynomial 37,[9, 172, 0, 173, 15],⟨areaIndex (2,3,8),true,(61903/500000)⟩⟩,
   .regular ⟨.polynomial 9,[31, 196, 185, 198, 186, 197, 163],⟨areaIndex (4,5,7),true,(44019/250000)⟩⟩, .regular ⟨.polynomial 10,[186, 196, 14, 198, 15, 197, 164],⟨areaIndex (5,7,8),true,(3663/25000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(3663/25000)⟩, ⟨areaIndex (4,5,7),true,(44019/250000)⟩, ⟨areaIndex (2,3,8),true,(61903/500000)⟩,
   ⟨areaIndex (2,3,7),true,(7389/50000)⟩, ⟨areaIndex (3,4,7),true,(142691/500000)⟩, ⟨areaIndex (2,3,4),true,(343449/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(323863/1000000)⟩, ⟨areaIndex (1,2,8),true,(66017/200000)⟩, ⟨areaIndex (1,2,4),true,(402151/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(352889/1000000)⟩, ⟨areaIndex (0,4,9),true,(206477/500000)⟩, ⟨areaIndex (0,2,4),true,(182013/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 40,[37, 40, 176, 11, 209, 33, 28],⟨areaIndex (0,5,8),true,(88663/500000)⟩⟩, .regular ⟨.polynomial 41,[201, 188, 5, 31, 199, 34, 130],⟨areaIndex (1,4,7),true,(187149/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[174, 39, 11, 183, 12, 178, 133],⟨areaIndex (0,4,8),true,(26611/200000)⟩⟩, .regular ⟨.polynomial 50,[11, 179, 43, 202, 10, 184, 132],⟨areaIndex (1,4,8),true,(79859/500000)⟩⟩,
   .regular ⟨.polynomial 43,[35, 192, 189, 8, 194, 5, 133],⟨areaIndex (4,7,9),true,(142521/1000000)⟩⟩, .regular ⟨.polynomial 12,[17, 177, 190, 184, 195, 178, 136],⟨areaIndex (2,4,8),true,(63339/500000)⟩⟩,
   .regular ⟨.polynomial 13,[187, 19, 39, 180, 18, 178, 34],⟨areaIndex (5,8,9),true,(172307/1000000)⟩⟩, .regular ⟨.polynomial 15,[216, 4, 186],⟨areaIndex (0,3,4),true,(63811/200000)⟩⟩,
   .regular ⟨.polynomial 16,[217, 7, 184],⟨areaIndex (0,3,5),true,(181663/500000)⟩⟩, .regular ⟨.polynomial 18,[35, 207, 12],⟨areaIndex (1,2,3),true,(5723/15625)⟩⟩,
   .regular ⟨.polynomial 45,[36, 8, 198],⟨areaIndex (1,2,4),true,(405641/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 5, 190],⟨areaIndex (2,3,4),true,(85871/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(85871/250000)⟩, ⟨areaIndex (1,2,4),true,(405641/1000000)⟩, ⟨areaIndex (1,2,3),true,(5723/15625)⟩,
   ⟨areaIndex (0,3,5),true,(181663/500000)⟩, ⟨areaIndex (0,3,4),true,(63811/200000)⟩, ⟨areaIndex (5,8,9),true,(172307/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(63339/500000)⟩, ⟨areaIndex (4,7,9),true,(142521/1000000)⟩, ⟨areaIndex (1,4,8),true,(79859/500000)⟩,
   ⟨areaIndex (0,4,8),true,(26611/200000)⟩, ⟨areaIndex (1,4,7),true,(187149/1000000)⟩, ⟨areaIndex (0,5,8),true,(88663/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[200, 199, 13],⟨areaIndex (2,4,5),true,(90519/250000)⟩⟩, .regular ⟨.polynomial 22,[189, 188, 13],⟨areaIndex (3,5,7),true,(8313/25000)⟩⟩,
   .regular ⟨.polynomial 23,[190, 188, 7],⟨areaIndex (3,5,9),true,(358307/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (1,2,5),true,(5723/15625)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(164129/250000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,3,4),false,(159481/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[186, 194, 17, 227, 134, 216, 39],⟨areaIndex (1,7,8),true,(52343/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[185, 14, 223, 44, 241, 8, 220],⟨areaIndex (1,2,7),true,(25207/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[185, 23, 218, 0, 240, 31, 12],⟨areaIndex (0,4,7),true,(8953/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[185, 209, 19, 1, 27, 34, 193],⟨areaIndex (7,8,9),true,(63611/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[185, 39, 216, 220, 42, 231, 31],⟨areaIndex (0,7,8),true,(13399/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[185, 194, 217, 44, 19, 196, 195],⟨areaIndex (4,7,8),true,(99533/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(99533/1000000)⟩, ⟨areaIndex (0,7,8),true,(13399/100000)⟩, ⟨areaIndex (7,8,9),true,(63611/500000)⟩,
   ⟨areaIndex (0,4,7),true,(8953/50000)⟩, ⟨areaIndex (1,2,7),true,(25207/200000)⟩, ⟨areaIndex (1,7,8),true,(52343/500000)⟩,
   ⟨areaIndex (2,3,4),false,(159481/250000)⟩, ⟨areaIndex (2,4,5),false,(164129/250000)⟩, ⟨areaIndex (1,2,5),true,(5723/15625)⟩,
   ⟨areaIndex (3,5,9),true,(358307/1000000)⟩, ⟨areaIndex (3,5,7),true,(8313/25000)⟩, ⟨areaIndex (2,4,5),true,(90519/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[153, 10, 211, 27, 8, 223],⟨areaIndex (1,5,7),true,(196423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[154, 201, 41, 27, 247, 246, 244],⟨areaIndex (0,1,8),true,(122897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 27, 213, 214, 14, 38],⟨areaIndex (2,3,7),true,(73921/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 28, 214, 215, 156, 208],⟨areaIndex (3,5,7),false,(636861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 29, 215, 216, 218, 206, 13],⟨areaIndex (3,7,9),true,(15693/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[187, 201, 203, 208, 41, 16, 214],⟨areaIndex (2,5,8),true,(346573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[188, 202, 204, 209, 3, 218, 213],⟨areaIndex (2,7,8),true,(100349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 31, 206, 207, 43, 4],⟨areaIndex (2,3,8),true,(30959/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 32, 207, 208, 222, 217, 215],⟨areaIndex (2,8,9),true,(120161/1000000)⟩⟩, .regular ⟨.polynomial 28,[2, 208],⟨areaIndex (2,3,5),true,(700199/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[247, 13, 222],⟨areaIndex (0,2,4),true,(18253/50000)⟩⟩, .regular ⟨.polynomial 46,[14, 239, 30],⟨areaIndex (0,4,9),true,(414581/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(414581/1000000)⟩, ⟨areaIndex (0,2,4),true,(18253/50000)⟩, ⟨areaIndex (2,3,5),true,(700199/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(120161/1000000)⟩, ⟨areaIndex (2,3,8),true,(30959/250000)⟩, ⟨areaIndex (2,7,8),true,(100349/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(346573/1000000)⟩, ⟨areaIndex (3,7,9),true,(15693/100000)⟩, ⟨areaIndex (3,5,7),false,(636861/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(73921/500000)⟩, ⟨areaIndex (0,1,8),true,(122897/1000000)⟩, ⟨areaIndex (1,5,7),true,(196423/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 31,[13, 240, 14],⟨areaIndex (0,8,9),true,(88553/250000)⟩⟩, .regular ⟨.polynomial 47,[17, 35, 225],⟨areaIndex (1,2,4),true,(50773/125000)⟩⟩,
   .regular ⟨.polynomial 48,[18, 19, 7],⟨areaIndex (1,2,8),true,(33107/100000)⟩⟩, .regular ⟨.polynomial 33,[20, 233, 17],⟨areaIndex (1,8,9),true,(81227/250000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 34, 219],⟨areaIndex (2,3,4),true,(171757/500000)⟩⟩, .regular ⟨.polynomial 35,[220, 216, 17],⟨areaIndex (3,4,7),true,(285533/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[1, 229, 8, 230, 25],⟨areaIndex (2,3,7),true,(147849/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 218, 0, 219, 15],⟨areaIndex (2,3,8),true,(123839/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[31, 242, 231, 244, 232, 243, 209],⟨areaIndex (4,5,7),true,(176099/1000000)⟩⟩, .regular ⟨.polynomial 10,[232, 242, 14, 244, 15, 243, 210],⟨areaIndex (5,7,8),true,(73269/500000)⟩⟩,
   .regular ⟨.polynomial 40,[37, 40, 222, 11, 255, 33, 28],⟨areaIndex (0,5,8),true,(89077/500000)⟩⟩, .regular ⟨.polynomial 41,[247, 234, 5, 31, 245, 34, 176],⟨areaIndex (1,4,7),true,(187907/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(187907/1000000)⟩, ⟨areaIndex (0,5,8),true,(89077/500000)⟩, ⟨areaIndex (5,7,8),true,(73269/500000)⟩,
   ⟨areaIndex (4,5,7),true,(176099/1000000)⟩, ⟨areaIndex (2,3,8),true,(123839/1000000)⟩, ⟨areaIndex (2,3,7),true,(147849/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(285533/1000000)⟩, ⟨areaIndex (2,3,4),true,(171757/500000)⟩, ⟨areaIndex (1,8,9),true,(81227/250000)⟩,
   ⟨areaIndex (1,2,8),true,(33107/100000)⟩, ⟨areaIndex (1,2,4),true,(50773/125000)⟩, ⟨areaIndex (0,8,9),true,(88553/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 49,[220, 39, 11, 229, 12, 224, 179],⟨areaIndex (0,4,8),true,(133759/1000000)⟩⟩, .regular ⟨.polynomial 50,[11, 225, 43, 248, 10, 230, 178],⟨areaIndex (1,4,8),true,(160241/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[35, 238, 235, 8, 240, 5, 179],⟨areaIndex (4,7,9),true,(142627/1000000)⟩⟩, .regular ⟨.polynomial 12,[17, 223, 236, 230, 241, 224, 182],⟨areaIndex (2,4,8),true,(126679/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[233, 19, 39, 226, 18, 224, 34],⟨areaIndex (5,8,9),true,(172381/1000000)⟩⟩, .regular ⟨.polynomial 15,[262, 4, 232],⟨areaIndex (0,3,4),true,(319759/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[263, 7, 230],⟨areaIndex (0,3,5),true,(182077/500000)⟩⟩, .regular ⟨.polynomial 18,[35, 253, 12],⟨areaIndex (1,2,3),true,(91721/250000)⟩⟩,
   .regular ⟨.polynomial 45,[36, 8, 244],⟨areaIndex (1,2,4),true,(203471/500000)⟩⟩, .regular ⟨.polynomial 51,[254, 7, 236],⟨areaIndex (1,3,4),true,(346241/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 6, 237],⟨areaIndex (2,3,4),true,(171759/500000)⟩⟩, .regular ⟨.polynomial 20,[247, 246, 14],⟨areaIndex (2,4,5),true,(362099/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(362099/1000000)⟩, ⟨areaIndex (2,3,4),true,(171759/500000)⟩, ⟨areaIndex (1,3,4),true,(346241/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(203471/500000)⟩, ⟨areaIndex (1,2,3),true,(91721/250000)⟩, ⟨areaIndex (0,3,5),true,(182077/500000)⟩,
   ⟨areaIndex (0,3,4),true,(319759/1000000)⟩, ⟨areaIndex (5,8,9),true,(172381/1000000)⟩, ⟨areaIndex (2,4,8),true,(126679/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(142627/1000000)⟩, ⟨areaIndex (1,4,8),true,(160241/1000000)⟩, ⟨areaIndex (0,4,8),true,(133759/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 22,[236, 235, 14],⟨areaIndex (3,5,7),true,(166269/500000)⟩⟩, .regular ⟨.polynomial 23,[237, 235, 8],⟨areaIndex (3,5,9),true,(358381/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6],⟨areaIndex (1,2,5),true,(91721/250000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(328241/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,3,4),false,(637901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[233, 241, 18, 274, 181, 263, 40],⟨areaIndex (1,7,8),true,(4191/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[232, 15, 270, 45, 288, 9, 267],⟨areaIndex (1,2,7),true,(31543/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[232, 24, 265, 0, 287, 32, 13],⟨areaIndex (0,4,7),true,(179369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[232, 256, 20, 1, 28, 35, 240],⟨areaIndex (7,8,9),true,(1019/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[232, 40, 263, 267, 43, 278, 32],⟨areaIndex (0,7,8),true,(67087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[232, 241, 264, 45, 20, 243, 242],⟨areaIndex (4,7,8),true,(1556/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[200, 10, 258, 28, 8, 270],⟨areaIndex (1,5,7),true,(39331/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(39331/200000)⟩, ⟨areaIndex (4,7,8),true,(1556/15625)⟩, ⟨areaIndex (0,7,8),true,(67087/500000)⟩,
   ⟨areaIndex (7,8,9),true,(1019/8000)⟩, ⟨areaIndex (0,4,7),true,(179369/1000000)⟩, ⟨areaIndex (1,2,7),true,(31543/250000)⟩,
   ⟨areaIndex (1,7,8),true,(4191/40000)⟩, ⟨areaIndex (2,3,4),false,(637901/1000000)⟩, ⟨areaIndex (2,4,5),false,(328241/500000)⟩,
   ⟨areaIndex (1,2,5),true,(91721/250000)⟩, ⟨areaIndex (3,5,9),true,(358381/1000000)⟩, ⟨areaIndex (3,5,7),true,(166269/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[201, 248, 42, 28, 294, 293, 291],⟨areaIndex (0,1,8),true,(1229/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 28, 260, 261, 14, 39],⟨areaIndex (2,3,7),true,(147857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 29, 261, 262, 203, 255],⟨areaIndex (3,5,7),false,(636847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 30, 262, 263, 265, 253, 13],⟨areaIndex (3,7,9),true,(9809/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[234, 248, 250, 255, 42, 16, 261],⟨areaIndex (2,5,8),true,(173289/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[235, 249, 251, 256, 3, 265, 260],⟨areaIndex (2,7,8),true,(100351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 32, 253, 254, 44, 4],⟨areaIndex (2,3,8),true,(123843/1000000)⟩⟩, .regular ⟨.polynomial 28,[1, 254],⟨areaIndex (2,3,5),true,(700201/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[293, 12, 268],⟨areaIndex (0,2,4),true,(365369/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 285, 30],⟨areaIndex (0,4,9),true,(103749/250000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 286, 13],⟨areaIndex (0,8,9),true,(354549/1000000)⟩⟩, .regular ⟨.polynomial 47,[16, 35, 271],⟨areaIndex (1,2,4),true,(407079/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(407079/1000000)⟩, ⟨areaIndex (0,8,9),true,(354549/1000000)⟩, ⟨areaIndex (0,4,9),true,(103749/250000)⟩,
   ⟨areaIndex (0,2,4),true,(365369/1000000)⟩, ⟨areaIndex (2,3,5),true,(700201/1000000)⟩, ⟨areaIndex (2,3,8),true,(123843/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(100351/1000000)⟩, ⟨areaIndex (2,5,8),true,(173289/500000)⟩, ⟨areaIndex (3,7,9),true,(9809/62500)⟩,
   ⟨areaIndex (3,5,7),false,(636847/1000000)⟩, ⟨areaIndex (2,3,7),true,(147857/1000000)⟩, ⟨areaIndex (0,1,8),true,(1229/10000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 48,[17, 18, 6],⟨areaIndex (1,2,8),true,(165649/500000)⟩⟩, .regular ⟨.polynomial 33,[19, 279, 16],⟨areaIndex (1,8,9),true,(6503/20000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 34, 265],⟨areaIndex (2,3,4),true,(171761/500000)⟩⟩, .regular ⟨.polynomial 35,[266, 262, 16],⟨areaIndex (3,4,7),true,(17849/62500)⟩⟩,
   .regular ⟨.polynomial 1,[1, 275, 8, 276, 24],⟨areaIndex (2,3,7),true,(73929/500000)⟩⟩, .regular ⟨.polynomial 9,[29, 287, 276, 31, 277, 288, 254],⟨areaIndex (4,5,7),true,(176137/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[277, 287, 12, 289, 13, 288, 255],⟨areaIndex (5,7,8),true,(146541/1000000)⟩⟩, .regular ⟨.polynomial 40,[36, 39, 267, 10, 300, 31, 26],⟨areaIndex (0,5,8),true,(89187/500000)⟩⟩,
   .regular ⟨.polynomial 41,[34, 279, 4, 29, 290, 32, 221],⟨areaIndex (1,4,7),true,(188149/1000000)⟩⟩, .regular ⟨.polynomial 49,[265, 38, 10, 274, 11, 269, 224],⟨areaIndex (0,4,8),true,(66973/500000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 270, 42, 293, 9, 275, 223],⟨areaIndex (1,4,8),true,(160357/1000000)⟩⟩, .regular ⟨.polynomial 43,[33, 283, 280, 7, 285, 5, 224],⟨areaIndex (4,7,9),true,(28531/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(28531/200000)⟩, ⟨areaIndex (1,4,8),true,(160357/1000000)⟩, ⟨areaIndex (0,4,8),true,(66973/500000)⟩,
   ⟨areaIndex (1,4,7),true,(188149/1000000)⟩, ⟨areaIndex (0,5,8),true,(89187/500000)⟩, ⟨areaIndex (5,7,8),true,(146541/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(176137/1000000)⟩, ⟨areaIndex (2,3,7),true,(73929/500000)⟩, ⟨areaIndex (3,4,7),true,(17849/62500)⟩,
   ⟨areaIndex (2,3,4),true,(171761/500000)⟩, ⟨areaIndex (1,8,9),true,(6503/20000)⟩, ⟨areaIndex (1,2,8),true,(165649/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 12,[16, 268, 281, 275, 286, 269, 227],⟨areaIndex (2,4,8),true,(3167/25000)⟩⟩, .regular ⟨.polynomial 13,[278, 64, 37, 271, 17, 269, 32],⟨areaIndex (5,8,9),true,(172391/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[307, 4, 277],⟨areaIndex (0,3,4),true,(159973/500000)⟩⟩, .regular ⟨.polynomial 16,[308, 7, 275],⟨areaIndex (0,3,5),true,(182187/500000)⟩⟩,
   .regular ⟨.polynomial 18,[33, 298, 11],⟨areaIndex (1,2,3),true,(36703/100000)⟩⟩, .regular ⟨.polynomial 45,[34, 8, 289],⟨areaIndex (1,2,4),true,(407321/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[299, 7, 281],⟨areaIndex (1,3,4),true,(346357/1000000)⟩⟩, .regular ⟨.polynomial 19,[24, 6, 282],⟨areaIndex (2,3,4),true,(343523/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[292, 291, 14],⟨areaIndex (2,4,5),true,(362137/1000000)⟩⟩, .regular ⟨.polynomial 22,[281, 280, 14],⟨areaIndex (3,5,7),true,(332541/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[282, 280, 8],⟨areaIndex (3,5,9),true,(358391/1000000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (1,2,5),true,(36703/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(36703/100000)⟩, ⟨areaIndex (3,5,9),true,(358391/1000000)⟩, ⟨areaIndex (3,5,7),true,(332541/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(362137/1000000)⟩, ⟨areaIndex (2,3,4),true,(343523/1000000)⟩, ⟨areaIndex (1,3,4),true,(346357/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(407321/1000000)⟩, ⟨areaIndex (1,2,3),true,(36703/100000)⟩, ⟨areaIndex (0,3,5),true,(182187/500000)⟩,
   ⟨areaIndex (0,3,4),true,(159973/500000)⟩, ⟨areaIndex (5,8,9),true,(172391/1000000)⟩, ⟨areaIndex (2,4,8),true,(3167/25000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(656477/1000000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,3,4),false,(637863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[278, 286, 18, 319, 226, 308, 38],⟨areaIndex (1,7,8),true,(131/1250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[277, 15, 315, 43, 333, 9, 312],⟨areaIndex (1,2,7),true,(31553/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[277, 23, 310, 0, 332, 31, 13],⟨areaIndex (0,4,7),true,(2804/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[277, 301, 20, 1, 27, 80, 285],⟨areaIndex (7,8,9),true,(31853/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[277, 38, 308, 312, 41, 323, 31],⟨areaIndex (0,7,8),true,(6711/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[277, 286, 309, 43, 20, 288, 287],⟨areaIndex (4,7,8),true,(24899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[245, 10, 303, 27, 8, 315],⟨areaIndex (1,5,7),true,(19671/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[246, 293, 40, 38, 339, 338, 336],⟨areaIndex (0,1,8),true,(122901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 28, 305, 306, 14, 38],⟨areaIndex (2,3,7),true,(147859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 29, 306, 307, 248, 300],⟨areaIndex (3,5,7),false,(127369/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(127369/200000)⟩, ⟨areaIndex (2,3,7),true,(147859/1000000)⟩, ⟨areaIndex (0,1,8),true,(122901/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(19671/100000)⟩, ⟨areaIndex (4,7,8),true,(24899/250000)⟩, ⟨areaIndex (0,7,8),true,(6711/50000)⟩,
   ⟨areaIndex (7,8,9),true,(31853/250000)⟩, ⟨areaIndex (0,4,7),true,(2804/15625)⟩, ⟨areaIndex (1,2,7),true,(31553/250000)⟩,
   ⟨areaIndex (1,7,8),true,(131/1250)⟩, ⟨areaIndex (2,3,4),false,(637863/1000000)⟩, ⟨areaIndex (2,4,5),false,(656477/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 30, 307, 308, 310, 298, 13],⟨areaIndex (3,7,9),true,(78473/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 30, 296, 297, 41, 2],⟨areaIndex (2,3,8),true,(30961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[2, 31, 297, 298, 312, 307, 305],⟨areaIndex (2,8,9),true,(60081/500000)⟩⟩, .regular ⟨.polynomial 29,[336, 10, 311],⟨areaIndex (0,2,4),true,(22841/62500)⟩⟩,
   .regular ⟨.polynomial 46,[11, 328, 28],⟨areaIndex (0,4,9),true,(415111/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 329, 11],⟨areaIndex (0,8,9),true,(44329/125000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 324, 7],⟨areaIndex (1,2,3),true,(367071/1000000)⟩⟩, .regular ⟨.polynomial 47,[15, 34, 315],⟨areaIndex (1,2,4),true,(407361/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 17, 50],⟨areaIndex (1,2,8),true,(331363/1000000)⟩⟩, .regular ⟨.polynomial 33,[18, 323, 15],⟨areaIndex (1,8,9),true,(81303/250000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 33, 309],⟨areaIndex (2,3,4),true,(85881/250000)⟩⟩, .regular ⟨.polynomial 35,[310, 306, 15],⟨areaIndex (3,4,7),true,(71399/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(71399/250000)⟩, ⟨areaIndex (2,3,4),true,(85881/250000)⟩, ⟨areaIndex (1,8,9),true,(81303/250000)⟩,
   ⟨areaIndex (1,2,8),true,(331363/1000000)⟩, ⟨areaIndex (1,2,4),true,(407361/1000000)⟩, ⟨areaIndex (1,2,3),true,(367071/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(44329/125000)⟩, ⟨areaIndex (0,4,9),true,(415111/1000000)⟩, ⟨areaIndex (0,2,4),true,(22841/62500)⟩,
   ⟨areaIndex (2,8,9),true,(60081/500000)⟩, ⟨areaIndex (2,3,8),true,(30961/250000)⟩, ⟨areaIndex (3,7,9),true,(78473/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 9,[27, 330, 319, 29, 320, 331, 297],⟨areaIndex (4,5,7),true,(176157/1000000)⟩⟩, .regular ⟨.polynomial 40,[33, 36, 309, 9, 342, 28, 23],⟨areaIndex (0,5,8),true,(178447/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[31, 321, 2, 26, 332, 29, 263],⟨areaIndex (1,4,7),true,(23527/125000)⟩⟩, .regular ⟨.polynomial 49,[307, 35, 9, 316, 10, 311, 266],⟨areaIndex (0,4,8),true,(26799/200000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 312, 39, 335, 7, 317, 265],⟨areaIndex (1,4,8),true,(160393/1000000)⟩⟩, .regular ⟨.polynomial 43,[30, 325, 322, 5, 327, 4, 266],⟨areaIndex (4,7,9),true,(142661/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[319, 15, 33, 312, 58, 310, 28],⟨areaIndex (5,8,9),true,(172407/1000000)⟩⟩, .regular ⟨.polynomial 15,[348, 3, 318],⟨areaIndex (0,3,4),true,(63999/200000)⟩⟩,
   .regular ⟨.polynomial 16,[349, 6, 316],⟨areaIndex (0,3,5),true,(364447/1000000)⟩⟩, .regular ⟨.polynomial 45,[29, 6, 329],⟨areaIndex (1,2,4),true,(101857/250000)⟩⟩,
   .regular ⟨.polynomial 51,[339, 5, 321],⟨areaIndex (1,3,4),true,(346393/1000000)⟩⟩, .regular ⟨.polynomial 20,[331, 330, 10],⟨areaIndex (2,4,5),true,(362157/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(362157/1000000)⟩, ⟨areaIndex (1,3,4),true,(346393/1000000)⟩, ⟨areaIndex (1,2,4),true,(101857/250000)⟩,
   ⟨areaIndex (0,3,5),true,(364447/1000000)⟩, ⟨areaIndex (0,3,4),true,(63999/200000)⟩, ⟨areaIndex (5,8,9),true,(172407/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(142661/1000000)⟩, ⟨areaIndex (1,4,8),true,(160393/1000000)⟩, ⟨areaIndex (0,4,8),true,(26799/200000)⟩,
   ⟨areaIndex (1,4,7),true,(23527/125000)⟩, ⟨areaIndex (0,5,8),true,(178447/1000000)⟩, ⟨areaIndex (4,5,7),true,(176157/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 23,[320, 318, 5],⟨areaIndex (3,5,9),true,(358407/1000000)⟩⟩, .regular ⟨.polynomial 25,[18],⟨areaIndex (1,2,5),true,(367071/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[15],⟨areaIndex (2,4,5),false,(164119/250000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,4),false,(637843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[316, 324, 14, 357, 264, 346, 31],⟨areaIndex (1,7,8),true,(52403/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[315, 11, 353, 36, 371, 7, 350],⟨areaIndex (1,2,7),true,(7889/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[315, 31, 348, 0, 370, 26, 10],⟨areaIndex (0,4,7),true,(179481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[315, 339, 16, 1, 21, 28, 323],⟨areaIndex (7,8,9),true,(63711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[315, 31, 346, 350, 34, 361, 26],⟨areaIndex (0,7,8),true,(134231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[315, 324, 347, 36, 16, 326, 325],⟨areaIndex (4,7,8),true,(99599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[283, 48, 341, 35, 8, 353],⟨areaIndex (1,5,7),true,(7869/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 22, 342, 343, 345, 333, 10],⟨areaIndex (3,7,9),true,(39237/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(39237/250000)⟩, ⟨areaIndex (1,5,7),true,(7869/40000)⟩, ⟨areaIndex (4,7,8),true,(99599/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(134231/1000000)⟩, ⟨areaIndex (7,8,9),true,(63711/500000)⟩, ⟨areaIndex (0,4,7),true,(179481/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(7889/62500)⟩, ⟨areaIndex (1,7,8),true,(52403/500000)⟩, ⟨areaIndex (2,3,4),false,(637843/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(164119/250000)⟩, ⟨areaIndex (1,2,5),true,(367071/1000000)⟩, ⟨areaIndex (3,5,9),true,(358407/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 29,[369, 5, 344],⟨areaIndex (0,2,4),true,(365481/1000000)⟩⟩, .regular ⟨.polynomial 46,[6, 361, 19],⟨areaIndex (0,4,9),true,(207571/500000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 362, 6],⟨areaIndex (0,8,9),true,(354653/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 357, 40],⟨areaIndex (1,2,3),true,(367083/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 25, 348],⟨areaIndex (1,2,4),true,(5093/12500)⟩⟩, .regular ⟨.polynomial 48,[11, 12, 83],⟨areaIndex (1,2,8),true,(331381/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 356, 10],⟨areaIndex (1,8,9),true,(81307/250000)⟩⟩, .regular ⟨.polynomial 35,[342, 338, 9],⟨areaIndex (3,4,7),true,(285599/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[20, 362, 351, 21, 352, 363, 329],⟨areaIndex (4,5,7),true,(35233/200000)⟩⟩, .regular ⟨.polynomial 40,[24, 68, 341, 8, 374, 21, 17],⟨areaIndex (0,5,8),true,(89237/500000)⟩⟩,
   .regular ⟨.polynomial 41,[23, 353, 2, 20, 364, 22, 295],⟨areaIndex (1,4,7),true,(47059/250000)⟩⟩, .regular ⟨.polynomial 49,[339, 26, 8, 348, 9, 343, 298],⟨areaIndex (0,4,8),true,(13401/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(13401/100000)⟩, ⟨areaIndex (1,4,7),true,(47059/250000)⟩, ⟨areaIndex (0,5,8),true,(89237/500000)⟩,
   ⟨areaIndex (4,5,7),true,(35233/200000)⟩, ⟨areaIndex (3,4,7),true,(285599/1000000)⟩, ⟨areaIndex (1,8,9),true,(81307/250000)⟩,
   ⟨areaIndex (1,2,8),true,(331381/1000000)⟩, ⟨areaIndex (1,2,4),true,(5093/12500)⟩, ⟨areaIndex (1,2,3),true,(367083/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(354653/1000000)⟩, ⟨areaIndex (0,4,9),true,(207571/500000)⟩, ⟨areaIndex (0,2,4),true,(365481/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 50,[7, 344, 71, 367, 6, 349, 297],⟨areaIndex (1,4,8),true,(160403/1000000)⟩⟩, .regular ⟨.polynomial 43,[24, 357, 354, 5, 359, 4, 298],⟨areaIndex (4,7,9),true,(28533/200000)⟩⟩,
   .regular ⟨.polynomial 13,[351, 47, 26, 344, 90, 342, 22],⟨areaIndex (5,8,9),true,(2694/15625)⟩⟩, .regular ⟨.polynomial 15,[380, 3, 350],⟨areaIndex (0,3,4),true,(32001/100000)⟩⟩,
   .regular ⟨.polynomial 16,[381, 6, 348],⟨areaIndex (0,3,5),true,(182237/500000)⟩⟩, .regular ⟨.polynomial 45,[23, 6, 361],⟨areaIndex (1,2,4),true,(20373/50000)⟩⟩,
   .regular ⟨.polynomial 51,[371, 5, 353],⟨areaIndex (1,3,4),true,(346403/1000000)⟩⟩, .regular ⟨.polynomial 20,[363, 362, 10],⟨areaIndex (2,4,5),true,(72433/200000)⟩⟩,
   .regular ⟨.polynomial 23,[352, 350, 5],⟨areaIndex (3,5,9),true,(22401/62500)⟩⟩, .regular ⟨.polynomial 25,[17],⟨areaIndex (1,2,5),true,(367083/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,3,4),false,(127567/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[347, 355, 13, 388, 295, 377, 24],⟨areaIndex (1,7,8),true,(104807/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(104807/1000000)⟩, ⟨areaIndex (2,3,4),false,(127567/200000)⟩, ⟨areaIndex (1,2,5),true,(367083/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(22401/62500)⟩, ⟨areaIndex (2,4,5),true,(72433/200000)⟩, ⟨areaIndex (1,3,4),true,(346403/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(20373/50000)⟩, ⟨areaIndex (0,3,5),true,(182237/500000)⟩, ⟨areaIndex (0,3,4),true,(32001/100000)⟩,
   ⟨areaIndex (5,8,9),true,(2694/15625)⟩, ⟨areaIndex (4,7,9),true,(28533/200000)⟩, ⟨areaIndex (1,4,8),true,(160403/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[346, 10, 384, 29, 402, 6, 381],⟨areaIndex (1,2,7),true,(126227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[346, 62, 379, 0, 401, 24, 9],⟨areaIndex (0,4,7),true,(5609/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[346, 370, 15, 1, 19, 59, 354],⟨areaIndex (7,8,9),true,(5097/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[346, 27, 377, 381, 65, 392, 24],⟨areaIndex (0,7,8),true,(67117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[346, 355, 378, 29, 15, 357, 356],⟨areaIndex (4,7,8),true,(249/2500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[38, 20, 372, 373, 375, 363, 8],⟨areaIndex (3,7,9),true,(3139/20000)⟩⟩,
   .regular ⟨.polynomial 29,[399, 4, 374],⟨areaIndex (0,2,4),true,(22843/62500)⟩⟩, .regular ⟨.polynomial 46,[5, 391, 17],⟨areaIndex (0,4,9),true,(415153/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 392, 5],⟨areaIndex (0,8,9),true,(354659/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 387, 70],⟨areaIndex (1,2,3),true,(183543/500000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 23, 378],⟨areaIndex (1,2,4),true,(407463/1000000)⟩⟩, .regular ⟨.polynomial 48,[10, 11, 113],⟨areaIndex (1,2,8),true,(66277/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(66277/200000)⟩, ⟨areaIndex (1,2,4),true,(407463/1000000)⟩, ⟨areaIndex (1,2,3),true,(183543/500000)⟩,
   ⟨areaIndex (0,8,9),true,(354659/1000000)⟩, ⟨areaIndex (0,4,9),true,(415153/1000000)⟩, ⟨areaIndex (0,2,4),true,(22843/62500)⟩,
   ⟨areaIndex (3,7,9),true,(3139/20000)⟩, ⟨areaIndex (4,7,8),true,(249/2500)⟩, ⟨areaIndex (0,7,8),true,(67117/500000)⟩,
   ⟨areaIndex (7,8,9),true,(5097/40000)⟩, ⟨areaIndex (0,4,7),true,(5609/31250)⟩, ⟨areaIndex (1,2,7),true,(126227/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 32,[390, 386, 6],⟨areaIndex (1,3,9),true,(6859/20000)⟩⟩, .regular ⟨.polynomial 35,[372, 368, 8],⟨areaIndex (3,4,7),true,(357/1250)⟩⟩,
   .regular ⟨.polynomial 9,[18, 392, 381, 19, 382, 393, 359],⟨areaIndex (4,5,7),true,(176167/1000000)⟩⟩, .regular ⟨.polynomial 40,[22, 98, 371, 8, 404, 19, 16],⟨areaIndex (0,5,8),true,(178483/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 383, 2, 18, 394, 20, 325],⟨areaIndex (1,4,7),true,(94121/500000)⟩⟩, .regular ⟨.polynomial 49,[369, 24, 8, 378, 9, 373, 328],⟨areaIndex (0,4,8),true,(26803/200000)⟩⟩,
   .regular ⟨.polynomial 50,[7, 374, 101, 397, 6, 379, 327],⟨areaIndex (1,4,8),true,(80203/500000)⟩⟩, .regular ⟨.polynomial 43,[22, 387, 384, 5, 389, 4, 328],⟨areaIndex (4,7,9),true,(71333/500000)⟩⟩,
   .regular ⟨.polynomial 15,[409, 2, 379],⟨areaIndex (0,3,4),true,(64003/200000)⟩⟩, .regular ⟨.polynomial 16,[410, 5, 377],⟨areaIndex (0,3,5),true,(364483/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[21, 5, 390],⟨areaIndex (1,2,4),true,(407469/1000000)⟩⟩, .regular ⟨.polynomial 51,[400, 4, 382],⟨areaIndex (1,3,4),true,(173203/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(173203/500000)⟩, ⟨areaIndex (1,2,4),true,(407469/1000000)⟩, ⟨areaIndex (0,3,5),true,(364483/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(64003/200000)⟩, ⟨areaIndex (4,7,9),true,(71333/500000)⟩, ⟨areaIndex (1,4,8),true,(80203/500000)⟩,
   ⟨areaIndex (0,4,8),true,(26803/200000)⟩, ⟨areaIndex (1,4,7),true,(94121/500000)⟩, ⟨areaIndex (0,5,8),true,(178483/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(176167/1000000)⟩, ⟨areaIndex (3,4,7),true,(357/1250)⟩, ⟨areaIndex (1,3,9),true,(6859/20000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 20,[392, 391, 9],⟨areaIndex (2,4,5),true,(362167/1000000)⟩⟩, .regular ⟨.polynomial 25,[15],⟨areaIndex (1,2,5),true,(183543/500000)⟩⟩,
   .regular ⟨.polynomial 27,[1],⟨areaIndex (2,3,4),false,(637833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[373, 7, 411, 25, 429, 4, 408],⟨areaIndex (1,2,7),true,(31557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[373, 89, 406, 0, 428, 21, 7],⟨areaIndex (0,4,7),true,(17949/100000)⟩⟩, .regular ⟨.polynomial 29,[422, 0, 397],⟨areaIndex (0,2,4),true,(36549/100000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 113, 386, 0, 419, 5, 3],⟨areaIndex (0,5,8),true,(89243/500000)⟩⟩, .regular ⟨.polynomial 41,[7, 398, 17, 5, 409, 6, 340],⟨areaIndex (1,4,7),true,(188243/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[421, 1, 388],⟨areaIndex (0,3,5),true,(182243/500000)⟩⟩, .regular ⟨.polynomial 45,[5, 1, 401],⟨areaIndex (1,2,4),true,(407471/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(407471/1000000)⟩, ⟨areaIndex (0,3,5),true,(182243/500000)⟩, ⟨areaIndex (1,4,7),true,(188243/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(89243/500000)⟩, ⟨areaIndex (0,2,4),true,(36549/100000)⟩, ⟨areaIndex (0,4,7),true,(17949/100000)⟩,
   ⟨areaIndex (1,2,7),true,(31557/250000)⟩, ⟨areaIndex (2,3,4),false,(637833/1000000)⟩, ⟨areaIndex (1,2,5),true,(183543/500000)⟩,
   ⟨areaIndex (2,4,5),true,(362167/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(182243/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(407471/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(6859/20000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphStage0
