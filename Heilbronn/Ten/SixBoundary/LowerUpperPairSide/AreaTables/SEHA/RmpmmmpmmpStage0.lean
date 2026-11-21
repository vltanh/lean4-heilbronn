module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(643331/1000000)), ((21139/200000),(201211/500000)), ((249109/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(135963/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((428887/1000000),(881851/1000000)), ((219131/1000000),(683183/1000000)), ((39739/200000),(318237/500000)), ((77367/250000),(823157/1000000)), ((71/100),(1)), ((119863/1000000),(528361/1000000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(126147362757/200000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (2,5,9),false,(382510480349/500000000000)⟩, ⟨areaIndex (2,3,5),false,(476832863/500000000)⟩, ⟨areaIndex (2,3,4),false,(857800361/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(190030023179/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,3),false,(875775526013/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(374718603159/500000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(90523898791/250000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (126147362757/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (382510480349/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (476832863/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (857800361/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190030023179/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (875775526013/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (374718603159/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (90523898791/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 3 2 5 8 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 8 1 2 3 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 3 0 4 7 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 3 4 5 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 7 2 3 5 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 5 9 1 2 3 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 9 1 2 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 9 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 8 9 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,2,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[(3,4,9),(3,8,9)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,4,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,3,4) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,4,7) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (0,5,7) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,2,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,4,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (2,3,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,5,9) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (3,8,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 5 0 3 8 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 5 1 3 8 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 7 9 0 2 3 4

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 5 9 0 1 3 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,4,8,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,5,9) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[70, 49, 68, 52, 17],⟨areaIndex (1,2,5),true,(109829/1000000)⟩⟩, .regular ⟨.polynomial 1,[65, 35, 64, 40, 5],⟨areaIndex (0,2,7),true,(57501/500000)⟩⟩,
   .regular ⟨.polynomial 2,[51, 41, 50, 42, 13],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 3,[39, 29, 35, 32, 7],⟨areaIndex (4,5,9),true,(10883/100000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 22, 37, 30, 7],⟨areaIndex (3,5,8),true,(118283/1000000)⟩⟩, .regular ⟨.polynomial 5,[38, 65, 23, 69, 37, 66, 19],⟨areaIndex (2,8,9),true,(48611/500000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 60, 46, 72, 5, 67, 13],⟨areaIndex (0,2,8),true,(50851/500000)⟩⟩, .regular ⟨.polynomial 7,[65, 44, 27, 71, 63, 46, 12],⟨areaIndex (0,7,9),true,(99753/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[30, 45, 28, 48, 4, 47, 13],⟨areaIndex (5,7,9),true,(97123/1000000)⟩⟩, .regular ⟨.polynomial 9,[49, 29, 41, 37, 46, 31, 10],⟨areaIndex (2,4,7),true,(4871/40000)⟩⟩,
   .regular ⟨.polynomial 10,[62, 1, 49, 53, 58, 42, 11],⟨areaIndex (1,2,7),true,(24257/250000)⟩⟩, .regular ⟨.polynomial 11,[63, 2, 60, 41, 10, 35, 15],⟨areaIndex (1,7,9),true,(49113/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(49113/500000)⟩, ⟨areaIndex (1,2,7),true,(24257/250000)⟩, ⟨areaIndex (2,4,7),true,(4871/40000)⟩,
   ⟨areaIndex (5,7,9),true,(97123/1000000)⟩, ⟨areaIndex (0,7,9),true,(99753/1000000)⟩, ⟨areaIndex (0,2,8),true,(50851/500000)⟩,
   ⟨areaIndex (2,8,9),true,(48611/500000)⟩, ⟨areaIndex (3,5,8),true,(118283/1000000)⟩, ⟨areaIndex (4,5,9),true,(10883/100000)⟩,
   ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (0,2,7),true,(57501/500000)⟩, ⟨areaIndex (1,2,5),true,(109829/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[41, 42, 48, 36, 52, 32, 17],⟨areaIndex (5,7,9),true,(28893/250000)⟩⟩, .regular ⟨.polynomial 13,[54, 31, 42, 7, 49, 36, 17],⟨areaIndex (4,8,9),true,(118311/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 71, 49],⟨areaIndex (0,2,4),true,(143851/500000)⟩⟩, .regular ⟨.polynomial 15,[77, 7, 39],⟨areaIndex (0,3,9),true,(285753/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 64, 55],⟨areaIndex (1,2,3),true,(70757/250000)⟩⟩, .regular ⟨.polynomial 17,[65, 5, 41],⟨areaIndex (1,3,9),true,(142113/500000)⟩⟩,
   .regular ⟨.polynomial 18,[63, 60, 4],⟨areaIndex (1,4,9),true,(304311/1000000)⟩⟩, .regular ⟨.polynomial 19,[58, 9, 47],⟨areaIndex (2,3,4),true,(12311/40000)⟩⟩,
   .regular ⟨.polynomial 20,[53, 14, 38],⟨areaIndex (2,5,9),true,(141611/500000)⟩⟩, .regular ⟨.polynomial 21,[18, 45, 8],⟨areaIndex (3,5,9),true,(382787/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[51],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .support 23 ⟨areaIndex (3,4,9), areaIndex (3,8,9), areaIndex (3,4,8), (1023/1000)⟩ [50, 23] ⟨areaIndex (3,4,8),true,(5349/50000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(5349/50000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,5,9),true,(382787/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(141611/500000)⟩, ⟨areaIndex (2,3,4),true,(12311/40000)⟩, ⟨areaIndex (1,4,9),true,(304311/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(142113/500000)⟩, ⟨areaIndex (1,2,3),true,(70757/250000)⟩, ⟨areaIndex (0,3,9),true,(285753/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(143851/500000)⟩, ⟨areaIndex (4,8,9),true,(118311/1000000)⟩, ⟨areaIndex (5,7,9),true,(28893/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[7],⟨areaIndex (1,2,5),true,(70757/250000)⟩⟩, .regular ⟨.polynomial 25,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (2,4,5),false,(27689/40000)⟩⟩, .regular ⟨.polynomial 26,[63],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[44, 67, 90, 26, 87, 64, 57],⟨areaIndex (4,5,7),true,(112751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[44, 5, 86, 90, 99, 12, 80],⟨areaIndex (1,2,8),true,(33799/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[45, 6, 87, 91, 97, 78, 76],⟨areaIndex (1,7,8),true,(7117/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[46, 7, 88, 92, 96, 13, 12],⟨areaIndex (1,8,9),true,(138171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[45, 56, 24, 94, 102, 15, 82],⟨areaIndex (1,2,7),true,(58541/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[45, 51, 86, 87, 91, 4, 53],⟨areaIndex (4,7,8),true,(5737/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[45, 73, 82, 1, 100, 27, 95],⟨areaIndex (0,7,8),true,(47083/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[46, 74, 83, 2, 45, 43],⟨areaIndex (1,4,7),false,(379297/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(379297/500000)⟩, ⟨areaIndex (0,7,8),true,(47083/500000)⟩, ⟨areaIndex (4,7,8),true,(5737/50000)⟩,
   ⟨areaIndex (1,2,7),true,(58541/500000)⟩, ⟨areaIndex (1,8,9),true,(138171/1000000)⟩, ⟨areaIndex (1,7,8),true,(7117/62500)⟩,
   ⟨areaIndex (1,2,8),true,(33799/250000)⟩, ⟨areaIndex (4,5,7),true,(112751/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(27689/40000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(70757/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[47, 75, 84, 3, 45, 43],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[48, 76, 85, 4, 84, 73, 66],⟨areaIndex (4,5,7),true,(59813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[48, 73, 83, 8, 49, 10],⟨areaIndex (2,3,8),false,(631343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[3, 5, 8, 84, 107, 98, 94],⟨areaIndex (0,5,8),true,(57901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[3, 59, 9, 84, 90, 19, 70],⟨areaIndex (2,8,9),true,(3723/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[47, 59, 9, 85, 87, 3, 61],⟨areaIndex (4,7,8),true,(115077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 39, 76, 81, 112, 111, 110],⟨areaIndex (0,1,7),true,(11707/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[17, 38, 76, 81, 113, 112, 111],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[5, 69, 75, 83, 80, 73, 65],⟨areaIndex (4,5,7),true,(60199/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[18, 66, 78, 80, 75, 65, 32],⟨areaIndex (7,8,9),true,(3001/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[49, 64, 5, 79, 26, 75, 73],⟨areaIndex (3,4,8),true,(3543/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[50, 65, 6, 80, 87, 25],⟨areaIndex (3,5,8),true,(130899/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(130899/1000000)⟩, ⟨areaIndex (3,4,8),true,(3543/25000)⟩, ⟨areaIndex (7,8,9),true,(3001/31250)⟩,
   ⟨areaIndex (4,5,7),true,(60199/500000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (0,1,7),true,(11707/100000)⟩,
   ⟨areaIndex (4,7,8),true,(115077/1000000)⟩, ⟨areaIndex (2,8,9),true,(3723/31250)⟩, ⟨areaIndex (0,5,8),true,(57901/500000)⟩,
   ⟨areaIndex (2,3,8),false,(631343/1000000)⟩, ⟨areaIndex (4,5,7),true,(59813/500000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[50, 68, 72, 76, 31, 99, 98],⟨areaIndex (1,2,7),true,(143389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[51, 69, 73, 77, 89, 85, 28],⟨areaIndex (2,5,7),true,(167589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[52, 70, 74, 78, 88, 85, 9],⟨areaIndex (2,7,8),true,(121427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[53, 71, 75, 79, 3, 72, 69],⟨areaIndex (5,7,8),true,(49039/500000)⟩⟩,
   .regular ⟨.polynomial 27,[77, 0],⟨areaIndex (2,3,5),true,(87241/125000)⟩⟩, .regular ⟨.polynomial 28,[114, 110, 6],⟨areaIndex (0,3,4),true,(8193/25000)⟩⟩,
   .regular ⟨.polynomial 29,[115, 14, 6],⟨areaIndex (0,3,5),true,(339701/1000000)⟩⟩, .regular ⟨.polynomial 30,[112, 20, 13],⟨areaIndex (0,4,7),true,(302243/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 21, 4],⟨areaIndex (0,5,7),true,(154023/500000)⟩⟩, .regular ⟨.polynomial 32,[8, 105, 96],⟨areaIndex (1,2,3),true,(329389/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[103, 27, 16],⟨areaIndex (1,4,7),true,(321949/1000000)⟩⟩, .regular ⟨.polynomial 34,[98, 8, 84],⟨areaIndex (2,3,8),true,(307427/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(307427/1000000)⟩, ⟨areaIndex (1,4,7),true,(321949/1000000)⟩, ⟨areaIndex (1,2,3),true,(329389/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(154023/500000)⟩, ⟨areaIndex (0,4,7),true,(302243/1000000)⟩, ⟨areaIndex (0,3,5),true,(339701/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(8193/25000)⟩, ⟨areaIndex (2,3,5),true,(87241/125000)⟩, ⟨areaIndex (5,7,8),true,(49039/500000)⟩,
   ⟨areaIndex (2,7,8),true,(121427/1000000)⟩, ⟨areaIndex (2,5,7),true,(167589/500000)⟩, ⟨areaIndex (1,2,7),true,(143389/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[93, 19, 78],⟨areaIndex (2,5,9),true,(19071/62500)⟩⟩, .regular ⟨.polynomial 36,[86, 85, 15],⟨areaIndex (3,8,9),true,(17627/62500)⟩⟩,
   .regular ⟨.polynomial 37,[4, 12, 37, 101, 36],⟨areaIndex (1,2,7),true,(18843/125000)⟩⟩, .regular ⟨.polynomial 38,[132, 3, 124, 5, 79],⟨areaIndex (1,3,8),true,(95093/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[113, 103, 112, 11, 75],⟨areaIndex (3,5,7),true,(87371/500000)⟩⟩, .regular ⟨.polynomial 39,[133, 12, 10, 40, 72],⟨areaIndex (0,2,5),true,(3253/20000)⟩⟩,
   .regular ⟨.polynomial 40,[41, 18, 115, 99, 40],⟨areaIndex (1,5,8),true,(102989/1000000)⟩⟩, .regular ⟨.polynomial 3,[103, 45, 6, 96, 41],⟨areaIndex (4,5,9),true,(29807/200000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 28, 15, 24, 43, 129, 75],⟨areaIndex (0,2,8),true,(17039/125000)⟩⟩, .regular ⟨.polynomial 8,[24, 106, 89, 16, 1, 108, 41],⟨areaIndex (5,7,9),true,(124777/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[131, 9, 8, 4, 54, 103, 44],⟨areaIndex (0,8,9),true,(111163/1000000)⟩⟩, .regular ⟨.polynomial 42,[7, 10, 9, 46, 53, 104, 45],⟨areaIndex (1,8,9),true,(74571/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(74571/500000)⟩, ⟨areaIndex (0,8,9),true,(111163/1000000)⟩, ⟨areaIndex (5,7,9),true,(124777/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(17039/125000)⟩, ⟨areaIndex (4,5,9),true,(29807/200000)⟩, ⟨areaIndex (1,5,8),true,(102989/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(3253/20000)⟩, ⟨areaIndex (3,5,7),true,(87371/500000)⟩, ⟨areaIndex (1,3,8),true,(95093/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(18843/125000)⟩, ⟨areaIndex (3,8,9),true,(17627/62500)⟩, ⟨areaIndex (2,5,9),true,(19071/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 9,[19, 92, 11, 100, 109, 27, 49],⟨areaIndex (2,4,7),true,(2074/15625)⟩⟩, .regular ⟨.polynomial 43,[137, 93, 19, 103, 58, 97, 45],⟨areaIndex (0,7,9),true,(126087/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 4, 123, 104, 49, 98, 48],⟨areaIndex (1,7,9),true,(136477/1000000)⟩⟩, .regular ⟨.polynomial 12,[104, 105, 111, 99, 22, 95, 47],⟨areaIndex (5,7,9),true,(138007/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[56, 94, 105, 35, 112, 14, 50],⟨areaIndex (4,8,9),true,(4079/31250)⟩⟩, .regular ⟨.polynomial 14,[8, 134, 112],⟨areaIndex (0,2,4),true,(40289/125000)⟩⟩,
   .regular ⟨.polynomial 15,[140, 4, 102],⟨areaIndex (0,3,9),true,(312087/1000000)⟩⟩, .regular ⟨.polynomial 16,[16, 127, 118],⟨areaIndex (1,2,3),true,(42093/125000)⟩⟩,
   .regular ⟨.polynomial 17,[128, 5, 104],⟨areaIndex (1,3,9),true,(322477/1000000)⟩⟩, .regular ⟨.polynomial 18,[126, 9, 4],⟨areaIndex (1,4,9),true,(37267/100000)⟩⟩,
   .regular ⟨.polynomial 19,[121, 9, 110],⟨areaIndex (2,3,4),true,(19921/62500)⟩⟩, .regular ⟨.polynomial 21,[18, 107, 7],⟨areaIndex (3,5,9),true,(405749/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(405749/1000000)⟩, ⟨areaIndex (2,3,4),true,(19921/62500)⟩, ⟨areaIndex (1,4,9),true,(37267/100000)⟩,
   ⟨areaIndex (1,3,9),true,(322477/1000000)⟩, ⟨areaIndex (1,2,3),true,(42093/125000)⟩, ⟨areaIndex (0,3,9),true,(312087/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(40289/125000)⟩, ⟨areaIndex (4,8,9),true,(4079/31250)⟩, ⟨areaIndex (5,7,9),true,(138007/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(136477/1000000)⟩, ⟨areaIndex (0,7,9),true,(126087/1000000)⟩, ⟨areaIndex (2,4,7),true,(2074/15625)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[4],⟨areaIndex (1,2,5),true,(42093/125000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (2,4,5),false,(42579/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[101, 39, 143, 147, 43, 134, 27],⟨areaIndex (1,7,8),true,(15351/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[102, 40, 144, 148, 152, 6, 5],⟨areaIndex (1,8,9),true,(30027/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[100, 106, 17, 48, 32, 43, 108],⟨areaIndex (4,7,8),true,(11857/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[100, 128, 137, 26, 45, 20, 150],⟨areaIndex (0,7,8),true,(99879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[101, 129, 138, 27, 5, 64],⟨areaIndex (2,5,7),false,(154697/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[55, 2, 4, 136, 159, 150, 34],⟨areaIndex (0,5,8),true,(119363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[55, 40, 5, 25, 142, 31, 122],⟨areaIndex (2,8,9),true,(62217/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[99, 111, 5, 26, 34, 48, 113],⟨areaIndex (4,7,8),true,(59869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[68, 29, 44, 133, 164, 163, 162],⟨areaIndex (0,1,7),true,(121917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 116, 128, 130, 125, 115, 19],⟨areaIndex (7,8,9),true,(99143/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(99143/1000000)⟩, ⟨areaIndex (0,1,7),true,(121917/1000000)⟩, ⟨areaIndex (4,7,8),true,(59869/500000)⟩,
   ⟨areaIndex (2,8,9),true,(62217/500000)⟩, ⟨areaIndex (0,5,8),true,(119363/1000000)⟩, ⟨areaIndex (2,5,7),false,(154697/250000)⟩,
   ⟨areaIndex (0,7,8),true,(99879/1000000)⟩, ⟨areaIndex (4,7,8),true,(11857/100000)⟩, ⟨areaIndex (1,8,9),true,(30027/200000)⟩,
   ⟨areaIndex (1,7,8),true,(15351/125000)⟩, ⟨areaIndex (2,4,5),false,(42579/62500)⟩, ⟨areaIndex (1,2,5),true,(42093/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 44, 45, 129, 43, 31],⟨areaIndex (3,5,8),true,(34221/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[100, 115, 4, 130, 14, 126, 124],⟨areaIndex (3,4,8),true,(35763/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[100, 118, 122, 126, 45, 134, 37],⟨areaIndex (2,5,7),true,(338641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[101, 119, 123, 127, 39, 134, 6],⟨areaIndex (2,7,8),true,(62973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[102, 120, 124, 128, 3, 121, 118],⟨areaIndex (5,7,8),true,(309/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[78, 25, 125, 36, 21, 16, 151],⟨areaIndex (1,2,7),true,(164533/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[127, 1],⟨areaIndex (2,3,5),true,(69873/100000)⟩⟩, .regular ⟨.polynomial 28,[164, 160, 5],⟨areaIndex (0,3,4),true,(82263/250000)⟩⟩,
   .regular ⟨.polynomial 29,[165, 12, 7],⟨areaIndex (0,3,5),true,(349247/1000000)⟩⟩, .regular ⟨.polynomial 30,[162, 15, 11],⟨areaIndex (0,4,7),true,(312617/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 16, 5],⟨areaIndex (0,5,7),true,(159061/500000)⟩⟩, .regular ⟨.polynomial 32,[5, 155, 146],⟨areaIndex (1,2,3),true,(350533/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(350533/1000000)⟩, ⟨areaIndex (0,5,7),true,(159061/500000)⟩, ⟨areaIndex (0,4,7),true,(312617/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(349247/1000000)⟩, ⟨areaIndex (0,3,4),true,(82263/250000)⟩, ⟨areaIndex (2,3,5),true,(69873/100000)⟩,
   ⟨areaIndex (1,2,7),true,(164533/1000000)⟩, ⟨areaIndex (5,7,8),true,(309/3125)⟩, ⟨areaIndex (2,7,8),true,(62973/500000)⟩,
   ⟨areaIndex (2,5,7),true,(338641/1000000)⟩, ⟨areaIndex (3,4,8),true,(35763/250000)⟩, ⟨areaIndex (3,5,8),true,(34221/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[153, 21, 14],⟨areaIndex (1,4,7),true,(167773/500000)⟩⟩, .regular ⟨.polynomial 34,[148, 9, 134],⟨areaIndex (2,3,8),true,(155973/500000)⟩⟩,
   .regular ⟨.polynomial 35,[143, 17, 128],⟨areaIndex (2,5,9),true,(155217/500000)⟩⟩, .regular ⟨.polynomial 36,[136, 135, 15],⟨areaIndex (3,8,9),true,(285143/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 13, 27, 151, 86],⟨areaIndex (1,2,7),true,(41351/250000)⟩⟩, .regular ⟨.polynomial 44,[182, 1, 174, 32, 126],⟨areaIndex (1,3,8),true,(100137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[163, 153, 162, 11, 125],⟨areaIndex (3,5,7),true,(174849/1000000)⟩⟩, .regular ⟨.polynomial 39,[183, 12, 10, 30, 122],⟨areaIndex (0,2,5),true,(184401/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[31, 19, 165, 149, 90],⟨areaIndex (1,5,8),true,(28241/250000)⟩⟩, .regular ⟨.polynomial 45,[32, 33, 166, 6, 91],⟨areaIndex (1,5,9),true,(89519/250000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 17, 151, 3, 27],⟨areaIndex (3,5,8),true,(137933/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 27, 16, 75, 34, 180, 126],⟨areaIndex (0,2,8),true,(36293/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(36293/250000)⟩, ⟨areaIndex (3,5,8),true,(137933/1000000)⟩, ⟨areaIndex (1,5,9),true,(89519/250000)⟩,
   ⟨areaIndex (1,5,8),true,(28241/250000)⟩, ⟨areaIndex (0,2,5),true,(184401/1000000)⟩, ⟨areaIndex (3,5,7),true,(174849/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(100137/1000000)⟩, ⟨areaIndex (1,2,7),true,(41351/250000)⟩, ⟨areaIndex (3,8,9),true,(285143/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(155217/500000)⟩, ⟨areaIndex (2,3,8),true,(155973/500000)⟩, ⟨areaIndex (1,4,7),true,(167773/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[181, 9, 8, 4, 41, 153, 94],⟨areaIndex (0,8,9),true,(60901/500000)⟩⟩, .regular ⟨.polynomial 42,[7, 10, 9, 36, 40, 154, 95],⟨areaIndex (1,8,9),true,(43301/250000)⟩⟩,
   .regular ⟨.polynomial 9,[19, 142, 11, 150, 159, 77, 99],⟨areaIndex (2,4,7),true,(133457/1000000)⟩⟩, .regular ⟨.polynomial 47,[192, 141, 184, 5, 79, 39, 135],⟨areaIndex (1,3,8),true,(102503/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[188, 144, 20, 154, 46, 148, 96],⟨areaIndex (0,7,9),true,(130723/1000000)⟩⟩, .regular ⟨.polynomial 11,[17, 49, 174, 155, 40, 149, 99],⟨areaIndex (1,7,9),true,(150007/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[155, 156, 162, 150, 23, 146, 98],⟨areaIndex (5,7,9),true,(13811/100000)⟩⟩, .regular ⟨.polynomial 13,[44, 145, 156, 34, 163, 15, 101],⟨areaIndex (4,8,9),true,(4161/31250)⟩⟩,
   .regular ⟨.polynomial 15,[190, 3, 152],⟨areaIndex (0,3,9),true,(316723/1000000)⟩⟩, .regular ⟨.polynomial 48,[186, 8, 1],⟨areaIndex (0,4,9),true,(173977/500000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 178, 169],⟨areaIndex (1,2,3),true,(87851/250000)⟩⟩, .regular ⟨.polynomial 17,[179, 5, 155],⟨areaIndex (1,3,9),true,(336007/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(336007/1000000)⟩, ⟨areaIndex (1,2,3),true,(87851/250000)⟩, ⟨areaIndex (0,4,9),true,(173977/500000)⟩,
   ⟨areaIndex (0,3,9),true,(316723/1000000)⟩, ⟨areaIndex (4,8,9),true,(4161/31250)⟩, ⟨areaIndex (5,7,9),true,(13811/100000)⟩,
   ⟨areaIndex (1,7,9),true,(150007/1000000)⟩, ⟨areaIndex (0,7,9),true,(130723/1000000)⟩, ⟨areaIndex (1,3,8),true,(102503/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(133457/1000000)⟩, ⟨areaIndex (1,8,9),true,(43301/250000)⟩, ⟨areaIndex (0,8,9),true,(60901/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 19,[171, 9, 160],⟨areaIndex (2,3,4),true,(319457/1000000)⟩⟩, .regular ⟨.polynomial 21,[18, 157, 6],⟨areaIndex (3,5,9),true,(405959/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (1,2,5),true,(87851/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[150, 37, 192, 196, 40, 183, 26],⟨areaIndex (1,7,8),true,(125209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[150, 17, 44, 197, 206, 5, 1],⟨areaIndex (1,2,8),true,(38837/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[149, 155, 16, 45, 33, 166, 164],⟨areaIndex (3,4,8),true,(143167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[150, 156, 17, 46, 32, 93, 158],⟨areaIndex (4,7,8),true,(119997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[150, 178, 187, 26, 95, 19, 200],⟨areaIndex (0,7,8),true,(50533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[151, 179, 188, 27, 5, 114],⟨areaIndex (2,5,7),false,(77103/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[151, 176, 186, 4, 15, 171, 161],⟨areaIndex (7,8,9),true,(99833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[106, 3, 6, 187, 210, 201, 35],⟨areaIndex (0,5,8),true,(60299/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[106, 42, 7, 26, 193, 32, 173],⟨areaIndex (2,8,9),true,(125849/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(125849/1000000)⟩, ⟨areaIndex (0,5,8),true,(60299/500000)⟩, ⟨areaIndex (7,8,9),true,(99833/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(77103/125000)⟩, ⟨areaIndex (0,7,8),true,(50533/500000)⟩, ⟨areaIndex (4,7,8),true,(119997/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(143167/1000000)⟩, ⟨areaIndex (1,2,8),true,(38837/250000)⟩, ⟨areaIndex (1,7,8),true,(125209/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(87851/250000)⟩, ⟨areaIndex (3,5,9),true,(405959/1000000)⟩, ⟨areaIndex (2,3,4),true,(319457/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[150, 162, 22, 27, 35, 99, 164],⟨areaIndex (4,7,8),true,(60867/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[119, 30, 46, 184, 215, 214, 213],⟨areaIndex (0,1,7),true,(15277/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[120, 27, 179, 36, 11, 195],⟨areaIndex (1,5,8),true,(115583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 46, 47, 180, 44, 32],⟨areaIndex (3,5,8),true,(34593/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[150, 168, 172, 176, 45, 184, 37],⟨areaIndex (2,5,7),true,(169729/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[151, 169, 173, 177, 39, 184, 5],⟨areaIndex (2,7,8),true,(126741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[152, 170, 174, 178, 2, 171, 168],⟨areaIndex (5,7,8),true,(2477/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[128, 24, 175, 36, 20, 16, 201],⟨areaIndex (1,2,7),true,(168869/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[177, 1],⟨areaIndex (2,3,5),true,(69893/100000)⟩⟩, .regular ⟨.polynomial 28,[214, 210, 15],⟨areaIndex (0,3,4),true,(329167/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[215, 11, 6],⟨areaIndex (0,3,5),true,(35197/100000)⟩⟩, .regular ⟨.polynomial 30,[212, 15, 10],⟨areaIndex (0,4,7),true,(1579/5000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(1579/5000)⟩, ⟨areaIndex (0,3,5),true,(35197/100000)⟩, ⟨areaIndex (0,3,4),true,(329167/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(69893/100000)⟩, ⟨areaIndex (1,2,7),true,(168869/1000000)⟩, ⟨areaIndex (5,7,8),true,(2477/25000)⟩,
   ⟨areaIndex (2,7,8),true,(126741/1000000)⟩, ⟨areaIndex (2,5,7),true,(169729/500000)⟩, ⟨areaIndex (3,5,8),true,(34593/250000)⟩,
   ⟨areaIndex (1,5,8),true,(115583/1000000)⟩, ⟨areaIndex (0,1,7),true,(15277/125000)⟩, ⟨areaIndex (4,7,8),true,(60867/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 31,[13, 16, 5],⟨areaIndex (0,5,7),true,(40093/125000)⟩⟩, .regular ⟨.polynomial 32,[5, 205, 196],⟨areaIndex (1,2,3),true,(354869/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[203, 22, 13],⟨areaIndex (1,4,7),true,(339943/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 37, 177],⟨areaIndex (1,5,9),true,(381787/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[199, 10, 185],⟨areaIndex (2,3,8),true,(312741/1000000)⟩⟩, .regular ⟨.polynomial 35,[194, 17, 179],⟨areaIndex (2,5,9),true,(311849/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[187, 186, 20],⟨areaIndex (3,8,9),true,(285833/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 196, 28, 2, 137],⟨areaIndex (1,2,8),true,(157553/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[213, 203, 212, 11, 175],⟨areaIndex (3,5,7),true,(43719/250000)⟩⟩, .regular ⟨.polynomial 39,[233, 12, 10, 30, 172],⟨areaIndex (0,2,5),true,(190557/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[31, 18, 215, 199, 140],⟨areaIndex (1,5,8),true,(115753/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 16, 200, 2, 26],⟨areaIndex (3,5,8),true,(27727/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(27727/200000)⟩, ⟨areaIndex (1,5,8),true,(115753/1000000)⟩, ⟨areaIndex (0,2,5),true,(190557/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(43719/250000)⟩, ⟨areaIndex (1,2,8),true,(157553/1000000)⟩, ⟨areaIndex (3,8,9),true,(285833/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(311849/1000000)⟩, ⟨areaIndex (2,3,8),true,(312741/1000000)⟩, ⟨areaIndex (1,5,9),true,(381787/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(339943/1000000)⟩, ⟨areaIndex (1,2,3),true,(354869/1000000)⟩, ⟨areaIndex (0,5,7),true,(40093/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 6,[10, 25, 15, 124, 33, 229, 175],⟨areaIndex (0,2,8),true,(29507/200000)⟩⟩, .regular ⟨.polynomial 7,[13, 206, 189, 233, 39, 208, 141],⟨areaIndex (0,7,9),true,(132321/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[231, 8, 7, 4, 41, 203, 144],⟨areaIndex (0,8,9),true,(124503/1000000)⟩⟩, .regular ⟨.polynomial 42,[47, 9, 8, 36, 39, 204, 145],⟨areaIndex (1,8,9),true,(180437/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[19, 192, 10, 200, 209, 127, 149],⟨areaIndex (2,4,7),true,(8353/62500)⟩⟩, .regular ⟨.polynomial 47,[242, 191, 234, 13, 129, 39, 185],⟨areaIndex (1,3,8),true,(105033/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 47, 223, 204, 39, 198, 148],⟨areaIndex (1,7,9),true,(15221/100000)⟩⟩, .regular ⟨.polynomial 12,[204, 205, 211, 199, 22, 195, 147],⟨areaIndex (5,7,9),true,(17267/125000)⟩⟩,
   .regular ⟨.polynomial 13,[43, 194, 205, 32, 212, 13, 150],⟨areaIndex (4,8,9),true,(8349/62500)⟩⟩, .regular ⟨.polynomial 15,[239, 7, 201],⟨areaIndex (0,3,9),true,(318321/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[235, 7, 1],⟨areaIndex (0,4,9),true,(351087/1000000)⟩⟩, .regular ⟨.polynomial 17,[227, 4, 203],⟨areaIndex (1,3,9),true,(33821/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(33821/100000)⟩, ⟨areaIndex (0,4,9),true,(351087/1000000)⟩, ⟨areaIndex (0,3,9),true,(318321/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(8349/62500)⟩, ⟨areaIndex (5,7,9),true,(17267/125000)⟩, ⟨areaIndex (1,7,9),true,(15221/100000)⟩,
   ⟨areaIndex (1,3,8),true,(105033/1000000)⟩, ⟨areaIndex (2,4,7),true,(8353/62500)⟩, ⟨areaIndex (1,8,9),true,(180437/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(124503/1000000)⟩, ⟨areaIndex (0,7,9),true,(132321/1000000)⟩, ⟨areaIndex (0,2,8),true,(29507/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 19,[219, 7, 208],⟨areaIndex (2,3,4),true,(9989/31250)⟩⟩, .regular ⟨.polynomial 21,[16, 205, 5],⟨areaIndex (3,5,9),true,(101503/250000)⟩⟩,
   .regular ⟨.polynomial 24,[24],⟨areaIndex (1,2,5),true,(354869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[198, 45, 240, 244, 37, 231, 24],⟨areaIndex (1,7,8),true,(62879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[196, 202, 13, 41, 30, 213, 211],⟨areaIndex (3,4,8),true,(1793/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[196, 224, 233, 33, 141, 16, 246],⟨areaIndex (0,7,8),true,(101383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[197, 225, 234, 34, 3, 160],⟨areaIndex (2,5,7),false,(15409/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[197, 222, 232, 23, 12, 217, 207],⟨areaIndex (7,8,9),true,(100097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[152, 43, 4, 233, 256, 247, 31],⟨areaIndex (0,5,8),true,(3023/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[152, 38, 5, 22, 239, 27, 219],⟨areaIndex (2,8,9),true,(1972/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[196, 208, 18, 23, 31, 145, 210],⟨areaIndex (4,7,8),true,(122373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[165, 26, 42, 230, 261, 260, 259],⟨areaIndex (0,1,7),true,(61143/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(61143/500000)⟩, ⟨areaIndex (4,7,8),true,(122373/1000000)⟩, ⟨areaIndex (2,8,9),true,(1972/15625)⟩,
   ⟨areaIndex (0,5,8),true,(3023/25000)⟩, ⟨areaIndex (7,8,9),true,(100097/1000000)⟩, ⟨areaIndex (2,5,7),false,(15409/25000)⟩,
   ⟨areaIndex (0,7,8),true,(101383/1000000)⟩, ⟨areaIndex (3,4,8),true,(1793/12500)⟩, ⟨areaIndex (1,7,8),true,(62879/500000)⟩,
   ⟨areaIndex (1,2,5),true,(354869/1000000)⟩, ⟨areaIndex (3,5,9),true,(101503/250000)⟩, ⟨areaIndex (2,3,4),true,(9989/31250)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[166, 24, 225, 31, 9, 241],⟨areaIndex (1,5,8),true,(3637/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 42, 43, 226, 40, 28],⟨areaIndex (3,5,8),true,(138739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[196, 214, 218, 222, 41, 230, 32],⟨areaIndex (2,5,7),true,(169837/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[197, 215, 219, 223, 34, 230, 5],⟨areaIndex (2,7,8),true,(7931/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[198, 216, 220, 224, 2, 217, 214],⟨areaIndex (5,7,8),true,(99129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[174, 21, 221, 32, 39, 14, 247],⟨areaIndex (1,2,7),true,(33979/200000)⟩⟩,
   .regular ⟨.polynomial 27,[223, 1],⟨areaIndex (2,3,5),true,(698979/1000000)⟩⟩, .regular ⟨.polynomial 28,[260, 256, 14],⟨areaIndex (0,3,4),true,(2059/6250)⟩⟩,
   .regular ⟨.polynomial 29,[261, 11, 6],⟨areaIndex (0,3,5),true,(352659/1000000)⟩⟩, .regular ⟨.polynomial 30,[258, 15, 10],⟨areaIndex (0,4,7),true,(79189/250000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 16, 5],⟨areaIndex (0,5,7),true,(40179/125000)⟩⟩, .regular ⟨.polynomial 32,[5, 251, 242],⟨areaIndex (1,2,3),true,(71179/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(71179/200000)⟩, ⟨areaIndex (0,5,7),true,(40179/125000)⟩, ⟨areaIndex (0,4,7),true,(79189/250000)⟩,
   ⟨areaIndex (0,3,5),true,(352659/1000000)⟩, ⟨areaIndex (0,3,4),true,(2059/6250)⟩, ⟨areaIndex (2,3,5),true,(698979/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(33979/200000)⟩, ⟨areaIndex (5,7,8),true,(99129/1000000)⟩, ⟨areaIndex (2,7,8),true,(7931/62500)⟩,
   ⟨areaIndex (2,5,7),true,(169837/500000)⟩, ⟨areaIndex (3,5,8),true,(138739/1000000)⟩, ⟨areaIndex (1,5,8),true,(3637/31250)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 33,[249, 20, 13],⟨areaIndex (1,4,7),true,(341131/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 33, 223],⟨areaIndex (1,5,9),true,(389821/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[245, 10, 231],⟨areaIndex (2,3,8),true,(4889/15625)⟩⟩, .regular ⟨.polynomial 35,[240, 17, 225],⟨areaIndex (2,5,9),true,(19513/62500)⟩⟩,
   .regular ⟨.polynomial 36,[233, 232, 20],⟨areaIndex (3,8,9),true,(286097/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 242, 26, 2, 183],⟨areaIndex (1,2,8),true,(79457/500000)⟩⟩,
   .regular ⟨.polynomial 2,[259, 249, 258, 11, 221],⟨areaIndex (3,5,7),true,(87441/500000)⟩⟩, .regular ⟨.polynomial 39,[279, 12, 10, 28, 218],⟨areaIndex (0,2,5),true,(4801/25000)⟩⟩,
   .regular ⟨.polynomial 40,[29, 18, 261, 245, 186],⟨areaIndex (1,5,8),true,(4657/40000)⟩⟩, .regular ⟨.polynomial 46,[14, 16, 246, 2, 26],⟨areaIndex (3,5,8),true,(138803/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 25, 15, 170, 31, 275, 221],⟨areaIndex (0,2,8),true,(74053/500000)⟩⟩, .regular ⟨.polynomial 7,[13, 252, 235, 279, 36, 254, 187],⟨areaIndex (0,7,9),true,(132849/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(132849/1000000)⟩, ⟨areaIndex (0,2,8),true,(74053/500000)⟩, ⟨areaIndex (3,5,8),true,(138803/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(4657/40000)⟩, ⟨areaIndex (0,2,5),true,(4801/25000)⟩, ⟨areaIndex (3,5,7),true,(87441/500000)⟩,
   ⟨areaIndex (1,2,8),true,(79457/500000)⟩, ⟨areaIndex (3,8,9),true,(286097/1000000)⟩, ⟨areaIndex (2,5,9),true,(19513/62500)⟩,
   ⟨areaIndex (2,3,8),true,(4889/15625)⟩, ⟨areaIndex (1,5,9),true,(389821/1000000)⟩, ⟨areaIndex (1,4,7),true,(341131/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 41,[277, 8, 7, 4, 38, 249, 190],⟨areaIndex (0,8,9),true,(125227/1000000)⟩⟩, .regular ⟨.polynomial 42,[43, 9, 8, 34, 37, 250, 191],⟨areaIndex (1,8,9),true,(18277/100000)⟩⟩,
   .regular ⟨.polynomial 47,[287, 236, 279, 12, 174, 36, 230],⟨areaIndex (1,3,8),true,(3309/31250)⟩⟩, .regular ⟨.polynomial 11,[15, 43, 268, 249, 36, 243, 193],⟨areaIndex (1,7,9),true,(38183/250000)⟩⟩,
   .regular ⟨.polynomial 12,[249, 250, 256, 244, 21, 240, 192],⟨areaIndex (5,7,9),true,(69071/500000)⟩⟩, .regular ⟨.polynomial 13,[40, 239, 250, 31, 257, 12, 195],⟨areaIndex (4,8,9),true,(133721/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[284, 6, 246],⟨areaIndex (0,3,9),true,(318849/1000000)⟩⟩, .regular ⟨.polynomial 48,[280, 6, 1],⟨areaIndex (0,4,9),true,(87987/250000)⟩⟩,
   .regular ⟨.polynomial 17,[272, 4, 248],⟨areaIndex (1,3,9),true,(84683/250000)⟩⟩, .regular ⟨.polynomial 21,[14, 249, 4],⟨areaIndex (3,5,9),true,(50753/125000)⟩⟩,
   .regular ⟨.polynomial 24,[22],⟨areaIndex (1,2,5),true,(71179/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[242, 42, 284, 288, 35, 275, 22],⟨areaIndex (1,7,8),true,(125913/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(125913/1000000)⟩, ⟨areaIndex (1,2,5),true,(71179/200000)⟩, ⟨areaIndex (3,5,9),true,(50753/125000)⟩,
   ⟨areaIndex (1,3,9),true,(84683/250000)⟩, ⟨areaIndex (0,4,9),true,(87987/250000)⟩, ⟨areaIndex (0,3,9),true,(318849/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(133721/1000000)⟩, ⟨areaIndex (5,7,9),true,(69071/500000)⟩, ⟨areaIndex (1,7,9),true,(38183/250000)⟩,
   ⟨areaIndex (1,3,8),true,(3309/31250)⟩, ⟨areaIndex (1,8,9),true,(18277/100000)⟩, ⟨areaIndex (0,8,9),true,(125227/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[240, 246, 11, 39, 28, 257, 255],⟨areaIndex (3,4,8),true,(143537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[240, 268, 277, 31, 185, 14, 290],⟨areaIndex (0,7,8),true,(101459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[241, 269, 278, 32, 3, 204],⟨areaIndex (2,5,7),false,(308111/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[241, 266, 276, 21, 11, 261, 251],⟨areaIndex (7,8,9),true,(100159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[196, 41, 4, 277, 300, 291, 29],⟨areaIndex (0,5,8),true,(30251/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[196, 36, 5, 20, 283, 25, 263],⟨areaIndex (2,8,9),true,(126303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[240, 252, 16, 21, 29, 189, 254],⟨areaIndex (4,7,8),true,(122557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[209, 24, 40, 274, 305, 304, 303],⟨areaIndex (0,1,7),true,(24461/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[210, 22, 269, 29, 9, 285],⟨areaIndex (1,5,8),true,(116607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 40, 41, 270, 38, 26],⟨areaIndex (3,5,8),true,(69417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[240, 258, 262, 266, 39, 274, 30],⟨areaIndex (2,5,7),true,(339729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[241, 259, 263, 267, 32, 274, 5],⟨areaIndex (2,7,8),true,(12693/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(12693/100000)⟩, ⟨areaIndex (2,5,7),true,(339729/1000000)⟩, ⟨areaIndex (3,5,8),true,(69417/500000)⟩,
   ⟨areaIndex (1,5,8),true,(116607/1000000)⟩, ⟨areaIndex (0,1,7),true,(24461/200000)⟩, ⟨areaIndex (4,7,8),true,(122557/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(126303/1000000)⟩, ⟨areaIndex (0,5,8),true,(30251/250000)⟩, ⟨areaIndex (7,8,9),true,(100159/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(308111/500000)⟩, ⟨areaIndex (0,7,8),true,(101459/1000000)⟩, ⟨areaIndex (3,4,8),true,(143537/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[242, 260, 264, 268, 2, 261, 258],⟨areaIndex (5,7,8),true,(49571/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[218, 20, 265, 30, 37, 14, 291],⟨areaIndex (1,2,7),true,(85099/500000)⟩⟩,
   .regular ⟨.polynomial 27,[267, 1],⟨areaIndex (2,3,5),true,(43687/62500)⟩⟩, .regular ⟨.polynomial 28,[304, 300, 14],⟨areaIndex (0,3,4),true,(329537/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[305, 11, 6],⟨areaIndex (0,3,5),true,(176419/500000)⟩⟩, .regular ⟨.polynomial 30,[302, 15, 10],⟨areaIndex (0,4,7),true,(39627/125000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 16, 5],⟨areaIndex (0,5,7),true,(64321/200000)⟩⟩, .regular ⟨.polynomial 32,[5, 295, 286],⟨areaIndex (1,2,3),true,(178099/500000)⟩⟩,
   .regular ⟨.polynomial 33,[293, 20, 13],⟨areaIndex (1,4,7),true,(34147/100000)⟩⟩, .regular ⟨.polynomial 49,[12, 31, 267],⟨areaIndex (1,5,9),true,(392377/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[289, 10, 275],⟨areaIndex (2,3,8),true,(31293/100000)⟩⟩, .regular ⟨.polynomial 35,[284, 17, 269],⟨areaIndex (2,5,9),true,(312303/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(312303/1000000)⟩, ⟨areaIndex (2,3,8),true,(31293/100000)⟩, ⟨areaIndex (1,5,9),true,(392377/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(34147/100000)⟩, ⟨areaIndex (1,2,3),true,(178099/500000)⟩, ⟨areaIndex (0,5,7),true,(64321/200000)⟩,
   ⟨areaIndex (0,4,7),true,(39627/125000)⟩, ⟨areaIndex (0,3,5),true,(176419/500000)⟩, ⟨areaIndex (0,3,4),true,(329537/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(43687/62500)⟩, ⟨areaIndex (1,2,7),true,(85099/500000)⟩, ⟨areaIndex (5,7,8),true,(49571/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 36,[277, 276, 20],⟨areaIndex (3,8,9),true,(286159/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 286, 26, 2, 227],⟨areaIndex (1,2,8),true,(9957/62500)⟩⟩,
   .regular ⟨.polynomial 2,[303, 293, 302, 11, 265],⟨areaIndex (3,5,7),true,(43721/250000)⟩⟩, .regular ⟨.polynomial 39,[323, 12, 10, 28, 262],⟨areaIndex (0,2,5),true,(192471/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[29, 18, 305, 289, 230],⟨areaIndex (1,5,8),true,(116619/1000000)⟩⟩, .regular ⟨.polynomial 6,[9, 24, 14, 213, 30, 318, 264],⟨areaIndex (0,2,8),true,(148271/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 295, 278, 322, 34, 297, 230],⟨areaIndex (0,7,9),true,(132993/1000000)⟩⟩, .regular ⟨.polynomial 41,[320, 7, 6, 3, 36, 292, 233],⟨areaIndex (0,8,9),true,(392/3125)⟩⟩,
   .regular ⟨.polynomial 42,[41, 8, 7, 33, 35, 293, 234],⟨areaIndex (1,8,9),true,(183477/1000000)⟩⟩, .regular ⟨.polynomial 47,[330, 279, 322, 11, 217, 35, 273],⟨areaIndex (1,3,8),true,(106159/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 41, 311, 292, 35, 286, 236],⟨areaIndex (1,7,9),true,(76443/500000)⟩⟩, .regular ⟨.polynomial 12,[292, 293, 299, 287, 20, 283, 235],⟨areaIndex (5,7,9),true,(4317/31250)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(4317/31250)⟩, ⟨areaIndex (1,7,9),true,(76443/500000)⟩, ⟨areaIndex (1,3,8),true,(106159/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(183477/1000000)⟩, ⟨areaIndex (0,8,9),true,(392/3125)⟩, ⟨areaIndex (0,7,9),true,(132993/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(148271/1000000)⟩, ⟨areaIndex (1,5,8),true,(116619/1000000)⟩, ⟨areaIndex (0,2,5),true,(192471/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(43721/250000)⟩, ⟨areaIndex (1,2,8),true,(9957/62500)⟩, ⟨areaIndex (3,8,9),true,(286159/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 15,[326, 5, 288],⟨areaIndex (0,3,9),true,(318993/1000000)⟩⟩, .regular ⟨.polynomial 17,[313, 2, 289],⟨areaIndex (1,3,9),true,(169443/500000)⟩⟩,
   .regular ⟨.polynomial 24,[18],⟨areaIndex (1,2,5),true,(178099/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[282, 38, 324, 328, 31, 315, 18],⟨areaIndex (1,7,8),true,(62979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[280, 286, 8, 35, 24, 297, 295],⟨areaIndex (3,4,8),true,(28713/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[280, 308, 317, 27, 225, 11, 330],⟨areaIndex (0,7,8),true,(101481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[281, 309, 318, 28, 3, 244],⟨areaIndex (2,5,7),false,(616181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[281, 306, 316, 17, 8, 301, 291],⟨areaIndex (7,8,9),true,(50089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[236, 37, 4, 317, 340, 331, 25],⟨areaIndex (0,5,8),true,(4841/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[236, 32, 5, 16, 323, 21, 303],⟨areaIndex (2,8,9),true,(12633/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[280, 292, 13, 17, 25, 229, 294],⟨areaIndex (4,7,8),true,(12261/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[249, 20, 36, 314, 345, 344, 343],⟨areaIndex (0,1,7),true,(12231/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(12231/100000)⟩, ⟨areaIndex (4,7,8),true,(12261/100000)⟩, ⟨areaIndex (2,8,9),true,(12633/100000)⟩,
   ⟨areaIndex (0,5,8),true,(4841/40000)⟩, ⟨areaIndex (7,8,9),true,(50089/500000)⟩, ⟨areaIndex (2,5,7),false,(616181/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(101481/1000000)⟩, ⟨areaIndex (3,4,8),true,(28713/200000)⟩, ⟨areaIndex (1,7,8),true,(62979/500000)⟩,
   ⟨areaIndex (1,2,5),true,(178099/500000)⟩, ⟨areaIndex (1,3,9),true,(169443/500000)⟩, ⟨areaIndex (0,3,9),true,(318993/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 35, 36, 309, 33, 21],⟨areaIndex (3,5,8),true,(138861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[279, 297, 301, 305, 34, 313, 25],⟨areaIndex (2,5,7),true,(10617/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[280, 298, 302, 306, 27, 313, 4],⟨areaIndex (2,7,8),true,(63469/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[281, 299, 303, 307, 2, 300, 297],⟨areaIndex (5,7,8),true,(19829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[257, 16, 304, 25, 32, 13, 330],⟨areaIndex (1,2,7),true,(10643/62500)⟩⟩, .regular ⟨.polynomial 27,[306, 1],⟨areaIndex (2,3,5),true,(139799/200000)⟩⟩,
   .regular ⟨.polynomial 28,[343, 339, 13],⟨areaIndex (0,3,4),true,(65913/200000)⟩⟩, .regular ⟨.polynomial 29,[344, 10, 6],⟨areaIndex (0,3,5),true,(176443/500000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 14, 4],⟨areaIndex (0,5,7),true,(321651/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 333, 324],⟨areaIndex (1,2,3),true,(5567/15625)⟩⟩,
   .regular ⟨.polynomial 33,[331, 18, 11],⟨areaIndex (1,4,7),true,(5337/15625)⟩⟩, .regular ⟨.polynomial 34,[326, 8, 312],⟨areaIndex (2,3,8),true,(156469/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(156469/500000)⟩, ⟨areaIndex (1,4,7),true,(5337/15625)⟩, ⟨areaIndex (1,2,3),true,(5567/15625)⟩,
   ⟨areaIndex (0,5,7),true,(321651/1000000)⟩, ⟨areaIndex (0,3,5),true,(176443/500000)⟩, ⟨areaIndex (0,3,4),true,(65913/200000)⟩,
   ⟨areaIndex (2,3,5),true,(139799/200000)⟩, ⟨areaIndex (1,2,7),true,(10643/62500)⟩, ⟨areaIndex (5,7,8),true,(19829/200000)⟩,
   ⟨areaIndex (2,7,8),true,(63469/500000)⟩, ⟨areaIndex (2,5,7),true,(10617/31250)⟩, ⟨areaIndex (3,5,8),true,(138861/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 35,[321, 14, 306],⟨areaIndex (2,5,9),true,(31233/100000)⟩⟩, .regular ⟨.polynomial 36,[314, 313, 17],⟨areaIndex (3,8,9),true,(143089/500000)⟩⟩,
   .regular ⟨.polynomial 2,[339, 329, 338, 8, 301],⟨areaIndex (3,5,7),true,(34977/200000)⟩⟩, .regular ⟨.polynomial 39,[359, 9, 7, 24, 298],⟨areaIndex (0,2,5),true,(48149/250000)⟩⟩,
   .regular ⟨.polynomial 40,[25, 15, 341, 325, 266],⟨areaIndex (1,5,8),true,(29169/250000)⟩⟩, .regular ⟨.polynomial 6,[7, 20, 11, 249, 26, 354, 300],⟨areaIndex (0,2,8),true,(74159/500000)⟩⟩,
   .regular ⟨.polynomial 41,[355, 5, 4, 2, 29, 327, 268],⟨areaIndex (0,8,9),true,(125501/1000000)⟩⟩, .regular ⟨.polynomial 42,[33, 6, 5, 28, 29, 328, 269],⟨areaIndex (1,8,9),true,(45923/250000)⟩⟩,
   .regular ⟨.polynomial 24,[10],⟨areaIndex (1,2,5),true,(5567/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[312, 28, 354, 358, 21, 345, 10],⟨areaIndex (1,7,8),true,(125971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[310, 316, 3, 25, 15, 327, 325],⟨areaIndex (3,4,8),true,(143573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[310, 338, 347, 18, 255, 5, 360],⟨areaIndex (0,7,8),true,(6343/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(6343/62500)⟩, ⟨areaIndex (3,4,8),true,(143573/1000000)⟩, ⟨areaIndex (1,7,8),true,(125971/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(5567/15625)⟩, ⟨areaIndex (1,8,9),true,(45923/250000)⟩, ⟨areaIndex (0,8,9),true,(125501/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(74159/500000)⟩, ⟨areaIndex (1,5,8),true,(29169/250000)⟩, ⟨areaIndex (0,2,5),true,(48149/250000)⟩,
   ⟨areaIndex (3,5,7),true,(34977/200000)⟩, ⟨areaIndex (3,8,9),true,(143089/500000)⟩, ⟨areaIndex (2,5,9),true,(31233/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[311, 339, 348, 19, 3, 274],⟨areaIndex (2,5,7),false,(616169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[265, 26, 3, 346, 369, 360, 16],⟨areaIndex (0,5,8),true,(121031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[265, 22, 4, 9, 352, 13, 332],⟨areaIndex (2,8,9),true,(126337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[309, 321, 7, 10, 16, 258, 323],⟨areaIndex (4,7,8),true,(61313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[278, 13, 26, 343, 374, 373, 372],⟨areaIndex (0,1,7),true,(122311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 25, 26, 338, 23, 14],⟨areaIndex (3,5,8),true,(34717/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[308, 326, 330, 334, 18, 341, 3],⟨areaIndex (2,7,8),true,(6347/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[309, 327, 331, 335, 1, 328, 325],⟨areaIndex (5,7,8),true,(49573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[285, 44, 332, 17, 22, 11, 358],⟨areaIndex (1,2,7),true,(85157/500000)⟩⟩, .regular ⟨.polynomial 27,[334, 1],⟨areaIndex (2,3,5),true,(174749/250000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 10, 2],⟨areaIndex (0,5,7),true,(64333/200000)⟩⟩, .regular ⟨.polynomial 32,[2, 359, 350],⟨areaIndex (1,2,3),true,(178157/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(178157/500000)⟩, ⟨areaIndex (0,5,7),true,(64333/200000)⟩, ⟨areaIndex (2,3,5),true,(174749/250000)⟩,
   ⟨areaIndex (1,2,7),true,(85157/500000)⟩, ⟨areaIndex (5,7,8),true,(49573/500000)⟩, ⟨areaIndex (2,7,8),true,(6347/50000)⟩,
   ⟨areaIndex (3,5,8),true,(34717/250000)⟩, ⟨areaIndex (0,1,7),true,(122311/1000000)⟩, ⟨areaIndex (4,7,8),true,(61313/500000)⟩,
   ⟨areaIndex (2,8,9),true,(126337/1000000)⟩, ⟨areaIndex (0,5,8),true,(121031/1000000)⟩, ⟨areaIndex (2,5,7),false,(616169/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 33,[357, 14, 8],⟨areaIndex (1,4,7),true,(341597/1000000)⟩⟩, .regular ⟨.polynomial 34,[352, 6, 338],⟨areaIndex (2,3,8),true,(15647/50000)⟩⟩,
   .regular ⟨.polynomial 35,[347, 11, 332],⟨areaIndex (2,5,9),true,(312337/1000000)⟩⟩, .regular ⟨.polynomial 50,[3, 348, 18, 1, 289],⟨areaIndex (1,2,8),true,(19933/125000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 52, 365, 346, 19, 340, 290],⟨areaIndex (1,7,9),true,(9559/62500)⟩⟩, .regular ⟨.polynomial 12,[346, 347, 353, 341, 7, 337, 289],⟨areaIndex (5,7,9),true,(27629/200000)⟩⟩,
   .regular ⟨.polynomial 21,[27, 342, 0],⟨areaIndex (3,5,9),true,(40603/100000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (1,2,5),true,(178157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[335, 21, 377, 381, 15, 368, 7],⟨areaIndex (1,7,8),true,(62987/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[331, 356, 366, 5, 4, 351, 341],⟨areaIndex (7,8,9),true,(20037/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[286, 18, 1, 367, 390, 381, 11],⟨areaIndex (0,5,8),true,(121033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[325, 343, 347, 351, 13, 359, 8],⟨areaIndex (2,5,7),true,(339749/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(339749/1000000)⟩, ⟨areaIndex (0,5,8),true,(121033/1000000)⟩, ⟨areaIndex (7,8,9),true,(20037/200000)⟩,
   ⟨areaIndex (1,7,8),true,(62987/500000)⟩, ⟨areaIndex (1,2,5),true,(178157/500000)⟩, ⟨areaIndex (3,5,9),true,(40603/100000)⟩,
   ⟨areaIndex (5,7,9),true,(27629/200000)⟩, ⟨areaIndex (1,7,9),true,(9559/62500)⟩, ⟨areaIndex (1,2,8),true,(19933/125000)⟩,
   ⟨areaIndex (2,5,9),true,(312337/1000000)⟩, ⟨areaIndex (2,3,8),true,(15647/50000)⟩, ⟨areaIndex (1,4,7),true,(341597/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[301, 6, 348, 33, 12, 4, 374],⟨areaIndex (1,2,7),true,(85161/500000)⟩⟩, .regular ⟨.polynomial 32,[0, 373, 364],⟨areaIndex (1,2,3),true,(178161/500000)⟩⟩,
   .regular ⟨.polynomial 36,[351, 350, 4],⟨areaIndex (3,8,9),true,(57237/200000)⟩⟩, .regular ⟨.polynomial 6,[1, 4, 17, 283, 7, 388, 334],⟨areaIndex (0,2,8),true,(9271/62500)⟩⟩,
   .regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(178161/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[340, 368, 377, 4, 285, 1, 390],⟨areaIndex (0,7,8),true,(10149/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[307, 12, 354, 39, 4, 1, 380],⟨areaIndex (1,2,7),true,(6813/40000)⟩⟩, .regular ⟨.polynomial 31,[8, 1, 23],⟨areaIndex (0,5,7),true,(321669/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 380, 371],⟨areaIndex (1,2,3),true,(14253/40000)⟩⟩, .regular ⟨.polynomial 11,[0, 15, 382, 363, 4, 357, 307],⟨areaIndex (1,7,9),true,(3059/20000)⟩⟩,
   .regular ⟨.polynomial 17,[382, 0, 358],⟨areaIndex (1,3,9),true,(6779/20000)⟩⟩, .regular ⟨.polynomial 24,[2],⟨areaIndex (1,2,5),true,(14253/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(14253/40000)⟩, ⟨areaIndex (1,3,9),true,(6779/20000)⟩, ⟨areaIndex (1,7,9),true,(3059/20000)⟩,
   ⟨areaIndex (1,2,3),true,(14253/40000)⟩, ⟨areaIndex (0,5,7),true,(321669/1000000)⟩, ⟨areaIndex (1,2,7),true,(6813/40000)⟩,
   ⟨areaIndex (0,7,8),true,(10149/100000)⟩, ⟨areaIndex (1,2,5),true,(178161/500000)⟩, ⟨areaIndex (0,2,8),true,(9271/62500)⟩,
   ⟨areaIndex (3,8,9),true,(57237/200000)⟩, ⟨areaIndex (1,2,3),true,(178161/500000)⟩, ⟨areaIndex (1,2,7),true,(85161/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[313, 18, 360, 45, 3, 0, 386],⟨areaIndex (1,2,7),true,(85163/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(85163/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(321669/1000000)⟩, ⟨areaIndex (1,2,3),true,(14253/40000)⟩, ⟨areaIndex (1,2,7),true,(85163/500000)⟩,
   ⟨areaIndex (1,3,9),true,(6779/20000)⟩, ⟨areaIndex (2,5,7),true,(339749/1000000)⟩, ⟨areaIndex (3,5,9),true,(40603/100000)⟩,
   ⟨areaIndex (3,8,9),true,(57237/200000)⟩, ⟨areaIndex (5,7,8),true,(49573/500000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpStage0
