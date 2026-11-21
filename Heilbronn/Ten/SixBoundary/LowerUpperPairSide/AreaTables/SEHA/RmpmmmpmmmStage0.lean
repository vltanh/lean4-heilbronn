module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmStage0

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
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(551209623587/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,7),false,(362003533947/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(476832863/500000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(875775526013/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(374718603159/500000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(58661634611/250000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(345982549/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(90523898791/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (551209623587/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (362003533947/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (58661634611/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (90523898791/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 2 3 5 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 3 5 2 4 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 5 9 1 2 3 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 9 1 2 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,3,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (3,8,9) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (5,7,9) 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 1 2 3 5 7 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 4 8 2 3 5 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,5,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (4,5,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,2,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,1,4,7,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 3 2 4 7 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 9 0 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,4,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,5,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (3,5,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 42, 36],⟨areaIndex (1,2,7),false,(127/250)⟩⟩, .regular ⟨.polynomial 1,[62, 44, 60, 47, 15],⟨areaIndex (1,2,5),true,(109829/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 36, 47, 39, 10],⟨areaIndex (2,5,9),true,(107717/1000000)⟩⟩, .regular ⟨.polynomial 3,[63, 24, 54, 44, 12],⟨areaIndex (1,3,8),true,(93663/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 40, 46, 41, 12],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 5,[64, 42, 58, 3, 10],⟨areaIndex (0,2,5),true,(96129/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 21, 44, 31, 7],⟨areaIndex (1,5,8),true,(48019/500000)⟩⟩, .regular ⟨.polynomial 7,[44, 24, 38, 2, 9],⟨areaIndex (3,5,8),true,(111523/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 23, 5, 0, 9],⟨areaIndex (2,5,8),true,(18807/200000)⟩⟩, .regular ⟨.polynomial 9,[4, 24, 33, 26, 9],⟨areaIndex (3,5,8),true,(29297/200000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 34, 48, 44, 14],⟨areaIndex (2,5,9),true,(61343/500000)⟩⟩, .regular ⟨.polynomial 11,[6, 66, 27, 67, 33, 5, 12],⟨areaIndex (0,2,7),true,(6199/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(6199/40000)⟩, ⟨areaIndex (2,5,9),true,(61343/500000)⟩, ⟨areaIndex (3,5,8),true,(29297/200000)⟩,
   ⟨areaIndex (2,5,8),true,(18807/200000)⟩, ⟨areaIndex (3,5,8),true,(111523/1000000)⟩, ⟨areaIndex (1,5,8),true,(48019/500000)⟩,
   ⟨areaIndex (0,2,5),true,(96129/1000000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (1,3,8),true,(93663/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(107717/1000000)⟩, ⟨areaIndex (1,2,5),true,(109829/1000000)⟩, ⟨areaIndex (1,2,7),false,(127/250)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[30, 49, 42, 41, 44, 7, 13],⟨areaIndex (2,4,7),true,(27451/250000)⟩⟩, .regular ⟨.polynomial 13,[59, 29, 49, 51, 55, 2, 14],⟨areaIndex (1,2,7),true,(27287/200000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 30, 57, 44, 12, 36, 17],⟨areaIndex (1,7,9),true,(30287/200000)⟩⟩, .regular ⟨.polynomial 15,[66, 63, 5],⟨areaIndex (0,3,5),true,(66497/200000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 58, 52],⟨areaIndex (1,2,3),true,(64487/200000)⟩⟩, .regular ⟨.polynomial 17,[59, 2, 39],⟨areaIndex (1,3,9),true,(67487/200000)⟩⟩,
   .regular ⟨.polynomial 18,[54, 5, 46],⟨areaIndex (2,3,4),true,(73951/250000)⟩⟩, .regular ⟨.polynomial 19,[38],⟨areaIndex (3,4,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[49],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 20,[45],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(64487/200000)⟩⟩, .regular ⟨.polynomial 22,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(64487/200000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,4,9),false,(601137/1000000)⟩, ⟨areaIndex (2,3,4),true,(73951/250000)⟩,
   ⟨areaIndex (1,3,9),true,(67487/200000)⟩, ⟨areaIndex (1,2,3),true,(64487/200000)⟩, ⟨areaIndex (0,3,5),true,(66497/200000)⟩,
   ⟨areaIndex (1,7,9),true,(30287/200000)⟩, ⟨areaIndex (1,2,7),true,(27287/200000)⟩, ⟨areaIndex (2,4,7),true,(27451/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[5],⟨areaIndex (2,4,5),false,(176049/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[38, 61, 77, 13, 37, 35],⟨areaIndex (0,5,7),false,(387803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[37, 53, 75, 77, 84, 68, 66],⟨areaIndex (1,7,8),true,(7117/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[1, 44, 74, 75, 81, 56, 55],⟨areaIndex (3,4,8),true,(57651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[36, 64, 70, 14, 35, 33],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[35, 1, 68, 25, 88, 13, 79],⟨areaIndex (0,5,8),true,(7369/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[1, 47, 3, 23, 75, 19, 60],⟨areaIndex (2,8,9),true,(48539/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[6, 51, 22, 64, 61, 49, 47],⟨areaIndex (7,8,9),true,(29391/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[12, 50, 54, 60, 67, 65, 1],⟨areaIndex (2,7,8),true,(61203/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[12, 49, 55, 28, 93, 92, 90],⟨areaIndex (0,1,7),true,(3773/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[13, 50, 56, 29, 90, 28, 89],⟨areaIndex (0,2,7),true,(151/800)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[14, 51, 57, 30, 18, 12, 80],⟨areaIndex (1,2,7),true,(20143/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(20143/100000)⟩, ⟨areaIndex (0,2,7),true,(151/800)⟩, ⟨areaIndex (0,1,7),true,(3773/31250)⟩,
   ⟨areaIndex (2,7,8),true,(61203/500000)⟩, ⟨areaIndex (7,8,9),true,(29391/250000)⟩, ⟨areaIndex (2,8,9),true,(48539/500000)⟩,
   ⟨areaIndex (0,5,8),true,(7369/62500)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (3,4,8),true,(57651/500000)⟩,
   ⟨areaIndex (1,7,8),true,(7117/62500)⟩, ⟨areaIndex (0,5,7),false,(387803/500000)⟩, ⟨areaIndex (2,4,5),false,(176049/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[15, 52, 58, 31, 15],⟨areaIndex (5,7,9),false,(259961/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[0, 5, 52, 54, 66, 65, 63],⟨areaIndex (3,4,8),true,(12627/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[1, 6, 53, 55, 33, 62],⟨areaIndex (3,5,8),true,(1553/10000)⟩⟩, .regular ⟨.polynomial 24,[4, 91, 75],⟨areaIndex (0,2,3),true,(1499/4000)⟩⟩,
   .regular ⟨.polynomial 25,[91, 10, 1],⟨areaIndex (0,3,5),true,(91551/250000)⟩⟩, .regular ⟨.polynomial 0,[5, 83, 77],⟨areaIndex (1,2,3),true,(38743/100000)⟩⟩,
   .regular ⟨.polynomial 26,[78, 9, 65],⟨areaIndex (2,3,8),true,(154203/500000)⟩⟩, .regular ⟨.polynomial 27,[66, 65, 11],⟨areaIndex (3,8,9),true,(75891/250000)⟩⟩,
   .regular ⟨.polynomial 28,[61, 59, 12],⟨areaIndex (5,7,9),true,(75891/250000)⟩⟩, .regular ⟨.polynomial 2,[22, 79, 90, 82, 53],⟨areaIndex (2,5,9),true,(8513/62500)⟩⟩,
   .regular ⟨.polynomial 3,[106, 2, 97, 28, 55],⟨areaIndex (1,3,8),true,(13239/125000)⟩⟩, .regular ⟨.polynomial 5,[106, 84, 6, 24, 52],⟨areaIndex (0,2,5),true,(184431/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(184431/1000000)⟩, ⟨areaIndex (1,3,8),true,(13239/125000)⟩, ⟨areaIndex (2,5,9),true,(8513/62500)⟩,
   ⟨areaIndex (5,7,9),true,(75891/250000)⟩, ⟨areaIndex (3,8,9),true,(75891/250000)⟩, ⟨areaIndex (2,3,8),true,(154203/500000)⟩,
   ⟨areaIndex (1,2,3),true,(38743/100000)⟩, ⟨areaIndex (0,3,5),true,(91551/250000)⟩, ⟨areaIndex (0,2,3),true,(1499/4000)⟩,
   ⟨areaIndex (3,5,8),true,(1553/10000)⟩, ⟨areaIndex (3,4,8),true,(12627/100000)⟩, ⟨areaIndex (5,7,9),false,(259961/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[25, 72, 91, 2, 24],⟨areaIndex (1,5,9),true,(337729/1000000)⟩⟩, .regular ⟨.polynomial 6,[92, 64, 0, 10, 28],⟨areaIndex (1,5,8),true,(69119/500000)⟩⟩,
   .regular ⟨.polynomial 8,[87, 65, 4, 11, 29],⟨areaIndex (2,5,8),true,(108869/1000000)⟩⟩, .regular ⟨.polynomial 10,[96, 75, 2, 85, 55],⟨areaIndex (2,5,9),true,(27261/200000)⟩⟩,
   .regular ⟨.polynomial 30,[47, 97, 7, 10, 74, 29, 31],⟨areaIndex (1,2,7),true,(208093/1000000)⟩⟩, .regular ⟨.polynomial 12,[71, 90, 83, 82, 85, 48, 32],⟨areaIndex (2,4,7),true,(113567/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[78, 87, 2, 16, 88, 74, 30],⟨areaIndex (4,8,9),true,(99671/1000000)⟩⟩, .regular ⟨.polynomial 14,[13, 10, 98, 85, 32, 77, 31],⟨areaIndex (1,7,9),true,(224873/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 98, 92],⟨areaIndex (1,2,3),true,(394093/1000000)⟩⟩, .regular ⟨.polynomial 17,[99, 1, 79],⟨areaIndex (1,3,9),true,(410873/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 31, 75],⟨areaIndex (1,5,7),true,(34511/100000)⟩⟩, .regular ⟨.polynomial 18,[95, 5, 87],⟨areaIndex (2,3,4),true,(299567/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(299567/1000000)⟩, ⟨areaIndex (1,5,7),true,(34511/100000)⟩, ⟨areaIndex (1,3,9),true,(410873/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(394093/1000000)⟩, ⟨areaIndex (1,7,9),true,(224873/1000000)⟩, ⟨areaIndex (4,8,9),true,(99671/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(113567/1000000)⟩, ⟨areaIndex (1,2,7),true,(208093/1000000)⟩, ⟨areaIndex (2,5,9),true,(27261/200000)⟩,
   ⟨areaIndex (2,5,8),true,(108869/1000000)⟩, ⟨areaIndex (1,5,8),true,(69119/500000)⟩, ⟨areaIndex (1,5,9),true,(337729/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[80, 5, 75],⟨areaIndex (4,5,9),true,(285671/1000000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (3,4,9),false,(297233/500000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (1,2,5),true,(394093/1000000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(700433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[74, 25, 34, 115, 30, 106, 5],⟨areaIndex (1,7,8),true,(124533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[73, 101, 107, 12, 16, 13, 44],⟨areaIndex (5,7,9),false,(128163/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[72, 28, 105, 19, 125, 25, 116],⟨areaIndex (0,5,8),true,(12141/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[38, 84, 2, 17, 112, 15, 97],⟨areaIndex (2,8,9),true,(99507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[4, 88, 17, 101, 98, 86, 23],⟨areaIndex (7,8,9),true,(120957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[7, 87, 91, 97, 26, 102, 1],⟨areaIndex (2,7,8),true,(31929/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[49, 25, 92, 65, 130, 129, 127],⟨areaIndex (0,1,7),true,(61589/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[50, 26, 93, 66, 31, 23, 126],⟨areaIndex (0,2,7),true,(212461/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(212461/1000000)⟩, ⟨areaIndex (0,1,7),true,(61589/500000)⟩, ⟨areaIndex (2,7,8),true,(31929/250000)⟩,
   ⟨areaIndex (7,8,9),true,(120957/1000000)⟩, ⟨areaIndex (2,8,9),true,(99507/1000000)⟩, ⟨areaIndex (0,5,8),true,(12141/100000)⟩,
   ⟨areaIndex (5,7,9),false,(128163/250000)⟩, ⟨areaIndex (1,7,8),true,(124533/1000000)⟩, ⟨areaIndex (2,4,5),false,(700433/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(394093/1000000)⟩, ⟨areaIndex (3,4,9),false,(297233/500000)⟩, ⟨areaIndex (4,5,9),true,(285671/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[51, 27, 94, 67, 15, 9, 117],⟨areaIndex (1,2,7),true,(61173/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[52, 88, 29, 34, 16, 10, 118],⟨areaIndex (1,2,8),true,(61173/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[8, 5, 89, 91, 103, 102, 100],⟨areaIndex (3,4,8),true,(63371/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 6, 90, 92, 70, 99],⟨areaIndex (3,5,8),true,(78751/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 128, 112],⟨areaIndex (0,2,3),true,(398461/1000000)⟩⟩, .regular ⟨.polynomial 25,[128, 10, 1],⟨areaIndex (0,3,5),true,(46489/125000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 120, 114],⟨areaIndex (1,2,3),true,(107673/250000)⟩⟩, .regular ⟨.polynomial 34,[5, 118, 112],⟨areaIndex (1,2,4),true,(107673/250000)⟩⟩,
   .regular ⟨.polynomial 26,[116, 10, 103],⟨areaIndex (2,3,8),true,(78429/250000)⟩⟩, .regular ⟨.polynomial 27,[104, 103, 12],⟨areaIndex (3,8,9),true,(306957/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[99, 97, 13],⟨areaIndex (5,7,9),true,(306957/1000000)⟩⟩, .regular ⟨.polynomial 2,[20, 117, 128, 120, 91],⟨areaIndex (2,5,9),true,(14581/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(14581/100000)⟩, ⟨areaIndex (5,7,9),true,(306957/1000000)⟩, ⟨areaIndex (3,8,9),true,(306957/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(78429/250000)⟩, ⟨areaIndex (1,2,4),true,(107673/250000)⟩, ⟨areaIndex (1,2,3),true,(107673/250000)⟩,
   ⟨areaIndex (0,3,5),true,(46489/125000)⟩, ⟨areaIndex (0,2,3),true,(398461/1000000)⟩, ⟨areaIndex (3,5,8),true,(78751/500000)⟩,
   ⟨areaIndex (3,4,8),true,(63371/500000)⟩, ⟨areaIndex (1,2,8),true,(61173/250000)⟩, ⟨areaIndex (1,2,7),true,(61173/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 35,[4, 114, 129, 30, 83],⟨areaIndex (2,4,9),true,(99637/1000000)⟩⟩, .regular ⟨.polynomial 3,[145, 3, 136, 27, 94],⟨areaIndex (1,3,8),true,(57663/500000)⟩⟩,
   .regular ⟨.polynomial 5,[145, 123, 8, 23, 91],⟨areaIndex (0,2,5),true,(42641/200000)⟩⟩, .regular ⟨.polynomial 29,[24, 111, 130, 3, 63],⟨areaIndex (1,5,9),true,(199487/500000)⟩⟩,
   .regular ⟨.polynomial 6,[131, 103, 0, 12, 67],⟨areaIndex (1,5,8),true,(75719/500000)⟩⟩, .regular ⟨.polynomial 8,[126, 104, 5, 13, 68],⟨areaIndex (2,5,8),true,(111171/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[108, 11, 120, 134, 5, 132, 94],⟨areaIndex (2,4,7),true,(28943/250000)⟩⟩, .regular ⟨.polynomial 31,[115, 124, 7, 16, 125, 111, 67],⟨areaIndex (4,8,9),true,(10107/100000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 9, 135, 122, 29, 114, 68],⟨areaIndex (1,7,9),true,(248311/1000000)⟩⟩, .regular ⟨.polynomial 17,[135, 0, 115],⟨areaIndex (1,3,9),true,(434311/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 29, 111],⟨areaIndex (1,5,7),true,(368971/1000000)⟩⟩, .regular ⟨.polynomial 18,[131, 4, 123],⟨areaIndex (2,3,4),true,(75443/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(75443/250000)⟩, ⟨areaIndex (1,5,7),true,(368971/1000000)⟩, ⟨areaIndex (1,3,9),true,(434311/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(248311/1000000)⟩, ⟨areaIndex (4,8,9),true,(10107/100000)⟩, ⟨areaIndex (2,4,7),true,(28943/250000)⟩,
   ⟨areaIndex (2,5,8),true,(111171/1000000)⟩, ⟨areaIndex (1,5,8),true,(75719/500000)⟩, ⟨areaIndex (1,5,9),true,(199487/500000)⟩,
   ⟨areaIndex (0,2,5),true,(42641/200000)⟩, ⟨areaIndex (1,3,8),true,(57663/500000)⟩, ⟨areaIndex (2,4,9),true,(99637/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[116, 4, 111],⟨areaIndex (4,5,9),true,(28707/100000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (3,4,9),false,(593067/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[19],⟨areaIndex (1,2,5),true,(107673/250000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(174557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[110, 24, 33, 151, 29, 142, 5],⟨areaIndex (1,7,8),true,(3189/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[109, 137, 143, 28, 13, 17, 80],⟨areaIndex (5,7,9),false,(125793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[108, 27, 141, 16, 161, 24, 152],⟨areaIndex (0,5,8),true,(30501/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[74, 120, 2, 14, 148, 19, 133],⟨areaIndex (2,8,9),true,(12641/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[4, 124, 14, 137, 134, 122, 21],⟨areaIndex (7,8,9),true,(121497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[7, 123, 127, 133, 24, 138, 1],⟨areaIndex (2,7,8),true,(25777/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[85, 23, 128, 101, 166, 165, 163],⟨areaIndex (0,1,7),true,(24703/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[86, 24, 129, 102, 30, 20, 162],⟨areaIndex (0,2,7),true,(226321/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(226321/1000000)⟩, ⟨areaIndex (0,1,7),true,(24703/200000)⟩, ⟨areaIndex (2,7,8),true,(25777/200000)⟩,
   ⟨areaIndex (7,8,9),true,(121497/1000000)⟩, ⟨areaIndex (2,8,9),true,(12641/125000)⟩, ⟨areaIndex (0,5,8),true,(30501/250000)⟩,
   ⟨areaIndex (5,7,9),false,(125793/250000)⟩, ⟨areaIndex (1,7,8),true,(3189/25000)⟩, ⟨areaIndex (2,4,5),false,(174557/250000)⟩,
   ⟨areaIndex (1,2,5),true,(107673/250000)⟩, ⟨areaIndex (3,4,9),false,(593067/1000000)⟩, ⟨areaIndex (4,5,9),true,(28707/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[87, 25, 130, 103, 29, 9, 153],⟨areaIndex (1,2,7),true,(132293/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[88, 124, 27, 33, 30, 10, 154],⟨areaIndex (1,2,8),true,(132293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[8, 5, 125, 127, 139, 138, 136],⟨areaIndex (3,4,8),true,(127377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 6, 126, 128, 106, 135],⟨areaIndex (3,5,8),true,(160469/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 164, 148],⟨areaIndex (0,2,3),true,(412321/1000000)⟩⟩, .regular ⟨.polynomial 25,[164, 10, 1],⟨areaIndex (0,3,5),true,(375473/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 156, 150],⟨areaIndex (1,2,3),true,(225293/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 154, 148],⟨areaIndex (1,2,4),true,(225293/500000)⟩⟩,
   .regular ⟨.polynomial 26,[152, 10, 139],⟨areaIndex (2,3,8),true,(62977/200000)⟩⟩, .regular ⟨.polynomial 27,[140, 139, 12],⟨areaIndex (3,8,9),true,(307497/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[135, 133, 13],⟨areaIndex (5,7,9),true,(307497/1000000)⟩⟩, .regular ⟨.polynomial 2,[20, 153, 164, 156, 127],⟨areaIndex (2,5,9),true,(30143/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(30143/200000)⟩, ⟨areaIndex (5,7,9),true,(307497/1000000)⟩, ⟨areaIndex (3,8,9),true,(307497/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(62977/200000)⟩, ⟨areaIndex (1,2,4),true,(225293/500000)⟩, ⟨areaIndex (1,2,3),true,(225293/500000)⟩,
   ⟨areaIndex (0,3,5),true,(375473/1000000)⟩, ⟨areaIndex (0,2,3),true,(412321/1000000)⟩, ⟨areaIndex (3,5,8),true,(160469/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(127377/1000000)⟩, ⟨areaIndex (1,2,8),true,(132293/500000)⟩, ⟨areaIndex (1,2,7),true,(132293/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 35,[4, 150, 165, 29, 119],⟨areaIndex (2,4,9),true,(103683/1000000)⟩⟩, .regular ⟨.polynomial 3,[181, 3, 172, 27, 130],⟨areaIndex (1,3,8),true,(118213/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[181, 159, 8, 23, 127],⟨areaIndex (0,2,5),true,(228501/1000000)⟩⟩, .regular ⟨.polynomial 29,[24, 147, 166, 3, 99],⟨areaIndex (1,5,9),true,(26891/62500)⟩⟩,
   .regular ⟨.polynomial 6,[167, 139, 0, 12, 103],⟨areaIndex (1,5,8),true,(159319/1000000)⟩⟩, .regular ⟨.polynomial 8,[162, 140, 5, 13, 104],⟨areaIndex (2,5,8),true,(112721/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[144, 11, 156, 170, 5, 168, 130],⟨areaIndex (2,4,7),true,(23787/200000)⟩⟩, .regular ⟨.polynomial 31,[151, 160, 7, 16, 161, 147, 103],⟨areaIndex (4,8,9),true,(101861/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 9, 171, 158, 29, 150, 104],⟨areaIndex (1,7,9),true,(32383/125000)⟩⟩, .regular ⟨.polynomial 17,[171, 0, 151],⟨areaIndex (1,3,9),true,(55633/125000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 29, 147],⟨areaIndex (1,5,7),true,(379879/1000000)⟩⟩, .regular ⟨.polynomial 18,[167, 4, 159],⟨areaIndex (2,3,4),true,(60987/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(60987/200000)⟩, ⟨areaIndex (1,5,7),true,(379879/1000000)⟩, ⟨areaIndex (1,3,9),true,(55633/125000)⟩,
   ⟨areaIndex (1,7,9),true,(32383/125000)⟩, ⟨areaIndex (4,8,9),true,(101861/1000000)⟩, ⟨areaIndex (2,4,7),true,(23787/200000)⟩,
   ⟨areaIndex (2,5,8),true,(112721/1000000)⟩, ⟨areaIndex (1,5,8),true,(159319/1000000)⟩, ⟨areaIndex (1,5,9),true,(26891/62500)⟩,
   ⟨areaIndex (0,2,5),true,(228501/1000000)⟩, ⟨areaIndex (1,3,8),true,(118213/1000000)⟩, ⟨areaIndex (2,4,9),true,(103683/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 33,[152, 4, 147],⟨areaIndex (4,5,9),true,(287861/1000000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (3,4,9),false,(148069/250000)⟩⟩,
   .regular ⟨.polynomial 21,[19],⟨areaIndex (1,2,5),true,(225293/500000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(139013/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[146, 24, 33, 187, 29, 178, 5],⟨areaIndex (1,7,8),true,(32219/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[145, 173, 179, 28, 13, 17, 116],⟨areaIndex (5,7,9),false,(249161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[144, 27, 177, 16, 197, 24, 188],⟨areaIndex (0,5,8),true,(61187/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[110, 156, 2, 14, 184, 19, 169],⟨areaIndex (2,8,9),true,(50987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[4, 160, 14, 173, 170, 158, 21],⟨areaIndex (7,8,9),true,(121699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[7, 159, 163, 169, 24, 174, 1],⟨areaIndex (2,7,8),true,(129249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[121, 23, 164, 137, 202, 201, 199],⟨areaIndex (0,1,7),true,(123569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[122, 24, 165, 138, 30, 20, 198],⟨areaIndex (0,2,7),true,(29219/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(29219/125000)⟩, ⟨areaIndex (0,1,7),true,(123569/1000000)⟩, ⟨areaIndex (2,7,8),true,(129249/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(121699/1000000)⟩, ⟨areaIndex (2,8,9),true,(50987/500000)⟩, ⟨areaIndex (0,5,8),true,(61187/500000)⟩,
   ⟨areaIndex (5,7,9),false,(249161/500000)⟩, ⟨areaIndex (1,7,8),true,(32219/250000)⟩, ⟨areaIndex (2,4,5),false,(139013/200000)⟩,
   ⟨areaIndex (1,2,5),true,(225293/500000)⟩, ⟨areaIndex (3,4,9),false,(148069/250000)⟩, ⟨areaIndex (4,5,9),true,(287861/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[123, 25, 166, 139, 29, 9, 189],⟨areaIndex (1,2,7),true,(13747/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[124, 160, 27, 33, 30, 10, 190],⟨areaIndex (1,2,8),true,(13747/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[8, 5, 161, 163, 175, 174, 172],⟨areaIndex (3,4,8),true,(3991/31250)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 6, 162, 164, 142, 171],⟨areaIndex (3,5,8),true,(162031/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 200, 184],⟨areaIndex (0,2,3),true,(52469/125000)⟩⟩, .regular ⟨.polynomial 25,[200, 10, 1],⟨areaIndex (0,3,5),true,(75481/200000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 192, 186],⟨areaIndex (1,2,3),true,(23047/50000)⟩⟩, .regular ⟨.polynomial 34,[5, 190, 184],⟨areaIndex (1,2,4),true,(23047/50000)⟩⟩,
   .regular ⟨.polynomial 26,[188, 10, 175],⟨areaIndex (2,3,8),true,(315249/1000000)⟩⟩, .regular ⟨.polynomial 27,[176, 175, 12],⟨areaIndex (3,8,9),true,(307699/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[171, 169, 13],⟨areaIndex (5,7,9),true,(307699/1000000)⟩⟩, .regular ⟨.polynomial 2,[20, 189, 200, 192, 163],⟨areaIndex (2,5,9),true,(153381/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(153381/1000000)⟩, ⟨areaIndex (5,7,9),true,(307699/1000000)⟩, ⟨areaIndex (3,8,9),true,(307699/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(315249/1000000)⟩, ⟨areaIndex (1,2,4),true,(23047/50000)⟩, ⟨areaIndex (1,2,3),true,(23047/50000)⟩,
   ⟨areaIndex (0,3,5),true,(75481/200000)⟩, ⟨areaIndex (0,2,3),true,(52469/125000)⟩, ⟨areaIndex (3,5,8),true,(162031/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(3991/31250)⟩, ⟨areaIndex (1,2,8),true,(13747/50000)⟩, ⟨areaIndex (1,2,7),true,(13747/50000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 35,[4, 186, 201, 29, 155],⟨areaIndex (2,4,9),true,(53079/500000)⟩⟩, .regular ⟨.polynomial 3,[217, 3, 208, 27, 166],⟨areaIndex (1,3,8),true,(14941/125000)⟩⟩,
   .regular ⟨.polynomial 5,[217, 195, 8, 23, 163],⟨areaIndex (0,2,5),true,(59231/250000)⟩⟩, .regular ⟨.polynomial 29,[24, 183, 202, 3, 135],⟨areaIndex (1,5,9),true,(22363/50000)⟩⟩,
   .regular ⟨.polynomial 6,[203, 175, 0, 12, 139],⟨areaIndex (1,5,8),true,(163673/1000000)⟩⟩, .regular ⟨.polynomial 8,[198, 176, 5, 13, 140],⟨areaIndex (2,5,8),true,(113569/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[180, 11, 192, 206, 5, 204, 166],⟨areaIndex (2,4,7),true,(12063/100000)⟩⟩, .regular ⟨.polynomial 31,[187, 196, 7, 16, 197, 183, 139],⟨areaIndex (4,8,9),true,(25573/250000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 9, 207, 194, 29, 186, 140],⟨areaIndex (1,7,9),true,(264717/1000000)⟩⟩, .regular ⟨.polynomial 17,[207, 0, 187],⟨areaIndex (1,3,9),true,(450717/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 29, 183],⟨areaIndex (1,5,7),true,(385549/1000000)⟩⟩, .regular ⟨.polynomial 18,[203, 4, 195],⟨areaIndex (2,3,4),true,(30663/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(30663/100000)⟩, ⟨areaIndex (1,5,7),true,(385549/1000000)⟩, ⟨areaIndex (1,3,9),true,(450717/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(264717/1000000)⟩, ⟨areaIndex (4,8,9),true,(25573/250000)⟩, ⟨areaIndex (2,4,7),true,(12063/100000)⟩,
   ⟨areaIndex (2,5,8),true,(113569/1000000)⟩, ⟨areaIndex (1,5,8),true,(163673/1000000)⟩, ⟨areaIndex (1,5,9),true,(22363/50000)⟩,
   ⟨areaIndex (0,2,5),true,(59231/250000)⟩, ⟨areaIndex (1,3,8),true,(14941/125000)⟩, ⟨areaIndex (2,4,9),true,(53079/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[188, 4, 183],⟨areaIndex (4,5,9),true,(72073/250000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (3,4,9),false,(118369/200000)⟩⟩,
   .regular ⟨.polynomial 21,[19],⟨areaIndex (1,2,5),true,(23047/50000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(69337/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[182, 24, 33, 223, 29, 214, 5],⟨areaIndex (1,7,8),true,(129539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[181, 209, 215, 28, 13, 17, 152],⟨areaIndex (5,7,9),false,(247843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[180, 27, 213, 16, 233, 24, 224],⟨areaIndex (0,5,8),true,(4903/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[146, 192, 2, 14, 220, 19, 205],⟨areaIndex (2,8,9),true,(102437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[4, 196, 14, 209, 206, 194, 21],⟨areaIndex (7,8,9),true,(121797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[7, 195, 199, 205, 24, 210, 1],⟨areaIndex (2,7,8),true,(64703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[157, 23, 200, 173, 238, 237, 235],⟨areaIndex (0,1,7),true,(123589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[158, 24, 201, 174, 30, 20, 234],⟨areaIndex (0,2,7),true,(118867/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(118867/500000)⟩, ⟨areaIndex (0,1,7),true,(123589/1000000)⟩, ⟨areaIndex (2,7,8),true,(64703/500000)⟩,
   ⟨areaIndex (7,8,9),true,(121797/1000000)⟩, ⟨areaIndex (2,8,9),true,(102437/1000000)⟩, ⟨areaIndex (0,5,8),true,(4903/40000)⟩,
   ⟨areaIndex (5,7,9),false,(247843/500000)⟩, ⟨areaIndex (1,7,8),true,(129539/1000000)⟩, ⟨areaIndex (2,4,5),false,(69337/100000)⟩,
   ⟨areaIndex (1,2,5),true,(23047/50000)⟩, ⟨areaIndex (3,4,9),false,(118369/200000)⟩, ⟨areaIndex (4,5,9),true,(72073/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[159, 25, 202, 175, 29, 9, 225],⟨areaIndex (1,2,7),true,(280303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[160, 196, 27, 33, 30, 10, 226],⟨areaIndex (1,2,8),true,(280303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[8, 5, 197, 199, 211, 210, 208],⟨areaIndex (3,4,8),true,(127897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 6, 198, 200, 178, 207],⟨areaIndex (3,5,8),true,(162893/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 236, 220],⟨areaIndex (0,2,3),true,(211867/500000)⟩⟩, .regular ⟨.polynomial 25,[236, 10, 1],⟨areaIndex (0,3,5),true,(94617/250000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 228, 222],⟨areaIndex (1,2,3),true,(466303/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 226, 220],⟨areaIndex (1,2,4),true,(466303/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[224, 10, 211],⟨areaIndex (2,3,8),true,(157703/500000)⟩⟩, .regular ⟨.polynomial 27,[212, 211, 12],⟨areaIndex (3,8,9),true,(307797/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[207, 205, 13],⟨areaIndex (5,7,9),true,(307797/1000000)⟩⟩, .regular ⟨.polynomial 2,[20, 225, 236, 228, 199],⟨areaIndex (2,5,9),true,(9673/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(9673/62500)⟩, ⟨areaIndex (5,7,9),true,(307797/1000000)⟩, ⟨areaIndex (3,8,9),true,(307797/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(157703/500000)⟩, ⟨areaIndex (1,2,4),true,(466303/1000000)⟩, ⟨areaIndex (1,2,3),true,(466303/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(94617/250000)⟩, ⟨areaIndex (0,2,3),true,(211867/500000)⟩, ⟨areaIndex (3,5,8),true,(162893/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(127897/1000000)⟩, ⟨areaIndex (1,2,8),true,(280303/1000000)⟩, ⟨areaIndex (1,2,7),true,(280303/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 35,[4, 222, 237, 29, 191],⟨areaIndex (2,4,9),true,(2149/20000)⟩⟩, .regular ⟨.polynomial 3,[253, 3, 244, 27, 202],⟨areaIndex (1,3,8),true,(120217/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[253, 231, 8, 23, 199],⟨areaIndex (0,2,5),true,(48273/200000)⟩⟩, .regular ⟨.polynomial 29,[24, 219, 238, 3, 171],⟨areaIndex (1,5,9),true,(456109/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[239, 211, 0, 12, 175],⟨areaIndex (1,5,8),true,(82997/500000)⟩⟩, .regular ⟨.polynomial 8,[234, 212, 5, 13, 176],⟨areaIndex (2,5,8),true,(14253/125000)⟩⟩,
   .regular ⟨.polynomial 36,[216, 11, 228, 242, 5, 240, 202],⟨areaIndex (2,4,7),true,(121509/1000000)⟩⟩, .regular ⟨.polynomial 31,[223, 232, 7, 16, 233, 219, 175],⟨areaIndex (4,8,9),true,(102519/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 9, 243, 230, 29, 222, 176],⟨areaIndex (1,7,9),true,(267649/1000000)⟩⟩, .regular ⟨.polynomial 17,[243, 0, 223],⟨areaIndex (1,3,9),true,(453649/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 29, 219],⟨areaIndex (1,5,7),true,(388533/1000000)⟩⟩, .regular ⟨.polynomial 18,[239, 4, 231],⟨areaIndex (2,3,4),true,(307509/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(307509/1000000)⟩, ⟨areaIndex (1,5,7),true,(388533/1000000)⟩, ⟨areaIndex (1,3,9),true,(453649/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(267649/1000000)⟩, ⟨areaIndex (4,8,9),true,(102519/1000000)⟩, ⟨areaIndex (2,4,7),true,(121509/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(14253/125000)⟩, ⟨areaIndex (1,5,8),true,(82997/500000)⟩, ⟨areaIndex (1,5,9),true,(456109/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(48273/200000)⟩, ⟨areaIndex (1,3,8),true,(120217/1000000)⟩, ⟨areaIndex (2,4,9),true,(2149/20000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 33,[224, 4, 219],⟨areaIndex (4,5,9),true,(288519/1000000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (3,4,9),false,(295809/500000)⟩⟩,
   .regular ⟨.polynomial 21,[19],⟨areaIndex (1,2,5),true,(466303/1000000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(692491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[218, 24, 33, 259, 29, 250, 5],⟨areaIndex (1,7,8),true,(4059/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[217, 245, 251, 28, 13, 17, 188],⟨areaIndex (5,7,9),false,(98863/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[216, 27, 249, 16, 269, 24, 260],⟨areaIndex (0,5,8),true,(61343/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[182, 228, 2, 14, 256, 19, 241],⟨areaIndex (2,8,9),true,(2567/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[4, 232, 14, 245, 242, 230, 21],⟨areaIndex (7,8,9),true,(60923/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[7, 231, 235, 241, 24, 246, 1],⟨areaIndex (2,7,8),true,(64741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[193, 23, 236, 209, 274, 273, 271],⟨areaIndex (0,1,7),true,(123599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[194, 24, 237, 210, 30, 20, 270],⟨areaIndex (0,2,7),true,(239857/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(239857/1000000)⟩, ⟨areaIndex (0,1,7),true,(123599/1000000)⟩, ⟨areaIndex (2,7,8),true,(64741/500000)⟩,
   ⟨areaIndex (7,8,9),true,(60923/500000)⟩, ⟨areaIndex (2,8,9),true,(2567/25000)⟩, ⟨areaIndex (0,5,8),true,(61343/500000)⟩,
   ⟨areaIndex (5,7,9),false,(98863/200000)⟩, ⟨areaIndex (1,7,8),true,(4059/31250)⟩, ⟨areaIndex (2,4,5),false,(692491/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(466303/1000000)⟩, ⟨areaIndex (3,4,9),false,(295809/500000)⟩, ⟨areaIndex (4,5,9),true,(288519/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[195, 25, 238, 211, 29, 9, 261],⟨areaIndex (1,2,7),true,(283079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[196, 232, 27, 33, 30, 10, 262],⟨areaIndex (1,2,8),true,(283079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[8, 5, 233, 235, 247, 246, 244],⟨areaIndex (3,4,8),true,(127993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 6, 234, 236, 214, 243],⟨areaIndex (3,5,8),true,(32669/200000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 272, 256],⟨areaIndex (0,2,3),true,(425857/1000000)⟩⟩, .regular ⟨.polynomial 25,[272, 10, 1],⟨areaIndex (0,3,5),true,(379031/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 264, 258],⟨areaIndex (1,2,3),true,(469079/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 262, 256],⟨areaIndex (1,2,4),true,(469079/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[260, 10, 247],⟨areaIndex (2,3,8),true,(157741/500000)⟩⟩, .regular ⟨.polynomial 27,[248, 247, 12],⟨areaIndex (3,8,9),true,(153923/500000)⟩⟩,
   .regular ⟨.polynomial 28,[243, 241, 13],⟨areaIndex (5,7,9),true,(153923/500000)⟩⟩, .regular ⟨.polynomial 2,[20, 261, 272, 264, 235],⟨areaIndex (2,5,9),true,(155487/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(155487/1000000)⟩, ⟨areaIndex (5,7,9),true,(153923/500000)⟩, ⟨areaIndex (3,8,9),true,(153923/500000)⟩,
   ⟨areaIndex (2,3,8),true,(157741/500000)⟩, ⟨areaIndex (1,2,4),true,(469079/1000000)⟩, ⟨areaIndex (1,2,3),true,(469079/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(379031/1000000)⟩, ⟨areaIndex (0,2,3),true,(425857/1000000)⟩, ⟨areaIndex (3,5,8),true,(32669/200000)⟩,
   ⟨areaIndex (3,4,8),true,(127993/1000000)⟩, ⟨areaIndex (1,2,8),true,(283079/1000000)⟩, ⟨areaIndex (1,2,7),true,(283079/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 35,[4, 258, 273, 29, 227],⟨areaIndex (2,4,9),true,(108119/1000000)⟩⟩, .regular ⟨.polynomial 3,[289, 3, 280, 27, 238],⟨areaIndex (1,3,8),true,(60287/500000)⟩⟩,
   .regular ⟨.polynomial 5,[289, 267, 8, 23, 235],⟨areaIndex (0,2,5),true,(1523/6250)⟩⟩, .regular ⟨.polynomial 29,[24, 255, 274, 3, 207],⟨areaIndex (1,5,9),true,(460693/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[275, 247, 0, 12, 211],⟨areaIndex (1,5,8),true,(167207/1000000)⟩⟩, .regular ⟨.polynomial 8,[270, 248, 5, 13, 212],⟨areaIndex (2,5,8),true,(57131/500000)⟩⟩,
   .regular ⟨.polynomial 36,[252, 11, 264, 278, 5, 276, 238],⟨areaIndex (2,4,7),true,(30491/250000)⟩⟩, .regular ⟨.polynomial 31,[259, 268, 7, 16, 269, 255, 211],⟨areaIndex (4,8,9),true,(102637/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 9, 279, 266, 29, 258, 212],⟨areaIndex (1,7,9),true,(134583/500000)⟩⟩, .regular ⟨.polynomial 17,[279, 0, 259],⟨areaIndex (1,3,9),true,(227583/500000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 29, 255],⟨areaIndex (1,5,7),true,(78019/200000)⟩⟩, .regular ⟨.polynomial 18,[275, 4, 267],⟨areaIndex (2,3,4),true,(76991/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(76991/250000)⟩, ⟨areaIndex (1,5,7),true,(78019/200000)⟩, ⟨areaIndex (1,3,9),true,(227583/500000)⟩,
   ⟨areaIndex (1,7,9),true,(134583/500000)⟩, ⟨areaIndex (4,8,9),true,(102637/1000000)⟩, ⟨areaIndex (2,4,7),true,(30491/250000)⟩,
   ⟨areaIndex (2,5,8),true,(57131/500000)⟩, ⟨areaIndex (1,5,8),true,(167207/1000000)⟩, ⟨areaIndex (1,5,9),true,(460693/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(1523/6250)⟩, ⟨areaIndex (1,3,8),true,(60287/500000)⟩, ⟨areaIndex (2,4,9),true,(108119/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 33,[260, 4, 255],⟨areaIndex (4,5,9),true,(288637/1000000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (3,4,9),false,(1183/2000)⟩⟩,
   .regular ⟨.polynomial 21,[19],⟨areaIndex (1,2,5),true,(469079/1000000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(173009/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[254, 24, 33, 295, 29, 286, 5],⟨areaIndex (1,7,8),true,(130071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[253, 281, 287, 28, 13, 17, 224],⟨areaIndex (5,7,9),false,(123401/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[252, 27, 285, 16, 305, 24, 296],⟨areaIndex (0,5,8),true,(15343/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[218, 264, 2, 14, 292, 19, 277],⟨areaIndex (2,8,9),true,(102807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[4, 268, 14, 281, 278, 266, 21],⟨areaIndex (7,8,9),true,(7617/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[7, 267, 271, 277, 24, 282, 1],⟨areaIndex (2,7,8),true,(64761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[229, 23, 272, 245, 310, 309, 307],⟨areaIndex (0,1,7),true,(123603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[230, 24, 273, 246, 30, 20, 306],⟨areaIndex (0,2,7),true,(240981/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(240981/1000000)⟩, ⟨areaIndex (0,1,7),true,(123603/1000000)⟩, ⟨areaIndex (2,7,8),true,(64761/500000)⟩,
   ⟨areaIndex (7,8,9),true,(7617/62500)⟩, ⟨areaIndex (2,8,9),true,(102807/1000000)⟩, ⟨areaIndex (0,5,8),true,(15343/125000)⟩,
   ⟨areaIndex (5,7,9),false,(123401/250000)⟩, ⟨areaIndex (1,7,8),true,(130071/1000000)⟩, ⟨areaIndex (2,4,5),false,(173009/250000)⟩,
   ⟨areaIndex (1,2,5),true,(469079/1000000)⟩, ⟨areaIndex (3,4,9),false,(1183/2000)⟩, ⟨areaIndex (4,5,9),true,(288637/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[231, 25, 274, 247, 29, 9, 297],⟨areaIndex (1,2,7),true,(71129/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[232, 268, 27, 33, 30, 10, 298],⟨areaIndex (1,2,8),true,(71129/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[8, 5, 269, 271, 283, 282, 280],⟨areaIndex (3,4,8),true,(32011/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 6, 270, 272, 250, 279],⟨areaIndex (3,5,8),true,(8179/50000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 308, 292],⟨areaIndex (0,2,3),true,(426981/1000000)⟩⟩, .regular ⟨.polynomial 25,[308, 10, 1],⟨areaIndex (0,3,5),true,(94831/250000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 300, 294],⟨areaIndex (1,2,3),true,(117629/250000)⟩⟩, .regular ⟨.polynomial 34,[5, 298, 292],⟨areaIndex (1,2,4),true,(117629/250000)⟩⟩,
   .regular ⟨.polynomial 26,[296, 10, 283],⟨areaIndex (2,3,8),true,(157761/500000)⟩⟩, .regular ⟨.polynomial 27,[284, 283, 12],⟨areaIndex (3,8,9),true,(9621/31250)⟩⟩,
   .regular ⟨.polynomial 28,[279, 277, 13],⟨areaIndex (5,7,9),true,(9621/31250)⟩⟩, .regular ⟨.polynomial 2,[20, 297, 308, 300, 271],⟨areaIndex (2,5,9),true,(155859/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(155859/1000000)⟩, ⟨areaIndex (5,7,9),true,(9621/31250)⟩, ⟨areaIndex (3,8,9),true,(9621/31250)⟩,
   ⟨areaIndex (2,3,8),true,(157761/500000)⟩, ⟨areaIndex (1,2,4),true,(117629/250000)⟩, ⟨areaIndex (1,2,3),true,(117629/250000)⟩,
   ⟨areaIndex (0,3,5),true,(94831/250000)⟩, ⟨areaIndex (0,2,3),true,(426981/1000000)⟩, ⟨areaIndex (3,5,8),true,(8179/50000)⟩,
   ⟨areaIndex (3,4,8),true,(32011/250000)⟩, ⟨areaIndex (1,2,8),true,(71129/250000)⟩, ⟨areaIndex (1,2,7),true,(71129/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 35,[4, 294, 309, 29, 263],⟨areaIndex (2,4,9),true,(21693/200000)⟩⟩, .regular ⟨.polynomial 3,[325, 3, 316, 27, 274],⟨areaIndex (1,3,8),true,(120759/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[325, 303, 8, 23, 271],⟨areaIndex (0,2,5),true,(122441/500000)⟩⟩, .regular ⟨.polynomial 29,[24, 291, 310, 3, 243],⟨areaIndex (1,5,9),true,(231533/500000)⟩⟩,
   .regular ⟨.polynomial 6,[311, 283, 0, 12, 247],⟨areaIndex (1,5,8),true,(83919/500000)⟩⟩, .regular ⟨.polynomial 8,[306, 284, 5, 13, 248],⟨areaIndex (2,5,8),true,(22877/200000)⟩⟩,
   .regular ⟨.polynomial 36,[288, 11, 300, 314, 5, 312, 274],⟨areaIndex (2,4,7),true,(611/5000)⟩⟩, .regular ⟨.polynomial 31,[295, 304, 7, 16, 305, 291, 247],⟨areaIndex (4,8,9),true,(51349/500000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 9, 315, 302, 29, 294, 248],⟨areaIndex (1,7,9),true,(4218/15625)⟩⟩, .regular ⟨.polynomial 17,[315, 0, 295],⟨areaIndex (1,3,9),true,(28497/62500)⟩⟩,
   .regular ⟨.polynomial 32,[5, 29, 291],⟨areaIndex (1,5,7),true,(390909/1000000)⟩⟩, .regular ⟨.polynomial 18,[311, 4, 303],⟨areaIndex (2,3,4),true,(1541/5000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(1541/5000)⟩, ⟨areaIndex (1,5,7),true,(390909/1000000)⟩, ⟨areaIndex (1,3,9),true,(28497/62500)⟩,
   ⟨areaIndex (1,7,9),true,(4218/15625)⟩, ⟨areaIndex (4,8,9),true,(51349/500000)⟩, ⟨areaIndex (2,4,7),true,(611/5000)⟩,
   ⟨areaIndex (2,5,8),true,(22877/200000)⟩, ⟨areaIndex (1,5,8),true,(83919/500000)⟩, ⟨areaIndex (1,5,9),true,(231533/500000)⟩,
   ⟨areaIndex (0,2,5),true,(122441/500000)⟩, ⟨areaIndex (1,3,8),true,(120759/1000000)⟩, ⟨areaIndex (2,4,9),true,(21693/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 33,[296, 4, 291],⟨areaIndex (4,5,9),true,(144349/500000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (3,4,9),false,(591439/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[19],⟨areaIndex (1,2,5),true,(117629/250000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(3459/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[290, 24, 33, 331, 29, 322, 5],⟨areaIndex (1,7,8),true,(65083/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[289, 317, 323, 28, 13, 17, 260],⟨areaIndex (5,7,9),false,(123309/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[288, 27, 321, 16, 341, 24, 332],⟨areaIndex (0,5,8),true,(4911/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[254, 300, 2, 14, 328, 19, 313],⟨areaIndex (2,8,9),true,(12859/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[4, 304, 14, 317, 314, 302, 21],⟨areaIndex (7,8,9),true,(24377/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[7, 303, 307, 313, 24, 318, 1],⟨areaIndex (2,7,8),true,(64771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[265, 23, 308, 281, 346, 345, 343],⟨areaIndex (0,1,7),true,(61803/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[266, 24, 309, 282, 30, 20, 342],⟨areaIndex (0,2,7),true,(120787/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(120787/500000)⟩, ⟨areaIndex (0,1,7),true,(61803/500000)⟩, ⟨areaIndex (2,7,8),true,(64771/500000)⟩,
   ⟨areaIndex (7,8,9),true,(24377/200000)⟩, ⟨areaIndex (2,8,9),true,(12859/125000)⟩, ⟨areaIndex (0,5,8),true,(4911/40000)⟩,
   ⟨areaIndex (5,7,9),false,(123309/250000)⟩, ⟨areaIndex (1,7,8),true,(65083/500000)⟩, ⟨areaIndex (2,4,5),false,(3459/5000)⟩,
   ⟨areaIndex (1,2,5),true,(117629/250000)⟩, ⟨areaIndex (3,4,9),false,(591439/1000000)⟩, ⟨areaIndex (4,5,9),true,(144349/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[267, 25, 310, 283, 29, 9, 333],⟨areaIndex (1,2,7),true,(14263/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[268, 304, 27, 33, 30, 10, 334],⟨areaIndex (1,2,8),true,(14263/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[8, 5, 305, 307, 319, 318, 316],⟨areaIndex (3,4,8),true,(12807/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 6, 306, 308, 286, 315],⟨areaIndex (3,5,8),true,(81851/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 344, 328],⟨areaIndex (0,2,3),true,(213787/500000)⟩⟩, .regular ⟨.polynomial 25,[344, 10, 1],⟨areaIndex (0,3,5),true,(379477/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 336, 330],⟨areaIndex (1,2,3),true,(23563/50000)⟩⟩, .regular ⟨.polynomial 34,[5, 334, 328],⟨areaIndex (1,2,4),true,(23563/50000)⟩⟩,
   .regular ⟨.polynomial 26,[332, 10, 319],⟨areaIndex (2,3,8),true,(157771/500000)⟩⟩, .regular ⟨.polynomial 27,[320, 319, 12],⟨areaIndex (3,8,9),true,(61577/200000)⟩⟩,
   .regular ⟨.polynomial 28,[315, 313, 13],⟨areaIndex (5,7,9),true,(61577/200000)⟩⟩, .regular ⟨.polynomial 2,[20, 333, 344, 336, 307],⟨areaIndex (2,5,9),true,(156051/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(156051/1000000)⟩, ⟨areaIndex (5,7,9),true,(61577/200000)⟩, ⟨areaIndex (3,8,9),true,(61577/200000)⟩,
   ⟨areaIndex (2,3,8),true,(157771/500000)⟩, ⟨areaIndex (1,2,4),true,(23563/50000)⟩, ⟨areaIndex (1,2,3),true,(23563/50000)⟩,
   ⟨areaIndex (0,3,5),true,(379477/1000000)⟩, ⟨areaIndex (0,2,3),true,(213787/500000)⟩, ⟨areaIndex (3,5,8),true,(81851/500000)⟩,
   ⟨areaIndex (3,4,8),true,(12807/100000)⟩, ⟨areaIndex (1,2,8),true,(14263/50000)⟩, ⟨areaIndex (1,2,7),true,(14263/50000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 35,[4, 330, 345, 29, 299],⟨areaIndex (2,4,9),true,(21729/200000)⟩⟩, .regular ⟨.polynomial 3,[361, 3, 352, 27, 310],⟨areaIndex (1,3,8),true,(60427/500000)⟩⟩,
   .regular ⟨.polynomial 5,[361, 339, 8, 23, 307],⟨areaIndex (0,2,5),true,(49101/200000)⟩⟩, .regular ⟨.polynomial 29,[24, 327, 346, 3, 279],⟨areaIndex (1,5,9),true,(464293/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[347, 319, 0, 12, 283],⟨areaIndex (1,5,8),true,(33633/200000)⟩⟩, .regular ⟨.polynomial 8,[342, 320, 5, 13, 284],⟨areaIndex (2,5,8),true,(2289/20000)⟩⟩,
   .regular ⟨.polynomial 36,[324, 11, 336, 350, 5, 348, 310],⟨areaIndex (2,4,7),true,(61161/500000)⟩⟩, .regular ⟨.polynomial 31,[331, 340, 7, 16, 341, 327, 283],⟨areaIndex (4,8,9),true,(10273/100000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 27, 325],⟨areaIndex (1,5,7),true,(391331/1000000)⟩⟩, .regular ⟨.polynomial 18,[345, 2, 337],⟨areaIndex (2,3,4),true,(154161/500000)⟩⟩,
   .regular ⟨.polynomial 33,[330, 2, 325],⟨areaIndex (4,5,9),true,(28873/100000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (3,4,9),false,(591407/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(591407/1000000)⟩, ⟨areaIndex (4,5,9),true,(28873/100000)⟩, ⟨areaIndex (2,3,4),true,(154161/500000)⟩,
   ⟨areaIndex (1,5,7),true,(391331/1000000)⟩, ⟨areaIndex (4,8,9),true,(10273/100000)⟩, ⟨areaIndex (2,4,7),true,(61161/500000)⟩,
   ⟨areaIndex (2,5,8),true,(2289/20000)⟩, ⟨areaIndex (1,5,8),true,(33633/200000)⟩, ⟨areaIndex (1,5,9),true,(464293/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(49101/200000)⟩, ⟨areaIndex (1,3,8),true,(60427/500000)⟩, ⟨areaIndex (2,4,9),true,(21729/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 21,[17],⟨areaIndex (1,2,5),true,(23563/50000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(345839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[324, 22, 31, 365, 27, 356, 5],⟨areaIndex (1,7,8),true,(26043/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[323, 351, 357, 26, 11, 15, 294],⟨areaIndex (5,7,9),false,(246523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[322, 25, 355, 14, 375, 22, 366],⟨areaIndex (0,5,8),true,(122791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[288, 334, 2, 12, 362, 17, 347],⟨areaIndex (2,8,9),true,(51453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[4, 338, 12, 351, 348, 336, 19],⟨areaIndex (7,8,9),true,(30473/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[7, 337, 341, 347, 22, 352, 1],⟨areaIndex (2,7,8),true,(8097/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[299, 21, 342, 315, 27, 17, 375],⟨areaIndex (0,2,7),true,(48377/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[300, 22, 343, 316, 26, 8, 366],⟨areaIndex (1,2,7),true,(57129/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[301, 337, 24, 30, 27, 9, 367],⟨areaIndex (1,2,8),true,(57129/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[7, 4, 338, 340, 318, 347],⟨areaIndex (3,5,8),true,(32753/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(32753/200000)⟩, ⟨areaIndex (1,2,8),true,(57129/200000)⟩, ⟨areaIndex (1,2,7),true,(57129/200000)⟩,
   ⟨areaIndex (0,2,7),true,(48377/200000)⟩, ⟨areaIndex (2,7,8),true,(8097/62500)⟩, ⟨areaIndex (7,8,9),true,(30473/250000)⟩,
   ⟨areaIndex (2,8,9),true,(51453/500000)⟩, ⟨areaIndex (0,5,8),true,(122791/1000000)⟩, ⟨areaIndex (5,7,9),false,(246523/500000)⟩,
   ⟨areaIndex (1,7,8),true,(26043/200000)⟩, ⟨areaIndex (2,4,5),false,(345839/500000)⟩, ⟨areaIndex (1,2,5),true,(23563/50000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 24,[3, 376, 360],⟨areaIndex (0,2,3),true,(85577/200000)⟩⟩, .regular ⟨.polynomial 25,[376, 8, 1],⟨areaIndex (0,3,5),true,(94889/250000)⟩⟩,
   .regular ⟨.polynomial 0,[4, 368, 362],⟨areaIndex (1,2,3),true,(94329/200000)⟩⟩, .regular ⟨.polynomial 34,[4, 366, 360],⟨areaIndex (1,2,4),true,(94329/200000)⟩⟩,
   .regular ⟨.polynomial 27,[351, 350, 9],⟨areaIndex (3,8,9),true,(76973/250000)⟩⟩, .regular ⟨.polynomial 28,[346, 344, 10],⟨areaIndex (5,7,9),true,(76973/250000)⟩⟩,
   .regular ⟨.polynomial 2,[17, 364, 375, 367, 338],⟨areaIndex (2,5,9),true,(156151/1000000)⟩⟩, .regular ⟨.polynomial 35,[3, 361, 376, 24, 330],⟨areaIndex (2,4,9),true,(54369/500000)⟩⟩,
   .regular ⟨.polynomial 5,[391, 369, 6, 19, 337],⟨areaIndex (0,2,5),true,(245827/1000000)⟩⟩, .regular ⟨.polynomial 29,[20, 357, 376, 2, 309],⟨areaIndex (1,5,9),true,(464929/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[371, 349, 3, 10, 313],⟨areaIndex (2,5,8),true,(114483/1000000)⟩⟩, .regular ⟨.polynomial 36,[353, 8, 365, 379, 3, 377, 339],⟨areaIndex (2,4,7),true,(24477/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(24477/200000)⟩, ⟨areaIndex (2,5,8),true,(114483/1000000)⟩, ⟨areaIndex (1,5,9),true,(464929/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(245827/1000000)⟩, ⟨areaIndex (2,4,9),true,(54369/500000)⟩, ⟨areaIndex (2,5,9),true,(156151/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(76973/250000)⟩, ⟨areaIndex (3,8,9),true,(76973/250000)⟩, ⟨areaIndex (1,2,4),true,(94329/200000)⟩,
   ⟨areaIndex (1,2,3),true,(94329/200000)⟩, ⟨areaIndex (0,3,5),true,(94889/250000)⟩, ⟨areaIndex (0,2,3),true,(85577/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 37,[11, 6, 10, 366, 3, 358, 312],⟨areaIndex (0,7,9),true,(104687/500000)⟩⟩, .regular ⟨.polynomial 14,[10, 7, 380, 367, 24, 359, 313],⟨areaIndex (1,7,9),true,(270569/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[390, 1, 360],⟨areaIndex (0,3,9),true,(197687/500000)⟩⟩, .regular ⟨.polynomial 17,[381, 1, 361],⟨areaIndex (1,3,9),true,(456569/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[376, 4, 368],⟨areaIndex (2,3,4),true,(61677/200000)⟩⟩, .regular ⟨.polynomial 39,[374, 6, 361],⟨areaIndex (2,4,5),true,(300483/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 22, 359],⟨areaIndex (2,5,7),true,(67407/200000)⟩⟩, .regular ⟨.polynomial 41,[322, 14, 358],⟨areaIndex (3,5,8),false,(77249/200000)⟩⟩,
   .regular ⟨.polynomial 21,[17],⟨areaIndex (1,2,5),true,(94329/200000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(138323/200000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,4),false,(699517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,5,9, true⟩,[355, 383, 389, 25, 13, 16, 326],⟨areaIndex (5,7,9),false,(492947/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(492947/1000000)⟩, ⟨areaIndex (2,3,4),false,(699517/1000000)⟩, ⟨areaIndex (2,4,5),false,(138323/200000)⟩,
   ⟨areaIndex (1,2,5),true,(94329/200000)⟩, ⟨areaIndex (3,5,8),false,(77249/200000)⟩, ⟨areaIndex (2,5,7),true,(67407/200000)⟩,
   ⟨areaIndex (2,4,5),true,(300483/1000000)⟩, ⟨areaIndex (2,3,4),true,(61677/200000)⟩, ⟨areaIndex (1,3,9),true,(456569/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(197687/500000)⟩, ⟨areaIndex (1,7,9),true,(270569/1000000)⟩, ⟨areaIndex (0,7,9),true,(104687/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[2, 368, 13, 381, 378, 366, 18],⟨areaIndex (7,8,9),true,(15237/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[328, 19, 371, 344, 22, 4, 394],⟨areaIndex (1,2,7),true,(57169/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[329, 365, 21, 26, 23, 5, 395],⟨areaIndex (1,2,8),true,(57169/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[3, 2, 366, 368, 346, 375],⟨areaIndex (3,5,8),true,(81899/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(81899/500000)⟩, ⟨areaIndex (1,2,8),true,(57169/200000)⟩, ⟨areaIndex (1,2,7),true,(57169/200000)⟩,
   ⟨areaIndex (7,8,9),true,(15237/125000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(94889/250000)⟩, ⟨areaIndex (0,3,9),true,(197687/500000)⟩, ⟨areaIndex (1,2,3),true,(94329/200000)⟩,
   ⟨areaIndex (1,2,5),true,(94329/200000)⟩, ⟨areaIndex (1,2,7),true,(57169/200000)⟩, ⟨areaIndex (1,2,8),true,(57169/200000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(456569/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),false,(699517/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(67407/200000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(81899/500000)⟩, ⟨areaIndex (3,5,8),false,(77249/200000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,8,9),true,(76973/250000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(76973/250000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmStage0
