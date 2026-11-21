module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLLp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(377123/1000000)), ((21139/200000),(78551/200000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(78551/200000)), ((614811/1000000),(1)), ((21133/200000),(633179/1000000)), ((119863/1000000),(774649/1000000)), ((522753/1000000),(881851/1000000)), ((27117/100000),(683183/1000000)), ((39739/200000),(633951/1000000)), ((77367/250000),(101201/125000)), ((71/100),(1)), ((119863/1000000),(509799/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,6) true, Bracket.fact (1,3,6) true,
   Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,7,9) false, Bracket.fact (0,6,7) false,
   Bracket.fact (0,6,8) false, Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩,
   ⟨areaIndex (2,3,4),false,(853728263/1000000000)⟩, ⟨areaIndex (1,5,7),false,(169673005437/200000000000)⟩, ⟨areaIndex (1,4,5),false,(78551/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(380078650111/500000000000)⟩, ⟨areaIndex (0,4,5),false,(69135641487/200000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(411492664307/500000000000)⟩, ⟨areaIndex (0,2,3),false,(844250376029/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(69135641487/200000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(207339475071/500000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(97819903/160000000)⟩,
   ⟨areaIndex (1,3,4),true,(121449/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,7),true,(51868225869/500000000000)⟩,
   ⟨areaIndex (0,2,3),true,(47923032599/125000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237398407/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (853728263/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (169673005437/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (380078650111/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (69135641487/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (411492664307/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (844250376029/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (69135641487/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (207339475071/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (97819903/160000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (121449/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (51868225869/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (47923032599/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,5) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,5,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨6,0,4,5,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 7 3 4 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 0 4 5 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 3 0 5 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 3 4 5 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 7 2 3 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 9 0 1 2 3

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 5 9 0 2 3 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 5 9 1 2 3 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 9 0 3 4 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,3,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,4,5,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,5,6,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,5,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (2,5,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,4,7,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (3,5,7,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((-1),[(0,5,7),(0,1,5)]), ((105741/100000),[(0,5,7)]), ((-105741/100000),[(1,5,7)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 1 2 7 5 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((-1),[(0,5,8),(0,1,5)]), ((1023/1000),[(0,5,8)]), ((-1023/1000),[(1,5,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 8) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[(0,4,5),(0,1,5)]), ((-1156/625),[(0,4,5)]), ((1156/625),[(1,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((-1),[(0,5,7),(0,1,5)]), ((20164/15625),[(0,5,7)]), ((-20164/15625),[(1,5,7)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 7) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 7) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 7) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,5,8) 6

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (2,5,9) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (3,5,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 7 9 2 3 4 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,2,3,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,4,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def terms50 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation51 : Relation := .fan (1,2,3) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (2,4,5) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 0 8 1 2 3 5

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (0,5,7) 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨5,0,6,7,8⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨0,1,4,6,7⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 5 7 0 1 4 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (3,8,9) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (1,2,4) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 7 9 1 2 3 4

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (1,3,7,9)

def clause64 : Clause := [(relation64.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 57, 52],⟨areaIndex (3,5,8),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[14, 56, 27],⟨areaIndex (0,5,6),false,(159679/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 57, 56],⟨areaIndex (4,5,6),false,(159679/1000000)⟩⟩, .regular ⟨.polynomial 2,[14, 55, 24],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 46, 41],⟨areaIndex (3,5,7),false,(288797/500000)⟩⟩, .regular ⟨.polynomial 4,[69, 58, 67, 64, 22],⟨areaIndex (0,1,7),true,(1494/15625)⟩⟩,
   .regular ⟨.polynomial 5,[54, 48, 52, 50, 16],⟨areaIndex (3,4,7),true,(136943/1000000)⟩⟩, .regular ⟨.polynomial 6,[54, 49, 53, 50, 17],⟨areaIndex (3,5,7),true,(174927/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[64, 0, 61, 40, 23],⟨areaIndex (4,5,7),true,(64391/500000)⟩⟩, .regular ⟨.polynomial 8,[65, 39, 60, 41, 24],⟨areaIndex (4,5,9),true,(161773/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[63, 31, 62, 32, 21],⟨areaIndex (5,7,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 10,[66, 34, 65, 36, 8],⟨areaIndex (0,6,8),true,(108329/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(108329/1000000)⟩, ⟨areaIndex (5,7,8),true,(25703/250000)⟩, ⟨areaIndex (4,5,9),true,(161773/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(64391/500000)⟩, ⟨areaIndex (3,5,7),true,(174927/1000000)⟩, ⟨areaIndex (3,4,7),true,(136943/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(1494/15625)⟩, ⟨areaIndex (3,5,7),false,(288797/500000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩,
   ⟨areaIndex (4,5,6),false,(159679/1000000)⟩, ⟨areaIndex (0,5,6),false,(159679/1000000)⟩, ⟨areaIndex (3,5,8),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[6, 4, 65, 58, 16],⟨areaIndex (0,3,7),true,(95793/1000000)⟩⟩, .regular ⟨.polynomial 12,[0, 35, 66, 41, 8],⟨areaIndex (0,7,9),true,(63583/500000)⟩⟩,
   .regular ⟨.polynomial 13,[67, 38, 0, 5, 26],⟨areaIndex (5,7,9),true,(106449/1000000)⟩⟩, .regular ⟨.polynomial 14,[72, 36, 67, 42, 11],⟨areaIndex (3,5,8),true,(17021/100000)⟩⟩,
   .regular ⟨.polynomial 15,[57, 37, 52, 43, 15],⟨areaIndex (2,8,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 16,[49, 3, 7, 4, 48, 70, 29],⟨areaIndex (3,5,9),true,(145331/500000)⟩⟩,
   .regular ⟨.polynomial 17,[74, 64, 9, 81, 71, 66, 30],⟨areaIndex (1,3,5),true,(308771/500000)⟩⟩, .regular ⟨.polynomial 18,[72, 59, 4, 79, 70, 61, 21],⟨areaIndex (0,7,9),true,(178913/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 60, 44, 63, 10, 62, 23],⟨areaIndex (5,7,9),true,(107251/1000000)⟩⟩, .regular ⟨.polynomial 20,[64, 45, 56, 14, 61, 12, 21],⟨areaIndex (2,4,7),true,(70461/500000)⟩⟩,
   .regular ⟨.polynomial 21,[86, 4, 72, 73, 85, 57, 41],⟨areaIndex (1,5,9),true,(158979/500000)⟩⟩, .regular ⟨.polynomial 22,[83, 2, 65, 74, 10, 58, 23],⟨areaIndex (0,2,7),true,(32523/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(32523/200000)⟩, ⟨areaIndex (1,5,9),true,(158979/500000)⟩, ⟨areaIndex (2,4,7),true,(70461/500000)⟩,
   ⟨areaIndex (5,7,9),true,(107251/1000000)⟩, ⟨areaIndex (0,7,9),true,(178913/1000000)⟩, ⟨areaIndex (1,3,5),true,(308771/500000)⟩,
   ⟨areaIndex (3,5,9),true,(145331/500000)⟩, ⟨areaIndex (2,8,9),true,(51063/500000)⟩, ⟨areaIndex (3,5,8),true,(17021/100000)⟩,
   ⟨areaIndex (5,7,9),true,(106449/1000000)⟩, ⟨areaIndex (0,7,9),true,(63583/500000)⟩, ⟨areaIndex (0,3,7),true,(95793/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[74, 3, 66, 1, 70, 59, 24],⟨areaIndex (1,2,7),true,(104949/1000000)⟩⟩, .regular ⟨.polynomial 24,[57, 5, 81, 53, 83, 49, 41],⟨areaIndex (5,7,9),true,(8079/62500)⟩⟩,
   .regular ⟨.polynomial 25,[13, 6, 54],⟨areaIndex (0,3,9),true,(183853/500000)⟩⟩, .regular ⟨.polynomial 26,[40, 80, 18],⟨areaIndex (0,4,7),true,(477103/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[82, 16, 51],⟨areaIndex (0,5,8),true,(294329/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 75, 71],⟨areaIndex (1,2,3),true,(290949/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[66, 64, 19],⟨areaIndex (2,5,7),true,(72203/250000)⟩⟩, .regular ⟨.polynomial 30,[67, 14, 52],⟨areaIndex (2,5,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 31,[25, 60, 56],⟨areaIndex (3,4,9),true,(322943/1000000)⟩⟩, .regular ⟨.polynomial 32,[25, 61, 7],⟨areaIndex (3,5,9),true,(397191/1000000)⟩⟩,
   .support 33 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (105741/100000)⟩ [87, 54] ⟨areaIndex (1,5,7),true,(116781/250000)⟩, .support 34 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [6, 55] ⟨areaIndex (1,5,8),true,(194873/1000000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(194873/1000000)⟩, ⟨areaIndex (1,5,7),true,(116781/250000)⟩, ⟨areaIndex (3,5,9),true,(397191/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(322943/1000000)⟩, ⟨areaIndex (2,5,9),true,(144063/500000)⟩, ⟨areaIndex (2,5,7),true,(72203/250000)⟩,
   ⟨areaIndex (1,2,3),true,(290949/1000000)⟩, ⟨areaIndex (0,5,8),true,(294329/1000000)⟩, ⟨areaIndex (0,4,7),true,(477103/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(183853/500000)⟩, ⟨areaIndex (5,7,9),true,(8079/62500)⟩, ⟨areaIndex (1,2,7),true,(104949/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[68],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 36,[76],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[57, 80, 25, 14, 94, 77, 70],⟨areaIndex (4,5,7),true,(134593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[54, 23, 10, 96, 12, 90],⟨areaIndex (0,8,9),true,(196297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[55, 24, 11, 97, 34, 86, 5],⟨areaIndex (1,7,8),true,(133037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[55, 69, 21, 28, 105, 11, 90],⟨areaIndex (1,2,7),true,(17249/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, true⟩,[55, 68, 96, 97, 60, 59],⟨areaIndex (0,2,6),false,(588907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[56, 69, 97, 98, 15, 96],⟨areaIndex (0,6,7),true,(315069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[55, 65, 4, 15, 102, 10],⟨areaIndex (3,5,8),true,(206157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[56, 66, 5, 16, 17, 6, 69],⟨areaIndex (4,7,8),true,(71431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[57, 67, 6, 17, 99, 20],⟨areaIndex (5,7,8),true,(116559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[57, 89, 93, 5, 56, 54],⟨areaIndex (1,4,7),false,(379297/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(379297/500000)⟩, ⟨areaIndex (5,7,8),true,(116559/1000000)⟩, ⟨areaIndex (4,7,8),true,(71431/500000)⟩,
   ⟨areaIndex (3,5,8),true,(206157/1000000)⟩, ⟨areaIndex (0,6,7),true,(315069/1000000)⟩, ⟨areaIndex (0,2,6),false,(588907/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(17249/125000)⟩, ⟨areaIndex (1,7,8),true,(133037/1000000)⟩, ⟨areaIndex (0,8,9),true,(196297/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(134593/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[58, 90, 94, 6, 56, 54],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[59, 91, 95, 7, 30, 92],⟨areaIndex (3,5,7),true,(87877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[2, 4, 9, 95, 111, 105, 6],⟨areaIndex (0,6,8),true,(3757/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[2, 4, 10, 15, 100, 19, 84],⟨areaIndex (2,8,9),true,(62161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[14, 45, 30, 94, 61, 59],⟨areaIndex (1,4,7),false,(756459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 3, 22, 95, 117, 116, 115],⟨areaIndex (0,1,7),true,(117917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[17, 4, 23, 96, 72, 70, 110],⟨areaIndex (0,4,7),false,(11157/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[18, 10, 91, 96, 119, 118, 117],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[57, 80, 84, 49, 99, 95, 24],⟨areaIndex (2,5,7),true,(336413/1000000)⟩⟩, .support 37 ⟨areaIndex (0,4,5), areaIndex (0,1,5), areaIndex (1,4,5), (1156/625)⟩ [113, 77] ⟨areaIndex (1,4,5),true,(28357/125000)⟩,
   .support 38 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (20164/15625)⟩ [111, 78] ⟨areaIndex (1,5,7),true,(508101/1000000)⟩, .regular ⟨.polynomial 39,[88, 12],⟨areaIndex (2,3,5),true,(716409/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(716409/1000000)⟩, ⟨areaIndex (1,5,7),true,(508101/1000000)⟩, ⟨areaIndex (1,4,5),true,(28357/125000)⟩,
   ⟨areaIndex (2,5,7),true,(336413/1000000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (0,4,7),false,(11157/15625)⟩,
   ⟨areaIndex (0,1,7),true,(117917/1000000)⟩, ⟨areaIndex (1,4,7),false,(756459/1000000)⟩, ⟨areaIndex (2,8,9),true,(62161/500000)⟩,
   ⟨areaIndex (0,6,8),true,(3757/31250)⟩, ⟨areaIndex (3,5,7),true,(87877/500000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[114, 9, 83],⟨areaIndex (0,5,8),true,(19139/62500)⟩⟩, .regular ⟨.polynomial 3,[24, 103, 4],⟨areaIndex (3,5,7),false,(477587/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[98, 10, 83],⟨areaIndex (2,5,9),true,(155161/500000)⟩⟩, .regular ⟨.polynomial 42,[13, 91, 37],⟨areaIndex (3,5,9),true,(199009/500000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 106, 110, 4, 74],⟨areaIndex (3,5,7),true,(178757/1000000)⟩⟩, .regular ⟨.polynomial 8,[121, 1, 116, 97, 80],⟨areaIndex (4,5,9),true,(199501/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[124, 87, 5, 2, 77],⟨areaIndex (3,5,8),true,(211813/1000000)⟩⟩, .regular ⟨.polynomial 44,[123, 88, 6, 1, 78],⟨areaIndex (4,5,8),true,(24723/250000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 3, 121, 114, 19],⟨areaIndex (0,3,7),true,(10331/100000)⟩⟩, .regular ⟨.polynomial 45,[0, 12, 122, 111, 7],⟨areaIndex (0,2,7),true,(207913/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[116, 13, 11, 112, 8],⟨areaIndex (1,2,7),true,(164451/1000000)⟩⟩, .regular ⟨.polynomial 17,[127, 117, 32, 134, 124, 119, 16],⟨areaIndex (1,3,5),true,(658813/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(658813/1000000)⟩, ⟨areaIndex (1,2,7),true,(164451/1000000)⟩, ⟨areaIndex (0,2,7),true,(207913/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(10331/100000)⟩, ⟨areaIndex (4,5,8),true,(24723/250000)⟩, ⟨areaIndex (3,5,8),true,(211813/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(199501/1000000)⟩, ⟨areaIndex (3,5,7),true,(178757/1000000)⟩, ⟨areaIndex (3,5,9),true,(199009/500000)⟩,
   ⟨areaIndex (2,5,9),true,(155161/500000)⟩, ⟨areaIndex (3,5,7),false,(477587/1000000)⟩, ⟨areaIndex (0,5,8),true,(19139/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[125, 112, 46, 132, 123, 114, 35],⟨areaIndex (0,7,9),true,(98479/500000)⟩⟩, .regular ⟨.polynomial 47,[105, 106, 112, 101, 13, 97, 35],⟨areaIndex (5,7,9),true,(140391/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[4, 5, 116],⟨areaIndex (0,2,3),true,(404223/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 2, 103],⟨areaIndex (0,3,9),true,(98317/250000)⟩⟩,
   .regular ⟨.polynomial 26,[89, 129, 37],⟨areaIndex (0,4,7),true,(241457/500000)⟩⟩, .regular ⟨.polynomial 28,[6, 123, 119],⟨areaIndex (1,2,3),true,(350451/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[116, 114, 10],⟨areaIndex (2,4,5),true,(71223/250000)⟩⟩, .support 34 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [18, 99] ⟨areaIndex (1,5,8),true,(50687/250000)⟩,
   .regular ⟨.polynomial 50,[2],⟨areaIndex (1,2,5),true,(350451/1000000)⟩⟩, .regular ⟨.polynomial 36,[2],⟨areaIndex (2,3,4),false,(178777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[101, 124, 13, 12, 138, 3, 114],⟨areaIndex (4,5,7),true,(13697/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[98, 16, 22, 140, 7, 134],⟨areaIndex (0,8,9),true,(2627/12500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(2627/12500)⟩, ⟨areaIndex (4,5,7),true,(13697/100000)⟩, ⟨areaIndex (2,3,4),false,(178777/250000)⟩,
   ⟨areaIndex (1,2,5),true,(350451/1000000)⟩, ⟨areaIndex (1,5,8),true,(50687/250000)⟩, ⟨areaIndex (2,4,5),true,(71223/250000)⟩,
   ⟨areaIndex (1,2,3),true,(350451/1000000)⟩, ⟨areaIndex (0,4,7),true,(241457/500000)⟩, ⟨areaIndex (0,3,9),true,(98317/250000)⟩,
   ⟨areaIndex (0,2,3),true,(404223/1000000)⟩, ⟨areaIndex (5,7,9),true,(140391/1000000)⟩, ⟨areaIndex (0,7,9),true,(98479/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[99, 17, 23, 141, 30, 130, 25],⟨areaIndex (1,7,8),true,(71429/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, false⟩,[100, 18, 24, 142, 141, 117],⟨areaIndex (4,5,8),true,(99501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[99, 112, 140, 141, 9, 139],⟨areaIndex (0,6,7),true,(39579/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[98, 108, 3, 26, 10, 4, 111],⟨areaIndex (4,7,8),true,(144699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[99, 109, 4, 27, 141, 14],⟨areaIndex (5,7,8),true,(122177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[99, 131, 135, 18, 17, 29],⟨areaIndex (3,5,7),true,(184287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[37, 2, 5, 135, 151, 145, 3],⟨areaIndex (0,6,8),true,(120493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[42, 2, 6, 11, 140, 28, 124],⟨areaIndex (2,8,9),true,(6523/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[55, 2, 35, 134, 156, 155, 154],⟨areaIndex (0,1,7),true,(15253/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[56, 3, 36, 135, 111, 109, 149],⟨areaIndex (0,4,7),false,(356997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[57, 4, 37, 136, 103, 101, 36],⟨areaIndex (1,4,7),false,(151057/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[96, 119, 123, 88, 35, 16, 32],⟨areaIndex (2,5,7),true,(69547/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(69547/200000)⟩, ⟨areaIndex (1,4,7),false,(151057/200000)⟩, ⟨areaIndex (0,4,7),false,(356997/500000)⟩,
   ⟨areaIndex (0,1,7),true,(15253/125000)⟩, ⟨areaIndex (2,8,9),true,(6523/50000)⟩, ⟨areaIndex (0,6,8),true,(120493/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(184287/1000000)⟩, ⟨areaIndex (5,7,8),true,(122177/1000000)⟩, ⟨areaIndex (4,7,8),true,(144699/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(39579/125000)⟩, ⟨areaIndex (4,5,8),true,(99501/1000000)⟩, ⟨areaIndex (1,7,8),true,(71429/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[96, 22, 124, 6, 18, 15, 145],⟨areaIndex (1,2,7),true,(83403/500000)⟩⟩, .regular ⟨.polynomial 39,[126, 8],⟨areaIndex (2,3,5),true,(722027/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[152, 7, 121],⟨areaIndex (0,5,8),true,(306493/1000000)⟩⟩, .regular ⟨.polynomial 51,[2, 145, 141],⟨areaIndex (1,2,3),true,(176403/500000)⟩⟩,
   .regular ⟨.polynomial 3,[63, 142, 4],⟨areaIndex (3,5,7),false,(93253/200000)⟩⟩, .regular ⟨.polynomial 52,[139, 137, 15],⟨areaIndex (2,4,5),true,(285501/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[138, 10, 123],⟨areaIndex (2,5,9),true,(15823/50000)⟩⟩, .regular ⟨.polynomial 42,[13, 131, 29],⟨areaIndex (3,5,9),true,(208839/500000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 8, 23, 146, 67],⟨areaIndex (1,2,7),true,(42799/250000)⟩⟩, .regular ⟨.polynomial 6,[33, 147, 151, 7, 115],⟨areaIndex (3,5,7),true,(2313/12500)⟩⟩,
   .regular ⟨.polynomial 8,[162, 2, 157, 138, 121],⟨areaIndex (4,5,9),true,(102867/500000)⟩⟩, .regular ⟨.polynomial 43,[165, 128, 8, 3, 118],⟨areaIndex (3,5,8),true,(218781/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(218781/1000000)⟩, ⟨areaIndex (4,5,9),true,(102867/500000)⟩, ⟨areaIndex (3,5,7),true,(2313/12500)⟩,
   ⟨areaIndex (1,2,7),true,(42799/250000)⟩, ⟨areaIndex (3,5,9),true,(208839/500000)⟩, ⟨areaIndex (2,5,9),true,(15823/50000)⟩,
   ⟨areaIndex (2,4,5),true,(285501/1000000)⟩, ⟨areaIndex (3,5,7),false,(93253/200000)⟩, ⟨areaIndex (1,2,3),true,(176403/500000)⟩,
   ⟨areaIndex (0,5,8),true,(306493/1000000)⟩, ⟨areaIndex (2,3,5),true,(722027/1000000)⟩, ⟨areaIndex (1,2,7),true,(83403/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 44,[164, 129, 9, 1, 119],⟨areaIndex (4,5,8),true,(25281/250000)⟩⟩, .regular ⟨.polynomial 11,[16, 3, 162, 155, 60],⟨areaIndex (0,3,7),true,(105121/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 14, 163, 152, 9],⟨areaIndex (0,2,7),true,(216821/1000000)⟩⟩, .regular ⟨.polynomial 17,[167, 157, 28, 174, 164, 159, 17],⟨areaIndex (1,3,5),true,(659433/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[165, 152, 38, 37, 163, 154, 75],⟨areaIndex (0,7,9),true,(204887/1000000)⟩⟩, .regular ⟨.polynomial 20,[15, 137, 10, 106, 153, 30, 113],⟨areaIndex (2,4,7),true,(473/3125)⟩⟩,
   .regular ⟨.polynomial 47,[146, 147, 12, 142, 16, 138, 32],⟨areaIndex (5,7,9),true,(143123/1000000)⟩⟩, .regular ⟨.polynomial 48,[4, 5, 157],⟨areaIndex (0,2,3),true,(207471/500000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 3, 144],⟨areaIndex (0,3,9),true,(6297/15625)⟩⟩, .regular ⟨.polynomial 26,[130, 170, 34],⟨areaIndex (0,4,7),true,(485291/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 164, 160],⟨areaIndex (1,2,3),true,(89299/250000)⟩⟩, .regular ⟨.polynomial 49,[157, 155, 10],⟨areaIndex (2,4,5),true,(71781/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(71781/250000)⟩, ⟨areaIndex (1,2,3),true,(89299/250000)⟩, ⟨areaIndex (0,4,7),true,(485291/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(6297/15625)⟩, ⟨areaIndex (0,2,3),true,(207471/500000)⟩, ⟨areaIndex (5,7,9),true,(143123/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(473/3125)⟩, ⟨areaIndex (0,7,9),true,(204887/1000000)⟩, ⟨areaIndex (1,3,5),true,(659433/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(216821/1000000)⟩, ⟨areaIndex (0,3,7),true,(105121/1000000)⟩, ⟨areaIndex (4,5,8),true,(25281/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 32,[14, 148, 5],⟨areaIndex (3,5,9),true,(421163/1000000)⟩⟩, .support 34 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [22, 141] ⟨areaIndex (1,5,8),true,(202927/1000000)⟩,
   .regular ⟨.polynomial 50,[3],⟨areaIndex (1,2,5),true,(89299/250000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (2,3,4),false,(178219/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[143, 166, 14, 13, 180, 4, 156],⟨areaIndex (4,5,7),true,(6883/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[140, 17, 26, 182, 8, 176],⟨areaIndex (0,8,9),true,(26709/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[141, 18, 27, 183, 33, 172, 67],⟨areaIndex (1,7,8),true,(36019/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, false⟩,[142, 19, 28, 184, 183, 159],⟨areaIndex (4,5,8),true,(50869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[141, 154, 182, 183, 10, 181],⟨areaIndex (0,6,7),true,(39659/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[140, 150, 3, 30, 187, 8],⟨areaIndex (3,5,8),true,(109997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[141, 151, 4, 31, 12, 5, 154],⟨areaIndex (4,7,8),true,(145293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[142, 152, 5, 32, 184, 16],⟨areaIndex (5,7,8),true,(123171/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(123171/1000000)⟩, ⟨areaIndex (4,7,8),true,(145293/1000000)⟩, ⟨areaIndex (3,5,8),true,(109997/500000)⟩,
   ⟨areaIndex (0,6,7),true,(39659/125000)⟩, ⟨areaIndex (4,5,8),true,(50869/500000)⟩, ⟨areaIndex (1,7,8),true,(36019/250000)⟩,
   ⟨areaIndex (0,8,9),true,(26709/125000)⟩, ⟨areaIndex (4,5,7),true,(6883/50000)⟩, ⟨areaIndex (2,3,4),false,(178219/250000)⟩,
   ⟨areaIndex (1,2,5),true,(89299/250000)⟩, ⟨areaIndex (1,5,8),true,(202927/1000000)⟩, ⟨areaIndex (3,5,9),true,(421163/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[142, 174, 178, 27, 20, 34],⟨areaIndex (3,5,7),true,(185123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[38, 2, 6, 178, 194, 188, 4],⟨areaIndex (0,6,8),true,(24123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[85, 2, 7, 12, 183, 31, 167],⟨areaIndex (2,8,9),true,(131847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[11, 128, 21, 177, 144, 142],⟨areaIndex (1,4,7),false,(94361/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[99, 3, 40, 178, 200, 199, 198],⟨areaIndex (0,1,7),true,(123/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[100, 4, 41, 179, 155, 153, 193],⟨areaIndex (0,4,7),false,(713989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[101, 5, 42, 180, 19, 15],⟨areaIndex (1,2,7),true,(17357/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[140, 163, 167, 132, 41, 19, 36],⟨areaIndex (2,5,7),true,(43899/125000)⟩⟩,
   .regular ⟨.polynomial 39,[169, 8],⟨areaIndex (2,3,5),true,(723021/1000000)⟩⟩, .regular ⟨.polynomial 40,[195, 7, 164],⟨areaIndex (0,5,8),true,(61323/200000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 188, 184],⟨areaIndex (1,2,3),true,(35957/100000)⟩⟩, .regular ⟨.polynomial 3,[106, 185, 3],⟨areaIndex (3,5,7),false,(57851/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(57851/125000)⟩, ⟨areaIndex (1,2,3),true,(35957/100000)⟩, ⟨areaIndex (0,5,8),true,(61323/200000)⟩,
   ⟨areaIndex (2,3,5),true,(723021/1000000)⟩, ⟨areaIndex (2,5,7),true,(43899/125000)⟩, ⟨areaIndex (1,2,7),true,(17357/100000)⟩,
   ⟨areaIndex (0,4,7),false,(713989/1000000)⟩, ⟨areaIndex (0,1,7),true,(123/1000)⟩, ⟨areaIndex (1,4,7),false,(94361/125000)⟩,
   ⟨areaIndex (2,8,9),true,(131847/1000000)⟩, ⟨areaIndex (0,6,8),true,(24123/200000)⟩, ⟨areaIndex (3,5,7),true,(185123/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 52,[182, 180, 16],⟨areaIndex (2,4,5),true,(143869/500000)⟩⟩, .regular ⟨.polynomial 41,[181, 10, 166],⟨areaIndex (2,5,9),true,(317847/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 174, 31],⟨areaIndex (3,5,9),true,(210623/500000)⟩⟩, .regular ⟨.polynomial 53,[4, 7, 24, 189, 110],⟨areaIndex (1,2,7),true,(175851/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 190, 194, 7, 158],⟨areaIndex (3,5,7),true,(23157/125000)⟩⟩, .regular ⟨.polynomial 54,[205, 19, 7, 181, 164],⟨areaIndex (4,5,8),true,(20427/200000)⟩⟩,
   .regular ⟨.polynomial 43,[208, 171, 8, 3, 161],⟨areaIndex (3,5,8),true,(110041/500000)⟩⟩, .regular ⟨.polynomial 11,[14, 2, 204, 197, 102],⟨areaIndex (0,3,7),true,(105371/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 12, 205, 194, 8],⟨areaIndex (0,2,7),true,(43883/200000)⟩⟩, .regular ⟨.polynomial 17,[209, 199, 28, 216, 206, 201, 15],⟨areaIndex (1,3,5),true,(659603/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[207, 194, 39, 38, 205, 196, 117],⟨areaIndex (0,7,9),true,(51949/250000)⟩⟩, .regular ⟨.polynomial 20,[14, 179, 9, 148, 195, 30, 155],⟨areaIndex (2,4,7),true,(75893/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(75893/500000)⟩, ⟨areaIndex (0,7,9),true,(51949/250000)⟩, ⟨areaIndex (1,3,5),true,(659603/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(43883/200000)⟩, ⟨areaIndex (0,3,7),true,(105371/1000000)⟩, ⟨areaIndex (3,5,8),true,(110041/500000)⟩,
   ⟨areaIndex (4,5,8),true,(20427/200000)⟩, ⟨areaIndex (3,5,7),true,(23157/125000)⟩, ⟨areaIndex (1,2,7),true,(175851/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(210623/500000)⟩, ⟨areaIndex (2,5,9),true,(317847/1000000)⟩, ⟨areaIndex (2,4,5),true,(143869/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 47,[188, 189, 11, 184, 15, 180, 32],⟨areaIndex (5,7,9),true,(143993/1000000)⟩⟩, .regular ⟨.polynomial 48,[4, 5, 199],⟨areaIndex (0,2,3),true,(208893/500000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 3, 186],⟨areaIndex (0,3,9),true,(406167/1000000)⟩⟩, .regular ⟨.polynomial 26,[172, 212, 34],⟨areaIndex (0,4,7),true,(485981/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 206, 202],⟨areaIndex (1,2,3),true,(361851/1000000)⟩⟩, .regular ⟨.polynomial 49,[199, 197, 11],⟨areaIndex (2,4,5),true,(57627/200000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 190, 5],⟨areaIndex (3,5,9),true,(422249/1000000)⟩⟩, .support 34 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [21, 183] ⟨areaIndex (1,5,8),true,(203007/1000000)⟩,
   .regular ⟨.polynomial 50,[3],⟨areaIndex (1,2,5),true,(361851/1000000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (2,3,4),false,(142373/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[185, 208, 14, 13, 222, 4, 198],⟨areaIndex (4,5,7),true,(34461/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[182, 16, 25, 224, 8, 218],⟨areaIndex (0,8,9),true,(53707/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(53707/250000)⟩, ⟨areaIndex (4,5,7),true,(34461/250000)⟩, ⟨areaIndex (2,3,4),false,(142373/200000)⟩,
   ⟨areaIndex (1,2,5),true,(361851/1000000)⟩, ⟨areaIndex (1,5,8),true,(203007/1000000)⟩, ⟨areaIndex (3,5,9),true,(422249/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(57627/200000)⟩, ⟨areaIndex (1,2,3),true,(361851/1000000)⟩, ⟨areaIndex (0,4,7),true,(485981/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(406167/1000000)⟩, ⟨areaIndex (0,2,3),true,(208893/500000)⟩, ⟨areaIndex (5,7,9),true,(143993/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[183, 17, 26, 225, 31, 214, 109],⟨areaIndex (1,7,8),true,(144363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, false⟩,[184, 18, 27, 226, 225, 201],⟨areaIndex (4,5,8),true,(102163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[183, 196, 224, 225, 10, 223],⟨areaIndex (0,6,7),true,(317457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[182, 192, 3, 29, 229, 8],⟨areaIndex (3,5,8),true,(220431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[183, 193, 4, 30, 12, 5, 196],⟨areaIndex (4,7,8),true,(14547/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[184, 194, 5, 31, 226, 16],⟨areaIndex (5,7,8),true,(61747/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[184, 216, 220, 26, 20, 33],⟨areaIndex (3,5,7),true,(185279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[39, 2, 6, 220, 236, 230, 4],⟨areaIndex (0,6,8),true,(30163/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[127, 2, 7, 12, 225, 30, 209],⟨areaIndex (2,8,9),true,(66083/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[11, 170, 21, 219, 186, 184],⟨areaIndex (1,4,7),false,(75469/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[141, 3, 38, 220, 242, 241, 240],⟨areaIndex (0,1,7),true,(123299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[142, 4, 39, 221, 197, 195, 235],⟨areaIndex (0,4,7),false,(178497/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(178497/250000)⟩, ⟨areaIndex (0,1,7),true,(123299/1000000)⟩, ⟨areaIndex (1,4,7),false,(75469/100000)⟩,
   ⟨areaIndex (2,8,9),true,(66083/500000)⟩, ⟨areaIndex (0,6,8),true,(30163/250000)⟩, ⟨areaIndex (3,5,7),true,(185279/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(61747/500000)⟩, ⟨areaIndex (4,7,8),true,(14547/100000)⟩, ⟨areaIndex (3,5,8),true,(220431/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(317457/1000000)⟩, ⟨areaIndex (4,5,8),true,(102163/1000000)⟩, ⟨areaIndex (1,7,8),true,(144363/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[143, 5, 40, 222, 19, 15],⟨areaIndex (1,2,7),true,(44303/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[182, 205, 209, 174, 40, 19, 35],⟨areaIndex (2,5,7),true,(14091/40000)⟩⟩,
   .regular ⟨.polynomial 39,[211, 8],⟨areaIndex (2,3,5),true,(45209/62500)⟩⟩, .regular ⟨.polynomial 40,[237, 7, 206],⟨areaIndex (0,5,8),true,(76663/250000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 230, 226],⟨areaIndex (1,2,3),true,(90803/250000)⟩⟩, .regular ⟨.polynomial 3,[148, 227, 3],⟨areaIndex (3,5,7),false,(18469/40000)⟩⟩,
   .regular ⟨.polynomial 52,[224, 222, 16],⟨areaIndex (2,4,5),true,(288163/1000000)⟩⟩, .regular ⟨.polynomial 41,[223, 10, 208],⟨areaIndex (2,5,9),true,(159083/500000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 216, 31],⟨areaIndex (3,5,9),true,(6598/15625)⟩⟩, .regular ⟨.polynomial 53,[4, 7, 24, 231, 152],⟨areaIndex (1,2,7),true,(44543/250000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 232, 236, 7, 200],⟨areaIndex (3,5,7),true,(92661/500000)⟩⟩, .regular ⟨.polynomial 54,[247, 19, 7, 223, 206],⟨areaIndex (4,5,8),true,(51139/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(51139/500000)⟩, ⟨areaIndex (3,5,7),true,(92661/500000)⟩, ⟨areaIndex (1,2,7),true,(44543/250000)⟩,
   ⟨areaIndex (3,5,9),true,(6598/15625)⟩, ⟨areaIndex (2,5,9),true,(159083/500000)⟩, ⟨areaIndex (2,4,5),true,(288163/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(18469/40000)⟩, ⟨areaIndex (1,2,3),true,(90803/250000)⟩, ⟨areaIndex (0,5,8),true,(76663/250000)⟩,
   ⟨areaIndex (2,3,5),true,(45209/62500)⟩, ⟨areaIndex (2,5,7),true,(14091/40000)⟩, ⟨areaIndex (1,2,7),true,(44303/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 43,[250, 213, 8, 3, 203],⟨areaIndex (3,5,8),true,(220457/1000000)⟩⟩, .regular ⟨.polynomial 11,[14, 2, 246, 239, 144],⟨areaIndex (0,3,7),true,(13181/125000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 12, 247, 236, 8],⟨areaIndex (0,2,7),true,(55059/250000)⟩⟩, .regular ⟨.polynomial 17,[251, 241, 28, 258, 248, 243, 15],⟨areaIndex (1,3,5),true,(10307/15625)⟩⟩,
   .regular ⟨.polynomial 18,[249, 236, 39, 38, 247, 238, 159],⟨areaIndex (0,7,9),true,(104323/500000)⟩⟩, .regular ⟨.polynomial 20,[14, 221, 9, 190, 237, 30, 197],⟨areaIndex (2,4,7),true,(151897/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[230, 231, 11, 226, 15, 222, 32],⟨areaIndex (5,7,9),true,(28859/200000)⟩⟩, .regular ⟨.polynomial 48,[4, 5, 241],⟨areaIndex (0,2,3),true,(104671/250000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 3, 228],⟨areaIndex (0,3,9),true,(203547/500000)⟩⟩, .regular ⟨.polynomial 26,[214, 254, 34],⟨areaIndex (0,4,7),true,(97233/200000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 248, 244],⟨areaIndex (1,2,3),true,(91043/250000)⟩⟩, .regular ⟨.polynomial 49,[241, 239, 11],⟨areaIndex (2,4,5),true,(144139/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(144139/500000)⟩, ⟨areaIndex (1,2,3),true,(91043/250000)⟩, ⟨areaIndex (0,4,7),true,(97233/200000)⟩,
   ⟨areaIndex (0,3,9),true,(203547/500000)⟩, ⟨areaIndex (0,2,3),true,(104671/250000)⟩, ⟨areaIndex (5,7,9),true,(28859/200000)⟩,
   ⟨areaIndex (2,4,7),true,(151897/1000000)⟩, ⟨areaIndex (0,7,9),true,(104323/500000)⟩, ⟨areaIndex (1,3,5),true,(10307/15625)⟩,
   ⟨areaIndex (0,2,7),true,(55059/250000)⟩, ⟨areaIndex (0,3,7),true,(13181/125000)⟩, ⟨areaIndex (3,5,8),true,(220457/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 32,[13, 232, 5],⟨areaIndex (3,5,9),true,(422617/1000000)⟩⟩, .support 34 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [21, 225] ⟨areaIndex (1,5,8),true,(25379/125000)⟩,
   .regular ⟨.polynomial 50,[3],⟨areaIndex (1,2,5),true,(91043/250000)⟩⟩, .regular ⟨.polynomial 36,[3],⟨areaIndex (2,3,4),false,(355861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[227, 250, 14, 13, 264, 4, 240],⟨areaIndex (4,5,7),true,(137879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[224, 16, 25, 266, 8, 260],⟨areaIndex (0,8,9),true,(3362/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[225, 17, 26, 267, 31, 256, 151],⟨areaIndex (1,7,8),true,(144451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, false⟩,[226, 18, 27, 268, 267, 243],⟨areaIndex (4,5,8),true,(51143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[225, 238, 266, 267, 10, 265],⟨areaIndex (0,6,7),true,(317507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[224, 234, 3, 29, 271, 8],⟨areaIndex (3,5,8),true,(220577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[225, 235, 4, 30, 12, 5, 238],⟨areaIndex (4,7,8),true,(29103/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[226, 236, 5, 31, 268, 16],⟨areaIndex (5,7,8),true,(61803/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(61803/500000)⟩, ⟨areaIndex (4,7,8),true,(29103/200000)⟩, ⟨areaIndex (3,5,8),true,(220577/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(317507/1000000)⟩, ⟨areaIndex (4,5,8),true,(51143/500000)⟩, ⟨areaIndex (1,7,8),true,(144451/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(3362/15625)⟩, ⟨areaIndex (4,5,7),true,(137879/1000000)⟩, ⟨areaIndex (2,3,4),false,(355861/500000)⟩,
   ⟨areaIndex (1,2,5),true,(91043/250000)⟩, ⟨areaIndex (1,5,8),true,(25379/125000)⟩, ⟨areaIndex (3,5,9),true,(422617/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[226, 258, 262, 26, 20, 33],⟨areaIndex (3,5,7),true,(11583/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[39, 2, 6, 262, 278, 272, 4],⟨areaIndex (0,6,8),true,(24133/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[169, 2, 7, 12, 267, 30, 251],⟨areaIndex (2,8,9),true,(26449/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[11, 212, 21, 261, 228, 226],⟨areaIndex (1,4,7),false,(377331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[183, 3, 38, 262, 284, 283, 282],⟨areaIndex (0,1,7),true,(1928/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,4, false⟩,[184, 4, 39, 263, 239, 237, 277],⟨areaIndex (0,4,7),false,(713987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[185, 5, 40, 264, 19, 15],⟨areaIndex (1,2,7),true,(178783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[224, 247, 251, 216, 40, 19, 35],⟨areaIndex (2,5,7),true,(88119/250000)⟩⟩,
   .regular ⟨.polynomial 39,[253, 8],⟨areaIndex (2,3,5),true,(11304/15625)⟩⟩, .regular ⟨.polynomial 40,[279, 7, 248],⟨areaIndex (0,5,8),true,(61333/200000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 272, 268],⟨areaIndex (1,2,3),true,(364783/1000000)⟩⟩, .regular ⟨.polynomial 3,[190, 269, 3],⟨areaIndex (3,5,7),false,(115381/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(115381/250000)⟩, ⟨areaIndex (1,2,3),true,(364783/1000000)⟩, ⟨areaIndex (0,5,8),true,(61333/200000)⟩,
   ⟨areaIndex (2,3,5),true,(11304/15625)⟩, ⟨areaIndex (2,5,7),true,(88119/250000)⟩, ⟨areaIndex (1,2,7),true,(178783/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(713987/1000000)⟩, ⟨areaIndex (0,1,7),true,(1928/15625)⟩, ⟨areaIndex (1,4,7),false,(377331/500000)⟩,
   ⟨areaIndex (2,8,9),true,(26449/200000)⟩, ⟨areaIndex (0,6,8),true,(24133/200000)⟩, ⟨areaIndex (3,5,7),true,(11583/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 52,[266, 264, 16],⟨areaIndex (2,4,5),true,(144143/500000)⟩⟩, .regular ⟨.polynomial 41,[265, 10, 250],⟨areaIndex (2,5,9),true,(63649/200000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 258, 31],⟨areaIndex (3,5,9),true,(422623/1000000)⟩⟩, .regular ⟨.polynomial 53,[4, 7, 24, 273, 194],⟨areaIndex (1,2,7),true,(179101/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 274, 278, 7, 242],⟨areaIndex (3,5,7),true,(185343/1000000)⟩⟩, .regular ⟨.polynomial 54,[289, 19, 7, 265, 248],⟨areaIndex (4,5,8),true,(4093/40000)⟩⟩,
   .regular ⟨.polynomial 43,[292, 255, 8, 3, 245],⟨areaIndex (3,5,8),true,(44117/200000)⟩⟩, .regular ⟨.polynomial 11,[14, 2, 288, 281, 186],⟨areaIndex (0,3,7),true,(1648/15625)⟩⟩,
   .regular ⟨.polynomial 45,[0, 12, 289, 278, 8],⟨areaIndex (0,2,7),true,(55099/250000)⟩⟩, .regular ⟨.polynomial 55,[10, 11, 12, 181, 30, 294, 243],⟨areaIndex (0,2,8),true,(3453/15625)⟩⟩,
   .regular ⟨.polynomial 17,[294, 284, 29, 301, 291, 286, 16],⟨areaIndex (1,3,5),true,(659657/1000000)⟩⟩, .regular ⟨.polynomial 18,[292, 279, 40, 39, 290, 281, 202],⟨areaIndex (0,7,9),true,(6529/31250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(6529/31250)⟩, ⟨areaIndex (1,3,5),true,(659657/1000000)⟩, ⟨areaIndex (0,2,8),true,(3453/15625)⟩,
   ⟨areaIndex (0,2,7),true,(55099/250000)⟩, ⟨areaIndex (0,3,7),true,(1648/15625)⟩, ⟨areaIndex (3,5,8),true,(44117/200000)⟩,
   ⟨areaIndex (4,5,8),true,(4093/40000)⟩, ⟨areaIndex (3,5,7),true,(185343/1000000)⟩, ⟨areaIndex (1,2,7),true,(179101/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(422623/1000000)⟩, ⟨areaIndex (2,5,9),true,(63649/200000)⟩, ⟨areaIndex (2,4,5),true,(144143/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 20,[15, 264, 10, 233, 280, 31, 240],⟨areaIndex (2,4,7),true,(151927/1000000)⟩⟩, .regular ⟨.polynomial 47,[273, 274, 12, 269, 16, 265, 33],⟨areaIndex (5,7,9),true,(28871/200000)⟩⟩,
   .regular ⟨.polynomial 48,[5, 6, 284],⟨areaIndex (0,2,3),true,(104717/250000)⟩⟩, .regular ⟨.polynomial 25,[7, 3, 271],⟨areaIndex (0,3,9),true,(2037/5000)⟩⟩,
   .regular ⟨.polynomial 26,[257, 297, 35],⟨areaIndex (0,4,7),true,(2431/5000)⟩⟩, .regular ⟨.polynomial 28,[13, 291, 287],⟨areaIndex (1,2,3),true,(365101/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[284, 282, 12],⟨areaIndex (2,4,5),true,(11533/40000)⟩⟩, .regular ⟨.polynomial 32,[14, 275, 5],⟨areaIndex (3,5,9),true,(211349/500000)⟩⟩,
   .support 34 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [22, 268] ⟨areaIndex (1,5,8),true,(1269/6250)⟩, .regular ⟨.polynomial 50,[3],⟨areaIndex (1,2,5),true,(365101/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3],⟨areaIndex (2,3,4),false,(28467/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[270, 293, 15, 14, 307, 4, 283],⟨areaIndex (4,5,7),true,(137891/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(137891/1000000)⟩, ⟨areaIndex (2,3,4),false,(28467/40000)⟩, ⟨areaIndex (1,2,5),true,(365101/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(1269/6250)⟩, ⟨areaIndex (3,5,9),true,(211349/500000)⟩, ⟨areaIndex (2,4,5),true,(11533/40000)⟩,
   ⟨areaIndex (1,2,3),true,(365101/1000000)⟩, ⟨areaIndex (0,4,7),true,(2431/5000)⟩, ⟨areaIndex (0,3,9),true,(2037/5000)⟩,
   ⟨areaIndex (0,2,3),true,(104717/250000)⟩, ⟨areaIndex (5,7,9),true,(28871/200000)⟩, ⟨areaIndex (2,4,7),true,(151927/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[267, 17, 26, 309, 8, 303],⟨areaIndex (0,8,9),true,(215281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[268, 18, 27, 310, 32, 299, 194],⟨areaIndex (1,7,8),true,(72239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, false⟩,[269, 19, 28, 311, 310, 286],⟨areaIndex (4,5,8),true,(12791/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[268, 281, 309, 310, 10, 308],⟨areaIndex (0,6,7),true,(79379/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[267, 277, 3, 30, 314, 8],⟨areaIndex (3,5,8),true,(220611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[268, 278, 4, 31, 12, 5, 281],⟨areaIndex (4,7,8),true,(145527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[269, 279, 5, 32, 311, 16],⟨areaIndex (5,7,8),true,(123629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[269, 301, 305, 27, 203, 21, 316],⟨areaIndex (0,7,8),true,(55613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[270, 302, 306, 28, 21, 35],⟨areaIndex (3,5,7),true,(37069/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[41, 3, 7, 306, 322, 316, 5],⟨areaIndex (0,6,8),true,(120667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[213, 3, 8, 13, 311, 32, 295],⟨areaIndex (2,8,9),true,(66133/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[12, 256, 22, 305, 272, 270],⟨areaIndex (1,4,7),false,(188663/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(188663/250000)⟩, ⟨areaIndex (2,8,9),true,(66133/500000)⟩, ⟨areaIndex (0,6,8),true,(120667/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(37069/200000)⟩, ⟨areaIndex (0,7,8),true,(55613/500000)⟩, ⟨areaIndex (5,7,8),true,(123629/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(145527/1000000)⟩, ⟨areaIndex (3,5,8),true,(220611/1000000)⟩, ⟨areaIndex (0,6,7),true,(79379/250000)⟩,
   ⟨areaIndex (4,5,8),true,(12791/125000)⟩, ⟨areaIndex (1,7,8),true,(72239/500000)⟩, ⟨areaIndex (0,8,9),true,(215281/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[227, 3, 40, 306, 328, 327, 326],⟨areaIndex (0,1,7),true,(123409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[228, 4, 41, 307, 282, 280],⟨areaIndex (0,5,7),false,(768593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[229, 5, 42, 308, 20, 16],⟨areaIndex (1,2,7),true,(4483/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[268, 291, 295, 260, 42, 20, 37],⟨areaIndex (2,5,7),true,(352539/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[297, 9],⟨areaIndex (2,3,5),true,(723479/1000000)⟩⟩, .regular ⟨.polynomial 56,[3, 9, 10],⟨areaIndex (0,5,8),false,(266869/500000)⟩⟩,
   .regular ⟨.polynomial 40,[324, 8, 293],⟨areaIndex (0,5,8),true,(306667/1000000)⟩⟩, .regular ⟨.polynomial 51,[4, 317, 313],⟨areaIndex (1,2,3),true,(9133/25000)⟩⟩,
   .regular ⟨.polynomial 3,[235, 314, 4],⟨areaIndex (3,5,7),false,(461461/1000000)⟩⟩, .regular ⟨.polynomial 52,[311, 309, 18],⟨areaIndex (2,4,5),true,(36041/125000)⟩⟩,
   .regular ⟨.polynomial 41,[310, 11, 295],⟨areaIndex (2,5,9),true,(159133/500000)⟩⟩, .regular ⟨.polynomial 42,[14, 303, 33],⟨areaIndex (3,5,9),true,(4227/10000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(4227/10000)⟩, ⟨areaIndex (2,5,9),true,(159133/500000)⟩, ⟨areaIndex (2,4,5),true,(36041/125000)⟩,
   ⟨areaIndex (3,5,7),false,(461461/1000000)⟩, ⟨areaIndex (1,2,3),true,(9133/25000)⟩, ⟨areaIndex (0,5,8),true,(306667/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(266869/500000)⟩, ⟨areaIndex (2,3,5),true,(723479/1000000)⟩, ⟨areaIndex (2,5,7),true,(352539/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(4483/25000)⟩, ⟨areaIndex (0,5,7),false,(768593/1000000)⟩, ⟨areaIndex (0,1,7),true,(123409/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 53,[4, 8, 26, 318, 239],⟨areaIndex (1,2,7),true,(179431/1000000)⟩⟩, .regular ⟨.polynomial 6,[38, 319, 323, 8, 287],⟨areaIndex (3,5,7),true,(46337/250000)⟩⟩,
   .regular ⟨.polynomial 54,[334, 21, 7, 310, 293],⟨areaIndex (4,5,8),true,(1599/15625)⟩⟩, .regular ⟨.polynomial 43,[337, 300, 8, 3, 290],⟨areaIndex (3,5,8),true,(220613/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[334, 21, 333, 303, 10],⟨areaIndex (5,6,7),true,(28493/200000)⟩⟩, .regular ⟨.polynomial 11,[16, 3, 334, 327, 232],⟨areaIndex (0,3,7),true,(26369/250000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 14, 335, 324, 9],⟨areaIndex (0,2,7),true,(55111/250000)⟩⟩, .regular ⟨.polynomial 17,[339, 329, 31, 346, 336, 331, 61],⟨areaIndex (1,3,5),true,(32983/50000)⟩⟩,
   .regular ⟨.polynomial 18,[337, 324, 42, 41, 335, 326, 247],⟨areaIndex (0,7,9),true,(41797/200000)⟩⟩, .regular ⟨.polynomial 47,[317, 318, 11, 313, 16, 309, 34],⟨areaIndex (5,7,9),true,(144373/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[3, 4, 328],⟨areaIndex (0,2,3),true,(10473/25000)⟩⟩, .regular ⟨.polynomial 25,[5, 2, 315],⟨areaIndex (0,3,9),true,(407461/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(407461/1000000)⟩, ⟨areaIndex (0,2,3),true,(10473/25000)⟩, ⟨areaIndex (5,7,9),true,(144373/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(41797/200000)⟩, ⟨areaIndex (1,3,5),true,(32983/50000)⟩, ⟨areaIndex (0,2,7),true,(55111/250000)⟩,
   ⟨areaIndex (0,3,7),true,(26369/250000)⟩, ⟨areaIndex (5,6,7),true,(28493/200000)⟩, ⟨areaIndex (3,5,8),true,(220613/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(1599/15625)⟩, ⟨areaIndex (3,5,7),true,(46337/250000)⟩, ⟨areaIndex (1,2,7),true,(179431/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 26,[301, 341, 36],⟨areaIndex (0,4,7),true,(121553/250000)⟩⟩, .regular ⟨.polynomial 28,[12, 335, 331],⟨areaIndex (1,2,3),true,(365431/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[328, 326, 11],⟨areaIndex (2,4,5),true,(18021/62500)⟩⟩, .regular ⟨.polynomial 32,[13, 319, 5],⟨areaIndex (3,5,9),true,(422721/1000000)⟩⟩,
   .support 34 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [21, 312] ⟨areaIndex (1,5,8),true,(101521/500000)⟩, .regular ⟨.polynomial 50,[3],⟨areaIndex (1,2,5),true,(365431/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3],⟨areaIndex (2,3,4),false,(44479/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[314, 337, 13, 12, 351, 4, 327],⟨areaIndex (4,5,7),true,(137893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[311, 16, 25, 353, 8, 347],⟨areaIndex (0,8,9),true,(215303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[312, 17, 26, 354, 32, 343, 238],⟨areaIndex (1,7,8),true,(36121/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, false⟩,[313, 18, 27, 355, 354, 330],⟨areaIndex (4,5,8),true,(102337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[312, 325, 353, 354, 10, 352],⟨areaIndex (0,6,7),true,(317519/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(317519/1000000)⟩, ⟨areaIndex (4,5,8),true,(102337/1000000)⟩, ⟨areaIndex (1,7,8),true,(36121/250000)⟩,
   ⟨areaIndex (0,8,9),true,(215303/1000000)⟩, ⟨areaIndex (4,5,7),true,(137893/1000000)⟩, ⟨areaIndex (2,3,4),false,(44479/62500)⟩,
   ⟨areaIndex (1,2,5),true,(365431/1000000)⟩, ⟨areaIndex (1,5,8),true,(101521/500000)⟩, ⟨areaIndex (3,5,9),true,(422721/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(18021/62500)⟩, ⟨areaIndex (1,2,3),true,(365431/1000000)⟩, ⟨areaIndex (0,4,7),true,(121553/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 6,0,3, true⟩,[34, 19, 0, 354, 315, 18],⟨areaIndex (0,3,6),false,(597737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[312, 322, 4, 30, 359, 9],⟨areaIndex (3,5,8),true,(11031/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[313, 323, 5, 31, 13, 6, 326],⟨areaIndex (4,7,8),true,(14553/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[314, 324, 6, 32, 356, 17],⟨areaIndex (5,7,8),true,(24727/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[40, 1, 6, 349, 365, 359, 4],⟨areaIndex (0,6,8),true,(30167/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[256, 1, 7, 12, 354, 30, 338],⟨areaIndex (2,8,9),true,(8267/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[269, 28, 38, 348, 370, 369, 368],⟨areaIndex (0,1,7),true,(24683/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,6, false⟩,[270, 29, 39, 349, 264, 6, 361],⟨areaIndex (0,6,7),false,(131277/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[271, 30, 40, 350, 18, 14],⟨areaIndex (1,2,7),true,(44877/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[310, 333, 337, 302, 40, 18, 34],⟨areaIndex (2,5,7),true,(352553/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[339, 6],⟨areaIndex (2,3,5),true,(144697/200000)⟩⟩, .regular ⟨.polynomial 40,[365, 6, 334],⟨areaIndex (0,5,8),true,(76667/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(76667/250000)⟩, ⟨areaIndex (2,3,5),true,(144697/200000)⟩, ⟨areaIndex (2,5,7),true,(352553/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(44877/250000)⟩, ⟨areaIndex (0,6,7),false,(131277/250000)⟩, ⟨areaIndex (0,1,7),true,(24683/200000)⟩,
   ⟨areaIndex (2,8,9),true,(8267/62500)⟩, ⟨areaIndex (0,6,8),true,(30167/250000)⟩, ⟨areaIndex (5,7,8),true,(24727/200000)⟩,
   ⟨areaIndex (4,7,8),true,(14553/100000)⟩, ⟨areaIndex (3,5,8),true,(11031/50000)⟩, ⟨areaIndex (0,3,6),false,(597737/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 51,[3, 358, 354],⟨areaIndex (1,2,3),true,(91377/250000)⟩⟩, .regular ⟨.polynomial 3,[276, 355, 3],⟨areaIndex (3,5,7),false,(461447/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[352, 350, 15],⟨areaIndex (2,4,5),true,(288337/1000000)⟩⟩, .regular ⟨.polynomial 41,[351, 9, 336],⟨areaIndex (2,5,9),true,(4973/15625)⟩⟩,
   .regular ⟨.polynomial 58,[377, 27, 9, 371, 8],⟨areaIndex (0,1,4),true,(1687/15625)⟩⟩, .regular ⟨.polynomial 53,[4, 7, 23, 359, 280],⟨areaIndex (1,2,7),true,(179543/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[34, 360, 364, 7, 328],⟨areaIndex (3,5,7),true,(185349/1000000)⟩⟩, .regular ⟨.polynomial 59,[2, 351, 375, 367, 324],⟨areaIndex (0,3,4),true,(114233/250000)⟩⟩,
   .regular ⟨.polynomial 54,[376, 18, 8, 352, 335],⟨areaIndex (4,5,8),true,(102339/1000000)⟩⟩, .regular ⟨.polynomial 43,[379, 342, 9, 29, 332],⟨areaIndex (3,5,8),true,(220621/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 3, 375, 368, 273],⟨areaIndex (0,3,7),true,(52739/500000)⟩⟩, .regular ⟨.polynomial 45,[0, 13, 376, 365, 9],⟨areaIndex (0,2,7),true,(44091/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(44091/200000)⟩, ⟨areaIndex (0,3,7),true,(52739/500000)⟩, ⟨areaIndex (3,5,8),true,(220621/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(102339/1000000)⟩, ⟨areaIndex (0,3,4),true,(114233/250000)⟩, ⟨areaIndex (3,5,7),true,(185349/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(179543/1000000)⟩, ⟨areaIndex (0,1,4),true,(1687/15625)⟩, ⟨areaIndex (2,5,9),true,(4973/15625)⟩,
   ⟨areaIndex (2,4,5),true,(288337/1000000)⟩, ⟨areaIndex (3,5,7),false,(461447/1000000)⟩, ⟨areaIndex (1,2,3),true,(91377/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 55,[11, 12, 13, 268, 30, 381, 330],⟨areaIndex (0,2,8),true,(110669/500000)⟩⟩, .regular ⟨.polynomial 18,[378, 365, 39, 38, 376, 367, 288],⟨areaIndex (0,7,9),true,(209001/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 22, 371, 379, 270, 30, 277],⟨areaIndex (0,4,8),true,(13849/125000)⟩⟩, .regular ⟨.polynomial 47,[359, 360, 12, 355, 16, 351, 32],⟨areaIndex (5,7,9),true,(144377/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[4, 5, 370],⟨areaIndex (0,2,3),true,(418933/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 3, 357],⟨areaIndex (0,3,9),true,(407479/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[343, 383, 34],⟨areaIndex (0,4,7),true,(243107/500000)⟩⟩, .regular ⟨.polynomial 28,[13, 377, 373],⟨areaIndex (1,2,3),true,(365543/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[370, 368, 11],⟨areaIndex (2,4,5),true,(288339/1000000)⟩⟩, .regular ⟨.polynomial 32,[14, 361, 5],⟨areaIndex (3,5,9),true,(211363/500000)⟩⟩,
   .regular ⟨.polynomial 50,[2],⟨areaIndex (1,2,5),true,(365543/1000000)⟩⟩, .regular ⟨.polynomial 36,[2],⟨areaIndex (2,3,4),false,(711661/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(711661/1000000)⟩, ⟨areaIndex (1,2,5),true,(365543/1000000)⟩, ⟨areaIndex (3,5,9),true,(211363/500000)⟩,
   ⟨areaIndex (2,4,5),true,(288339/1000000)⟩, ⟨areaIndex (1,2,3),true,(365543/1000000)⟩, ⟨areaIndex (0,4,7),true,(243107/500000)⟩,
   ⟨areaIndex (0,3,9),true,(407479/1000000)⟩, ⟨areaIndex (0,2,3),true,(418933/1000000)⟩, ⟨areaIndex (5,7,9),true,(144377/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(13849/125000)⟩, ⟨areaIndex (0,7,9),true,(209001/1000000)⟩, ⟨areaIndex (0,2,8),true,(110669/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[355, 378, 13, 12, 392, 3, 368],⟨areaIndex (4,5,7),true,(68947/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[355, 375, 10, 12, 11, 370, 361],⟨areaIndex (7,8,9),true,(26527/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[353, 16, 26, 395, 8, 389],⟨areaIndex (0,8,9),true,(21531/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[354, 17, 27, 396, 32, 385, 280],⟨areaIndex (1,7,8),true,(28897/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, false⟩,[355, 18, 28, 397, 396, 372],⟨areaIndex (4,5,8),true,(5117/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[352, 362, 2, 29, 21, 373, 308],⟨areaIndex (3,4,8),true,(105787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[353, 363, 3, 30, 400, 8],⟨areaIndex (3,5,8),true,(220623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[354, 364, 4, 31, 12, 6, 367],⟨areaIndex (4,7,8),true,(145531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[355, 365, 5, 32, 397, 16],⟨areaIndex (5,7,8),true,(123637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[296, 0, 5, 52, 394, 29, 378],⟨areaIndex (2,8,9),true,(132273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[309, 27, 36, 388, 14, 11],⟨areaIndex (1,2,7),true,(11223/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[348, 371, 375, 340, 36, 14, 31],⟨areaIndex (2,5,7),true,(352557/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(352557/1000000)⟩, ⟨areaIndex (1,2,7),true,(11223/62500)⟩, ⟨areaIndex (2,8,9),true,(132273/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(123637/1000000)⟩, ⟨areaIndex (4,7,8),true,(145531/1000000)⟩, ⟨areaIndex (3,5,8),true,(220623/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(105787/500000)⟩, ⟨areaIndex (4,5,8),true,(5117/50000)⟩, ⟨areaIndex (1,7,8),true,(28897/200000)⟩,
   ⟨areaIndex (0,8,9),true,(21531/100000)⟩, ⟨areaIndex (7,8,9),true,(26527/250000)⟩, ⟨areaIndex (4,5,7),true,(68947/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 39,[377, 3],⟨areaIndex (2,3,5),true,(723487/1000000)⟩⟩, .regular ⟨.polynomial 51,[2, 395, 391],⟨areaIndex (1,2,3),true,(5712/15625)⟩⟩,
   .regular ⟨.polynomial 3,[313, 392, 2],⟨areaIndex (3,5,7),false,(461443/1000000)⟩⟩, .regular ⟨.polynomial 52,[389, 387, 10],⟨areaIndex (2,4,5),true,(14417/50000)⟩⟩,
   .regular ⟨.polynomial 41,[388, 6, 373],⟨areaIndex (2,5,9),true,(318273/1000000)⟩⟩, .regular ⟨.polynomial 61,[382, 381, 15],⟨areaIndex (3,8,9),true,(73027/250000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 6, 19, 396, 317],⟨areaIndex (1,2,7),true,(179579/1000000)⟩⟩, .regular ⟨.polynomial 45,[32, 7, 408, 397, 4],⟨areaIndex (0,2,7),true,(110229/500000)⟩⟩,
   .regular ⟨.polynomial 18,[409, 396, 28, 27, 407, 398, 319],⟨areaIndex (0,7,9),true,(41801/200000)⟩⟩, .regular ⟨.polynomial 47,[389, 390, 5, 385, 8, 381, 21],⟨areaIndex (5,7,9),true,(144379/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[2, 35, 400],⟨areaIndex (0,2,3),true,(52367/125000)⟩⟩, .regular ⟨.polynomial 25,[36, 2, 387],⟨areaIndex (0,3,9),true,(407483/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(407483/1000000)⟩, ⟨areaIndex (0,2,3),true,(52367/125000)⟩, ⟨areaIndex (5,7,9),true,(144379/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(41801/200000)⟩, ⟨areaIndex (0,2,7),true,(110229/500000)⟩, ⟨areaIndex (1,2,7),true,(179579/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(73027/250000)⟩, ⟨areaIndex (2,5,9),true,(318273/1000000)⟩, ⟨areaIndex (2,4,5),true,(14417/50000)⟩,
   ⟨areaIndex (3,5,7),false,(461443/1000000)⟩, ⟨areaIndex (1,2,3),true,(5712/15625)⟩, ⟨areaIndex (2,3,5),true,(723487/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 28,[5, 406, 402],⟨areaIndex (1,2,3),true,(365579/1000000)⟩⟩, .regular ⟨.polynomial 32,[42, 389, 3],⟨areaIndex (3,5,9),true,(52841/125000)⟩⟩,
   .regular ⟨.polynomial 50,[1],⟨areaIndex (1,2,5),true,(365579/1000000)⟩⟩, .regular ⟨.polynomial 36,[11],⟨areaIndex (2,3,4),false,(35583/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[379, 21, 52, 421, 4, 415],⟨areaIndex (0,8,9),true,(215311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[380, 22, 53, 422, 429, 4, 2],⟨areaIndex (1,2,8),true,(216777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,3,9, true⟩,[379, 392, 420, 421, 6, 333, 4],⟨areaIndex (3,6,9),true,(372533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[378, 388, 2, 55, 420, 9],⟨areaIndex (5,7,8),true,(61819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[331, 49, 20, 410, 7, 5],⟨areaIndex (1,2,7),true,(179587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[370, 393, 397, 362, 20, 17, 16],⟨areaIndex (2,5,7),true,(176279/500000)⟩⟩,
   .regular ⟨.polynomial 51,[1, 416, 412],⟨areaIndex (1,2,3),true,(365587/1000000)⟩⟩, .regular ⟨.polynomial 62,[5, 416, 409],⟨areaIndex (1,2,4),true,(402777/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(402777/1000000)⟩, ⟨areaIndex (1,2,3),true,(365587/1000000)⟩, ⟨areaIndex (2,5,7),true,(176279/500000)⟩,
   ⟨areaIndex (1,2,7),true,(179587/1000000)⟩, ⟨areaIndex (5,7,8),true,(61819/500000)⟩, ⟨areaIndex (3,6,9),true,(372533/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(216777/1000000)⟩, ⟨areaIndex (0,8,9),true,(215311/1000000)⟩, ⟨areaIndex (2,3,4),false,(35583/50000)⟩,
   ⟨areaIndex (1,2,5),true,(365579/1000000)⟩, ⟨areaIndex (3,5,9),true,(52841/125000)⟩, ⟨areaIndex (1,2,3),true,(365579/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 53,[1, 2, 9, 414, 335],⟨areaIndex (1,2,7),true,(179591/1000000)⟩⟩, .regular ⟨.polynomial 18,[426, 413, 15, 14, 424, 415, 336],⟨areaIndex (0,7,9),true,(209007/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[3, 398, 422, 407, 2, 402, 10],⟨areaIndex (1,7,9),true,(35953/200000)⟩⟩, .regular ⟨.polynomial 25,[52, 1, 403],⟨areaIndex (0,3,9),true,(81497/200000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 422, 418],⟨areaIndex (1,2,3),true,(365591/1000000)⟩⟩, .regular ⟨.polynomial 64,[423, 2, 405],⟨areaIndex (1,3,9),true,(73153/200000)⟩⟩,
   .regular ⟨.polynomial 50,[1],⟨areaIndex (1,2,5),true,(365591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[394, 36, 67, 436, 3, 430],⟨areaIndex (0,8,9),true,(13457/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[393, 406, 434, 435, 444, 8, 1],⟨areaIndex (1,2,6),true,(124839/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(124839/500000)⟩, ⟨areaIndex (0,8,9),true,(13457/62500)⟩, ⟨areaIndex (1,2,5),true,(365591/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(73153/200000)⟩, ⟨areaIndex (1,2,3),true,(365591/1000000)⟩, ⟨areaIndex (0,3,9),true,(81497/200000)⟩,
   ⟨areaIndex (1,7,9),true,(35953/200000)⟩, ⟨areaIndex (0,7,9),true,(209007/1000000)⟩, ⟨areaIndex (1,2,7),true,(179591/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(81497/200000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),false,(159679/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(76667/250000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,7,9),true,(209007/1000000)⟩, ⟨areaIndex (0,8,9),true,(13457/62500)⟩, ⟨areaIndex (1,2,6),true,(124839/500000)⟩,
   ⟨areaIndex (1,3,9),true,(73153/200000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(105787/500000)⟩,
   ⟨areaIndex (3,4,9),true,(322943/1000000)⟩, ⟨areaIndex (3,6,9),true,(372533/1000000)⟩, ⟨areaIndex (3,8,9),true,(73027/250000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (4,5,6),false,(159679/1000000)⟩, ⟨areaIndex (4,7,8),true,(145531/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(61819/500000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state31.contains) = true := by decide +kernel
  intro e he
  exact hb32 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllpStage0
