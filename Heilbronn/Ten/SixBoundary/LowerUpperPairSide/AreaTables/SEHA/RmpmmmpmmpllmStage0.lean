module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLLm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmStage0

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
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,7,9) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(126147362757/200000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (2,5,9),false,(183577274299/250000000000)⟩, ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩, ⟨areaIndex (2,3,4),false,(853728263/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(189637641061/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(411492664307/500000000000)⟩, ⟨areaIndex (0,2,3),false,(844250376029/1000000000000)⟩, ⟨areaIndex (0,1,7),false,(452772889973/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(69135641487/200000000000)⟩, ⟨areaIndex (0,1,4),false,(78551/200000)⟩, ⟨areaIndex (0,1,3),false,(117046968227/200000000000)⟩,
   ⟨areaIndex (0,1,2),false,(146301473743/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(207339475071/500000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(63449/200000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(97819903/160000000)⟩, ⟨areaIndex (1,3,4),true,(121449/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(82953031773/200000000000)⟩, ⟨areaIndex (0,2,5),true,(4025870211/31250000000)⟩, ⟨areaIndex (0,2,4),true,(377461840993/1000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(47923032599/125000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (183577274299/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (189637641061/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (452772889973/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (117046968227/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (146301473743/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (63449/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (82953031773/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (4025870211/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (377461840993/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 0 3 2 5 8 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 8 1 2 3 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 4 0 3 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 4 3 5 8 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 4 7 2 3 5 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 9 1 2 3 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 9 0 2 3 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 9 1 2 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (1,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,3,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,4,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (3,5,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[(0,1,2)]), ((1),[(0,2,4)]), ((-93/125),[])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,2,4)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[(0,1,4)]), ((1),[(1,2,4)]), ((-93/125),[])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,2,4)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[(0,1,7)]), ((-1),[(0,4,7)]), ((-93/125),[])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,4)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[(0,1,4)]), ((-1),[(1,4,7)]), ((-93/125),[])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,4)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[(0,1,7)]), ((-1),[(0,5,7)]), ((-93/125),[])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,5)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[(0,1,5)]), ((-1),[(1,5,7)]), ((-93/125),[])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,5)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[(0,1,5)]), ((-1),[(1,5,9)]), ((-93/125),[])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,5)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[(3,4,9),(3,8,9)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,4,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,5,7) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,2,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,3,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,5,9) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (3,8,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 2 4 0 1 3 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 8 9 2 3 4 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 2 5 1 3 4 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 5 1 3 8 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 4 9 0 1 3 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 5 8 1 3 4 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[73, 52, 70, 56, 23],⟨areaIndex (1,2,5),true,(141489/1000000)⟩⟩, .regular ⟨.polynomial 1,[67, 40, 65, 45, 5],⟨areaIndex (0,2,7),true,(125259/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[48, 39, 44, 43, 6],⟨areaIndex (2,4,9),true,(149161/1000000)⟩⟩, .regular ⟨.polynomial 3,[56, 47, 54, 49, 15],⟨areaIndex (3,4,7),true,(136943/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[56, 48, 55, 49, 16],⟨areaIndex (3,5,7),true,(174927/1000000)⟩⟩, .regular ⟨.polynomial 5,[43, 65, 30, 71, 42, 66, 21],⟨areaIndex (2,8,9),true,(99471/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 63, 51, 74, 5, 67, 14],⟨areaIndex (0,2,8),true,(26169/250000)⟩⟩, .regular ⟨.polynomial 7,[68, 55, 37, 78, 67, 56, 16],⟨areaIndex (0,8,9),true,(47489/500000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 61, 38, 58, 41, 57, 15],⟨areaIndex (3,5,8),true,(25027/200000)⟩⟩, .regular ⟨.polynomial 9,[54, 36, 46, 5, 51, 38, 10],⟨areaIndex (2,4,7),true,(68417/500000)⟩⟩,
   .regular ⟨.polynomial 10,[66, 37, 54, 58, 61, 7, 12],⟨areaIndex (1,2,7),true,(6243/62500)⟩⟩, .regular ⟨.polynomial 11,[77, 38, 74, 46, 76, 42, 16],⟨areaIndex (0,7,9),true,(128063/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(128063/1000000)⟩, ⟨areaIndex (1,2,7),true,(6243/62500)⟩, ⟨areaIndex (2,4,7),true,(68417/500000)⟩,
   ⟨areaIndex (3,5,8),true,(25027/200000)⟩, ⟨areaIndex (0,8,9),true,(47489/500000)⟩, ⟨areaIndex (0,2,8),true,(26169/250000)⟩,
   ⟨areaIndex (2,8,9),true,(99471/1000000)⟩, ⟨areaIndex (3,5,7),true,(174927/1000000)⟩, ⟨areaIndex (3,4,7),true,(136943/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(149161/1000000)⟩, ⟨areaIndex (0,2,7),true,(125259/1000000)⟩, ⟨areaIndex (1,2,5),true,(141489/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[68, 39, 65, 47, 67, 43, 17],⟨areaIndex (1,7,9),true,(63467/500000)⟩⟩, .regular ⟨.polynomial 13,[47, 48, 54, 44, 58, 40, 18],⟨areaIndex (5,7,9),true,(116123/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 65, 58],⟨areaIndex (1,2,3),true,(4467/15625)⟩⟩, .regular ⟨.polynomial 15,[66, 2, 46],⟨areaIndex (1,3,9),true,(156467/500000)⟩⟩,
   .regular ⟨.polynomial 16,[54, 10, 41],⟨areaIndex (2,5,9),true,(285471/1000000)⟩⟩, .regular ⟨.polynomial 17,[13, 48, 44],⟨areaIndex (3,4,9),true,(322943/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 49, 4],⟨areaIndex (3,5,9),true,(7681/20000)⟩⟩, .regular ⟨.polynomial 19,[43],⟨areaIndex (0,2,4),true,(451397/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[42],⟨areaIndex (1,2,4),true,(70249/200000)⟩⟩, .regular ⟨.polynomial 21,[41],⟨areaIndex (0,4,7),true,(291227/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[44],⟨areaIndex (1,4,7),true,(70249/200000)⟩⟩, .regular ⟨.polynomial 23,[43],⟨areaIndex (0,5,7),true,(291227/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(291227/1000000)⟩, ⟨areaIndex (1,4,7),true,(70249/200000)⟩, ⟨areaIndex (0,4,7),true,(291227/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(70249/200000)⟩, ⟨areaIndex (0,2,4),true,(451397/1000000)⟩, ⟨areaIndex (3,5,9),true,(7681/20000)⟩,
   ⟨areaIndex (3,4,9),true,(322943/1000000)⟩, ⟨areaIndex (2,5,9),true,(285471/1000000)⟩, ⟨areaIndex (1,3,9),true,(156467/500000)⟩,
   ⟨areaIndex (1,2,3),true,(4467/15625)⟩, ⟨areaIndex (5,7,9),true,(116123/1000000)⟩, ⟨areaIndex (1,7,9),true,(63467/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[45],⟨areaIndex (1,5,7),true,(398321/1000000)⟩⟩, .regular ⟨.polynomial 25,[46],⟨areaIndex (1,5,9),true,(398321/1000000)⟩⟩,
   .support 26 ⟨areaIndex (3,4,9), areaIndex (3,8,9), areaIndex (3,4,8), (1023/1000)⟩ [8, 26] ⟨areaIndex (3,4,8),true,(12383/100000)⟩, .regular ⟨.polynomial 27,[12],⟨areaIndex (1,2,5),true,(4467/15625)⟩⟩,
   .regular ⟨.polynomial 28,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 29,[70],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[49, 74, 92, 28, 89, 71, 64],⟨areaIndex (4,5,7),true,(113489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[48, 4, 89, 92, 104, 16, 10],⟨areaIndex (1,2,8),true,(17953/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[48, 23, 89, 93, 101, 83, 7],⟨areaIndex (1,7,8),true,(125261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[49, 24, 90, 94, 100, 17, 7],⟨areaIndex (1,8,9),true,(148501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[49, 65, 22, 96, 107, 19, 88],⟨areaIndex (1,2,7),true,(124381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[48, 60, 27, 92, 13, 4, 62],⟨areaIndex (4,7,8),true,(29039/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(29039/250000)⟩, ⟨areaIndex (1,2,7),true,(124381/1000000)⟩, ⟨areaIndex (1,8,9),true,(148501/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(125261/1000000)⟩, ⟨areaIndex (1,2,8),true,(17953/125000)⟩, ⟨areaIndex (4,5,7),true,(113489/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(4467/15625)⟩,
   ⟨areaIndex (3,4,8),true,(12383/100000)⟩, ⟨areaIndex (1,5,9),true,(398321/1000000)⟩, ⟨areaIndex (1,5,7),true,(398321/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[48, 80, 87, 1, 104, 29, 97],⟨areaIndex (0,7,8),true,(23641/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[49, 81, 88, 2, 48, 46],⟨areaIndex (1,4,7),false,(379297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[50, 82, 89, 3, 48, 46],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[51, 83, 90, 4, 89, 80, 73],⟨areaIndex (4,5,7),true,(59813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[51, 80, 89, 8, 52, 10],⟨areaIndex (2,3,8),false,(631343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[52, 81, 90, 9, 28, 76, 68],⟨areaIndex (7,8,9),true,(97067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 6, 9, 91, 112, 101, 18],⟨areaIndex (0,5,8),true,(117301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[4, 69, 10, 90, 97, 26, 78],⟨areaIndex (2,8,9),true,(12209/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[50, 69, 10, 91, 21, 4, 71],⟨areaIndex (4,7,8),true,(122499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[15, 41, 35, 89, 56, 54],⟨areaIndex (1,4,7),false,(756459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[17, 41, 85, 90, 119, 118, 116],⟨areaIndex (0,1,7),true,(11707/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[18, 38, 85, 90, 120, 119, 117],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (0,1,7),true,(11707/100000)⟩, ⟨areaIndex (1,4,7),false,(756459/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(122499/1000000)⟩, ⟨areaIndex (2,8,9),true,(12209/100000)⟩, ⟨areaIndex (0,5,8),true,(117301/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(97067/1000000)⟩, ⟨areaIndex (2,3,8),false,(631343/1000000)⟩, ⟨areaIndex (4,5,7),true,(59813/500000)⟩,
   ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (1,4,7),false,(379297/500000)⟩, ⟨areaIndex (0,7,8),true,(23641/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[7, 80, 84, 92, 89, 82, 76],⟨areaIndex (4,5,7),true,(60199/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[52, 74, 5, 87, 94, 30],⟨areaIndex (3,5,8),true,(68267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[52, 77, 81, 46, 35, 29, 104],⟨areaIndex (1,2,7),true,(76727/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[53, 78, 82, 47, 96, 92, 34],⟨areaIndex (2,5,7),true,(335889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[54, 79, 83, 48, 95, 92, 8],⟨areaIndex (2,7,8),true,(24733/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[55, 80, 84, 49, 3, 81, 78],⟨areaIndex (5,7,8),true,(98833/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[86, 0],⟨areaIndex (2,3,5),true,(698683/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 18, 1],⟨areaIndex (0,5,7),true,(155349/500000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 107, 100],⟨areaIndex (1,2,3),true,(169727/500000)⟩⟩, .regular ⟨.polynomial 33,[101, 4, 89],⟨areaIndex (2,3,8),true,(61933/200000)⟩⟩,
   .regular ⟨.polynomial 34,[96, 14, 83],⟨areaIndex (2,5,9),true,(30809/100000)⟩⟩, .regular ⟨.polynomial 35,[91, 90, 17],⟨areaIndex (3,8,9),true,(283067/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(283067/1000000)⟩, ⟨areaIndex (2,5,9),true,(30809/100000)⟩, ⟨areaIndex (2,3,8),true,(61933/200000)⟩,
   ⟨areaIndex (1,2,3),true,(169727/500000)⟩, ⟨areaIndex (0,5,7),true,(155349/500000)⟩, ⟨areaIndex (2,3,5),true,(698683/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(98833/1000000)⟩, ⟨areaIndex (2,7,8),true,(24733/200000)⟩, ⟨areaIndex (2,5,7),true,(335889/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(76727/500000)⟩, ⟨areaIndex (3,5,8),true,(68267/500000)⟩, ⟨areaIndex (4,5,7),true,(60199/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[3, 8, 32, 104, 31],⟨areaIndex (1,2,7),true,(155023/1000000)⟩⟩, .regular ⟨.polynomial 4,[113, 105, 112, 6, 73],⟨areaIndex (3,5,7),true,(35111/200000)⟩⟩,
   .regular ⟨.polynomial 37,[34, 12, 114, 100, 33],⟨areaIndex (1,5,8),true,(105723/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 88, 101, 44, 66],⟨areaIndex (3,5,8),true,(137127/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 21, 9, 16, 36, 125, 72],⟨areaIndex (0,2,8),true,(34587/250000)⟩⟩, .regular ⟨.polynomial 39,[137, 105, 126, 44, 17, 111, 83],⟨areaIndex (1,3,8),true,(54973/500000)⟩⟩,
   .regular ⟨.polynomial 11,[132, 93, 129, 101, 46, 97, 36],⟨areaIndex (0,7,9),true,(6447/40000)⟩⟩, .regular ⟨.polynomial 12,[10, 94, 120, 102, 46, 98, 37],⟨areaIndex (1,7,9),true,(83709/500000)⟩⟩,
   .regular ⟨.polynomial 13,[102, 103, 109, 99, 13, 95, 38],⟨areaIndex (5,7,9),true,(17263/125000)⟩⟩, .regular ⟨.polynomial 40,[115, 94, 103, 25, 110, 9, 40],⟨areaIndex (4,8,9),true,(142111/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 121, 114],⟨areaIndex (1,2,3),true,(341023/1000000)⟩⟩, .regular ⟨.polynomial 15,[122, 3, 102],⟨areaIndex (1,3,9),true,(176709/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(176709/500000)⟩, ⟨areaIndex (1,2,3),true,(341023/1000000)⟩, ⟨areaIndex (4,8,9),true,(142111/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(17263/125000)⟩, ⟨areaIndex (1,7,9),true,(83709/500000)⟩, ⟨areaIndex (0,7,9),true,(6447/40000)⟩,
   ⟨areaIndex (1,3,8),true,(54973/500000)⟩, ⟨areaIndex (0,2,8),true,(34587/250000)⟩, ⟨areaIndex (3,5,8),true,(137127/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(105723/1000000)⟩, ⟨areaIndex (3,5,7),true,(35111/200000)⟩, ⟨areaIndex (1,2,7),true,(155023/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[10, 103, 3],⟨areaIndex (3,5,9),true,(406659/1000000)⟩⟩, .regular ⟨.polynomial 27,[2],⟨areaIndex (1,2,5),true,(341023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[90, 10, 31, 135, 147, 3, 0],⟨areaIndex (1,2,8),true,(76131/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[91, 11, 32, 136, 28, 126, 50],⟨areaIndex (1,7,8),true,(32253/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[92, 12, 33, 137, 143, 4, 50],⟨areaIndex (1,8,9),true,(159969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[89, 121, 128, 16, 29, 12, 138],⟨areaIndex (0,7,8),true,(12519/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[89, 118, 127, 3, 10, 113, 105],⟨areaIndex (7,8,9),true,(637/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[33, 34, 3, 128, 149, 138, 23],⟨areaIndex (0,5,8),true,(29941/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[41, 26, 4, 17, 134, 21, 115],⟨areaIndex (2,8,9),true,(63241/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[87, 106, 4, 18, 58, 32, 108],⟨areaIndex (4,7,8),true,(122951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[53, 20, 30, 126, 155, 154, 152],⟨areaIndex (0,1,7),true,(60989/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[86, 108, 2, 121, 28, 10],⟨areaIndex (3,5,8),true,(139991/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(139991/1000000)⟩, ⟨areaIndex (0,1,7),true,(60989/500000)⟩, ⟨areaIndex (4,7,8),true,(122951/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(63241/500000)⟩, ⟨areaIndex (0,5,8),true,(29941/250000)⟩, ⟨areaIndex (7,8,9),true,(637/6250)⟩,
   ⟨areaIndex (0,7,8),true,(12519/125000)⟩, ⟨areaIndex (1,8,9),true,(159969/1000000)⟩, ⟨areaIndex (1,7,8),true,(32253/250000)⟩,
   ⟨areaIndex (1,2,8),true,(76131/500000)⟩, ⟨areaIndex (1,2,5),true,(341023/1000000)⟩, ⟨areaIndex (3,5,9),true,(406659/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[86, 111, 115, 80, 29, 125, 25],⟨areaIndex (2,5,7),true,(17049/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[87, 112, 116, 81, 27, 125, 4],⟨areaIndex (2,7,8),true,(128641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[88, 113, 117, 82, 2, 114, 111],⟨areaIndex (5,7,8),true,(99297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[88, 18, 118, 25, 16, 13, 141],⟨areaIndex (1,2,7),true,(163407/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[120, 1],⟨areaIndex (2,3,5),true,(699147/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 11, 2],⟨areaIndex (0,5,7),true,(319213/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 141, 134],⟨areaIndex (1,2,3),true,(349407/1000000)⟩⟩, .regular ⟨.polynomial 33,[135, 5, 123],⟨areaIndex (2,3,8),true,(314641/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[130, 11, 117],⟨areaIndex (2,5,9),true,(156241/500000)⟩⟩, .regular ⟨.polynomial 35,[125, 124, 14],⟨areaIndex (3,8,9),true,(3599/12500)⟩⟩,
   .regular ⟨.polynomial 36,[3, 9, 20, 138, 65],⟨areaIndex (1,2,7),true,(41581/250000)⟩⟩, .regular ⟨.polynomial 4,[147, 139, 146, 6, 107],⟨areaIndex (3,5,7),true,(175617/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(175617/1000000)⟩, ⟨areaIndex (1,2,7),true,(41581/250000)⟩, ⟨areaIndex (3,8,9),true,(3599/12500)⟩,
   ⟨areaIndex (2,5,9),true,(156241/500000)⟩, ⟨areaIndex (2,3,8),true,(314641/1000000)⟩, ⟨areaIndex (1,2,3),true,(349407/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(319213/1000000)⟩, ⟨areaIndex (2,3,5),true,(699147/1000000)⟩, ⟨areaIndex (1,2,7),true,(163407/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(99297/1000000)⟩, ⟨areaIndex (2,7,8),true,(128641/1000000)⟩, ⟨areaIndex (2,5,7),true,(17049/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 37,[22, 12, 148, 134, 67],⟨areaIndex (1,5,8),true,(115323/1000000)⟩⟩, .regular ⟨.polynomial 6,[6, 17, 8, 49, 23, 158, 105],⟨areaIndex (0,2,8),true,(72811/500000)⟩⟩,
   .regular ⟨.polynomial 41,[151, 5, 80, 24, 26, 139, 69],⟨areaIndex (1,4,9),true,(439347/1000000)⟩⟩, .regular ⟨.polynomial 42,[33, 6, 5, 25, 27, 137, 70],⟨areaIndex (1,8,9),true,(182371/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[172, 30, 161, 1, 52, 82, 114],⟨areaIndex (1,3,8),true,(55571/500000)⟩⟩, .regular ⟨.polynomial 44,[154, 126, 83, 4, 29, 129, 108],⟨areaIndex (3,5,8),true,(28309/200000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 129, 155, 137, 81, 133, 72],⟨areaIndex (1,7,9),true,(84351/500000)⟩⟩, .regular ⟨.polynomial 40,[149, 128, 137, 22, 144, 9, 74],⟨areaIndex (4,8,9),true,(72027/500000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 155, 148],⟨areaIndex (1,2,3),true,(88081/250000)⟩⟩, .regular ⟨.polynomial 15,[156, 2, 136],⟨areaIndex (1,3,9),true,(177351/500000)⟩⟩,
   .regular ⟨.polynomial 27,[1],⟨areaIndex (1,2,5),true,(88081/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[123, 5, 27, 168, 180, 2, 0],⟨areaIndex (1,2,8),true,(19461/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(19461/125000)⟩, ⟨areaIndex (1,2,5),true,(88081/250000)⟩, ⟨areaIndex (1,3,9),true,(177351/500000)⟩,
   ⟨areaIndex (1,2,3),true,(88081/250000)⟩, ⟨areaIndex (4,8,9),true,(72027/500000)⟩, ⟨areaIndex (1,7,9),true,(84351/500000)⟩,
   ⟨areaIndex (3,5,8),true,(28309/200000)⟩, ⟨areaIndex (1,3,8),true,(55571/500000)⟩, ⟨areaIndex (1,8,9),true,(182371/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(439347/1000000)⟩, ⟨areaIndex (0,2,8),true,(72811/500000)⟩, ⟨areaIndex (1,5,8),true,(115323/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[124, 6, 28, 169, 25, 159, 83],⟨areaIndex (1,7,8),true,(64961/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[121, 153, 160, 14, 61, 11, 170],⟨areaIndex (0,7,8),true,(50563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[121, 150, 159, 2, 7, 145, 137],⟨areaIndex (7,8,9),true,(102073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[65, 29, 2, 160, 181, 170, 21],⟨areaIndex (0,5,8),true,(12081/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[73, 25, 3, 15, 166, 19, 147],⟨areaIndex (2,8,9),true,(127407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[119, 138, 13, 16, 90, 64, 140],⟨areaIndex (4,7,8),true,(61799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[85, 18, 29, 158, 187, 186, 184],⟨areaIndex (0,1,7),true,(61209/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[86, 19, 30, 159, 10, 8],⟨areaIndex (1,2,7),true,(168579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[87, 14, 154, 24, 9, 168],⟨areaIndex (1,5,8),true,(11767/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[119, 144, 148, 113, 28, 158, 24],⟨areaIndex (2,5,7),true,(85477/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[120, 145, 149, 114, 26, 158, 5],⟨areaIndex (2,7,8),true,(12949/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[121, 146, 150, 115, 17, 147, 144],⟨areaIndex (5,7,8),true,(19901/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(19901/200000)⟩, ⟨areaIndex (2,7,8),true,(12949/100000)⟩, ⟨areaIndex (2,5,7),true,(85477/250000)⟩,
   ⟨areaIndex (1,5,8),true,(11767/100000)⟩, ⟨areaIndex (1,2,7),true,(168579/1000000)⟩, ⟨areaIndex (0,1,7),true,(61209/500000)⟩,
   ⟨areaIndex (4,7,8),true,(61799/500000)⟩, ⟨areaIndex (2,8,9),true,(127407/1000000)⟩, ⟨areaIndex (0,5,8),true,(12081/100000)⟩,
   ⟨areaIndex (7,8,9),true,(102073/1000000)⟩, ⟨areaIndex (0,7,8),true,(50563/500000)⟩, ⟨areaIndex (1,7,8),true,(64961/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 30,[152, 0],⟨areaIndex (2,3,5),true,(139871/200000)⟩⟩, .regular ⟨.polynomial 31,[9, 11, 1],⟨areaIndex (0,5,7),true,(321441/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 173, 166],⟨areaIndex (1,2,3),true,(354579/1000000)⟩⟩, .regular ⟨.polynomial 33,[167, 4, 155],⟨areaIndex (2,3,8),true,(31549/100000)⟩⟩,
   .regular ⟨.polynomial 34,[162, 11, 149],⟨areaIndex (2,5,9),true,(313407/1000000)⟩⟩, .regular ⟨.polynomial 35,[157, 156, 14],⟨areaIndex (3,8,9),true,(288073/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 8, 19, 170, 97],⟨areaIndex (1,2,7),true,(169789/1000000)⟩⟩, .regular ⟨.polynomial 45,[4, 165, 20, 3, 98],⟨areaIndex (1,2,8),true,(158909/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[180, 172, 179, 7, 140],⟨areaIndex (3,5,7),true,(35129/200000)⟩⟩, .regular ⟨.polynomial 6,[6, 17, 8, 81, 22, 190, 137],⟨areaIndex (0,2,8),true,(29541/200000)⟩⟩,
   .regular ⟨.polynomial 41,[183, 5, 112, 23, 24, 171, 101],⟨areaIndex (1,4,9),true,(88877/200000)⟩⟩, .regular ⟨.polynomial 42,[30, 6, 5, 24, 25, 169, 102],⟨areaIndex (1,8,9),true,(7467/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(7467/40000)⟩, ⟨areaIndex (1,4,9),true,(88877/200000)⟩, ⟨areaIndex (0,2,8),true,(29541/200000)⟩,
   ⟨areaIndex (3,5,7),true,(35129/200000)⟩, ⟨areaIndex (1,2,8),true,(158909/1000000)⟩, ⟨areaIndex (1,2,7),true,(169789/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(288073/1000000)⟩, ⟨areaIndex (2,5,9),true,(313407/1000000)⟩, ⟨areaIndex (2,3,8),true,(31549/100000)⟩,
   ⟨areaIndex (1,2,3),true,(354579/1000000)⟩, ⟨areaIndex (0,5,7),true,(321441/1000000)⟩, ⟨areaIndex (2,3,5),true,(139871/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 43,[204, 28, 193, 1, 84, 114, 146],⟨areaIndex (1,3,8),true,(28013/250000)⟩⟩, .regular ⟨.polynomial 44,[186, 158, 115, 16, 27, 161, 140],⟨areaIndex (3,5,8),true,(71263/500000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 161, 187, 169, 113, 165, 104],⟨areaIndex (1,7,9),true,(169369/1000000)⟩⟩, .regular ⟨.polynomial 14,[8, 186, 179],⟨areaIndex (1,2,3),true,(355789/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[187, 1, 167],⟨areaIndex (1,3,9),true,(355369/1000000)⟩⟩, .regular ⟨.polynomial 27,[1],⟨areaIndex (1,2,5),true,(355789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[154, 4, 26, 199, 23, 189, 113],⟨areaIndex (1,7,8),true,(5201/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[151, 183, 190, 12, 91, 9, 200],⟨areaIndex (0,7,8),true,(20281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[151, 180, 189, 12, 5, 175, 167],⟨areaIndex (7,8,9),true,(102153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[95, 27, 2, 190, 211, 200, 19],⟨areaIndex (0,5,8),true,(30271/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[103, 22, 3, 25, 196, 17, 177],⟨areaIndex (2,8,9),true,(127579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[149, 168, 11, 26, 120, 94, 170],⟨areaIndex (4,7,8),true,(123723/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(123723/1000000)⟩, ⟨areaIndex (2,8,9),true,(127579/1000000)⟩, ⟨areaIndex (0,5,8),true,(30271/250000)⟩,
   ⟨areaIndex (7,8,9),true,(102153/1000000)⟩, ⟨areaIndex (0,7,8),true,(20281/200000)⟩, ⟨areaIndex (1,7,8),true,(5201/40000)⟩,
   ⟨areaIndex (1,2,5),true,(355789/1000000)⟩, ⟨areaIndex (1,3,9),true,(355369/1000000)⟩, ⟨areaIndex (1,2,3),true,(355789/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(169369/1000000)⟩, ⟨areaIndex (3,5,8),true,(71263/500000)⟩, ⟨areaIndex (1,3,8),true,(28013/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[115, 15, 26, 188, 217, 216, 214],⟨areaIndex (0,1,7),true,(61249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[116, 16, 27, 189, 9, 7],⟨areaIndex (1,2,7),true,(170601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[117, 12, 184, 22, 8, 198],⟨areaIndex (1,5,8),true,(29649/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[149, 174, 178, 143, 26, 188, 22],⟨areaIndex (2,5,7),true,(342119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[150, 175, 179, 144, 24, 188, 5],⟨areaIndex (2,7,8),true,(64819/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[151, 176, 180, 145, 15, 177, 174],⟨areaIndex (5,7,8),true,(24909/250000)⟩⟩,
   .regular ⟨.polynomial 30,[182, 0],⟨areaIndex (2,3,5),true,(349743/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 11, 1],⟨areaIndex (0,5,7),true,(2577/8000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 203, 196],⟨areaIndex (1,2,3),true,(356601/1000000)⟩⟩, .regular ⟨.polynomial 33,[197, 4, 185],⟨areaIndex (2,3,8),true,(157819/500000)⟩⟩,
   .regular ⟨.polynomial 34,[192, 11, 179],⟨areaIndex (2,5,9),true,(313579/1000000)⟩⟩, .regular ⟨.polynomial 35,[187, 186, 14],⟨areaIndex (3,8,9),true,(288153/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(288153/1000000)⟩, ⟨areaIndex (2,5,9),true,(313579/1000000)⟩, ⟨areaIndex (2,3,8),true,(157819/500000)⟩,
   ⟨areaIndex (1,2,3),true,(356601/1000000)⟩, ⟨areaIndex (0,5,7),true,(2577/8000)⟩, ⟨areaIndex (2,3,5),true,(349743/500000)⟩,
   ⟨areaIndex (5,7,8),true,(24909/250000)⟩, ⟨areaIndex (2,7,8),true,(64819/500000)⟩, ⟨areaIndex (2,5,7),true,(342119/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(29649/250000)⟩, ⟨areaIndex (1,2,7),true,(170601/1000000)⟩, ⟨areaIndex (0,1,7),true,(61249/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 36,[3, 8, 18, 200, 127],⟨areaIndex (1,2,7),true,(17099/100000)⟩⟩, .regular ⟨.polynomial 4,[209, 201, 208, 6, 169],⟨areaIndex (3,5,7),true,(87831/500000)⟩⟩,
   .regular ⟨.polynomial 6,[5, 16, 7, 110, 20, 219, 166],⟨areaIndex (0,2,8),true,(148389/1000000)⟩⟩, .regular ⟨.polynomial 42,[26, 4, 3, 21, 22, 197, 130],⟨areaIndex (1,8,9),true,(188211/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[213, 185, 142, 13, 23, 188, 167],⟨areaIndex (3,5,8),true,(142929/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 188, 214, 196, 140, 192, 131],⟨areaIndex (1,7,9),true,(16963/100000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 213, 206],⟨areaIndex (1,2,3),true,(35699/100000)⟩⟩, .regular ⟨.polynomial 15,[214, 1, 194],⟨areaIndex (1,3,9),true,(35563/100000)⟩⟩,
   .regular ⟨.polynomial 27,[1],⟨areaIndex (1,2,5),true,(35699/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[181, 4, 23, 226, 20, 216, 140],⟨areaIndex (1,7,8),true,(32513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[178, 210, 217, 9, 118, 7, 227],⟨areaIndex (0,7,8),true,(101497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[121, 23, 1, 216, 237, 226, 15],⟨areaIndex (0,5,8),true,(7573/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(7573/62500)⟩, ⟨areaIndex (0,7,8),true,(101497/1000000)⟩, ⟨areaIndex (1,7,8),true,(32513/250000)⟩,
   ⟨areaIndex (1,2,5),true,(35699/100000)⟩, ⟨areaIndex (1,3,9),true,(35563/100000)⟩, ⟨areaIndex (1,2,3),true,(35699/100000)⟩,
   ⟨areaIndex (1,7,9),true,(16963/100000)⟩, ⟨areaIndex (3,5,8),true,(142929/1000000)⟩, ⟨areaIndex (1,8,9),true,(188211/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(148389/1000000)⟩, ⟨areaIndex (3,5,7),true,(87831/500000)⟩, ⟨areaIndex (1,2,7),true,(17099/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[129, 18, 2, 21, 222, 13, 203],⟨areaIndex (2,8,9),true,(127613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[175, 194, 9, 22, 146, 120, 196],⟨areaIndex (4,7,8),true,(123767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[141, 12, 22, 214, 243, 242, 240],⟨areaIndex (0,1,7),true,(30629/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[142, 13, 23, 215, 8, 6],⟨areaIndex (1,2,7),true,(8563/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[143, 11, 210, 18, 7, 224],⟨areaIndex (1,5,8),true,(118943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[175, 200, 204, 169, 22, 214, 18],⟨areaIndex (2,5,7),true,(34217/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[176, 201, 205, 170, 20, 214, 5],⟨areaIndex (2,7,8),true,(2026/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[177, 202, 206, 171, 14, 203, 200],⟨areaIndex (5,7,8),true,(9969/100000)⟩⟩,
   .regular ⟨.polynomial 30,[208, 0],⟨areaIndex (2,3,5),true,(34977/50000)⟩⟩, .regular ⟨.polynomial 31,[9, 10, 1],⟨areaIndex (0,5,7),true,(64471/200000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 229, 222],⟨areaIndex (1,2,3),true,(17863/50000)⟩⟩, .regular ⟨.polynomial 33,[223, 4, 211],⟨areaIndex (2,3,8),true,(19729/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(19729/62500)⟩, ⟨areaIndex (1,2,3),true,(17863/50000)⟩, ⟨areaIndex (0,5,7),true,(64471/200000)⟩,
   ⟨areaIndex (2,3,5),true,(34977/50000)⟩, ⟨areaIndex (5,7,8),true,(9969/100000)⟩, ⟨areaIndex (2,7,8),true,(2026/15625)⟩,
   ⟨areaIndex (2,5,7),true,(34217/100000)⟩, ⟨areaIndex (1,5,8),true,(118943/1000000)⟩, ⟨areaIndex (1,2,7),true,(8563/50000)⟩,
   ⟨areaIndex (0,1,7),true,(30629/250000)⟩, ⟨areaIndex (4,7,8),true,(123767/1000000)⟩, ⟨areaIndex (2,8,9),true,(127613/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 34,[218, 11, 205],⟨areaIndex (2,5,9),true,(313613/1000000)⟩⟩, .regular ⟨.polynomial 36,[2, 7, 16, 225, 152],⟨areaIndex (1,2,7),true,(85691/500000)⟩⟩,
   .regular ⟨.polynomial 4,[234, 226, 233, 5, 194],⟨areaIndex (3,5,7),true,(17567/100000)⟩⟩, .regular ⟨.polynomial 44,[236, 208, 165, 10, 19, 211, 190],⟨areaIndex (3,5,8),true,(71541/500000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 211, 237, 219, 163, 215, 154],⟨areaIndex (1,7,9),true,(33943/200000)⟩⟩, .regular ⟨.polynomial 14,[3, 236, 229],⟨areaIndex (1,2,3),true,(178691/500000)⟩⟩,
   .regular ⟨.polynomial 15,[237, 1, 217],⟨areaIndex (1,3,9),true,(71143/200000)⟩⟩, .regular ⟨.polynomial 27,[1],⟨areaIndex (1,2,5),true,(178691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[204, 4, 20, 249, 17, 239, 163],⟨areaIndex (1,7,8),true,(6503/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[143, 19, 0, 238, 259, 248, 11],⟨areaIndex (0,5,8),true,(121197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[151, 14, 1, 17, 244, 9, 225],⟨areaIndex (2,8,9),true,(127621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[162, 8, 17, 235, 264, 263, 261],⟨areaIndex (0,1,7),true,(3063/25000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(3063/25000)⟩, ⟨areaIndex (2,8,9),true,(127621/1000000)⟩, ⟨areaIndex (0,5,8),true,(121197/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(6503/50000)⟩, ⟨areaIndex (1,2,5),true,(178691/500000)⟩, ⟨areaIndex (1,3,9),true,(71143/200000)⟩,
   ⟨areaIndex (1,2,3),true,(178691/500000)⟩, ⟨areaIndex (1,7,9),true,(33943/200000)⟩, ⟨areaIndex (3,5,8),true,(71541/500000)⟩,
   ⟨areaIndex (3,5,7),true,(17567/100000)⟩, ⟨areaIndex (1,2,7),true,(85691/500000)⟩, ⟨areaIndex (2,5,9),true,(313613/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[163, 9, 18, 236, 6, 4],⟨areaIndex (1,2,7),true,(42867/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[164, 9, 231, 13, 5, 245],⟨areaIndex (1,5,8),true,(23813/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[196, 221, 225, 190, 17, 235, 13],⟨areaIndex (2,5,7),true,(42773/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[197, 222, 226, 191, 15, 235, 4],⟨areaIndex (2,7,8),true,(129669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[198, 223, 227, 192, 12, 224, 221],⟨areaIndex (5,7,8),true,(99711/1000000)⟩⟩, .regular ⟨.polynomial 30,[229, 0],⟨areaIndex (2,3,5),true,(699561/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 249, 242],⟨areaIndex (1,2,3),true,(89367/250000)⟩⟩, .regular ⟨.polynomial 33,[243, 3, 231],⟨areaIndex (2,3,8),true,(315669/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[238, 9, 225],⟨areaIndex (2,5,9),true,(313621/1000000)⟩⟩, .regular ⟨.polynomial 36,[2, 6, 13, 245, 172],⟨areaIndex (1,2,7),true,(85753/500000)⟩⟩,
   .regular ⟨.polynomial 4,[254, 246, 253, 4, 214],⟨areaIndex (3,5,7),true,(21959/125000)⟩⟩, .regular ⟨.polynomial 44,[256, 228, 185, 9, 16, 231, 210],⟨areaIndex (3,5,8),true,(28627/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(28627/200000)⟩, ⟨areaIndex (3,5,7),true,(21959/125000)⟩, ⟨areaIndex (1,2,7),true,(85753/500000)⟩,
   ⟨areaIndex (2,5,9),true,(313621/1000000)⟩, ⟨areaIndex (2,3,8),true,(315669/1000000)⟩, ⟨areaIndex (1,2,3),true,(89367/250000)⟩,
   ⟨areaIndex (2,3,5),true,(699561/1000000)⟩, ⟨areaIndex (5,7,8),true,(99711/1000000)⟩, ⟨areaIndex (2,7,8),true,(129669/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(42773/125000)⟩, ⟨areaIndex (1,5,8),true,(23813/200000)⟩, ⟨areaIndex (1,2,7),true,(42867/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 12,[5, 231, 257, 239, 183, 235, 174],⟨areaIndex (1,7,9),true,(84871/500000)⟩⟩, .regular ⟨.polynomial 14,[3, 256, 249],⟨areaIndex (1,2,3),true,(178753/500000)⟩⟩,
   .regular ⟨.polynomial 15,[257, 1, 237],⟨areaIndex (1,3,9),true,(177871/500000)⟩⟩, .regular ⟨.polynomial 27,[1],⟨areaIndex (1,2,5),true,(178753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[224, 4, 18, 269, 16, 259, 183],⟨areaIndex (1,7,8),true,(65031/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[170, 12, 0, 15, 263, 8, 244],⟨areaIndex (2,8,9),true,(127623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[181, 7, 15, 254, 4, 2],⟨areaIndex (1,2,7),true,(171533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[182, 7, 249, 11, 3, 263],⟨areaIndex (1,5,8),true,(59553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[214, 239, 243, 208, 14, 253, 11],⟨areaIndex (2,5,7),true,(342189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[215, 240, 244, 209, 13, 253, 3],⟨areaIndex (2,7,8),true,(12967/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[216, 241, 245, 210, 10, 242, 239],⟨areaIndex (5,7,8),true,(49859/500000)⟩⟩, .regular ⟨.polynomial 30,[247, 0],⟨areaIndex (2,3,5),true,(43723/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(43723/62500)⟩, ⟨areaIndex (5,7,8),true,(49859/500000)⟩, ⟨areaIndex (2,7,8),true,(12967/100000)⟩,
   ⟨areaIndex (2,5,7),true,(342189/1000000)⟩, ⟨areaIndex (1,5,8),true,(59553/500000)⟩, ⟨areaIndex (1,2,7),true,(171533/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(127623/1000000)⟩, ⟨areaIndex (1,7,8),true,(65031/500000)⟩, ⟨areaIndex (1,2,5),true,(178753/500000)⟩,
   ⟨areaIndex (1,3,9),true,(177871/500000)⟩, ⟨areaIndex (1,2,3),true,(178753/500000)⟩, ⟨areaIndex (1,7,9),true,(84871/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 32,[5, 267, 260],⟨areaIndex (1,2,3),true,(357533/1000000)⟩⟩, .regular ⟨.polynomial 33,[261, 3, 249],⟨areaIndex (2,3,8),true,(31567/100000)⟩⟩,
   .regular ⟨.polynomial 34,[256, 8, 243],⟨areaIndex (2,5,9),true,(313623/1000000)⟩⟩, .regular ⟨.polynomial 36,[2, 6, 11, 263, 190],⟨areaIndex (1,2,7),true,(34309/200000)⟩⟩,
   .regular ⟨.polynomial 45,[3, 258, 12, 2, 191],⟨areaIndex (1,2,8),true,(32217/200000)⟩⟩, .regular ⟨.polynomial 4,[273, 265, 272, 5, 233],⟨areaIndex (3,5,7),true,(175673/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[275, 247, 204, 10, 15, 250, 229],⟨areaIndex (3,5,8),true,(8947/62500)⟩⟩, .regular ⟨.polynomial 12,[6, 250, 276, 258, 202, 254, 193],⟨areaIndex (1,7,9),true,(679/4000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 275, 268],⟨areaIndex (1,2,3),true,(71509/200000)⟩⟩, .regular ⟨.polynomial 27,[0],⟨areaIndex (1,2,5),true,(71509/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[237, 266, 275, 5, 2, 261, 253],⟨areaIndex (7,8,9),true,(102199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[198, 5, 14, 271, 2, 1],⟨areaIndex (1,2,7),true,(85777/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(85777/500000)⟩, ⟨areaIndex (7,8,9),true,(102199/1000000)⟩, ⟨areaIndex (1,2,5),true,(71509/200000)⟩,
   ⟨areaIndex (1,2,3),true,(71509/200000)⟩, ⟨areaIndex (1,7,9),true,(679/4000)⟩, ⟨areaIndex (3,5,8),true,(8947/62500)⟩,
   ⟨areaIndex (3,5,7),true,(175673/1000000)⟩, ⟨areaIndex (1,2,8),true,(32217/200000)⟩, ⟨areaIndex (1,2,7),true,(34309/200000)⟩,
   ⟨areaIndex (2,5,9),true,(313623/1000000)⟩, ⟨areaIndex (2,3,8),true,(31567/100000)⟩, ⟨areaIndex (1,2,3),true,(357533/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[230, 255, 259, 224, 12, 269, 9],⟨areaIndex (2,5,7),true,(34219/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[231, 256, 260, 225, 6, 257, 254],⟨areaIndex (5,7,8),true,(2493/25000)⟩⟩,
   .regular ⟨.polynomial 30,[262, 0],⟨areaIndex (2,3,5),true,(69957/100000)⟩⟩, .regular ⟨.polynomial 32,[3, 282, 275],⟨areaIndex (1,2,3),true,(178777/500000)⟩⟩,
   .regular ⟨.polynomial 35,[264, 263, 5],⟨areaIndex (3,8,9),true,(288199/1000000)⟩⟩, .regular ⟨.polynomial 36,[1, 4, 7, 277, 204],⟨areaIndex (1,2,7),true,(171557/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[286, 278, 285, 3, 246],⟨areaIndex (3,5,7),true,(87837/500000)⟩⟩, .regular ⟨.polynomial 14,[1, 286, 279],⟨areaIndex (1,2,3),true,(357557/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[0],⟨areaIndex (1,2,5),true,(357557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[208, 2, 8, 281, 1, 0],⟨areaIndex (1,2,7),true,(4289/25000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 289, 282],⟨areaIndex (1,2,3),true,(8939/25000)⟩⟩, .regular ⟨.polynomial 12,[0, 266, 292, 274, 218, 270, 209],⟨areaIndex (1,7,9),true,(84877/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(84877/500000)⟩, ⟨areaIndex (1,2,3),true,(8939/25000)⟩, ⟨areaIndex (1,2,7),true,(4289/25000)⟩,
   ⟨areaIndex (1,2,5),true,(357557/1000000)⟩, ⟨areaIndex (1,2,3),true,(357557/1000000)⟩, ⟨areaIndex (3,5,7),true,(87837/500000)⟩,
   ⟨areaIndex (1,2,7),true,(171557/1000000)⟩, ⟨areaIndex (3,8,9),true,(288199/1000000)⟩, ⟨areaIndex (1,2,3),true,(178777/500000)⟩,
   ⟨areaIndex (2,3,5),true,(69957/100000)⟩, ⟨areaIndex (5,7,8),true,(2493/25000)⟩, ⟨areaIndex (2,5,7),true,(34219/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 15,[291, 0, 271],⟨areaIndex (1,3,9),true,(177877/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(177877/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(6447/40000)⟩, ⟨areaIndex (1,3,9),true,(177877/500000)⟩, ⟨areaIndex (3,8,9),true,(288199/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmStage0
