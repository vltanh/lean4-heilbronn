module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLLm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(377123/1000000)), ((21139/200000),(78551/200000)), ((635743/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(78551/200000)), ((614811/1000000),(1)), ((21133/200000),(633179/1000000)), ((119863/1000000),(774649/1000000)), ((582293/1000000),(881851/1000000)), ((140519/500000),(683183/1000000)), ((39739/200000),(126773/200000)), ((77367/250000),(809481/1000000)), ((49151/62500),(1)), ((119863/1000000),(509201/1000000))]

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
  [⟨areaIndex (3,8,9),false,(126147362757/200000000000)⟩, ⟨areaIndex (3,5,9),false,(100875039/125000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (2,5,9),false,(687977971343/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(286720162209/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(940875901/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(105626317/125000000)⟩, ⟨areaIndex (1,5,9),false,(189624999939/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(411492664307/500000000000)⟩, ⟨areaIndex (0,2,3),false,(844250376029/1000000000000)⟩, ⟨areaIndex (0,1,7),false,(452772889973/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(69135641487/200000000000)⟩, ⟨areaIndex (0,1,4),false,(78551/200000)⟩, ⟨areaIndex (0,1,2),false,(146301473743/500000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(207339475071/500000000000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(393661/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(97819903/160000000)⟩, ⟨areaIndex (1,3,4),true,(121449/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(82953031773/200000000000)⟩, ⟨areaIndex (0,2,5),true,(18888560273/125000000000)⟩, ⟨areaIndex (0,2,4),true,(6810151689/15625000000)⟩,
   ⟨areaIndex (0,2,3),true,(214479987557/500000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (100875039/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (687977971343/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (286720162209/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (940875901/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (105626317/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (189624999939/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (207339475071/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (393661/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2, 5]), ((1),[0, 2])] (18888560273/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (6810151689/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (214479987557/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 0 3 2 5 8 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 4 0 2 3 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 4 0 3 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 4 7 2 3 5 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 9 1 2 3 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 7 9 0 2 3 4

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 9 1 2 3 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 9 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (1,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,3,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,5,8,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,4,7,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (3,5,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def terms18 : SignedPoly := [((1),[(0,1,2)]), ((1),[(0,2,4)]), ((-93/125),[])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,2,4)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[(0,1,4)]), ((1),[(1,2,4)]), ((-93/125),[])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,2,4)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[(0,1,7)]), ((-1),[(0,4,7)]), ((-93/125),[])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,4)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[(0,1,4)]), ((-1),[(1,4,7)]), ((-93/125),[])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,4)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[(0,1,7)]), ((-1),[(0,5,7)]), ((-93/125),[])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,5)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[(0,1,5)]), ((-1),[(1,5,7)]), ((-93/125),[])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,5)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[(3,4,9),(3,8,9)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,4,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (1,2,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,3,6) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,3,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,5,9) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,8,9) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨2,3,5,6,7⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 4 0 1 3 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 5 1 3 8 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 8 9 2 3 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,3,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,3,6,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 0 8 1 2 3 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 2 5 1 3 4 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 4 9 0 1 3 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,5,7) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   clause18_holds S hs,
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
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[69, 41, 67, 47, 5],⟨areaIndex (0,2,7),true,(17767/125000)⟩⟩, .regular ⟨.polynomial 1,[51, 40, 46, 45, 6],⟨areaIndex (2,4,9),true,(150543/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[58, 49, 56, 52, 14],⟨areaIndex (3,4,7),true,(136943/1000000)⟩⟩, .regular ⟨.polynomial 3,[58, 50, 57, 52, 15],⟨areaIndex (3,5,7),true,(174927/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 28, 44, 37, 7],⟨areaIndex (3,5,8),true,(16441/125000)⟩⟩, .regular ⟨.polynomial 5,[45, 68, 29, 74, 44, 69, 21],⟨areaIndex (2,8,9),true,(104287/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[75, 59, 52, 78, 70, 64, 15],⟨areaIndex (0,2,8),true,(21319/200000)⟩⟩, .regular ⟨.polynomial 7,[71, 59, 36, 79, 70, 60, 16],⟨areaIndex (0,8,9),true,(4117/40000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 34, 47, 5, 53, 36, 9],⟨areaIndex (2,4,7),true,(138039/1000000)⟩⟩, .regular ⟨.polynomial 9,[68, 35, 56, 61, 63, 7, 11],⟨areaIndex (1,2,7),true,(55157/500000)⟩⟩,
   .regular ⟨.polynomial 10,[79, 36, 76, 45, 78, 40, 16],⟨areaIndex (0,7,9),true,(140827/1000000)⟩⟩, .regular ⟨.polynomial 11,[70, 37, 67, 46, 69, 41, 17],⟨areaIndex (1,7,9),true,(32061/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(32061/250000)⟩, ⟨areaIndex (0,7,9),true,(140827/1000000)⟩, ⟨areaIndex (1,2,7),true,(55157/500000)⟩,
   ⟨areaIndex (2,4,7),true,(138039/1000000)⟩, ⟨areaIndex (0,8,9),true,(4117/40000)⟩, ⟨areaIndex (0,2,8),true,(21319/200000)⟩,
   ⟨areaIndex (2,8,9),true,(104287/1000000)⟩, ⟨areaIndex (3,5,8),true,(16441/125000)⟩, ⟨areaIndex (3,5,7),true,(174927/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(136943/1000000)⟩, ⟨areaIndex (2,4,9),true,(150543/1000000)⟩, ⟨areaIndex (0,2,7),true,(17767/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 47, 56, 42, 61, 38, 18],⟨areaIndex (5,7,9),true,(117321/1000000)⟩⟩, .regular ⟨.polynomial 13,[3, 67, 60],⟨areaIndex (1,2,3),true,(148157/500000)⟩⟩,
   .regular ⟨.polynomial 14,[68, 2, 44],⟨areaIndex (1,3,9),true,(78561/250000)⟩⟩, .regular ⟨.polynomial 15,[55, 9, 39],⟨areaIndex (2,5,9),true,(290287/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 46, 42],⟨areaIndex (3,4,9),true,(322943/1000000)⟩⟩, .regular ⟨.polynomial 17,[13, 47, 4],⟨areaIndex (3,5,9),true,(12039/31250)⟩⟩,
   .regular ⟨.polynomial 18,[41],⟨areaIndex (0,2,4),true,(451397/1000000)⟩⟩, .regular ⟨.polynomial 19,[41],⟨areaIndex (1,2,4),true,(70249/200000)⟩⟩,
   .regular ⟨.polynomial 20,[40],⟨areaIndex (0,4,7),true,(291227/1000000)⟩⟩, .regular ⟨.polynomial 21,[43],⟨areaIndex (1,4,7),true,(70249/200000)⟩⟩,
   .regular ⟨.polynomial 22,[42],⟨areaIndex (0,5,7),true,(291227/1000000)⟩⟩, .regular ⟨.polynomial 23,[44],⟨areaIndex (1,5,7),true,(398321/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(398321/1000000)⟩, ⟨areaIndex (0,5,7),true,(291227/1000000)⟩, ⟨areaIndex (1,4,7),true,(70249/200000)⟩,
   ⟨areaIndex (0,4,7),true,(291227/1000000)⟩, ⟨areaIndex (1,2,4),true,(70249/200000)⟩, ⟨areaIndex (0,2,4),true,(451397/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(12039/31250)⟩, ⟨areaIndex (3,4,9),true,(322943/1000000)⟩, ⟨areaIndex (2,5,9),true,(290287/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(78561/250000)⟩, ⟨areaIndex (1,2,3),true,(148157/500000)⟩, ⟨areaIndex (5,7,9),true,(117321/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 24 ⟨areaIndex (3,4,9), areaIndex (3,8,9), areaIndex (3,4,8), (1023/1000)⟩ [7, 24] ⟨areaIndex (3,4,8),true,(12383/100000)⟩, .regular ⟨.polynomial 25,[11],⟨areaIndex (1,2,5),true,(148157/500000)⟩⟩,
   .regular ⟨.polynomial 26,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 27,[71],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[47, 75, 93, 27, 90, 72, 62],⟨areaIndex (4,5,7),true,(113489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[47, 72, 90, 22, 18, 64, 55],⟨areaIndex (7,8,9),true,(24601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[47, 5, 91, 94, 104, 16, 10],⟨areaIndex (1,2,8),true,(72397/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[47, 26, 91, 95, 101, 85, 7],⟨areaIndex (1,7,8),true,(125261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[47, 62, 21, 97, 106, 18, 89],⟨areaIndex (1,2,7),true,(64687/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[46, 57, 25, 93, 12, 4, 59],⟨areaIndex (4,7,8),true,(116341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[46, 81, 88, 1, 45, 43],⟨areaIndex (1,4,7),false,(379297/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[47, 82, 89, 2, 45, 43],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (1,4,7),false,(379297/500000)⟩, ⟨areaIndex (4,7,8),true,(116341/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(64687/500000)⟩, ⟨areaIndex (1,7,8),true,(125261/1000000)⟩, ⟨areaIndex (1,2,8),true,(72397/500000)⟩,
   ⟨areaIndex (7,8,9),true,(24601/250000)⟩, ⟨areaIndex (4,5,7),true,(113489/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(148157/500000)⟩, ⟨areaIndex (3,4,8),true,(12383/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[47, 79, 89, 5, 48, 8],⟨areaIndex (2,3,8),false,(631343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 3, 5, 90, 108, 99, 14],⟨areaIndex (0,5,8),true,(117301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[2, 63, 6, 89, 95, 22, 73],⟨areaIndex (2,8,9),true,(61409/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[11, 36, 30, 86, 50, 48],⟨areaIndex (1,4,7),false,(756459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 36, 81, 87, 114, 113, 111],⟨areaIndex (0,1,7),true,(11707/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 36, 81, 87, 115, 114, 112],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[5, 73, 78, 89, 86, 76, 69],⟨areaIndex (4,5,7),true,(60199/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[46, 67, 4, 83, 93, 77, 26],⟨areaIndex (3,4,8),true,(167567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[47, 68, 5, 84, 93, 26],⟨areaIndex (3,5,8),true,(145891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[48, 69, 6, 85, 49, 46],⟨areaIndex (3,8,9),false,(627581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[48, 72, 76, 43, 32, 26, 103],⟨areaIndex (1,2,7),true,(154851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[49, 73, 77, 44, 96, 91, 31],⟨areaIndex (2,5,7),true,(336839/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(336839/1000000)⟩, ⟨areaIndex (1,2,7),true,(154851/1000000)⟩, ⟨areaIndex (3,8,9),false,(627581/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(145891/1000000)⟩, ⟨areaIndex (3,4,8),true,(167567/1000000)⟩, ⟨areaIndex (4,5,7),true,(60199/500000)⟩,
   ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (0,1,7),true,(11707/100000)⟩, ⟨areaIndex (1,4,7),false,(756459/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(61409/500000)⟩, ⟨areaIndex (0,5,8),true,(117301/1000000)⟩, ⟨areaIndex (2,3,8),false,(631343/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[50, 74, 78, 45, 94, 91, 9],⟨areaIndex (2,7,8),true,(3869/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[51, 75, 79, 46, 4, 76, 73],⟨areaIndex (5,7,8),true,(100087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,6, true⟩,[4, 20, 80, 81, 98, 88, 87],⟨areaIndex (2,6,7),true,(30541/250000)⟩⟩, .regular ⟨.polynomial 28,[82, 1],⟨areaIndex (2,3,5),true,(699937/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 106, 99],⟨areaIndex (1,2,3),true,(340851/1000000)⟩⟩, .regular ⟨.polynomial 30,[100, 2, 85],⟨areaIndex (2,3,6),true,(77041/250000)⟩⟩,
   .regular ⟨.polynomial 31,[101, 5, 85],⟨areaIndex (2,3,8),true,(19363/62500)⟩⟩, .regular ⟨.polynomial 32,[95, 16, 79],⟨areaIndex (2,5,9),true,(154409/500000)⟩⟩,
   .regular ⟨.polynomial 33,[87, 86, 26],⟨areaIndex (3,8,9),true,(71101/250000)⟩⟩, .regular ⟨.polynomial 34,[4, 9, 31, 104, 30],⟨areaIndex (1,2,7),true,(156967/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 10, 105, 100, 31],⟨areaIndex (2,6,7),true,(6199/50000)⟩⟩, .regular ⟨.polynomial 3,[114, 106, 113, 7, 71],⟨areaIndex (3,5,7),true,(175723/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(175723/1000000)⟩, ⟨areaIndex (2,6,7),true,(6199/50000)⟩, ⟨areaIndex (1,2,7),true,(156967/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(71101/250000)⟩, ⟨areaIndex (2,5,9),true,(154409/500000)⟩, ⟨areaIndex (2,3,8),true,(19363/62500)⟩,
   ⟨areaIndex (2,3,6),true,(77041/250000)⟩, ⟨areaIndex (1,2,3),true,(340851/1000000)⟩, ⟨areaIndex (2,3,5),true,(699937/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(30541/250000)⟩, ⟨areaIndex (5,7,8),true,(100087/1000000)⟩, ⟨areaIndex (2,7,8),true,(3869/31250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[34, 15, 115, 100, 33],⟨areaIndex (1,5,8),true,(110349/1000000)⟩⟩, .regular ⟨.polynomial 4,[9, 85, 101, 43, 64],⟨areaIndex (3,5,8),true,(146693/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[135, 105, 126, 42, 20, 112, 80],⟨areaIndex (1,3,8),true,(54973/500000)⟩⟩, .regular ⟨.polynomial 38,[0, 7, 6, 37, 48, 103, 36],⟨areaIndex (1,8,9),true,(162569/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[133, 90, 130, 99, 45, 94, 36],⟨areaIndex (0,7,9),true,(83527/500000)⟩⟩, .regular ⟨.polynomial 11,[12, 91, 121, 100, 45, 95, 37],⟨areaIndex (1,7,9),true,(83799/500000)⟩⟩,
   .regular ⟨.polynomial 12,[100, 101, 110, 96, 14, 92, 38],⟨areaIndex (5,7,9),true,(69133/500000)⟩⟩, .regular ⟨.polynomial 39,[117, 91, 101, 28, 111, 10, 40],⟨areaIndex (4,8,9),true,(142597/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[132, 30, 6],⟨areaIndex (0,3,5),true,(178497/500000)⟩⟩, .regular ⟨.polynomial 13,[11, 123, 116],⟨areaIndex (1,2,3),true,(342967/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[124, 4, 100],⟨areaIndex (1,3,9),true,(176799/500000)⟩⟩, .regular ⟨.polynomial 41,[118, 12, 103],⟨areaIndex (2,3,6),true,(15499/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(15499/50000)⟩, ⟨areaIndex (1,3,9),true,(176799/500000)⟩, ⟨areaIndex (1,2,3),true,(342967/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(178497/500000)⟩, ⟨areaIndex (4,8,9),true,(142597/1000000)⟩, ⟨areaIndex (5,7,9),true,(69133/500000)⟩,
   ⟨areaIndex (1,7,9),true,(83799/500000)⟩, ⟨areaIndex (0,7,9),true,(83527/500000)⟩, ⟨areaIndex (1,8,9),true,(162569/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(54973/500000)⟩, ⟨areaIndex (3,5,8),true,(146693/1000000)⟩, ⟨areaIndex (1,5,8),true,(110349/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[12, 102, 5],⟨areaIndex (3,5,9),true,(406989/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (1,2,5),true,(342967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[90, 12, 36, 138, 148, 4, 0],⟨areaIndex (1,2,8),true,(152727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[91, 13, 37, 139, 34, 129, 51],⟨areaIndex (1,7,8),true,(129273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[87, 119, 129, 1, 10, 111, 102],⟨areaIndex (7,8,9),true,(101941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[86, 33, 130, 14, 148, 8, 139],⟨areaIndex (0,5,8),true,(120453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[42, 28, 2, 17, 135, 22, 113],⟨areaIndex (2,8,9),true,(126663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[86, 103, 15, 18, 135, 113, 62],⟨areaIndex (3,4,8),true,(170203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[53, 20, 32, 127, 154, 153, 151],⟨areaIndex (0,1,7),true,(6103/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[84, 105, 2, 121, 29, 8],⟨areaIndex (3,5,8),true,(2338/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[84, 108, 112, 79, 30, 126, 26],⟨areaIndex (2,5,7),true,(341291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[85, 109, 113, 80, 28, 126, 4],⟨areaIndex (2,7,8),true,(16087/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(16087/125000)⟩, ⟨areaIndex (2,5,7),true,(341291/1000000)⟩, ⟨areaIndex (3,5,8),true,(2338/15625)⟩,
   ⟨areaIndex (0,1,7),true,(6103/50000)⟩, ⟨areaIndex (3,4,8),true,(170203/1000000)⟩, ⟨areaIndex (2,8,9),true,(126663/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(120453/1000000)⟩, ⟨areaIndex (7,8,9),true,(101941/1000000)⟩, ⟨areaIndex (1,7,8),true,(129273/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(152727/1000000)⟩, ⟨areaIndex (1,2,5),true,(342967/1000000)⟩, ⟨areaIndex (3,5,9),true,(406989/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[86, 110, 114, 81, 2, 111, 108],⟨areaIndex (5,7,8),true,(100589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[86, 18, 115, 25, 15, 11, 142],⟨areaIndex (1,2,7),true,(82317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[87, 19, 116, 26, 14, 128, 123],⟨areaIndex (2,6,7),true,(5207/40000)⟩⟩, .regular ⟨.polynomial 28,[118, 2],⟨areaIndex (2,3,5),true,(700439/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 142, 135],⟨areaIndex (1,2,3),true,(175317/500000)⟩⟩, .regular ⟨.polynomial 30,[136, 2, 121],⟨areaIndex (2,3,6),true,(12647/40000)⟩⟩,
   .regular ⟨.polynomial 31,[137, 6, 121],⟨areaIndex (2,3,8),true,(39337/125000)⟩⟩, .regular ⟨.polynomial 32,[131, 12, 115],⟨areaIndex (2,5,9),true,(312663/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[123, 122, 15],⟨areaIndex (3,8,9),true,(287941/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 10, 19, 140, 66],⟨areaIndex (1,2,7),true,(2611/15625)⟩⟩,
   .regular ⟨.polynomial 3,[149, 141, 148, 6, 106],⟨areaIndex (3,5,7),true,(17579/100000)⟩⟩, .regular ⟨.polynomial 36,[21, 13, 150, 135, 68],⟨areaIndex (1,5,8),true,(29817/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(29817/250000)⟩, ⟨areaIndex (3,5,7),true,(17579/100000)⟩, ⟨areaIndex (1,2,7),true,(2611/15625)⟩,
   ⟨areaIndex (3,8,9),true,(287941/1000000)⟩, ⟨areaIndex (2,5,9),true,(312663/1000000)⟩, ⟨areaIndex (2,3,8),true,(39337/125000)⟩,
   ⟨areaIndex (2,3,6),true,(12647/40000)⟩, ⟨areaIndex (1,2,3),true,(175317/500000)⟩, ⟨areaIndex (2,3,5),true,(700439/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(5207/40000)⟩, ⟨areaIndex (1,2,7),true,(82317/500000)⟩, ⟨areaIndex (5,7,8),true,(100589/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 4,[8, 120, 136, 23, 99],⟨areaIndex (3,5,8),true,(1497/10000)⟩⟩, .regular ⟨.polynomial 42,[8, 19, 9, 55, 23, 161, 105],⟨areaIndex (0,2,8),true,(146329/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[154, 6, 81, 24, 27, 142, 71],⟨areaIndex (1,4,9),true,(88043/200000)⟩⟩, .regular ⟨.polynomial 38,[36, 7, 6, 25, 28, 139, 72],⟨areaIndex (1,8,9),true,(183037/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[173, 32, 164, 1, 58, 83, 114],⟨areaIndex (1,3,8),true,(3479/31250)⟩⟩, .regular ⟨.polynomial 11,[12, 127, 157, 136, 81, 131, 73],⟨areaIndex (1,7,9),true,(8443/50000)⟩⟩,
   .regular ⟨.polynomial 12,[136, 137, 146, 132, 14, 128, 74],⟨areaIndex (5,7,9),true,(138331/1000000)⟩⟩, .regular ⟨.polynomial 40,[167, 25, 6],⟨areaIndex (0,3,5),true,(363153/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 158, 151],⟨areaIndex (1,2,3),true,(22069/62500)⟩⟩, .regular ⟨.polynomial 14,[159, 3, 135],⟨areaIndex (1,3,9),true,(17743/50000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 136, 3],⟨areaIndex (3,5,9),true,(407121/1000000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (1,2,5),true,(22069/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(22069/62500)⟩, ⟨areaIndex (3,5,9),true,(407121/1000000)⟩, ⟨areaIndex (1,3,9),true,(17743/50000)⟩,
   ⟨areaIndex (1,2,3),true,(22069/62500)⟩, ⟨areaIndex (0,3,5),true,(363153/1000000)⟩, ⟨areaIndex (5,7,9),true,(138331/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(8443/50000)⟩, ⟨areaIndex (1,3,8),true,(3479/31250)⟩, ⟨areaIndex (1,8,9),true,(183037/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(88043/200000)⟩, ⟨areaIndex (0,2,8),true,(146329/1000000)⟩, ⟨areaIndex (3,5,8),true,(1497/10000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[124, 11, 30, 172, 182, 3, 0],⟨areaIndex (1,2,8),true,(156081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[125, 12, 31, 173, 28, 163, 85],⟨areaIndex (1,7,8),true,(32551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[122, 157, 164, 16, 68, 12, 174],⟨areaIndex (0,7,8),true,(101221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[122, 154, 164, 2, 9, 146, 137],⟨areaIndex (7,8,9),true,(25523/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[121, 32, 165, 11, 183, 8, 174],⟨areaIndex (0,5,8),true,(121093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[77, 28, 3, 17, 170, 21, 148],⟨areaIndex (2,8,9),true,(12751/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[121, 138, 14, 18, 92, 71, 140],⟨areaIndex (4,7,8),true,(6181/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[88, 20, 32, 162, 189, 188, 186],⟨areaIndex (0,1,7),true,(30611/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[89, 21, 33, 163, 11, 8],⟨areaIndex (1,2,7),true,(169073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[120, 141, 3, 157, 29, 10],⟨areaIndex (3,5,8),true,(74859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[120, 144, 148, 115, 30, 162, 26],⟨areaIndex (2,5,7),true,(342117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[121, 145, 149, 116, 28, 162, 5],⟨areaIndex (2,7,8),true,(64759/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(64759/500000)⟩, ⟨areaIndex (2,5,7),true,(342117/1000000)⟩, ⟨areaIndex (3,5,8),true,(74859/500000)⟩,
   ⟨areaIndex (1,2,7),true,(169073/1000000)⟩, ⟨areaIndex (0,1,7),true,(30611/250000)⟩, ⟨areaIndex (4,7,8),true,(6181/50000)⟩,
   ⟨areaIndex (2,8,9),true,(12751/100000)⟩, ⟨areaIndex (0,5,8),true,(121093/1000000)⟩, ⟨areaIndex (7,8,9),true,(25523/250000)⟩,
   ⟨areaIndex (0,7,8),true,(101221/1000000)⟩, ⟨areaIndex (1,7,8),true,(32551/250000)⟩, ⟨areaIndex (1,2,8),true,(156081/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[122, 146, 150, 117, 2, 147, 144],⟨areaIndex (5,7,8),true,(503/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[122, 18, 151, 26, 31, 163, 158],⟨areaIndex (2,6,7),true,(26251/200000)⟩⟩,
   .regular ⟨.polynomial 28,[153, 1],⟨areaIndex (2,3,5),true,(14009/20000)⟩⟩, .regular ⟨.polynomial 45,[10, 12, 2],⟨areaIndex (0,5,7),true,(161457/500000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 178, 171],⟨areaIndex (1,2,3),true,(355073/1000000)⟩⟩, .regular ⟨.polynomial 30,[172, 3, 157],⟨areaIndex (2,3,6),true,(63451/200000)⟩⟩,
   .regular ⟨.polynomial 31,[173, 6, 157],⟨areaIndex (2,3,8),true,(157759/500000)⟩⟩, .regular ⟨.polynomial 32,[167, 13, 151],⟨areaIndex (2,5,9),true,(31351/100000)⟩⟩,
   .regular ⟨.polynomial 33,[159, 158, 16],⟨areaIndex (3,8,9),true,(72023/250000)⟩⟩, .regular ⟨.polynomial 34,[4, 10, 21, 176, 102],⟨areaIndex (1,2,7),true,(85069/500000)⟩⟩,
   .regular ⟨.polynomial 3,[185, 177, 184, 7, 142],⟨areaIndex (3,5,7),true,(10987/62500)⟩⟩, .regular ⟨.polynomial 36,[23, 13, 186, 171, 104],⟨areaIndex (1,5,8),true,(60487/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(60487/500000)⟩, ⟨areaIndex (3,5,7),true,(10987/62500)⟩, ⟨areaIndex (1,2,7),true,(85069/500000)⟩,
   ⟨areaIndex (3,8,9),true,(72023/250000)⟩, ⟨areaIndex (2,5,9),true,(31351/100000)⟩, ⟨areaIndex (2,3,8),true,(157759/500000)⟩,
   ⟨areaIndex (2,3,6),true,(63451/200000)⟩, ⟨areaIndex (1,2,3),true,(355073/1000000)⟩, ⟨areaIndex (0,5,7),true,(161457/500000)⟩,
   ⟨areaIndex (2,3,5),true,(14009/20000)⟩, ⟨areaIndex (2,6,7),true,(26251/200000)⟩, ⟨areaIndex (5,7,8),true,(503/5000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 4,[9, 156, 172, 25, 135],⟨areaIndex (3,5,8),true,(3743/25000)⟩⟩, .regular ⟨.polynomial 42,[8, 20, 10, 91, 25, 197, 141],⟨areaIndex (0,2,8),true,(37013/250000)⟩⟩,
   .regular ⟨.polynomial 38,[33, 6, 5, 26, 28, 174, 107],⟨areaIndex (1,8,9),true,(11689/62500)⟩⟩, .regular ⟨.polynomial 12,[169, 170, 179, 165, 12, 161, 107],⟨areaIndex (5,7,9),true,(34583/250000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 190, 183],⟨areaIndex (1,2,3),true,(178069/500000)⟩⟩, .regular ⟨.polynomial 25,[0],⟨areaIndex (1,2,5),true,(178069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[154, 5, 25, 202, 22, 192, 114],⟨areaIndex (1,7,8),true,(13027/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[151, 186, 193, 9, 97, 5, 203],⟨areaIndex (0,7,8),true,(25363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[100, 25, 1, 193, 211, 202, 16],⟨areaIndex (0,5,8),true,(24253/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[105, 20, 2, 9, 198, 13, 176],⟨areaIndex (2,8,9),true,(6383/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[149, 166, 7, 10, 120, 99, 168],⟨areaIndex (4,7,8),true,(24747/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[116, 12, 24, 190, 217, 216, 214],⟨areaIndex (0,1,7),true,(30629/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(30629/250000)⟩, ⟨areaIndex (4,7,8),true,(24747/200000)⟩, ⟨areaIndex (2,8,9),true,(6383/50000)⟩,
   ⟨areaIndex (0,5,8),true,(24253/200000)⟩, ⟨areaIndex (0,7,8),true,(25363/250000)⟩, ⟨areaIndex (1,7,8),true,(13027/100000)⟩,
   ⟨areaIndex (1,2,5),true,(178069/500000)⟩, ⟨areaIndex (1,2,3),true,(178069/500000)⟩, ⟨areaIndex (5,7,9),true,(34583/250000)⟩,
   ⟨areaIndex (1,8,9),true,(11689/62500)⟩, ⟨areaIndex (0,2,8),true,(37013/250000)⟩, ⟨areaIndex (3,5,8),true,(3743/25000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[117, 13, 25, 191, 7, 6],⟨areaIndex (1,2,7),true,(3417/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[118, 12, 185, 18, 7, 200],⟨areaIndex (1,5,8),true,(30369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[148, 172, 176, 143, 23, 190, 18],⟨areaIndex (2,5,7),true,(171143/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[149, 173, 177, 144, 20, 190, 5],⟨areaIndex (2,7,8),true,(129657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[149, 12, 178, 17, 22, 190, 185],⟨areaIndex (2,6,7),true,(1643/12500)⟩⟩, .regular ⟨.polynomial 45,[8, 9, 28],⟨areaIndex (0,5,7),true,(323317/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 204, 197],⟨areaIndex (1,2,3),true,(7137/20000)⟩⟩, .regular ⟨.polynomial 30,[198, 2, 183],⟨areaIndex (2,3,6),true,(992/3125)⟩⟩,
   .regular ⟨.polynomial 31,[199, 4, 183],⟨areaIndex (2,3,8),true,(315657/1000000)⟩⟩, .regular ⟨.polynomial 32,[193, 11, 177],⟨areaIndex (2,5,9),true,(15683/50000)⟩⟩,
   .regular ⟨.polynomial 34,[3, 7, 16, 201, 127],⟨areaIndex (1,2,7),true,(34237/200000)⟩⟩, .regular ⟨.polynomial 13,[0, 209, 202],⟨areaIndex (1,2,3),true,(71437/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(71437/200000)⟩, ⟨areaIndex (1,2,7),true,(34237/200000)⟩, ⟨areaIndex (2,5,9),true,(15683/50000)⟩,
   ⟨areaIndex (2,3,8),true,(315657/1000000)⟩, ⟨areaIndex (2,3,6),true,(992/3125)⟩, ⟨areaIndex (1,2,3),true,(7137/20000)⟩,
   ⟨areaIndex (0,5,7),true,(323317/1000000)⟩, ⟨areaIndex (2,6,7),true,(1643/12500)⟩, ⟨areaIndex (2,7,8),true,(129657/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(171143/500000)⟩, ⟨areaIndex (1,5,8),true,(30369/250000)⟩, ⟨areaIndex (1,2,7),true,(3417/20000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[0],⟨areaIndex (1,2,5),true,(71437/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[173, 24, 16, 221, 13, 211, 133],⟨areaIndex (1,7,8),true,(65141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[118, 15, 0, 211, 229, 220, 8],⟨areaIndex (0,5,8),true,(24263/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[123, 38, 1, 13, 216, 5, 194],⟨areaIndex (2,8,9),true,(127687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[133, 29, 13, 207, 234, 233, 231],⟨areaIndex (0,1,7),true,(12253/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[134, 30, 14, 208, 5, 4],⟨areaIndex (1,2,7),true,(171419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[135, 29, 202, 9, 5, 217],⟨areaIndex (1,5,8),true,(7603/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[165, 189, 193, 160, 40, 207, 9],⟨areaIndex (2,5,7),true,(68463/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[165, 28, 194, 33, 12, 206, 201],⟨areaIndex (2,6,7),true,(8217/62500)⟩⟩, .regular ⟨.polynomial 29,[3, 219, 212],⟨areaIndex (1,2,3),true,(357419/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[213, 1, 198],⟨areaIndex (2,3,6),true,(9921/31250)⟩⟩, .regular ⟨.polynomial 32,[207, 7, 191],⟨areaIndex (2,5,9),true,(313687/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(313687/1000000)⟩, ⟨areaIndex (2,3,6),true,(9921/31250)⟩, ⟨areaIndex (1,2,3),true,(357419/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(8217/62500)⟩, ⟨areaIndex (2,5,7),true,(68463/200000)⟩, ⟨areaIndex (1,5,8),true,(7603/62500)⟩,
   ⟨areaIndex (1,2,7),true,(171419/1000000)⟩, ⟨areaIndex (0,1,7),true,(12253/100000)⟩, ⟨areaIndex (2,8,9),true,(127687/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(24263/200000)⟩, ⟨areaIndex (1,7,8),true,(65141/500000)⟩, ⟨areaIndex (1,2,5),true,(71437/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 34,[2, 4, 11, 215, 141],⟨areaIndex (1,2,7),true,(171519/1000000)⟩⟩, .regular ⟨.polynomial 13,[0, 223, 216],⟨areaIndex (1,2,3),true,(357519/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[0],⟨areaIndex (1,2,5),true,(357519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[187, 38, 12, 235, 10, 225, 147],⟨areaIndex (1,7,8),true,(26057/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[136, 51, 0, 9, 229, 4, 207],⟨areaIndex (2,8,9),true,(31923/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[146, 42, 9, 220, 3, 2],⟨areaIndex (1,2,7),true,(171591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[176, 200, 204, 171, 51, 218, 6],⟨areaIndex (2,5,7),true,(342321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[176, 39, 205, 44, 8, 217, 212],⟨areaIndex (2,6,7),true,(131477/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 230, 223],⟨areaIndex (1,2,3),true,(357591/1000000)⟩⟩, .regular ⟨.polynomial 30,[224, 1, 209],⟨areaIndex (2,3,6),true,(317477/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[218, 5, 202],⟨areaIndex (2,5,9),true,(78423/250000)⟩⟩, .regular ⟨.polynomial 34,[2, 4, 8, 226, 152],⟨areaIndex (1,2,7),true,(8581/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(8581/50000)⟩, ⟨areaIndex (2,5,9),true,(78423/250000)⟩, ⟨areaIndex (2,3,6),true,(317477/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(357591/1000000)⟩, ⟨areaIndex (2,6,7),true,(131477/1000000)⟩, ⟨areaIndex (2,5,7),true,(342321/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(171591/1000000)⟩, ⟨areaIndex (2,8,9),true,(31923/250000)⟩, ⟨areaIndex (1,7,8),true,(26057/200000)⟩,
   ⟨areaIndex (1,2,5),true,(357519/1000000)⟩, ⟨areaIndex (1,2,3),true,(357519/1000000)⟩, ⟨areaIndex (1,2,7),true,(171519/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 13,[0, 234, 227],⟨areaIndex (1,2,3),true,(17881/50000)⟩⟩, .regular ⟨.polynomial 25,[0],⟨areaIndex (1,2,5),true,(17881/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[155, 51, 7, 229, 1, 0],⟨areaIndex (1,2,7),true,(85821/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[185, 209, 213, 180, 60, 227, 4],⟨areaIndex (2,5,7),true,(171161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[185, 48, 214, 53, 6, 226, 221],⟨areaIndex (2,6,7),true,(65739/500000)⟩⟩, .regular ⟨.polynomial 29,[2, 239, 232],⟨areaIndex (1,2,3),true,(178821/500000)⟩⟩,
   .regular ⟨.polynomial 30,[233, 1, 218],⟨areaIndex (2,3,6),true,(158739/500000)⟩⟩, .regular ⟨.polynomial 34,[1, 3, 5, 234, 160],⟨areaIndex (1,2,7),true,(3433/20000)⟩⟩,
   .regular ⟨.polynomial 13,[0, 242, 235],⟨areaIndex (1,2,3),true,(7153/20000)⟩⟩, .regular ⟨.polynomial 25,[0],⟨areaIndex (1,2,5),true,(7153/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[163, 59, 6, 237, 1, 0],⟨areaIndex (1,2,7),true,(171657/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 245, 238],⟨areaIndex (1,2,3),true,(357657/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(357657/1000000)⟩, ⟨areaIndex (1,2,7),true,(171657/1000000)⟩, ⟨areaIndex (1,2,5),true,(7153/20000)⟩,
   ⟨areaIndex (1,2,3),true,(7153/20000)⟩, ⟨areaIndex (1,2,7),true,(3433/20000)⟩, ⟨areaIndex (2,3,6),true,(158739/500000)⟩,
   ⟨areaIndex (1,2,3),true,(178821/500000)⟩, ⟨areaIndex (2,6,7),true,(65739/500000)⟩, ⟨areaIndex (2,5,7),true,(171161/500000)⟩,
   ⟨areaIndex (1,2,7),true,(85821/500000)⟩, ⟨areaIndex (1,2,5),true,(17881/50000)⟩, ⟨areaIndex (1,2,3),true,(17881/50000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 34,[0, 8, 2, 239, 165],⟨areaIndex (1,2,7),true,(171659/1000000)⟩⟩, .regular ⟨.polynomial 13,[0, 247, 240],⟨areaIndex (1,2,3),true,(357659/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[0],⟨areaIndex (1,2,5),true,(357659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[168, 64, 11, 242, 1, 0],⟨areaIndex (1,2,7),true,(171661/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 250, 243],⟨areaIndex (1,2,3),true,(357661/1000000)⟩⟩, .regular ⟨.polynomial 11,[0, 223, 253, 232, 177, 227, 169],⟨areaIndex (1,7,9),true,(169767/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[252, 0, 228],⟨areaIndex (1,3,9),true,(355767/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(355767/1000000)⟩, ⟨areaIndex (1,7,9),true,(169767/1000000)⟩, ⟨areaIndex (1,2,3),true,(357661/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(171661/1000000)⟩, ⟨areaIndex (1,2,5),true,(357659/1000000)⟩, ⟨areaIndex (1,2,3),true,(357659/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(171659/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(83527/500000)⟩, ⟨areaIndex (1,3,9),true,(355767/1000000)⟩, ⟨areaIndex (2,3,6),true,(158739/500000)⟩]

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
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmStage1
