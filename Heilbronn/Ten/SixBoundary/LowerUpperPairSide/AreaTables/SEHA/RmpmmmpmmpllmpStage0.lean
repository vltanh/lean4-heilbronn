module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLLmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(377123/1000000)), ((21139/200000),(78551/200000)), ((635743/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(78551/200000)), ((614811/1000000),(1)), ((21133/200000),(632689/1000000)), ((119863/1000000),(774649/1000000)), ((582293/1000000),(881851/1000000)), ((286917/1000000),(683183/1000000)), ((39739/200000),(126773/200000)), ((77367/250000),(809481/1000000)), ((49151/62500),(1)), ((119863/1000000),(509187/1000000))]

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
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,6) true,
   Bracket.fact (5,6,9) true, Bracket.fact (4,8,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (5,7,9) false, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,7,9) false, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(687969070941/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(290521928679/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(940875901/1000000000)⟩, ⟨areaIndex (2,3,4),false,(105626317/125000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,7),false,(758492921057/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(411492664307/500000000000)⟩,
   ⟨areaIndex (0,2,3),false,(844250376029/1000000000000)⟩, ⟨areaIndex (0,1,7),false,(452772889973/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(69135641487/200000000000)⟩,
   ⟨areaIndex (0,1,4),false,(78551/200000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(207339475071/500000000000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(393661/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(97819903/160000000)⟩, ⟨areaIndex (1,3,4),true,(121449/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(82953031773/200000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(214479987557/500000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (687969070941/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (290521928679/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (758492921057/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (82953031773/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 3 2 5 8 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 5 0 3 8 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 3 7 0 1 2 4

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 9 1 2 3 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 8 0 2 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 0 2 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 1 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 9 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,1,2,4)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,5,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,5,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,7,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((1),[(0,1,7)]), ((-1),[(0,4,7)]), ((-93/125),[])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,4)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[(0,1,7)]), ((-1),[(0,5,7)]), ((-93/125),[])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,5)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[(0,1,5)]), ((-1),[(1,5,7)]), ((-93/125),[])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,5)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-1),[(0,2,4),(0,4,7)]), ((-105741/100000),[(0,2,4)]), ((105741/100000),[(0,2,7)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 2 9 7 4 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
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

def terms30 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((20164/15625),[(2,5,9)]), ((-20164/15625),[(2,4,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (1,2,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,3,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,5,9) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (3,8,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 4 0 1 3 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 5 1 3 8 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 8 9 2 3 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,5,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,2,3) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,6,9) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[69, 38, 63, 51, 9],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 1,[64, 37, 63, 40, 3],⟨areaIndex (0,2,8),true,(31147/200000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 37, 43, 42, 5],⟨areaIndex (2,4,9),true,(150543/1000000)⟩⟩, .regular ⟨.polynomial 3,[53, 45, 51, 47, 13],⟨areaIndex (3,4,7),true,(136943/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 46, 52, 47, 14],⟨areaIndex (3,5,7),true,(174927/1000000)⟩⟩, .regular ⟨.polynomial 5,[72, 44, 68, 52, 14],⟨areaIndex (0,4,8),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 6,[49, 29, 42, 38, 7],⟨areaIndex (3,5,8),true,(13153/100000)⟩⟩, .regular ⟨.polynomial 7,[43, 65, 30, 71, 42, 66, 22],⟨areaIndex (2,8,9),true,(104287/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[67, 43, 36, 70, 66, 44, 11],⟨areaIndex (0,8,9),true,(137887/1000000)⟩⟩, .regular ⟨.polynomial 9,[78, 5, 72, 57, 76, 51, 18],⟨areaIndex (0,3,7),true,(28067/250000)⟩⟩,
   .regular ⟨.polynomial 10,[63, 35, 52, 56, 58, 7, 10],⟨areaIndex (1,2,7),true,(55157/500000)⟩⟩, .regular ⟨.polynomial 11,[74, 33, 8, 65, 10, 37, 23],⟨areaIndex (2,7,8),true,(49603/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(49603/500000)⟩, ⟨areaIndex (1,2,7),true,(55157/500000)⟩, ⟨areaIndex (0,3,7),true,(28067/250000)⟩,
   ⟨areaIndex (0,8,9),true,(137887/1000000)⟩, ⟨areaIndex (2,8,9),true,(104287/1000000)⟩, ⟨areaIndex (3,5,8),true,(13153/100000)⟩,
   ⟨areaIndex (0,4,8),true,(47927/500000)⟩, ⟨areaIndex (3,5,7),true,(174927/1000000)⟩, ⟨areaIndex (3,4,7),true,(136943/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(150543/1000000)⟩, ⟨areaIndex (0,2,8),true,(31147/200000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[76, 37, 72, 46, 75, 41, 16],⟨areaIndex (0,7,9),true,(84619/500000)⟩⟩, .regular ⟨.polynomial 13,[66, 38, 63, 47, 65, 42, 17],⟨areaIndex (1,7,9),true,(32061/250000)⟩⟩,
   .regular ⟨.polynomial 14,[47, 48, 54, 43, 57, 39, 18],⟨areaIndex (5,7,9),true,(117321/1000000)⟩⟩, .regular ⟨.polynomial 15,[84, 36, 78],⟨areaIndex (1,2,4),true,(78849/200000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 3, 45],⟨areaIndex (0,3,9),true,(187253/500000)⟩⟩, .regular ⟨.polynomial 17,[6, 65, 59],⟨areaIndex (1,2,3),true,(148157/500000)⟩⟩,
   .regular ⟨.polynomial 18,[66, 4, 47],⟨areaIndex (1,3,9),true,(78561/250000)⟩⟩, .regular ⟨.polynomial 19,[61, 7, 49],⟨areaIndex (2,3,8),true,(142603/500000)⟩⟩,
   .regular ⟨.polynomial 20,[56, 8, 44],⟨areaIndex (2,5,7),true,(142603/500000)⟩⟩, .regular ⟨.polynomial 21,[57, 13, 44],⟨areaIndex (2,5,9),true,(290287/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 51, 7],⟨areaIndex (3,5,9),true,(12039/31250)⟩⟩, .regular ⟨.polynomial 23,[42],⟨areaIndex (0,4,7),true,(291227/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(291227/1000000)⟩, ⟨areaIndex (3,5,9),true,(12039/31250)⟩, ⟨areaIndex (2,5,9),true,(290287/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(142603/500000)⟩, ⟨areaIndex (2,3,8),true,(142603/500000)⟩, ⟨areaIndex (1,3,9),true,(78561/250000)⟩,
   ⟨areaIndex (1,2,3),true,(148157/500000)⟩, ⟨areaIndex (0,3,9),true,(187253/500000)⟩, ⟨areaIndex (1,2,4),true,(78849/200000)⟩,
   ⟨areaIndex (5,7,9),true,(117321/1000000)⟩, ⟨areaIndex (1,7,9),true,(32061/250000)⟩, ⟨areaIndex (0,7,9),true,(84619/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[43],⟨areaIndex (0,5,7),true,(291227/1000000)⟩⟩, .regular ⟨.polynomial 25,[45],⟨areaIndex (1,5,7),true,(398321/1000000)⟩⟩,
   .support 26 ⟨areaIndex (0,2,4), areaIndex (0,4,7), areaIndex (0,2,7), (105741/100000)⟩ [89, 39] ⟨areaIndex (0,2,7),true,(39237/200000)⟩, .regular ⟨.polynomial 27,[9],⟨areaIndex (1,2,5),true,(148157/500000)⟩⟩,
   .regular ⟨.polynomial 28,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 29,[69],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[48, 72, 20, 3, 87, 70, 63],⟨areaIndex (4,5,7),true,(58867/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[48, 70, 25, 29, 18, 65, 56],⟨areaIndex (7,8,9),true,(20323/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[47, 25, 87, 91, 97, 80, 6],⟨areaIndex (1,7,8),true,(125261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[47, 62, 20, 23, 102, 15, 84],⟨areaIndex (1,2,7),true,(136713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[45, 57, 25, 89, 10, 3, 59],⟨areaIndex (4,7,8),true,(5891/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[45, 77, 83, 1, 44, 42],⟨areaIndex (1,4,7),false,(379297/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(379297/500000)⟩, ⟨areaIndex (4,7,8),true,(5891/50000)⟩, ⟨areaIndex (1,2,7),true,(136713/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(125261/1000000)⟩, ⟨areaIndex (7,8,9),true,(20323/200000)⟩, ⟨areaIndex (4,5,7),true,(58867/500000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(148157/500000)⟩,
   ⟨areaIndex (0,2,7),true,(39237/200000)⟩, ⟨areaIndex (1,5,7),true,(398321/1000000)⟩, ⟨areaIndex (0,5,7),true,(291227/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[46, 78, 84, 2, 44, 42],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 2, 4, 84, 103, 94, 12],⟨areaIndex (0,5,8),true,(117301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[1, 62, 5, 83, 89, 16, 72],⟨areaIndex (2,8,9),true,(61409/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 34, 18, 81, 108, 107, 105],⟨areaIndex (0,1,7),true,(58803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 33, 76, 20, 109, 108, 106],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[42, 64, 2, 77, 84, 18],⟨areaIndex (3,5,8),true,(145893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[42, 67, 71, 38, 24, 26, 93],⟨areaIndex (1,2,7),true,(160613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[43, 68, 72, 39, 86, 83, 21],⟨areaIndex (2,5,7),true,(336839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[44, 69, 73, 40, 24, 83, 5],⟨areaIndex (2,7,8),true,(779/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[45, 70, 74, 41, 3, 72, 68],⟨areaIndex (5,7,8),true,(100087/1000000)⟩⟩,
   .support 30 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [24, 48] ⟨areaIndex (2,4,9),true,(31917/200000)⟩, .regular ⟨.polynomial 31,[77, 1],⟨areaIndex (2,3,5),true,(699937/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(699937/1000000)⟩, ⟨areaIndex (2,4,9),true,(31917/200000)⟩, ⟨areaIndex (5,7,8),true,(100087/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(779/6250)⟩, ⟨areaIndex (2,5,7),true,(336839/1000000)⟩, ⟨areaIndex (1,2,7),true,(160613/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(145893/1000000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (0,1,7),true,(58803/500000)⟩,
   ⟨areaIndex (2,8,9),true,(61409/500000)⟩, ⟨areaIndex (0,5,8),true,(117301/1000000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[5, 96, 90],⟨areaIndex (1,2,3),true,(346613/1000000)⟩⟩, .regular ⟨.polynomial 33,[91, 4, 79],⟨areaIndex (2,3,8),true,(3883/12500)⟩⟩,
   .regular ⟨.polynomial 34,[86, 11, 73],⟨areaIndex (2,5,9),true,(154409/500000)⟩⟩, .regular ⟨.polynomial 35,[81, 80, 19],⟨areaIndex (3,8,9),true,(57523/200000)⟩⟩,
   .regular ⟨.polynomial 0,[121, 5, 115, 103, 61],⟨areaIndex (0,2,9),true,(102313/1000000)⟩⟩, .regular ⟨.polynomial 2,[97, 2, 94, 93, 24],⟨areaIndex (2,4,9),true,(84899/500000)⟩⟩,
   .regular ⟨.polynomial 4,[103, 96, 102, 6, 64],⟨areaIndex (3,5,7),true,(175723/1000000)⟩⟩, .regular ⟨.polynomial 36,[27, 13, 104, 91, 26],⟨areaIndex (1,5,8),true,(2207/20000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 79, 92, 33, 57],⟨areaIndex (3,5,8),true,(29339/200000)⟩⟩, .regular ⟨.polynomial 37,[125, 96, 116, 41, 16, 101, 74],⟨areaIndex (1,3,8),true,(22961/200000)⟩⟩,
   .regular ⟨.polynomial 8,[117, 7, 6, 120, 41, 94, 29],⟨areaIndex (0,8,9),true,(158537/1000000)⟩⟩, .regular ⟨.polynomial 38,[1, 8, 7, 31, 40, 95, 30],⟨areaIndex (1,8,9),true,(165273/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(165273/1000000)⟩, ⟨areaIndex (0,8,9),true,(158537/1000000)⟩, ⟨areaIndex (1,3,8),true,(22961/200000)⟩,
   ⟨areaIndex (3,5,8),true,(29339/200000)⟩, ⟨areaIndex (1,5,8),true,(2207/20000)⟩, ⟨areaIndex (3,5,7),true,(175723/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(84899/500000)⟩, ⟨areaIndex (0,2,9),true,(102313/1000000)⟩, ⟨areaIndex (3,8,9),true,(57523/200000)⟩,
   ⟨areaIndex (2,5,9),true,(154409/500000)⟩, ⟨areaIndex (2,3,8),true,(3883/12500)⟩, ⟨areaIndex (1,2,3),true,(346613/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 12,[124, 85, 120, 94, 123, 89, 30],⟨areaIndex (0,7,9),true,(198347/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 86, 111, 95, 45, 90, 31],⟨areaIndex (1,7,9),true,(2717/15625)⟩⟩,
   .regular ⟨.polynomial 14,[95, 96, 102, 91, 14, 87, 32],⟨areaIndex (5,7,9),true,(69133/500000)⟩⟩, .regular ⟨.polynomial 39,[107, 86, 96, 24, 103, 11, 34],⟨areaIndex (4,8,9),true,(28717/200000)⟩⟩,
   .regular ⟨.polynomial 16,[54, 3, 93],⟨areaIndex (0,3,9),true,(80723/200000)⟩⟩, .regular ⟨.polynomial 40,[27, 6, 88],⟨areaIndex (0,5,9),true,(184419/500000)⟩⟩,
   .regular ⟨.polynomial 18,[114, 4, 95],⟨areaIndex (1,3,9),true,(22493/62500)⟩⟩, .regular ⟨.polynomial 22,[12, 96, 4],⟨areaIndex (3,5,9),true,(406989/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[19],⟨areaIndex (1,2,5),true,(346613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[86, 108, 63, 67, 8, 103, 94],⟨areaIndex (7,8,9),true,(13113/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[85, 13, 32, 129, 30, 118, 44],⟨areaIndex (1,7,8),true,(129363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[76, 7, 11, 118, 137, 128, 5],⟨areaIndex (0,5,8),true,(30421/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(30421/250000)⟩, ⟨areaIndex (1,7,8),true,(129363/1000000)⟩, ⟨areaIndex (7,8,9),true,(13113/125000)⟩,
   ⟨areaIndex (1,2,5),true,(346613/1000000)⟩, ⟨areaIndex (3,5,9),true,(406989/1000000)⟩, ⟨areaIndex (1,3,9),true,(22493/62500)⟩,
   ⟨areaIndex (0,5,9),true,(184419/500000)⟩, ⟨areaIndex (0,3,9),true,(80723/200000)⟩, ⟨areaIndex (4,8,9),true,(28717/200000)⟩,
   ⟨areaIndex (5,7,9),true,(69133/500000)⟩, ⟨areaIndex (1,7,9),true,(2717/15625)⟩, ⟨areaIndex (0,7,9),true,(198347/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[35, 26, 1, 16, 123, 21, 106],⟨areaIndex (2,8,9),true,(126687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[44, 18, 29, 115, 142, 141, 139],⟨areaIndex (0,1,7),true,(6103/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[75, 97, 1, 110, 26, 6],⟨areaIndex (3,5,8),true,(74817/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[75, 100, 104, 71, 139, 138, 22],⟨areaIndex (0,2,7),true,(1803/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[76, 101, 105, 72, 27, 60, 127],⟨areaIndex (1,2,7),true,(83677/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[77, 102, 106, 73, 29, 117, 26],⟨areaIndex (2,5,7),true,(341291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[78, 103, 107, 74, 28, 117, 5],⟨areaIndex (2,7,8),true,(32203/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[79, 104, 108, 75, 4, 106, 102],⟨areaIndex (5,7,8),true,(100589/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[110, 0],⟨areaIndex (2,3,5),true,(700439/1000000)⟩⟩, .regular ⟨.polynomial 41,[5, 71, 123],⟨areaIndex (0,2,3),true,(430643/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 130, 124],⟨areaIndex (1,2,3),true,(176677/500000)⟩⟩, .regular ⟨.polynomial 33,[125, 4, 113],⟨areaIndex (2,3,8),true,(78703/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(78703/250000)⟩, ⟨areaIndex (1,2,3),true,(176677/500000)⟩, ⟨areaIndex (0,2,3),true,(430643/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(700439/1000000)⟩, ⟨areaIndex (5,7,8),true,(100589/1000000)⟩, ⟨areaIndex (2,7,8),true,(32203/250000)⟩,
   ⟨areaIndex (2,5,7),true,(341291/1000000)⟩, ⟨areaIndex (1,2,7),true,(83677/500000)⟩, ⟨areaIndex (0,2,7),true,(1803/8000)⟩,
   ⟨areaIndex (3,5,8),true,(74817/500000)⟩, ⟨areaIndex (0,1,7),true,(6103/50000)⟩, ⟨areaIndex (2,8,9),true,(126687/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 34,[120, 11, 107],⟨areaIndex (2,5,9),true,(312687/1000000)⟩⟩, .regular ⟨.polynomial 35,[115, 114, 15],⟨areaIndex (3,8,9),true,(36363/125000)⟩⟩,
   .regular ⟨.polynomial 0,[155, 32, 149, 137, 95],⟨areaIndex (0,2,9),true,(103537/1000000)⟩⟩, .regular ⟨.polynomial 42,[4, 9, 18, 129, 58],⟨areaIndex (1,2,7),true,(84251/500000)⟩⟩,
   .regular ⟨.polynomial 4,[137, 130, 136, 7, 98],⟨areaIndex (3,5,7),true,(17579/100000)⟩⟩, .regular ⟨.polynomial 36,[20, 14, 138, 125, 60],⟨areaIndex (1,5,8),true,(11987/100000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 113, 126, 22, 91],⟨areaIndex (3,5,8),true,(74851/500000)⟩⟩, .regular ⟨.polynomial 8,[150, 6, 5, 153, 26, 127, 62],⟨areaIndex (0,8,9),true,(16293/100000)⟩⟩,
   .regular ⟨.polynomial 38,[34, 7, 6, 23, 25, 128, 63],⟨areaIndex (1,8,9),true,(3753/20000)⟩⟩, .regular ⟨.polynomial 12,[11, 118, 153, 127, 156, 122, 63],⟨areaIndex (0,7,9),true,(49641/250000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 119, 144, 128, 78, 123, 64],⟨areaIndex (1,7,9),true,(174757/1000000)⟩⟩, .regular ⟨.polynomial 14,[128, 129, 135, 124, 14, 120, 65],⟨areaIndex (5,7,9),true,(138331/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(138331/1000000)⟩, ⟨areaIndex (1,7,9),true,(174757/1000000)⟩, ⟨areaIndex (0,7,9),true,(49641/250000)⟩,
   ⟨areaIndex (1,8,9),true,(3753/20000)⟩, ⟨areaIndex (0,8,9),true,(16293/100000)⟩, ⟨areaIndex (3,5,8),true,(74851/500000)⟩,
   ⟨areaIndex (1,5,8),true,(11987/100000)⟩, ⟨areaIndex (3,5,7),true,(17579/100000)⟩, ⟨areaIndex (1,2,7),true,(84251/500000)⟩,
   ⟨areaIndex (0,2,9),true,(103537/1000000)⟩, ⟨areaIndex (3,8,9),true,(36363/125000)⟩, ⟨areaIndex (2,5,9),true,(312687/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 39,[140, 119, 129, 23, 136, 10, 67],⟨areaIndex (4,8,9),true,(144993/1000000)⟩⟩, .regular ⟨.polynomial 16,[87, 3, 126],⟨areaIndex (0,3,9),true,(50479/125000)⟩⟩,
   .regular ⟨.polynomial 40,[26, 6, 121],⟨areaIndex (0,5,9),true,(188807/500000)⟩⟩, .regular ⟨.polynomial 17,[11, 147, 141],⟨areaIndex (1,2,3),true,(177251/500000)⟩⟩,
   .regular ⟨.polynomial 18,[148, 5, 129],⟨areaIndex (1,3,9),true,(360757/1000000)⟩⟩, .regular ⟨.polynomial 22,[12, 130, 5],⟨areaIndex (3,5,9),true,(407121/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (1,2,5),true,(177251/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[120, 142, 97, 101, 9, 137, 128],⟨areaIndex (7,8,9),true,(104929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[119, 13, 32, 163, 30, 152, 78],⟨areaIndex (1,7,8),true,(32551/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[110, 8, 12, 152, 171, 162, 6],⟨areaIndex (0,5,8),true,(122597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[69, 26, 1, 16, 157, 21, 140],⟨areaIndex (2,8,9),true,(63757/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[78, 18, 29, 149, 176, 175, 173],⟨areaIndex (0,1,7),true,(30611/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(30611/250000)⟩, ⟨areaIndex (2,8,9),true,(63757/500000)⟩, ⟨areaIndex (0,5,8),true,(122597/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(32551/250000)⟩, ⟨areaIndex (7,8,9),true,(104929/1000000)⟩, ⟨areaIndex (1,2,5),true,(177251/500000)⟩,
   ⟨areaIndex (3,5,9),true,(407121/1000000)⟩, ⟨areaIndex (1,3,9),true,(360757/1000000)⟩, ⟨areaIndex (1,2,3),true,(177251/500000)⟩,
   ⟨areaIndex (0,5,9),true,(188807/500000)⟩, ⟨areaIndex (0,3,9),true,(50479/125000)⟩, ⟨areaIndex (4,8,9),true,(144993/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[79, 19, 30, 150, 8, 5],⟨areaIndex (1,2,7),true,(169743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[110, 132, 2, 145, 28, 7],⟨areaIndex (3,5,8),true,(3743/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[110, 135, 139, 106, 28, 173, 23],⟨areaIndex (0,2,7),true,(3539/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[111, 136, 140, 107, 30, 151, 26],⟨areaIndex (2,5,7),true,(171061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[112, 137, 141, 108, 28, 151, 5],⟨areaIndex (2,7,8),true,(64767/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[113, 138, 142, 109, 3, 140, 136],⟨areaIndex (5,7,8),true,(503/5000)⟩⟩,
   .support 30 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [29, 116] ⟨areaIndex (2,4,9),true,(1719/10000)⟩, .regular ⟨.polynomial 31,[145, 1],⟨areaIndex (2,3,5),true,(14009/20000)⟩⟩,
   .regular ⟨.polynomial 41,[5, 106, 158],⟨areaIndex (0,2,3),true,(107941/250000)⟩⟩, .regular ⟨.polynomial 32,[8, 165, 159],⟨areaIndex (1,2,3),true,(355743/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[160, 5, 148],⟨areaIndex (2,3,8),true,(157767/500000)⟩⟩, .regular ⟨.polynomial 34,[155, 12, 142],⟨areaIndex (2,5,9),true,(156757/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(156757/500000)⟩, ⟨areaIndex (2,3,8),true,(157767/500000)⟩, ⟨areaIndex (1,2,3),true,(355743/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(107941/250000)⟩, ⟨areaIndex (2,3,5),true,(14009/20000)⟩, ⟨areaIndex (2,4,9),true,(1719/10000)⟩,
   ⟨areaIndex (5,7,8),true,(503/5000)⟩, ⟨areaIndex (2,7,8),true,(64767/500000)⟩, ⟨areaIndex (2,5,7),true,(171061/500000)⟩,
   ⟨areaIndex (0,2,7),true,(3539/15625)⟩, ⟨areaIndex (3,5,8),true,(3743/25000)⟩, ⟨areaIndex (1,2,7),true,(169743/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 35,[150, 149, 16],⟨areaIndex (3,8,9),true,(290929/1000000)⟩⟩, .regular ⟨.polynomial 0,[190, 6, 184, 172, 130],⟨areaIndex (0,2,9),true,(103789/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 10, 19, 164, 93],⟨areaIndex (1,2,7),true,(21317/125000)⟩⟩, .regular ⟨.polynomial 4,[172, 165, 171, 7, 133],⟨areaIndex (3,5,7),true,(10987/62500)⟩⟩,
   .regular ⟨.polynomial 36,[21, 14, 173, 160, 95],⟨areaIndex (1,5,8),true,(60603/500000)⟩⟩, .regular ⟨.polynomial 6,[9, 148, 161, 23, 126],⟨areaIndex (3,5,8),true,(149721/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[185, 6, 5, 188, 28, 162, 97],⟨areaIndex (0,8,9),true,(32609/200000)⟩⟩, .regular ⟨.polynomial 38,[69, 7, 6, 24, 26, 163, 98],⟨areaIndex (1,8,9),true,(11899/62500)⟩⟩,
   .regular ⟨.polynomial 14,[161, 162, 168, 157, 12, 153, 98],⟨areaIndex (5,7,9),true,(34583/250000)⟩⟩, .regular ⟨.polynomial 39,[173, 152, 162, 22, 169, 8, 100],⟨areaIndex (4,8,9),true,(72543/500000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 3, 153],⟨areaIndex (0,5,9),true,(189321/500000)⟩⟩, .regular ⟨.polynomial 17,[8, 179, 173],⟨areaIndex (1,2,3),true,(44567/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(44567/125000)⟩, ⟨areaIndex (0,5,9),true,(189321/500000)⟩, ⟨areaIndex (4,8,9),true,(72543/500000)⟩,
   ⟨areaIndex (5,7,9),true,(34583/250000)⟩, ⟨areaIndex (1,8,9),true,(11899/62500)⟩, ⟨areaIndex (0,8,9),true,(32609/200000)⟩,
   ⟨areaIndex (3,5,8),true,(149721/1000000)⟩, ⟨areaIndex (1,5,8),true,(60603/500000)⟩, ⟨areaIndex (3,5,7),true,(10987/62500)⟩,
   ⟨areaIndex (1,2,7),true,(21317/125000)⟩, ⟨areaIndex (0,2,9),true,(103789/1000000)⟩, ⟨areaIndex (3,8,9),true,(290929/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 22,[8, 161, 3],⟨areaIndex (3,5,9),true,(101781/250000)⟩⟩, .regular ⟨.polynomial 27,[1],⟨areaIndex (1,2,5),true,(44567/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[149, 8, 28, 193, 26, 182, 108],⟨areaIndex (1,7,8),true,(13027/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[140, 5, 7, 182, 201, 192, 4],⟨areaIndex (0,5,8),true,(7669/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[99, 22, 1, 11, 187, 16, 170],⟨areaIndex (2,8,9),true,(127661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[108, 13, 25, 179, 206, 205, 203],⟨areaIndex (0,1,7),true,(30629/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[109, 12, 174, 19, 4, 187],⟨areaIndex (1,5,8),true,(60771/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[140, 162, 2, 175, 23, 6],⟨areaIndex (3,5,8),true,(74861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[140, 165, 169, 136, 23, 203, 18],⟨areaIndex (0,2,7),true,(226831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[141, 166, 170, 137, 1, 168, 164],⟨areaIndex (5,7,8),true,(100601/1000000)⟩⟩,
   .support 30 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [22, 144] ⟨areaIndex (2,4,9),true,(86177/500000)⟩, .regular ⟨.polynomial 41,[2, 133, 185],⟨areaIndex (0,2,3),true,(432099/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(432099/1000000)⟩, ⟨areaIndex (2,4,9),true,(86177/500000)⟩, ⟨areaIndex (5,7,8),true,(100601/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(226831/1000000)⟩, ⟨areaIndex (3,5,8),true,(74861/500000)⟩, ⟨areaIndex (1,5,8),true,(60771/500000)⟩,
   ⟨areaIndex (0,1,7),true,(30629/250000)⟩, ⟨areaIndex (2,8,9),true,(127661/1000000)⟩, ⟨areaIndex (0,5,8),true,(7669/62500)⟩,
   ⟨areaIndex (1,7,8),true,(13027/100000)⟩, ⟨areaIndex (1,2,5),true,(44567/125000)⟩, ⟨areaIndex (3,5,9),true,(101781/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 34,[180, 7, 167],⟨areaIndex (2,5,9),true,(313661/1000000)⟩⟩, .regular ⟨.polynomial 0,[214, 2, 208, 196, 154],⟨areaIndex (0,2,9),true,(25961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[161, 6, 10, 205, 8, 194, 120],⟨areaIndex (1,7,8),true,(65141/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[110, 5, 0, 8, 198, 2, 181],⟨areaIndex (2,8,9),true,(127687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[148, 173, 177, 144, 4, 211, 2],⟨areaIndex (0,2,7),true,(56729/250000)⟩⟩, .support 30 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [4, 151] ⟨areaIndex (2,4,9),true,(34487/200000)⟩,
   .regular ⟨.polynomial 41,[1, 140, 192],⟨areaIndex (0,2,3),true,(54023/125000)⟩⟩, .regular ⟨.polynomial 34,[187, 3, 174],⟨areaIndex (2,5,9),true,(313687/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[221, 2, 215, 203, 161],⟨areaIndex (0,2,9),true,(51927/500000)⟩⟩, .regular ⟨.polynomial 12,[2, 178, 213, 187, 216, 182, 123],⟨areaIndex (0,7,9),true,(198763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[171, 193, 148, 152, 0, 188, 179],⟨areaIndex (7,8,9),true,(104951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,9, true⟩,[171, 192, 211, 216, 1, 189, 26],⟨areaIndex (6,7,9),true,(11111/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (6,7,9),true,(11111/100000)⟩, ⟨areaIndex (7,8,9),true,(104951/1000000)⟩, ⟨areaIndex (0,7,9),true,(198763/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(51927/500000)⟩, ⟨areaIndex (2,5,9),true,(313687/1000000)⟩, ⟨areaIndex (0,2,3),true,(54023/125000)⟩,
   ⟨areaIndex (2,4,9),true,(34487/200000)⟩, ⟨areaIndex (0,2,7),true,(56729/250000)⟩, ⟨areaIndex (2,8,9),true,(127687/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(65141/500000)⟩, ⟨areaIndex (0,2,9),true,(25961/250000)⟩, ⟨areaIndex (2,5,9),true,(313661/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[156, 181, 185, 152, 5, 219, 3],⟨areaIndex (0,2,7),true,(45387/200000)⟩⟩, .support 30 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [5, 159] ⟨areaIndex (2,4,9),true,(172449/1000000)⟩,
   .regular ⟨.polynomial 41,[1, 148, 200],⟨areaIndex (0,2,3),true,(432203/1000000)⟩⟩, .regular ⟨.polynomial 43,[190, 188, 3],⟨areaIndex (3,6,9),true,(29711/100000)⟩⟩,
   .regular ⟨.polynomial 35,[190, 189, 5],⟨areaIndex (3,8,9),true,(290951/1000000)⟩⟩, .regular ⟨.polynomial 0,[230, 3, 224, 212, 170],⟨areaIndex (0,2,9),true,(20771/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[162, 187, 191, 158, 3, 225, 0],⟨areaIndex (0,2,7),true,(113469/500000)⟩⟩, .regular ⟨.polynomial 41,[0, 153, 205],⟨areaIndex (0,2,3),true,(216103/500000)⟩⟩,
   .regular ⟨.polynomial 12,[0, 189, 224, 198, 227, 193, 134],⟨areaIndex (0,7,9),true,(99383/500000)⟩⟩, .regular ⟨.polynomial 16,[155, 0, 194],⟨areaIndex (0,3,9),true,(202017/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(202017/500000)⟩, ⟨areaIndex (0,7,9),true,(99383/500000)⟩, ⟨areaIndex (0,2,3),true,(216103/500000)⟩,
   ⟨areaIndex (0,2,7),true,(113469/500000)⟩, ⟨areaIndex (0,2,9),true,(20771/200000)⟩, ⟨areaIndex (3,8,9),true,(290951/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(29711/100000)⟩, ⟨areaIndex (0,2,3),true,(432203/1000000)⟩, ⟨areaIndex (2,4,9),true,(172449/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(45387/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(202017/500000)⟩,
   ⟨areaIndex (0,7,9),true,(99383/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(29711/100000)⟩, ⟨areaIndex (3,8,9),true,(290951/1000000)⟩,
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
  have hsub : exported.all (state13.contains) = true := by decide +kernel
  intro e he
  exact hb14 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmpStage0
