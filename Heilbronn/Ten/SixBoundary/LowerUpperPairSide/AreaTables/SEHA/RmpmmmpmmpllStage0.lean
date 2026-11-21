module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(377123/1000000)), ((21139/200000),(78551/200000)), ((99953/200000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(78551/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((452129/1000000),(881851/1000000)), ((23561/100000),(683183/1000000)), ((39739/200000),(633951/1000000)), ((77367/250000),(101201/125000)), ((71/100),(1)), ((119863/1000000),(6373/12500))]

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
   Bracket.fact (5,8,9) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,7,9) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(126147362757/200000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (2,5,9),false,(1887587969/2500000000)⟩, ⟨areaIndex (2,3,5),false,(190704371/200000000)⟩, ⟨areaIndex (2,3,4),false,(85765649/100000000)⟩,
   ⟨areaIndex (1,5,9),false,(2370481347/2500000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(411492664307/500000000000)⟩, ⟨areaIndex (0,2,3),false,(844250376029/1000000000000)⟩, ⟨areaIndex (0,1,7),false,(452772889973/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(69135641487/200000000000)⟩, ⟨areaIndex (0,1,3),false,(117046968227/200000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(207339475071/500000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(63449/200000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(121449/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(78023480933/200000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(82953031773/200000000000)⟩,
   ⟨areaIndex (0,2,4),true,(35115213939/100000000000)⟩, ⟨areaIndex (0,2,3),true,(36284774347/100000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (1887587969/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (190704371/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (85765649/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (2370481347/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (117046968227/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (63449/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (121449/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (78023480933/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (35115213939/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (36284774347/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation1 : Relation := .plucker ⟨2,3,4,5,6⟩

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

def relation10 : Relation := .six 4 9 0 2 3 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 9 1 2 3 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 0 2 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 1 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 9 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,3,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,4,7,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (3,5,7,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((1),[(0,1,7)]), ((-1),[(0,5,7)]), ((-93/125),[])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,5)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[(0,1,5)]), ((-1),[(1,5,7)]), ((-93/125),[])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,5)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[(0,1,5)]), ((-1),[(1,5,9)]), ((-93/125),[])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,5)) (ps := [6, 8]) (by decide +kernel)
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

def relation29 : Relation := .fan (0,3,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,4,7) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (0,5,7) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,2,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,2,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,4,7) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,3,6) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,3,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,5,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,8,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨2,3,5,6,7⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 5 0 3 8 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 8 9 2 3 4 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (2,3,6,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 4 0 1 3 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 5 1 3 4 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 5 1 3 8 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 9 0 1 3 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 5 8 1 3 4 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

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
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[80, 56, 77, 61, 22],⟨areaIndex (1,2,5),true,(28129/200000)⟩⟩, .regular ⟨.polynomial 1,[50, 42, 48, 44, 5],⟨areaIndex (2,4,6),true,(763/6250)⟩⟩,
   .regular ⟨.polynomial 2,[51, 40, 46, 45, 6],⟨areaIndex (2,4,9),true,(74273/500000)⟩⟩, .regular ⟨.polynomial 3,[60, 49, 58, 52, 15],⟨areaIndex (3,4,7),true,(136943/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 50, 59, 52, 16],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 5,[44, 73, 28, 78, 43, 74, 21],⟨areaIndex (2,8,9),true,(97301/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[67, 68, 54, 81, 5, 75, 14],⟨areaIndex (0,2,8),true,(104597/1000000)⟩⟩, .regular ⟨.polynomial 7,[76, 58, 35, 85, 75, 59, 16],⟨areaIndex (0,8,9),true,(47489/500000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 65, 36, 62, 41, 60, 15],⟨areaIndex (3,5,8),true,(25027/200000)⟩⟩, .regular ⟨.polynomial 9,[57, 34, 47, 5, 53, 36, 10],⟨areaIndex (2,4,7),true,(68417/500000)⟩⟩,
   .regular ⟨.polynomial 10,[83, 35, 56, 74, 80, 7, 12],⟨areaIndex (0,2,7),true,(120807/1000000)⟩⟩, .regular ⟨.polynomial 11,[72, 36, 57, 62, 66, 8, 13],⟨areaIndex (1,2,7),true,(49903/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(49903/500000)⟩, ⟨areaIndex (0,2,7),true,(120807/1000000)⟩, ⟨areaIndex (2,4,7),true,(68417/500000)⟩,
   ⟨areaIndex (3,5,8),true,(25027/200000)⟩, ⟨areaIndex (0,8,9),true,(47489/500000)⟩, ⟨areaIndex (0,2,8),true,(104597/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(97301/1000000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (3,4,7),true,(136943/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(74273/500000)⟩, ⟨areaIndex (2,4,6),true,(763/6250)⟩, ⟨areaIndex (1,2,5),true,(28129/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[85, 37, 83, 47, 84, 41, 17],⟨areaIndex (0,7,9),true,(122397/1000000)⟩⟩, .regular ⟨.polynomial 13,[74, 38, 70, 48, 73, 42, 18],⟨areaIndex (1,7,9),true,(126353/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[48, 49, 57, 43, 62, 39, 19],⟨areaIndex (5,7,9),true,(115591/1000000)⟩⟩, .regular ⟨.polynomial 15,[85, 2, 44],⟨areaIndex (0,3,9),true,(308397/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 71, 62],⟨areaIndex (1,2,3),true,(142903/500000)⟩⟩, .regular ⟨.polynomial 17,[72, 3, 46],⟨areaIndex (1,3,9),true,(312353/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[57, 12, 41],⟨areaIndex (2,5,9),true,(283301/1000000)⟩⟩, .regular ⟨.polynomial 19,[15, 48, 44],⟨areaIndex (3,4,9),true,(322943/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 49, 5],⟨areaIndex (3,5,9),true,(191403/500000)⟩⟩, .regular ⟨.polynomial 21,[41],⟨areaIndex (0,5,7),true,(291227/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[43],⟨areaIndex (1,5,7),true,(398321/1000000)⟩⟩, .regular ⟨.polynomial 23,[44],⟨areaIndex (1,5,9),true,(398321/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(398321/1000000)⟩, ⟨areaIndex (1,5,7),true,(398321/1000000)⟩, ⟨areaIndex (0,5,7),true,(291227/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(191403/500000)⟩, ⟨areaIndex (3,4,9),true,(322943/1000000)⟩, ⟨areaIndex (2,5,9),true,(283301/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(312353/1000000)⟩, ⟨areaIndex (1,2,3),true,(142903/500000)⟩, ⟨areaIndex (0,3,9),true,(308397/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(115591/1000000)⟩, ⟨areaIndex (1,7,9),true,(126353/1000000)⟩, ⟨areaIndex (0,7,9),true,(122397/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 24 ⟨areaIndex (3,4,9), areaIndex (3,8,9), areaIndex (3,4,8), (1023/1000)⟩ [4, 24] ⟨areaIndex (3,4,8),true,(12383/100000)⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (1,2,5),true,(142903/500000)⟩⟩,
   .regular ⟨.polynomial 26,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 27,[70],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[47, 74, 98, 17, 95, 71, 62],⟨areaIndex (4,5,7),true,(113489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[46, 4, 94, 98, 109, 12, 89],⟨areaIndex (1,2,8),true,(33877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[46, 21, 92, 99, 106, 85, 7],⟨areaIndex (1,7,8),true,(125261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[47, 22, 93, 100, 105, 13, 7],⟨areaIndex (1,8,9),true,(148439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[47, 61, 19, 102, 112, 15, 90],⟨areaIndex (1,2,7),true,(6149/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[46, 56, 25, 95, 99, 4, 58],⟨areaIndex (4,7,8),true,(7179/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[46, 80, 89, 1, 109, 27, 103],⟨areaIndex (0,7,8),true,(47277/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[47, 81, 90, 2, 46, 44],⟨areaIndex (1,4,7),false,(379297/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(379297/500000)⟩, ⟨areaIndex (0,7,8),true,(47277/500000)⟩, ⟨areaIndex (4,7,8),true,(7179/62500)⟩,
   ⟨areaIndex (1,2,7),true,(6149/50000)⟩, ⟨areaIndex (1,8,9),true,(148439/1000000)⟩, ⟨areaIndex (1,7,8),true,(125261/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(33877/250000)⟩, ⟨areaIndex (4,5,7),true,(113489/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(142903/500000)⟩, ⟨areaIndex (3,4,8),true,(12383/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[48, 82, 91, 3, 46, 44],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[49, 83, 92, 4, 11, 10],⟨areaIndex (2,5,7),false,(312807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[50, 84, 93, 5, 92, 81, 72],⟨areaIndex (4,5,7),true,(59813/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[50, 81, 91, 9, 51, 11],⟨areaIndex (2,3,8),false,(631343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[51, 82, 92, 10, 26, 75, 65],⟨areaIndex (7,8,9),true,(96997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 7, 10, 93, 118, 108, 19],⟨areaIndex (0,5,8),true,(117301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[5, 66, 11, 92, 100, 23, 77],⟨areaIndex (2,8,9),true,(60881/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[49, 66, 11, 93, 96, 4, 68],⟨areaIndex (4,7,8),true,(115411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[16, 40, 34, 90, 55, 53],⟨areaIndex (1,4,7),false,(756459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[18, 40, 85, 91, 125, 124, 122],⟨areaIndex (0,1,7),true,(11707/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[19, 37, 85, 91, 126, 125, 123],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[7, 77, 83, 93, 90, 81, 73],⟨areaIndex (4,5,7),true,(60199/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(60199/500000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (0,1,7),true,(11707/100000)⟩,
   ⟨areaIndex (1,4,7),false,(756459/1000000)⟩, ⟨areaIndex (4,7,8),true,(115411/1000000)⟩, ⟨areaIndex (2,8,9),true,(60881/500000)⟩,
   ⟨areaIndex (0,5,8),true,(117301/1000000)⟩, ⟨areaIndex (7,8,9),true,(96997/1000000)⟩, ⟨areaIndex (2,3,8),false,(631343/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(59813/500000)⟩, ⟨areaIndex (2,5,7),false,(312807/500000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[51, 71, 5, 87, 96, 27],⟨areaIndex (3,5,8),true,(132633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[51, 74, 78, 45, 32, 109, 107],⟨areaIndex (1,2,7),true,(71881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[52, 75, 79, 46, 98, 93, 31],⟨areaIndex (2,5,7),true,(335461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[53, 76, 80, 47, 98, 49, 88],⟨areaIndex (2,6,7),true,(121821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[54, 77, 81, 48, 97, 94, 9],⟨areaIndex (2,7,8),true,(309/2500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[55, 78, 82, 49, 4, 79, 76],⟨areaIndex (5,7,8),true,(98311/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[84, 0],⟨areaIndex (2,3,5),true,(698161/1000000)⟩⟩, .regular ⟨.polynomial 29,[124, 13, 6],⟨areaIndex (0,3,5),true,(171467/500000)⟩⟩,
   .regular ⟨.polynomial 30,[121, 21, 12],⟨areaIndex (0,4,7),true,(60593/200000)⟩⟩, .regular ⟨.polynomial 31,[15, 22, 3],⟨areaIndex (0,5,7),true,(155083/500000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 113, 104],⟨areaIndex (1,2,3),true,(164881/500000)⟩⟩, .regular ⟨.polynomial 33,[29, 111, 101],⟨areaIndex (1,2,4),true,(80377/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(80377/250000)⟩, ⟨areaIndex (1,2,3),true,(164881/500000)⟩, ⟨areaIndex (0,5,7),true,(155083/500000)⟩,
   ⟨areaIndex (0,4,7),true,(60593/200000)⟩, ⟨areaIndex (0,3,5),true,(171467/500000)⟩, ⟨areaIndex (2,3,5),true,(698161/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(98311/1000000)⟩, ⟨areaIndex (2,7,8),true,(309/2500)⟩, ⟨areaIndex (2,6,7),true,(121821/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(335461/1000000)⟩, ⟨areaIndex (1,2,7),true,(71881/500000)⟩, ⟨areaIndex (3,5,8),true,(132633/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[112, 29, 16],⟨areaIndex (1,4,7),true,(41709/125000)⟩⟩, .regular ⟨.polynomial 35,[107, 9, 93],⟨areaIndex (2,3,6),true,(307821/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[108, 9, 92],⟨areaIndex (2,3,8),true,(387/1250)⟩⟩, .regular ⟨.polynomial 37,[102, 20, 86],⟨areaIndex (2,5,9),true,(153881/500000)⟩⟩,
   .regular ⟨.polynomial 38,[94, 93, 23],⟨areaIndex (3,8,9),true,(282997/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 14, 39, 111, 38],⟨areaIndex (1,2,7),true,(15127/100000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 15, 112, 107, 39],⟨areaIndex (2,6,7),true,(24677/200000)⟩⟩, .regular ⟨.polynomial 4,[123, 113, 122, 12, 79],⟨areaIndex (3,5,7),true,(174773/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[145, 13, 12, 42, 76],⟨areaIndex (0,2,5),true,(164559/1000000)⟩⟩, .regular ⟨.polynomial 42,[43, 15, 46, 108, 31],⟨areaIndex (1,5,8),true,(26031/250000)⟩⟩,
   .regular ⟨.polynomial 6,[11, 28, 15, 23, 44, 139, 78],⟨areaIndex (0,2,8),true,(137139/1000000)⟩⟩, .regular ⟨.polynomial 8,[94, 128, 6, 125, 50, 123, 78],⟨areaIndex (3,5,8),true,(136403/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(136403/1000000)⟩, ⟨areaIndex (0,2,8),true,(137139/1000000)⟩, ⟨areaIndex (1,5,8),true,(26031/250000)⟩,
   ⟨areaIndex (0,2,5),true,(164559/1000000)⟩, ⟨areaIndex (3,5,7),true,(174773/1000000)⟩, ⟨areaIndex (2,6,7),true,(24677/200000)⟩,
   ⟨areaIndex (1,2,7),true,(15127/100000)⟩, ⟨areaIndex (3,8,9),true,(282997/1000000)⟩, ⟨areaIndex (2,5,9),true,(153881/500000)⟩,
   ⟨areaIndex (2,3,8),true,(387/1250)⟩, ⟨areaIndex (2,3,6),true,(307821/1000000)⟩, ⟨areaIndex (1,4,7),true,(41709/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[141, 8, 7, 3, 56, 111, 45],⟨areaIndex (0,8,9),true,(114523/1000000)⟩⟩, .regular ⟨.polynomial 12,[146, 98, 144, 108, 145, 102, 45],⟨areaIndex (0,7,9),true,(36399/250000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 99, 131, 109, 14, 103, 46],⟨areaIndex (1,7,9),true,(40583/250000)⟩⟩, .regular ⟨.polynomial 14,[109, 110, 118, 104, 20, 100, 47],⟨areaIndex (5,7,9),true,(138037/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[125, 99, 110, 33, 119, 11, 49],⟨areaIndex (4,8,9),true,(17757/125000)⟩⟩, .regular ⟨.polynomial 16,[11, 132, 123],⟨areaIndex (1,2,3),true,(33727/100000)⟩⟩,
   .regular ⟨.polynomial 17,[133, 3, 107],⟨areaIndex (1,3,9),true,(87083/250000)⟩⟩, .regular ⟨.polynomial 45,[125, 12, 111],⟨areaIndex (2,3,6),true,(61877/200000)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (1,2,5),true,(33727/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[97, 9, 39, 150, 161, 3, 0],⟨areaIndex (1,2,8),true,(75683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[98, 10, 40, 151, 36, 137, 59],⟨areaIndex (1,7,8),true,(4031/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[99, 11, 41, 152, 157, 4, 59],⟨areaIndex (1,8,9),true,(159291/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(159291/1000000)⟩, ⟨areaIndex (1,7,8),true,(4031/31250)⟩, ⟨areaIndex (1,2,8),true,(75683/500000)⟩,
   ⟨areaIndex (1,2,5),true,(33727/100000)⟩, ⟨areaIndex (2,3,6),true,(61877/200000)⟩, ⟨areaIndex (1,3,9),true,(87083/250000)⟩,
   ⟨areaIndex (1,2,3),true,(33727/100000)⟩, ⟨areaIndex (4,8,9),true,(17757/125000)⟩, ⟨areaIndex (5,7,9),true,(138037/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(40583/250000)⟩, ⟨areaIndex (0,7,9),true,(36399/250000)⟩, ⟨areaIndex (0,8,9),true,(114523/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[97, 107, 11, 42, 27, 36, 109],⟨areaIndex (4,7,8),true,(118751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[97, 131, 140, 19, 38, 14, 154],⟨areaIndex (0,7,8),true,(9999/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[98, 132, 141, 20, 5, 59],⟨areaIndex (2,5,7),false,(309359/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[98, 129, 139, 5, 12, 122, 112],⟨areaIndex (7,8,9),true,(10131/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[43, 3, 5, 140, 165, 155, 30],⟨areaIndex (0,5,8),true,(59849/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[52, 35, 6, 19, 147, 25, 124],⟨areaIndex (2,8,9),true,(63213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[96, 113, 6, 20, 29, 42, 115],⟨areaIndex (4,7,8),true,(15151/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[64, 23, 40, 137, 171, 170, 168],⟨areaIndex (0,1,7),true,(121941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[5, 38, 39, 131, 37, 24],⟨areaIndex (3,5,8),true,(34301/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[95, 118, 122, 89, 38, 136, 29],⟨areaIndex (2,5,7),true,(68169/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[96, 119, 123, 90, 31, 136, 4],⟨areaIndex (2,7,8),true,(128621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[97, 120, 124, 91, 2, 121, 118],⟨areaIndex (5,7,8),true,(98923/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(98923/1000000)⟩, ⟨areaIndex (2,7,8),true,(128621/1000000)⟩, ⟨areaIndex (2,5,7),true,(68169/200000)⟩,
   ⟨areaIndex (3,5,8),true,(34301/250000)⟩, ⟨areaIndex (0,1,7),true,(121941/1000000)⟩, ⟨areaIndex (4,7,8),true,(15151/125000)⟩,
   ⟨areaIndex (2,8,9),true,(63213/500000)⟩, ⟨areaIndex (0,5,8),true,(59849/500000)⟩, ⟨areaIndex (7,8,9),true,(10131/100000)⟩,
   ⟨areaIndex (2,5,7),false,(309359/500000)⟩, ⟨areaIndex (0,7,8),true,(9999/100000)⟩, ⟨areaIndex (4,7,8),true,(118751/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[97, 20, 125, 28, 18, 15, 154],⟨areaIndex (1,2,7),true,(162321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[98, 21, 126, 29, 17, 138, 134],⟨areaIndex (2,6,7),true,(129689/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[128, 2],⟨areaIndex (2,3,5),true,(698773/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 13, 3],⟨areaIndex (0,5,7),true,(318611/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 155, 146],⟨areaIndex (1,2,3),true,(348321/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 153, 143],⟨areaIndex (1,2,4),true,(168683/500000)⟩⟩,
   .regular ⟨.polynomial 34,[154, 19, 11],⟨areaIndex (1,4,7),true,(429/1250)⟩⟩, .regular ⟨.polynomial 35,[149, 5, 135],⟨areaIndex (2,3,6),true,(315689/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[150, 9, 134],⟨areaIndex (2,3,8),true,(314621/1000000)⟩⟩, .regular ⟨.polynomial 37,[144, 15, 128],⟨areaIndex (2,5,9),true,(156213/500000)⟩⟩,
   .regular ⟨.polynomial 38,[136, 135, 18],⟨areaIndex (3,8,9),true,(28731/100000)⟩⟩, .regular ⟨.polynomial 39,[6, 13, 26, 153, 80],⟨areaIndex (1,2,7),true,(165479/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(165479/1000000)⟩, ⟨areaIndex (3,8,9),true,(28731/100000)⟩, ⟨areaIndex (2,5,9),true,(156213/500000)⟩,
   ⟨areaIndex (2,3,8),true,(314621/1000000)⟩, ⟨areaIndex (2,3,6),true,(315689/1000000)⟩, ⟨areaIndex (1,4,7),true,(429/1250)⟩,
   ⟨areaIndex (1,2,4),true,(168683/500000)⟩, ⟨areaIndex (1,2,3),true,(348321/1000000)⟩, ⟨areaIndex (0,5,7),true,(318611/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(698773/1000000)⟩, ⟨areaIndex (2,6,7),true,(129689/1000000)⟩, ⟨areaIndex (1,2,7),true,(162321/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 4,[164, 154, 163, 9, 120],⟨areaIndex (3,5,7),true,(34971/200000)⟩⟩, .regular ⟨.polynomial 42,[28, 13, 86, 148, 22],⟨areaIndex (1,5,8),true,(22759/200000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 21, 11, 63, 29, 179, 118],⟨areaIndex (0,2,8),true,(145077/1000000)⟩⟩, .regular ⟨.polynomial 46,[190, 153, 180, 9, 64, 160, 129],⟨areaIndex (1,3,8),true,(54189/500000)⟩⟩,
   .regular ⟨.polynomial 47,[169, 6, 92, 31, 33, 155, 85],⟨areaIndex (1,4,9),true,(54551/125000)⟩⟩, .regular ⟨.polynomial 48,[1, 7, 6, 32, 34, 152, 86],⟨areaIndex (1,8,9),true,(35977/200000)⟩⟩,
   .regular ⟨.polynomial 49,[193, 37, 183, 1, 67, 94, 128],⟨areaIndex (1,3,8),true,(110821/1000000)⟩⟩, .regular ⟨.polynomial 50,[172, 138, 95, 5, 36, 141, 122],⟨areaIndex (3,5,8),true,(8779/62500)⟩⟩,
   .regular ⟨.polynomial 13,[15, 141, 173, 151, 14, 145, 88],⟨areaIndex (1,7,9),true,(41693/250000)⟩⟩, .regular ⟨.polynomial 14,[151, 152, 160, 146, 18, 142, 89],⟨areaIndex (5,7,9),true,(34529/250000)⟩⟩,
   .regular ⟨.polynomial 44,[167, 141, 152, 28, 161, 11, 91],⟨areaIndex (4,8,9),true,(143861/1000000)⟩⟩, .regular ⟨.polynomial 16,[11, 174, 165],⟨areaIndex (1,2,3),true,(351479/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(351479/1000000)⟩, ⟨areaIndex (4,8,9),true,(143861/1000000)⟩, ⟨areaIndex (5,7,9),true,(34529/250000)⟩,
   ⟨areaIndex (1,7,9),true,(41693/250000)⟩, ⟨areaIndex (3,5,8),true,(8779/62500)⟩, ⟨areaIndex (1,3,8),true,(110821/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(35977/200000)⟩, ⟨areaIndex (1,4,9),true,(54551/125000)⟩, ⟨areaIndex (1,3,8),true,(54189/500000)⟩,
   ⟨areaIndex (0,2,8),true,(145077/1000000)⟩, ⟨areaIndex (1,5,8),true,(22759/200000)⟩, ⟨areaIndex (3,5,7),true,(34971/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 17,[175, 3, 149],⟨areaIndex (1,3,9),true,(88193/250000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (1,2,5),true,(351479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[138, 6, 33, 191, 202, 2, 0],⟨areaIndex (1,2,8),true,(31093/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[139, 7, 34, 192, 31, 178, 100],⟨areaIndex (1,7,8),true,(3247/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[136, 170, 179, 16, 77, 13, 193],⟨areaIndex (0,7,8),true,(101053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[137, 171, 180, 17, 3, 98],⟨areaIndex (2,5,7),false,(308407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[137, 168, 178, 3, 9, 161, 151],⟨areaIndex (7,8,9),true,(50921/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[82, 36, 3, 179, 204, 194, 27],⟨areaIndex (0,5,8),true,(3773/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[91, 32, 4, 18, 186, 22, 163],⟨areaIndex (2,8,9),true,(127387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[135, 152, 15, 19, 26, 81, 154],⟨areaIndex (4,7,8),true,(122737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[103, 21, 36, 176, 210, 209, 207],⟨areaIndex (0,1,7),true,(61203/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[104, 22, 37, 177, 11, 9],⟨areaIndex (1,2,7),true,(84061/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(84061/500000)⟩, ⟨areaIndex (0,1,7),true,(61203/500000)⟩, ⟨areaIndex (4,7,8),true,(122737/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(127387/1000000)⟩, ⟨areaIndex (0,5,8),true,(3773/31250)⟩, ⟨areaIndex (7,8,9),true,(50921/500000)⟩,
   ⟨areaIndex (2,5,7),false,(308407/500000)⟩, ⟨areaIndex (0,7,8),true,(101053/1000000)⟩, ⟨areaIndex (1,7,8),true,(3247/25000)⟩,
   ⟨areaIndex (1,2,8),true,(31093/200000)⟩, ⟨areaIndex (1,2,5),true,(351479/1000000)⟩, ⟨areaIndex (1,3,9),true,(88193/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[105, 16, 171, 27, 12, 10],⟨areaIndex (1,2,8),true,(3949/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[135, 158, 162, 129, 34, 176, 27],⟨areaIndex (2,5,7),true,(341847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[136, 159, 163, 130, 29, 176, 5],⟨areaIndex (2,7,8),true,(129483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[137, 160, 164, 131, 19, 161, 158],⟨areaIndex (5,7,8),true,(621/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[137, 18, 165, 27, 32, 177, 173],⟨areaIndex (2,6,7),true,(130779/1000000)⟩⟩, .regular ⟨.polynomial 28,[167, 1],⟨areaIndex (2,3,5),true,(69921/100000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 13, 2],⟨areaIndex (0,5,7),true,(321149/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 194, 185],⟨areaIndex (1,2,3),true,(177061/500000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 192, 182],⟨areaIndex (1,2,4),true,(8599/25000)⟩⟩, .regular ⟨.polynomial 34,[193, 17, 11],⟨areaIndex (1,4,7),true,(345617/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[188, 5, 174],⟨areaIndex (2,3,6),true,(316779/1000000)⟩⟩, .regular ⟨.polynomial 36,[189, 8, 173],⟨areaIndex (2,3,8),true,(315483/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(315483/1000000)⟩, ⟨areaIndex (2,3,6),true,(316779/1000000)⟩, ⟨areaIndex (1,4,7),true,(345617/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(8599/25000)⟩, ⟨areaIndex (1,2,3),true,(177061/500000)⟩, ⟨areaIndex (0,5,7),true,(321149/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(69921/100000)⟩, ⟨areaIndex (2,6,7),true,(130779/1000000)⟩, ⟨areaIndex (5,7,8),true,(621/6250)⟩,
   ⟨areaIndex (2,7,8),true,(129483/1000000)⟩, ⟨areaIndex (2,5,7),true,(341847/1000000)⟩, ⟨areaIndex (1,2,8),true,(3949/25000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 37,[183, 15, 167],⟨areaIndex (2,5,9),true,(313387/1000000)⟩⟩, .regular ⟨.polynomial 38,[175, 174, 18],⟨areaIndex (3,8,9),true,(143921/500000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 12, 24, 192, 119],⟨areaIndex (1,2,7),true,(169507/1000000)⟩⟩, .regular ⟨.polynomial 51,[7, 186, 25, 3, 120],⟨areaIndex (1,2,8),true,(31713/200000)⟩⟩,
   .regular ⟨.polynomial 4,[204, 194, 203, 10, 160],⟨areaIndex (3,5,7),true,(174913/1000000)⟩⟩, .regular ⟨.polynomial 42,[27, 13, 126, 188, 23],⟨areaIndex (1,5,8),true,(4667/40000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 22, 12, 103, 28, 219, 158],⟨areaIndex (0,2,8),true,(147529/1000000)⟩⟩, .regular ⟨.polynomial 47,[208, 6, 131, 29, 30, 194, 124],⟨areaIndex (1,4,9),true,(443477/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[37, 7, 6, 30, 31, 191, 125],⟨areaIndex (1,8,9),true,(93003/500000)⟩⟩, .regular ⟨.polynomial 49,[232, 34, 222, 1, 106, 133, 167],⟨areaIndex (1,3,8),true,(111919/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[211, 177, 134, 4, 33, 180, 161],⟨areaIndex (3,5,8),true,(70983/500000)⟩⟩, .regular ⟨.polynomial 13,[15, 180, 212, 190, 14, 184, 127],⟨areaIndex (1,7,9),true,(16837/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(16837/100000)⟩, ⟨areaIndex (3,5,8),true,(70983/500000)⟩, ⟨areaIndex (1,3,8),true,(111919/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(93003/500000)⟩, ⟨areaIndex (1,4,9),true,(443477/1000000)⟩, ⟨areaIndex (0,2,8),true,(147529/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(4667/40000)⟩, ⟨areaIndex (3,5,7),true,(174913/1000000)⟩, ⟨areaIndex (1,2,8),true,(31713/200000)⟩,
   ⟨areaIndex (1,2,7),true,(169507/1000000)⟩, ⟨areaIndex (3,8,9),true,(143921/500000)⟩, ⟨areaIndex (2,5,9),true,(313387/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 14,[190, 191, 199, 185, 18, 181, 128],⟨areaIndex (5,7,9),true,(34543/250000)⟩⟩, .regular ⟨.polynomial 44,[206, 180, 191, 28, 200, 11, 130],⟨areaIndex (4,8,9),true,(144123/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 213, 204],⟨areaIndex (1,2,3),true,(355507/1000000)⟩⟩, .regular ⟨.polynomial 17,[214, 3, 188],⟨areaIndex (1,3,9),true,(35437/100000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (1,2,5),true,(355507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[177, 6, 33, 230, 30, 216, 138],⟨areaIndex (1,7,8),true,(26001/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[174, 208, 217, 15, 115, 11, 231],⟨areaIndex (0,7,8),true,(50691/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[174, 205, 215, 15, 7, 198, 188],⟨areaIndex (7,8,9),true,(51017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[119, 34, 2, 216, 241, 231, 25],⟨areaIndex (0,5,8),true,(15131/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[128, 29, 3, 15, 223, 20, 200],⟨areaIndex (2,8,9),true,(127571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[172, 189, 13, 16, 24, 118, 191],⟨areaIndex (4,7,8),true,(123151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[140, 18, 33, 213, 247, 246, 244],⟨areaIndex (0,1,7),true,(30623/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(30623/250000)⟩, ⟨areaIndex (4,7,8),true,(123151/1000000)⟩, ⟨areaIndex (2,8,9),true,(127571/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(15131/125000)⟩, ⟨areaIndex (7,8,9),true,(51017/500000)⟩, ⟨areaIndex (0,7,8),true,(50691/500000)⟩,
   ⟨areaIndex (1,7,8),true,(26001/200000)⟩, ⟨areaIndex (1,2,5),true,(355507/1000000)⟩, ⟨areaIndex (1,3,9),true,(35437/100000)⟩,
   ⟨areaIndex (1,2,3),true,(355507/1000000)⟩, ⟨areaIndex (4,8,9),true,(144123/1000000)⟩, ⟨areaIndex (5,7,9),true,(34543/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[141, 19, 34, 214, 9, 7],⟨areaIndex (1,2,7),true,(85221/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[142, 14, 208, 25, 10, 8],⟨areaIndex (1,2,8),true,(40027/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[143, 15, 209, 26, 9, 226],⟨areaIndex (1,5,8),true,(117787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[173, 196, 200, 167, 33, 214, 26],⟨areaIndex (2,5,7),true,(68419/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[174, 197, 201, 168, 28, 214, 6],⟨areaIndex (2,7,8),true,(25927/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[175, 198, 202, 169, 18, 199, 196],⟨areaIndex (5,7,8),true,(99561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[175, 17, 203, 25, 31, 215, 211],⟨areaIndex (2,6,7),true,(6549/50000)⟩⟩, .regular ⟨.polynomial 28,[205, 1],⟨areaIndex (2,3,5),true,(699411/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 13, 2],⟨areaIndex (0,5,7),true,(321991/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 232, 223],⟨areaIndex (1,2,3),true,(178221/500000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 230, 220],⟨areaIndex (1,2,4),true,(86527/250000)⟩⟩, .regular ⟨.polynomial 34,[231, 17, 12],⟨areaIndex (1,4,7),true,(86539/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(86539/250000)⟩, ⟨areaIndex (1,2,4),true,(86527/250000)⟩, ⟨areaIndex (1,2,3),true,(178221/500000)⟩,
   ⟨areaIndex (0,5,7),true,(321991/1000000)⟩, ⟨areaIndex (2,3,5),true,(699411/1000000)⟩, ⟨areaIndex (2,6,7),true,(6549/50000)⟩,
   ⟨areaIndex (5,7,8),true,(99561/1000000)⟩, ⟨areaIndex (2,7,8),true,(25927/200000)⟩, ⟨areaIndex (2,5,7),true,(68419/200000)⟩,
   ⟨areaIndex (1,5,8),true,(117787/1000000)⟩, ⟨areaIndex (1,2,8),true,(40027/250000)⟩, ⟨areaIndex (1,2,7),true,(85221/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 35,[226, 5, 212],⟨areaIndex (2,3,6),true,(15849/50000)⟩⟩, .regular ⟨.polynomial 36,[227, 8, 211],⟨areaIndex (2,3,8),true,(63127/200000)⟩⟩,
   .regular ⟨.polynomial 37,[221, 16, 205],⟨areaIndex (2,5,9),true,(313571/1000000)⟩⟩, .regular ⟨.polynomial 38,[213, 212, 19],⟨areaIndex (3,8,9),true,(144017/500000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 12, 23, 230, 157],⟨areaIndex (1,2,7),true,(42723/250000)⟩⟩, .regular ⟨.polynomial 51,[7, 224, 24, 3, 158],⟨areaIndex (1,2,8),true,(20033/125000)⟩⟩,
   .regular ⟨.polynomial 4,[242, 232, 241, 10, 198],⟨areaIndex (3,5,7),true,(8747/50000)⟩⟩, .regular ⟨.polynomial 6,[9, 22, 11, 140, 26, 256, 195],⟨areaIndex (0,2,8),true,(148323/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[245, 5, 168, 27, 28, 231, 161],⟨areaIndex (1,4,9),true,(222763/500000)⟩⟩, .regular ⟨.polynomial 48,[35, 6, 5, 28, 29, 228, 162],⟨areaIndex (1,8,9),true,(93963/500000)⟩⟩,
   .regular ⟨.polynomial 49,[269, 32, 259, 1, 143, 170, 204],⟨areaIndex (1,3,8),true,(56093/500000)⟩⟩, .regular ⟨.polynomial 50,[248, 214, 171, 20, 31, 217, 198],⟨areaIndex (3,5,8),true,(142533/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(142533/1000000)⟩, ⟨areaIndex (1,3,8),true,(56093/500000)⟩, ⟨areaIndex (1,8,9),true,(93963/500000)⟩,
   ⟨areaIndex (1,4,9),true,(222763/500000)⟩, ⟨areaIndex (0,2,8),true,(148323/1000000)⟩, ⟨areaIndex (3,5,7),true,(8747/50000)⟩,
   ⟨areaIndex (1,2,8),true,(20033/125000)⟩, ⟨areaIndex (1,2,7),true,(42723/250000)⟩, ⟨areaIndex (3,8,9),true,(144017/500000)⟩,
   ⟨areaIndex (2,5,9),true,(313571/1000000)⟩, ⟨areaIndex (2,3,8),true,(63127/200000)⟩, ⟨areaIndex (2,3,6),true,(15849/50000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 13,[14, 217, 249, 227, 13, 221, 164],⟨areaIndex (1,7,9),true,(168947/1000000)⟩⟩, .regular ⟨.polynomial 14,[227, 228, 236, 222, 17, 218, 165],⟨areaIndex (5,7,9),true,(69099/500000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 249, 240],⟨areaIndex (1,2,3),true,(89223/250000)⟩⟩, .regular ⟨.polynomial 17,[250, 2, 224],⟨areaIndex (1,3,9),true,(354947/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (1,2,5),true,(89223/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[213, 5, 32, 266, 29, 252, 174],⟨areaIndex (1,7,8),true,(130037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[210, 244, 253, 13, 151, 10, 267],⟨areaIndex (0,7,8),true,(6343/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[210, 241, 251, 13, 6, 234, 224],⟨areaIndex (7,8,9),true,(102103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[155, 33, 2, 252, 277, 267, 23],⟨areaIndex (0,5,8),true,(1893/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[164, 27, 3, 30, 259, 18, 236],⟨areaIndex (2,8,9),true,(15951/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[208, 225, 12, 31, 22, 154, 227],⟨areaIndex (4,7,8),true,(123259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[176, 16, 31, 249, 283, 282, 280],⟨areaIndex (0,1,7),true,(61257/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(61257/500000)⟩, ⟨areaIndex (4,7,8),true,(123259/1000000)⟩, ⟨areaIndex (2,8,9),true,(15951/125000)⟩,
   ⟨areaIndex (0,5,8),true,(1893/15625)⟩, ⟨areaIndex (7,8,9),true,(102103/1000000)⟩, ⟨areaIndex (0,7,8),true,(6343/62500)⟩,
   ⟨areaIndex (1,7,8),true,(130037/1000000)⟩, ⟨areaIndex (1,2,5),true,(89223/250000)⟩, ⟨areaIndex (1,3,9),true,(354947/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(89223/250000)⟩, ⟨areaIndex (5,7,9),true,(69099/500000)⟩, ⟨areaIndex (1,7,9),true,(168947/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[177, 17, 32, 250, 9, 7],⟨areaIndex (1,2,7),true,(171203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[178, 13, 244, 23, 10, 8],⟨areaIndex (1,2,8),true,(20099/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[179, 14, 245, 24, 9, 262],⟨areaIndex (1,5,8),true,(118227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[209, 232, 236, 203, 31, 250, 24],⟨areaIndex (2,5,7),true,(342159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[210, 233, 237, 204, 26, 250, 6],⟨areaIndex (2,7,8),true,(129663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[211, 234, 238, 205, 17, 235, 232],⟨areaIndex (5,7,8),true,(99637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[211, 16, 239, 23, 29, 251, 247],⟨areaIndex (2,6,7),true,(131021/1000000)⟩⟩, .regular ⟨.polynomial 28,[241, 1],⟨areaIndex (2,3,5),true,(699487/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 13, 2],⟨areaIndex (0,5,7),true,(322277/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 268, 259],⟨areaIndex (1,2,3),true,(357203/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 266, 256],⟨areaIndex (1,2,4),true,(43349/125000)⟩⟩, .regular ⟨.polynomial 34,[267, 17, 12],⟨areaIndex (1,4,7),true,(43287/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(43287/125000)⟩, ⟨areaIndex (1,2,4),true,(43349/125000)⟩, ⟨areaIndex (1,2,3),true,(357203/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(322277/1000000)⟩, ⟨areaIndex (2,3,5),true,(699487/1000000)⟩, ⟨areaIndex (2,6,7),true,(131021/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(99637/1000000)⟩, ⟨areaIndex (2,7,8),true,(129663/1000000)⟩, ⟨areaIndex (2,5,7),true,(342159/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(118227/1000000)⟩, ⟨areaIndex (1,2,8),true,(20099/125000)⟩, ⟨areaIndex (1,2,7),true,(171203/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[262, 5, 248],⟨areaIndex (2,3,6),true,(317021/1000000)⟩⟩, .regular ⟨.polynomial 36,[263, 8, 247],⟨areaIndex (2,3,8),true,(315663/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[257, 16, 241],⟨areaIndex (2,5,9),true,(39201/125000)⟩⟩, .regular ⟨.polynomial 38,[249, 248, 19],⟨areaIndex (3,8,9),true,(288103/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 12, 23, 266, 193],⟨areaIndex (1,2,7),true,(85673/500000)⟩⟩, .regular ⟨.polynomial 4,[277, 267, 276, 9, 233],⟨areaIndex (3,5,7),true,(3499/20000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 21, 10, 175, 25, 291, 230],⟨areaIndex (0,2,8),true,(148591/1000000)⟩⟩, .regular ⟨.polynomial 48,[32, 4, 3, 26, 27, 262, 196],⟨areaIndex (1,8,9),true,(188549/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[281, 247, 204, 17, 28, 250, 231],⟨areaIndex (3,5,8),true,(4461/31250)⟩⟩, .regular ⟨.polynomial 13,[11, 250, 282, 260, 10, 254, 197],⟨areaIndex (1,7,9),true,(169133/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[260, 261, 269, 255, 14, 251, 198],⟨areaIndex (5,7,9),true,(4319/31250)⟩⟩, .regular ⟨.polynomial 16,[6, 282, 273],⟨areaIndex (1,2,3),true,(178673/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(178673/500000)⟩, ⟨areaIndex (5,7,9),true,(4319/31250)⟩, ⟨areaIndex (1,7,9),true,(169133/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(4461/31250)⟩, ⟨areaIndex (1,8,9),true,(188549/1000000)⟩, ⟨areaIndex (0,2,8),true,(148591/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(3499/20000)⟩, ⟨areaIndex (1,2,7),true,(85673/500000)⟩, ⟨areaIndex (3,8,9),true,(288103/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(39201/125000)⟩, ⟨areaIndex (2,3,8),true,(315663/1000000)⟩, ⟨areaIndex (2,3,6),true,(317021/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 17,[283, 2, 257],⟨areaIndex (1,3,9),true,(355133/1000000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (1,2,5),true,(178673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[246, 5, 29, 299, 26, 285, 207],⟨areaIndex (1,7,8),true,(2032/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[243, 277, 286, 10, 184, 8, 300],⟨areaIndex (0,7,8),true,(25381/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[187, 29, 1, 284, 309, 299, 19],⟨areaIndex (0,5,8),true,(121187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[196, 23, 2, 26, 291, 14, 268],⟨areaIndex (2,8,9),true,(127617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[240, 257, 10, 27, 18, 186, 259],⟨areaIndex (4,7,8),true,(123291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[208, 13, 27, 281, 315, 314, 312],⟨areaIndex (0,1,7),true,(122519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[209, 14, 28, 282, 8, 6],⟨areaIndex (1,2,7),true,(85723/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[210, 12, 276, 19, 9, 7],⟨areaIndex (1,2,8),true,(161007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[211, 13, 277, 20, 8, 294],⟨areaIndex (1,5,8),true,(23677/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[241, 264, 268, 235, 27, 282, 20],⟨areaIndex (2,5,7),true,(10693/31250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(10693/31250)⟩, ⟨areaIndex (1,5,8),true,(23677/200000)⟩, ⟨areaIndex (1,2,8),true,(161007/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(85723/500000)⟩, ⟨areaIndex (0,1,7),true,(122519/1000000)⟩, ⟨areaIndex (4,7,8),true,(123291/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(127617/1000000)⟩, ⟨areaIndex (0,5,8),true,(121187/1000000)⟩, ⟨areaIndex (0,7,8),true,(25381/250000)⟩,
   ⟨areaIndex (1,7,8),true,(2032/15625)⟩, ⟨areaIndex (1,2,5),true,(178673/500000)⟩, ⟨areaIndex (1,3,9),true,(355133/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[242, 265, 269, 236, 22, 282, 6],⟨areaIndex (2,7,8),true,(32417/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[243, 266, 270, 237, 16, 267, 264],⟨areaIndex (5,7,8),true,(99667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[243, 15, 271, 20, 25, 283, 279],⟨areaIndex (2,6,7),true,(131031/1000000)⟩⟩, .regular ⟨.polynomial 28,[273, 1],⟨areaIndex (2,3,5),true,(699517/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 12, 2],⟨areaIndex (0,5,7),true,(161189/500000)⟩⟩, .regular ⟨.polynomial 32,[8, 300, 291],⟨areaIndex (1,2,3),true,(178723/500000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 298, 288],⟨areaIndex (1,2,4),true,(347007/1000000)⟩⟩, .regular ⟨.polynomial 35,[293, 4, 279],⟨areaIndex (2,3,6),true,(317031/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[294, 7, 278],⟨areaIndex (2,3,8),true,(78917/250000)⟩⟩, .regular ⟨.polynomial 37,[288, 15, 272],⟨areaIndex (2,5,9),true,(313617/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 10, 20, 296, 223],⟨areaIndex (1,2,7),true,(171491/1000000)⟩⟩, .regular ⟨.polynomial 4,[307, 297, 306, 7, 263],⟨areaIndex (3,5,7),true,(87477/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(87477/500000)⟩, ⟨areaIndex (1,2,7),true,(171491/1000000)⟩, ⟨areaIndex (2,5,9),true,(313617/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(78917/250000)⟩, ⟨areaIndex (2,3,6),true,(317031/1000000)⟩, ⟨areaIndex (1,2,4),true,(347007/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(178723/500000)⟩, ⟨areaIndex (0,5,7),true,(161189/500000)⟩, ⟨areaIndex (2,3,5),true,(699517/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(131031/1000000)⟩, ⟨areaIndex (5,7,8),true,(99667/1000000)⟩, ⟨areaIndex (2,7,8),true,(32417/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 50,[309, 275, 232, 13, 23, 278, 259],⟨areaIndex (3,5,8),true,(142829/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 278, 310, 288, 6, 282, 225],⟨areaIndex (1,7,9),true,(21149/125000)⟩⟩,
   .regular ⟨.polynomial 14,[288, 289, 297, 283, 10, 279, 226],⟨areaIndex (5,7,9),true,(34553/250000)⟩⟩, .regular ⟨.polynomial 16,[4, 310, 301],⟨areaIndex (1,2,3),true,(357491/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[311, 2, 285],⟨areaIndex (1,3,9),true,(44399/125000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (1,2,5),true,(357491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[274, 5, 25, 327, 22, 313, 235],⟨areaIndex (1,7,8),true,(32513/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[214, 24, 0, 311, 336, 326, 14],⟨areaIndex (0,5,8),true,(303/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[223, 18, 1, 21, 318, 10, 295],⟨areaIndex (2,8,9),true,(127619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[234, 9, 21, 307, 341, 340, 338],⟨areaIndex (0,1,7),true,(122521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[235, 10, 22, 308, 6, 4],⟨areaIndex (1,2,7),true,(171523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[236, 10, 302, 14, 7, 5],⟨areaIndex (1,2,8),true,(6443/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(6443/40000)⟩, ⟨areaIndex (1,2,7),true,(171523/1000000)⟩, ⟨areaIndex (0,1,7),true,(122521/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(127619/1000000)⟩, ⟨areaIndex (0,5,8),true,(303/2500)⟩, ⟨areaIndex (1,7,8),true,(32513/250000)⟩,
   ⟨areaIndex (1,2,5),true,(357491/1000000)⟩, ⟨areaIndex (1,3,9),true,(44399/125000)⟩, ⟨areaIndex (1,2,3),true,(357491/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(34553/250000)⟩, ⟨areaIndex (1,7,9),true,(21149/125000)⟩, ⟨areaIndex (3,5,8),true,(142829/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[237, 11, 303, 15, 6, 320],⟨areaIndex (1,5,8),true,(59219/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[267, 290, 294, 261, 21, 308, 15],⟨areaIndex (2,5,7),true,(171091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[268, 291, 295, 262, 17, 308, 5],⟨areaIndex (2,7,8),true,(129669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[269, 292, 296, 263, 14, 293, 290],⟨areaIndex (5,7,8),true,(99677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[269, 13, 297, 16, 20, 309, 305],⟨areaIndex (2,6,7),true,(65517/500000)⟩⟩, .regular ⟨.polynomial 28,[299, 1],⟨areaIndex (2,3,5),true,(699527/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 325, 316],⟨areaIndex (1,2,3),true,(357523/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 323, 313],⟨areaIndex (1,2,4),true,(13883/40000)⟩⟩,
   .regular ⟨.polynomial 35,[318, 3, 304],⟨areaIndex (2,3,6),true,(158517/500000)⟩⟩, .regular ⟨.polynomial 36,[319, 6, 303],⟨areaIndex (2,3,8),true,(315669/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[313, 13, 297],⟨areaIndex (2,5,9),true,(313619/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 9, 17, 321, 248],⟨areaIndex (1,2,7),true,(171537/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(171537/1000000)⟩, ⟨areaIndex (2,5,9),true,(313619/1000000)⟩, ⟨areaIndex (2,3,8),true,(315669/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(158517/500000)⟩, ⟨areaIndex (1,2,4),true,(13883/40000)⟩, ⟨areaIndex (1,2,3),true,(357523/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(699527/1000000)⟩, ⟨areaIndex (2,6,7),true,(65517/500000)⟩, ⟨areaIndex (5,7,8),true,(99677/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(129669/1000000)⟩, ⟨areaIndex (2,5,7),true,(171091/500000)⟩, ⟨areaIndex (1,5,8),true,(59219/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 4,[332, 322, 331, 6, 288],⟨areaIndex (3,5,7),true,(43739/250000)⟩⟩, .regular ⟨.polynomial 50,[334, 300, 257, 12, 20, 303, 284],⟨areaIndex (3,5,8),true,(71427/500000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 303, 335, 313, 6, 307, 250],⟨areaIndex (1,7,9),true,(169211/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 334, 325],⟨areaIndex (1,2,3),true,(357537/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[335, 1, 309],⟨areaIndex (1,3,9),true,(355211/1000000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (1,2,5),true,(357537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[298, 4, 22, 351, 20, 337, 259],⟨areaIndex (1,7,8),true,(130053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[246, 15, 0, 18, 341, 8, 318],⟨areaIndex (2,8,9),true,(6381/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[257, 7, 18, 330, 4, 2],⟨areaIndex (1,2,7),true,(171547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[258, 7, 324, 11, 3, 341],⟨areaIndex (1,5,8),true,(23691/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[288, 311, 315, 282, 16, 329, 11],⟨areaIndex (2,5,7),true,(42773/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[289, 312, 316, 283, 13, 329, 3],⟨areaIndex (2,7,8),true,(12967/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(12967/100000)⟩, ⟨areaIndex (2,5,7),true,(42773/125000)⟩, ⟨areaIndex (1,5,8),true,(23691/200000)⟩,
   ⟨areaIndex (1,2,7),true,(171547/1000000)⟩, ⟨areaIndex (2,8,9),true,(6381/50000)⟩, ⟨areaIndex (1,7,8),true,(130053/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(357537/1000000)⟩, ⟨areaIndex (1,3,9),true,(355211/1000000)⟩, ⟨areaIndex (1,2,3),true,(357537/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(169211/1000000)⟩, ⟨areaIndex (3,5,8),true,(71427/500000)⟩, ⟨areaIndex (3,5,7),true,(43739/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 32,[3, 343, 334],⟨areaIndex (1,2,3),true,(357547/1000000)⟩⟩, .regular ⟨.polynomial 36,[335, 1, 319],⟨areaIndex (2,3,8),true,(31567/100000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 3, 8, 336, 263],⟨areaIndex (1,2,7),true,(5361/31250)⟩⟩, .regular ⟨.polynomial 50,[348, 314, 271, 5, 10, 317, 298],⟨areaIndex (3,5,8),true,(71431/500000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 347, 338],⟨areaIndex (1,2,3),true,(22347/62500)⟩⟩, .regular ⟨.polynomial 25,[0],⟨areaIndex (1,2,5),true,(22347/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[267, 17, 7, 340, 1, 0],⟨areaIndex (1,2,7),true,(34311/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[268, 3, 334, 5, 2, 1],⟨areaIndex (1,2,8),true,(161103/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1, 351, 342],⟨areaIndex (1,2,3),true,(71511/200000)⟩⟩, .regular ⟨.polynomial 33,[1, 349, 339],⟨areaIndex (1,2,4),true,(347103/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 11, 4, 344, 271],⟨areaIndex (1,2,7),true,(42889/250000)⟩⟩, .regular ⟨.polynomial 13,[2, 324, 356, 334, 1, 328, 271],⟨areaIndex (1,7,9),true,(169219/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(169219/1000000)⟩, ⟨areaIndex (1,2,7),true,(42889/250000)⟩, ⟨areaIndex (1,2,4),true,(347103/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(71511/200000)⟩, ⟨areaIndex (1,2,8),true,(161103/1000000)⟩, ⟨areaIndex (1,2,7),true,(34311/200000)⟩,
   ⟨areaIndex (1,2,5),true,(22347/62500)⟩, ⟨areaIndex (1,2,3),true,(22347/62500)⟩, ⟨areaIndex (3,5,8),true,(71431/500000)⟩,
   ⟨areaIndex (1,2,7),true,(5361/31250)⟩, ⟨areaIndex (2,3,8),true,(31567/100000)⟩, ⟨areaIndex (1,2,3),true,(357547/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 16,[1, 355, 346],⟨areaIndex (1,2,3),true,(89389/250000)⟩⟩, .regular ⟨.polynomial 17,[356, 1, 330],⟨areaIndex (1,3,9),true,(355219/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(355219/1000000)⟩, ⟨areaIndex (1,2,3),true,(89389/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(36399/250000)⟩, ⟨areaIndex (1,2,3),true,(89389/250000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(355219/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(158517/500000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(42773/125000)⟩,
   ⟨areaIndex (3,6,9),true,(279/1000)⟩]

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
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllStage0
