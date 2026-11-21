module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmplhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((377123/1000000),(634383/1000000)), ((21139/200000),(78551/200000)), ((99953/200000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(78551/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((452129/1000000),(881851/1000000)), ((23561/100000),(683183/1000000)), ((39739/200000),(633951/1000000)), ((77367/250000),(101201/125000)), ((71/100),(1)), ((119863/1000000),(6373/12500))]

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
   Bracket.fact (1,5,6) false, Bracket.fact (0,3,6) false, Bracket.fact (0,4,6) false,
   Bracket.fact (0,6,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) true,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false,
   Bracket.fact (6,7,8) true, Bracket.fact (6,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(1887587969/2500000000)⟩,
   ⟨areaIndex (2,3,5),false,(190704371/200000000)⟩, ⟨areaIndex (2,3,4),false,(85765649/100000000)⟩, ⟨areaIndex (1,5,9),false,(2370481347/2500000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,7),false,(194039/250000)⟩, ⟨areaIndex (1,4,5),false,(78551/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(622877/1000000)⟩, ⟨areaIndex (0,5,7),false,(549284705327/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(622877/1000000)⟩, ⟨areaIndex (0,3,4),false,(59867939809/100000000000)⟩, ⟨areaIndex (0,2,5),false,(549114037029/1000000000000)⟩,
   ⟨areaIndex (0,1,9),false,(124243885523/200000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,7),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(207339475071/500000000000)⟩, ⟨areaIndex (1,6,9),true,(93/1000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(121449/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(49153819957/100000000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(40132060191/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (194039/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5, 12]), ((-1),[0, 12])] (622877/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (549284705327/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[0])] (622877/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (59867939809/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (549114037029/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (124243885523/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (207339475071/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (49153819957/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (40132060191/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,3,5) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,4,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 3 1 2 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 1 4 5 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 2 5 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 3 2 5 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 6 1 3 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 4 3 5 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 5 0 3 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 3 0 4 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 3 1 5 7 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 5 7 0 1 3 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 8 2 3 6 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 6 9 0 3 5 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 9 2 3 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 8 9 2 3 4 5

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,3,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,4,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,2,3,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,2,4,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,3,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,3,6,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,5,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,5,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (3,4,7,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (3,5,7,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (5,6,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def terms40 : SignedPoly := [((-1),[(1,5,7),(1,4,5)]), ((105741/100000),[(1,5,7)]), ((-105741/100000),[(1,4,7)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 1 7 3 4 5 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (0,1,7) 6

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,1,9) 6

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (0,4,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,4,7) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (2,3,6) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,5,9) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (3,8,9) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (5,6,7) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (5,6,9) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 8 1 2 3 5

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 0 8 1 3 5 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 2 3 4 5 7 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 3 5 6 7 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 5 8 1 3 4 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (0,5,8,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (3,6,7,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (0,3,4) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (1,4,9) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (2,3,7,8)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (0,5,7) 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[18, 75, 68],⟨areaIndex (3,5,8),false,(436877/1000000)⟩⟩, .regular ⟨.polynomial 1,[15, 58, 47],⟨areaIndex (1,2,7),false,(127/250)⟩⟩,
   .regular ⟨.polynomial 2,[12, 60, 56],⟨areaIndex (3,5,6),false,(804171/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 49, 44],⟨areaIndex (3,5,7),false,(290761/500000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 46, 51, 48, 7],⟨areaIndex (2,4,6),true,(763/6250)⟩⟩, .regular ⟨.polynomial 5,[88, 51, 82, 62, 19],⟨areaIndex (0,3,7),true,(3739/31250)⟩⟩,
   .regular ⟨.polynomial 6,[66, 52, 63, 55, 20],⟨areaIndex (3,4,7),true,(136943/1000000)⟩⟩, .regular ⟨.polynomial 7,[66, 53, 64, 55, 21],⟨areaIndex (3,5,7),true,(93/500)⟩⟩,
   .regular ⟨.polynomial 8,[68, 51, 63, 57, 21],⟨areaIndex (3,4,8),true,(122491/1000000)⟩⟩, .regular ⟨.polynomial 9,[91, 39, 82, 62, 25],⟨areaIndex (1,4,5),true,(133247/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[67, 51, 63, 56, 6],⟨areaIndex (1,2,7),true,(155607/1000000)⟩⟩, .regular ⟨.polynomial 11,[68, 34, 64, 43, 7],⟨areaIndex (1,7,9),true,(125861/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(125861/1000000)⟩, ⟨areaIndex (1,2,7),true,(155607/1000000)⟩, ⟨areaIndex (1,4,5),true,(133247/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(122491/1000000)⟩, ⟨areaIndex (3,5,7),true,(93/500)⟩, ⟨areaIndex (3,4,7),true,(136943/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(3739/31250)⟩, ⟨areaIndex (2,4,6),true,(763/6250)⟩, ⟨areaIndex (3,5,7),false,(290761/500000)⟩,
   ⟨areaIndex (3,5,6),false,(804171/1000000)⟩, ⟨areaIndex (1,2,7),false,(127/250)⟩, ⟨areaIndex (3,5,8),false,(436877/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65, 40, 0, 42, 19],⟨areaIndex (5,7,9),true,(24559/250000)⟩⟩, .regular ⟨.polynomial 13,[76, 88, 56, 96, 68, 90, 32],⟨areaIndex (1,2,8),true,(91019/500000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 89, 43, 97, 69, 90, 33],⟨areaIndex (1,5,8),true,(126381/1000000)⟩⟩, .regular ⟨.polynomial 15,[56, 90, 39, 92, 55, 9, 33],⟨areaIndex (2,7,8),true,(132911/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[56, 90, 38, 93, 55, 91, 34],⟨areaIndex (2,8,9),true,(156703/1000000)⟩⟩, .regular ⟨.polynomial 17,[76, 82, 53, 98, 73, 86, 22],⟨areaIndex (0,3,6),true,(122797/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[40, 78, 49, 8, 54, 73, 24],⟨areaIndex (3,5,8),true,(133731/1000000)⟩⟩, .regular ⟨.polynomial 19,[94, 71, 50, 101, 93, 4, 29],⟨areaIndex (0,8,9),true,(126997/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[92, 65, 48, 97, 90, 66, 24],⟨areaIndex (0,7,9),true,(56903/500000)⟩⟩, .regular ⟨.polynomial 21,[74, 66, 8, 85, 73, 67, 24],⟨areaIndex (1,7,9),true,(164119/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[105, 46, 97, 75, 101, 14, 38],⟨areaIndex (1,3,8),true,(216941/1000000)⟩⟩, .regular ⟨.polynomial 23,[70, 47, 58, 63, 69, 49, 22],⟨areaIndex (2,6,7),true,(49493/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(49493/500000)⟩, ⟨areaIndex (1,3,8),true,(216941/1000000)⟩, ⟨areaIndex (1,7,9),true,(164119/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(56903/500000)⟩, ⟨areaIndex (0,8,9),true,(126997/1000000)⟩, ⟨areaIndex (3,5,8),true,(133731/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(122797/1000000)⟩, ⟨areaIndex (2,8,9),true,(156703/1000000)⟩, ⟨areaIndex (2,7,8),true,(132911/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(126381/1000000)⟩, ⟨areaIndex (1,2,8),true,(91019/500000)⟩, ⟨areaIndex (5,7,9),true,(24559/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[5, 89, 92, 58, 99, 49, 42],⟨areaIndex (6,8,9),true,(1291/12500)⟩⟩, .regular ⟨.polynomial 25,[62, 63, 69, 57, 73, 53, 29],⟨areaIndex (5,7,9),true,(115591/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[75, 48, 63, 9, 70, 57, 29],⟨areaIndex (4,8,9),true,(137363/1000000)⟩⟩, .regular ⟨.polynomial 27,[102, 98, 18],⟨areaIndex (0,3,4),true,(308491/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[103, 96, 9],⟨areaIndex (0,3,5),true,(319731/1000000)⟩⟩, .regular ⟨.polynomial 29,[23, 8, 61],⟨areaIndex (0,3,9),true,(163227/500000)⟩⟩,
   .regular ⟨.polynomial 30,[101, 10, 3],⟨areaIndex (0,4,9),true,(4467/12500)⟩⟩, .regular ⟨.polynomial 31,[20, 88, 77],⟨areaIndex (1,2,3),true,(341607/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 87, 75],⟨areaIndex (1,2,4),true,(184019/500000)⟩⟩, .regular ⟨.polynomial 33,[90, 11, 65],⟨areaIndex (1,3,9),true,(350119/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[80, 10, 69],⟨areaIndex (2,3,6),true,(142493/500000)⟩⟩, .regular ⟨.polynomial 35,[75, 19, 59],⟨areaIndex (2,5,7),true,(318911/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(318911/1000000)⟩, ⟨areaIndex (2,3,6),true,(142493/500000)⟩, ⟨areaIndex (1,3,9),true,(350119/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(184019/500000)⟩, ⟨areaIndex (1,2,3),true,(341607/1000000)⟩, ⟨areaIndex (0,4,9),true,(4467/12500)⟩,
   ⟨areaIndex (0,3,9),true,(163227/500000)⟩, ⟨areaIndex (0,3,5),true,(319731/1000000)⟩, ⟨areaIndex (0,3,4),true,(308491/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(137363/1000000)⟩, ⟨areaIndex (5,7,9),true,(115591/1000000)⟩, ⟨areaIndex (6,8,9),true,(1291/12500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[76, 19, 58],⟨areaIndex (2,5,9),true,(342703/1000000)⟩⟩, .regular ⟨.polynomial 37,[30, 69, 65],⟨areaIndex (3,4,9),true,(322943/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[30, 70, 12],⟨areaIndex (3,5,9),true,(394591/1000000)⟩⟩, .regular ⟨.polynomial 39,[65, 61, 14],⟨areaIndex (5,6,9),true,(904/3125)⟩⟩,
   .support 40 ⟨areaIndex (1,5,7), areaIndex (1,4,5), areaIndex (1,4,7), (105741/100000)⟩ [93, 48] ⟨areaIndex (1,4,7),true,(218113/500000)⟩, .regular ⟨.polynomial 41,[9],⟨areaIndex (1,2,5),true,(341607/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[79],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 43,[87],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,3,5, false⟩,[65, 94, 109, 125, 15, 103, 5],⟨areaIndex (3,5,6),true,(48371/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,3,8, false⟩,[66, 95, 110, 126, 120, 22, 76],⟨areaIndex (3,6,8),true,(139399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,3,9, false⟩,[67, 96, 111, 127, 63, 55],⟨areaIndex (3,6,9),false,(164211/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[65, 28, 115, 122, 127, 104, 100],⟨areaIndex (1,7,8),true,(222667/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(222667/1000000)⟩, ⟨areaIndex (3,6,9),false,(164211/250000)⟩, ⟨areaIndex (3,6,8),true,(139399/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(48371/125000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(341607/1000000)⟩, ⟨areaIndex (1,4,7),true,(218113/500000)⟩, ⟨areaIndex (5,6,9),true,(904/3125)⟩,
   ⟨areaIndex (3,5,9),true,(394591/1000000)⟩, ⟨areaIndex (3,4,9),true,(322943/1000000)⟩, ⟨areaIndex (2,5,9),true,(342703/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[66, 29, 116, 123, 126, 14, 100],⟨areaIndex (1,8,9),true,(351581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[67, 30, 117, 124, 116, 84, 76],⟨areaIndex (6,7,8),true,(120771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,9, false⟩,[68, 31, 118, 125, 115, 84, 10],⟨areaIndex (6,8,9),true,(150077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[66, 73, 31, 119, 23, 88, 13],⟨areaIndex (3,4,8),true,(79753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[66, 98, 109, 41, 64, 62],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[67, 99, 110, 42, 11, 10],⟨areaIndex (2,5,7),false,(618137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[68, 100, 111, 43, 44, 98, 91],⟨areaIndex (4,5,7),true,(61659/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[68, 98, 110, 41, 33, 93, 83],⟨areaIndex (7,8,9),true,(25381/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,7,9, true⟩,[68, 98, 110, 118, 34, 94, 30],⟨areaIndex (6,7,9),true,(13029/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[68, 5, 112, 34, 139, 28, 130],⟨areaIndex (0,5,8),true,(58289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 6,1,9, false⟩,[68, 13, 112, 116, 24, 110],⟨areaIndex (1,6,9),true,(98067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,9, false⟩,[65, 32, 10, 114, 68, 60],⟨areaIndex (3,8,9),false,(626829/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(626829/1000000)⟩, ⟨areaIndex (1,6,9),true,(98067/1000000)⟩, ⟨areaIndex (0,5,8),true,(58289/500000)⟩,
   ⟨areaIndex (6,7,9),true,(13029/125000)⟩, ⟨areaIndex (7,8,9),true,(25381/250000)⟩, ⟨areaIndex (4,5,7),true,(61659/500000)⟩,
   ⟨areaIndex (2,5,7),false,(618137/1000000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (3,4,8),true,(79753/500000)⟩,
   ⟨areaIndex (6,8,9),true,(150077/1000000)⟩, ⟨areaIndex (6,7,8),true,(120771/1000000)⟩, ⟨areaIndex (1,8,9),true,(351581/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[7, 87, 111, 114, 121, 23, 98],⟨areaIndex (2,6,9),true,(6051/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[8, 85, 13, 46, 122, 24, 99],⟨areaIndex (2,8,9),true,(20011/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[67, 84, 13, 47, 21, 7, 90],⟨areaIndex (4,7,8),true,(27581/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[20, 55, 27, 109, 83, 81],⟨areaIndex (0,5,7),false,(135971/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[66, 86, 2, 104, 112, 25],⟨areaIndex (3,5,8),true,(26817/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[66, 93, 97, 58, 33, 32, 126],⟨areaIndex (1,2,7),true,(163171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[67, 94, 98, 59, 114, 110, 29],⟨areaIndex (2,5,7),true,(173591/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[68, 95, 99, 60, 32, 62, 6],⟨areaIndex (2,6,7),true,(71567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[69, 96, 100, 61, 3, 97, 90],⟨areaIndex (5,7,8),true,(19701/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,1, false⟩,[66, 95, 23, 4, 152, 151, 150],⟨areaIndex (0,1,8),true,(8041/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[23, 13, 102, 105, 145, 136, 50],⟨areaIndex (0,7,8),true,(97813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,6, false⟩,[11, 15, 103, 104, 53, 137, 136],⟨areaIndex (0,6,7),true,(48913/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(48913/500000)⟩, ⟨areaIndex (0,7,8),true,(97813/1000000)⟩, ⟨areaIndex (0,1,8),true,(8041/62500)⟩,
   ⟨areaIndex (5,7,8),true,(19701/200000)⟩, ⟨areaIndex (2,6,7),true,(71567/500000)⟩, ⟨areaIndex (2,5,7),true,(173591/500000)⟩,
   ⟨areaIndex (1,2,7),true,(163171/1000000)⟩, ⟨areaIndex (3,5,8),true,(26817/200000)⟩, ⟨areaIndex (0,5,7),false,(135971/250000)⟩,
   ⟨areaIndex (4,7,8),true,(27581/200000)⟩, ⟨areaIndex (2,8,9),true,(20011/125000)⟩, ⟨areaIndex (2,6,9),true,(6051/50000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[105, 3],⟨areaIndex (2,3,5),true,(139671/200000)⟩⟩, .regular ⟨.polynomial 45,[154, 1, 124],⟨areaIndex (0,1,7),true,(141913/500000)⟩⟩,
   .regular ⟨.polynomial 46,[155, 139, 15],⟨areaIndex (0,1,9),true,(284067/1000000)⟩⟩, .regular ⟨.polynomial 47,[146, 4, 12],⟨areaIndex (0,4,7),true,(164359/500000)⟩⟩,
   .regular ⟨.polynomial 1,[10, 133, 122],⟨areaIndex (1,2,3),true,(349171/1000000)⟩⟩, .regular ⟨.polynomial 48,[132, 29, 14],⟨areaIndex (1,4,7),true,(113393/250000)⟩⟩,
   .regular ⟨.polynomial 3,[35, 124, 11],⟨areaIndex (3,5,7),false,(233409/500000)⟩⟩, .regular ⟨.polynomial 49,[125, 11, 114],⟨areaIndex (2,3,6),true,(164567/500000)⟩⟩,
   .regular ⟨.polynomial 50,[120, 18, 102],⟨areaIndex (2,5,9),true,(43261/125000)⟩⟩, .regular ⟨.polynomial 51,[114, 113, 25],⟨areaIndex (3,8,9),true,(71881/250000)⟩⟩,
   .regular ⟨.polynomial 52,[108, 13, 32],⟨areaIndex (5,6,7),true,(78069/250000)⟩⟩, .regular ⟨.polynomial 53,[109, 105, 32],⟨areaIndex (5,6,9),true,(336077/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(336077/1000000)⟩, ⟨areaIndex (5,6,7),true,(78069/250000)⟩, ⟨areaIndex (3,8,9),true,(71881/250000)⟩,
   ⟨areaIndex (2,5,9),true,(43261/125000)⟩, ⟨areaIndex (2,3,6),true,(164567/500000)⟩, ⟨areaIndex (3,5,7),false,(233409/500000)⟩,
   ⟨areaIndex (1,4,7),true,(113393/250000)⟩, ⟨areaIndex (1,2,3),true,(349171/1000000)⟩, ⟨areaIndex (0,4,7),true,(164359/500000)⟩,
   ⟨areaIndex (0,1,9),true,(284067/1000000)⟩, ⟨areaIndex (0,1,7),true,(141913/500000)⟩, ⟨areaIndex (2,3,5),true,(139671/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 4,[133, 126, 4, 128, 41],⟨areaIndex (2,4,6),true,(143763/1000000)⟩⟩, .regular ⟨.polynomial 9,[167, 30, 158, 138, 21],⟨areaIndex (1,4,5),true,(27951/200000)⟩⟩,
   .regular ⟨.polynomial 54,[44, 17, 139, 126, 32],⟨areaIndex (1,5,8),true,(158851/1000000)⟩⟩, .regular ⟨.polynomial 55,[131, 48, 6, 124, 44],⟨areaIndex (4,5,9),true,(31373/200000)⟩⟩,
   .regular ⟨.polynomial 10,[145, 21, 141, 134, 9],⟨areaIndex (1,2,7),true,(8297/40000)⟩⟩, .regular ⟨.polynomial 10,[146, 22, 142, 135, 87],⟨areaIndex (3,5,7),true,(19061/100000)⟩⟩,
   .regular ⟨.polynomial 13,[57, 165, 133, 173, 145, 167, 109],⟨areaIndex (1,2,8),true,(19587/100000)⟩⟩, .regular ⟨.polynomial 16,[131, 61, 113, 168, 10, 166, 109],⟨areaIndex (2,8,9),true,(34761/200000)⟩⟩,
   .regular ⟨.polynomial 17,[151, 157, 53, 173, 58, 161, 97],⟨areaIndex (0,3,6),true,(14111/100000)⟩⟩, .regular ⟨.polynomial 56,[16, 35, 20, 23, 51, 168, 103],⟨areaIndex (0,2,8),true,(81967/500000)⟩⟩,
   .regular ⟨.polynomial 57,[55, 24, 146, 169, 60, 36, 104],⟨areaIndex (0,8,9),true,(78837/500000)⟩⟩, .regular ⟨.polynomial 20,[19, 140, 123, 172, 64, 141, 51],⟨areaIndex (0,7,9),true,(151897/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(151897/1000000)⟩, ⟨areaIndex (0,8,9),true,(78837/500000)⟩, ⟨areaIndex (0,2,8),true,(81967/500000)⟩,
   ⟨areaIndex (0,3,6),true,(14111/100000)⟩, ⟨areaIndex (2,8,9),true,(34761/200000)⟩, ⟨areaIndex (1,2,8),true,(19587/100000)⟩,
   ⟨areaIndex (3,5,7),true,(19061/100000)⟩, ⟨areaIndex (1,2,7),true,(8297/40000)⟩, ⟨areaIndex (4,5,9),true,(31373/200000)⟩,
   ⟨areaIndex (1,5,8),true,(158851/1000000)⟩, ⟨areaIndex (1,4,5),true,(27951/200000)⟩, ⟨areaIndex (2,4,6),true,(143763/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[149, 141, 70, 19, 148, 142, 53],⟨areaIndex (1,7,9),true,(186819/1000000)⟩⟩, .regular ⟨.polynomial 58,[42, 142, 125, 24, 9, 143, 53],⟨areaIndex (5,7,9),true,(126219/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[15, 143, 0, 18, 14, 144, 55],⟨areaIndex (6,7,9),true,(56141/500000)⟩⟩, .regular ⟨.polynomial 60,[159, 121, 61, 12, 65, 128, 105],⟨areaIndex (3,5,8),true,(3923/25000)⟩⟩,
   .regular ⟨.polynomial 25,[137, 138, 144, 132, 27, 128, 56],⟨areaIndex (5,7,9),true,(69031/500000)⟩⟩, .regular ⟨.polynomial 26,[150, 123, 138, 9, 145, 19, 58],⟨areaIndex (4,8,9),true,(29757/200000)⟩⟩,
   .regular ⟨.polynomial 28,[177, 44, 2],⟨areaIndex (0,3,5),true,(183249/500000)⟩⟩, .regular ⟨.polynomial 29,[97, 7, 135],⟨areaIndex (0,3,9),true,(72909/200000)⟩⟩,
   .regular ⟨.polynomial 30,[175, 9, 2],⟨areaIndex (0,4,9),true,(399459/1000000)⟩⟩, .regular ⟨.polynomial 61,[47, 10, 127],⟨areaIndex (0,5,9),true,(91813/250000)⟩⟩,
   .regular ⟨.polynomial 31,[17, 163, 152],⟨areaIndex (1,2,3),true,(15737/40000)⟩⟩, .regular ⟨.polynomial 32,[16, 162, 150],⟨areaIndex (1,2,4),true,(38187/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(38187/100000)⟩, ⟨areaIndex (1,2,3),true,(15737/40000)⟩, ⟨areaIndex (0,5,9),true,(91813/250000)⟩,
   ⟨areaIndex (0,4,9),true,(399459/1000000)⟩, ⟨areaIndex (0,3,9),true,(72909/200000)⟩, ⟨areaIndex (0,3,5),true,(183249/500000)⟩,
   ⟨areaIndex (4,8,9),true,(29757/200000)⟩, ⟨areaIndex (5,7,9),true,(69031/500000)⟩, ⟨areaIndex (3,5,8),true,(3923/25000)⟩,
   ⟨areaIndex (6,7,9),true,(56141/500000)⟩, ⟨areaIndex (5,7,9),true,(126219/1000000)⟩, ⟨areaIndex (1,7,9),true,(186819/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[165, 11, 140],⟨areaIndex (1,3,9),true,(372819/1000000)⟩⟩, .regular ⟨.polynomial 36,[149, 17, 131],⟨areaIndex (2,5,9),true,(71961/200000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 142, 9],⟨areaIndex (3,5,9),true,(52709/125000)⟩⟩, .regular ⟨.polynomial 62,[146, 143, 12],⟨areaIndex (3,6,9),true,(149141/500000)⟩⟩,
   .regular ⟨.polynomial 41,[5],⟨areaIndex (1,2,5),true,(15737/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,3,5, false⟩,[134, 54, 178, 194, 10, 172, 2],⟨areaIndex (3,5,6),true,(211893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[132, 14, 56, 189, 40, 171, 167],⟨areaIndex (1,7,8),true,(230807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[133, 15, 57, 190, 40, 6, 167],⟨areaIndex (1,8,9),true,(361883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[134, 16, 58, 191, 44, 151, 33],⟨areaIndex (6,7,8),true,(25391/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,9, false⟩,[135, 17, 59, 192, 182, 5, 33],⟨areaIndex (6,8,9),true,(167713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[132, 164, 175, 29, 48, 24, 193],⟨areaIndex (0,7,8),true,(107283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[133, 165, 176, 30, 6, 76],⟨areaIndex (2,5,7),false,(611193/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(611193/1000000)⟩, ⟨areaIndex (0,7,8),true,(107283/1000000)⟩, ⟨areaIndex (6,8,9),true,(167713/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(25391/200000)⟩, ⟨areaIndex (1,8,9),true,(361883/1000000)⟩, ⟨areaIndex (1,7,8),true,(230807/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(211893/500000)⟩, ⟨areaIndex (1,2,5),true,(15737/40000)⟩, ⟨areaIndex (3,6,9),true,(149141/500000)⟩,
   ⟨areaIndex (3,5,9),true,(52709/125000)⟩, ⟨areaIndex (2,5,9),true,(71961/200000)⟩, ⟨areaIndex (1,3,9),true,(372819/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[134, 166, 177, 31, 34, 164, 157],⟨areaIndex (4,5,7),true,(12419/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[134, 164, 176, 30, 24, 159, 149],⟨areaIndex (7,8,9),true,(20849/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 6,1,9, false⟩,[132, 8, 176, 180, 13, 174],⟨areaIndex (1,6,9),true,(100199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[129, 21, 7, 178, 205, 196, 17],⟨areaIndex (0,5,8),true,(121519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[71, 41, 175, 178, 185, 14, 162],⟨areaIndex (2,6,9),true,(122939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[130, 147, 9, 38, 47, 4, 153],⟨areaIndex (4,7,8),true,(140269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[83, 36, 59, 172, 146, 144],⟨areaIndex (0,5,7),false,(543509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[128, 155, 159, 120, 54, 171, 17],⟨areaIndex (2,5,7),true,(17557/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[129, 156, 160, 121, 48, 43, 3],⟨areaIndex (2,6,7),true,(1917/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[130, 157, 161, 122, 29, 158, 151],⟨areaIndex (5,7,8),true,(20313/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,6, false⟩,[130, 29, 162, 40, 37, 199, 195],⟨areaIndex (0,6,7),true,(50579/500000)⟩⟩, .regular ⟨.polynomial 44,[164, 1],⟨areaIndex (2,3,5),true,(140283/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(140283/200000)⟩, ⟨areaIndex (0,6,7),true,(50579/500000)⟩, ⟨areaIndex (5,7,8),true,(20313/200000)⟩,
   ⟨areaIndex (2,6,7),true,(1917/12500)⟩, ⟨areaIndex (2,5,7),true,(17557/50000)⟩, ⟨areaIndex (0,5,7),false,(543509/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(140269/1000000)⟩, ⟨areaIndex (2,6,9),true,(122939/1000000)⟩, ⟨areaIndex (0,5,8),true,(121519/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(100199/1000000)⟩, ⟨areaIndex (7,8,9),true,(20849/200000)⟩, ⟨areaIndex (4,5,7),true,(12419/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 45,[213, 1, 183],⟨areaIndex (0,1,7),true,(143579/500000)⟩⟩, .regular ⟨.polynomial 46,[214, 198, 10],⟨areaIndex (0,1,9),true,(286199/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[205, 15, 8],⟨areaIndex (0,4,7),true,(42569/125000)⟩⟩, .regular ⟨.polynomial 48,[190, 20, 9],⟨areaIndex (1,4,7),true,(116019/250000)⟩⟩,
   .regular ⟨.polynomial 3,[93, 182, 8],⟨areaIndex (3,5,7),false,(23143/50000)⟩⟩, .regular ⟨.polynomial 49,[183, 8, 172],⟨areaIndex (2,3,6),true,(2121/6250)⟩⟩,
   .regular ⟨.polynomial 51,[171, 170, 16],⟨areaIndex (3,8,9),true,(58049/200000)⟩⟩, .regular ⟨.polynomial 52,[165, 9, 22],⟨areaIndex (5,6,7),true,(4019/12500)⟩⟩,
   .regular ⟨.polynomial 53,[166, 162, 22],⟨areaIndex (5,6,9),true,(353713/1000000)⟩⟩, .regular ⟨.polynomial 4,[190, 183, 3, 185, 98],⟨areaIndex (2,4,6),true,(146909/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[224, 21, 215, 195, 15],⟨areaIndex (1,4,5),true,(7/50)⟩⟩, .regular ⟨.polynomial 54,[30, 13, 196, 183, 23],⟨areaIndex (1,5,8),true,(170977/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(170977/1000000)⟩, ⟨areaIndex (1,4,5),true,(7/50)⟩, ⟨areaIndex (2,4,6),true,(146909/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(353713/1000000)⟩, ⟨areaIndex (5,6,7),true,(4019/12500)⟩, ⟨areaIndex (3,8,9),true,(58049/200000)⟩,
   ⟨areaIndex (2,3,6),true,(2121/6250)⟩, ⟨areaIndex (3,5,7),false,(23143/50000)⟩, ⟨areaIndex (1,4,7),true,(116019/250000)⟩,
   ⟨areaIndex (0,4,7),true,(42569/125000)⟩, ⟨areaIndex (0,1,9),true,(286199/1000000)⟩, ⟨areaIndex (0,1,7),true,(143579/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 10,[201, 16, 197, 190, 7],⟨areaIndex (1,2,7),true,(104997/500000)⟩⟩, .regular ⟨.polynomial 10,[202, 17, 198, 191, 143],⟨areaIndex (3,5,7),true,(95667/500000)⟩⟩,
   .regular ⟨.polynomial 13,[38, 221, 189, 229, 201, 223, 165],⟨areaIndex (1,2,8),true,(99009/500000)⟩⟩, .regular ⟨.polynomial 16,[187, 43, 169, 224, 37, 222, 165],⟨areaIndex (2,8,9),true,(9077/50000)⟩⟩,
   .regular ⟨.polynomial 17,[207, 213, 37, 229, 39, 217, 153],⟨areaIndex (0,3,6),true,(145993/1000000)⟩⟩, .regular ⟨.polynomial 56,[42, 25, 17, 79, 36, 224, 159],⟨areaIndex (0,2,8),true,(44093/250000)⟩⟩,
   .regular ⟨.polynomial 57,[39, 80, 202, 225, 41, 26, 160],⟨areaIndex (0,8,9),true,(82863/500000)⟩⟩, .regular ⟨.polynomial 20,[16, 196, 179, 228, 46, 197, 107],⟨areaIndex (0,7,9),true,(79427/500000)⟩⟩,
   .regular ⟨.polynomial 21,[205, 197, 51, 45, 204, 198, 109],⟨areaIndex (1,7,9),true,(101103/500000)⟩⟩, .regular ⟨.polynomial 59,[13, 198, 52, 15, 12, 199, 110],⟨areaIndex (6,7,9),true,(30223/250000)⟩⟩,
   .regular ⟨.polynomial 60,[214, 176, 116, 10, 45, 183, 160],⟨areaIndex (3,5,8),true,(163659/1000000)⟩⟩, .regular ⟨.polynomial 25,[192, 193, 199, 187, 23, 183, 111],⟨areaIndex (5,7,9),true,(138457/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(138457/1000000)⟩, ⟨areaIndex (3,5,8),true,(163659/1000000)⟩, ⟨areaIndex (6,7,9),true,(30223/250000)⟩,
   ⟨areaIndex (1,7,9),true,(101103/500000)⟩, ⟨areaIndex (0,7,9),true,(79427/500000)⟩, ⟨areaIndex (0,8,9),true,(82863/500000)⟩,
   ⟨areaIndex (0,2,8),true,(44093/250000)⟩, ⟨areaIndex (0,3,6),true,(145993/1000000)⟩, ⟨areaIndex (2,8,9),true,(9077/50000)⟩,
   ⟨areaIndex (1,2,8),true,(99009/500000)⟩, ⟨areaIndex (3,5,7),true,(95667/500000)⟩, ⟨areaIndex (1,2,7),true,(104997/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 26,[205, 178, 193, 8, 200, 17, 113],⟨areaIndex (4,8,9),true,(30083/200000)⟩⟩, .regular ⟨.polynomial 28,[232, 33, 2],⟨areaIndex (0,3,5),true,(189089/500000)⟩⟩,
   .regular ⟨.polynomial 29,[152, 6, 190],⟨areaIndex (0,3,9),true,(185751/500000)⟩⟩, .regular ⟨.polynomial 30,[230, 8, 2],⟨areaIndex (0,4,9),true,(409141/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[36, 9, 182],⟨areaIndex (0,5,9),true,(76049/200000)⟩⟩, .regular ⟨.polynomial 31,[16, 218, 207],⟨areaIndex (1,2,3),true,(197997/500000)⟩⟩,
   .regular ⟨.polynomial 33,[219, 9, 194],⟨areaIndex (1,3,9),true,(194103/500000)⟩⟩, .regular ⟨.polynomial 36,[203, 15, 185],⟨areaIndex (2,5,9),true,(18377/50000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 196, 8],⟨areaIndex (3,5,9),true,(422791/1000000)⟩⟩, .regular ⟨.polynomial 62,[200, 197, 11],⟨areaIndex (3,6,9),true,(76723/250000)⟩⟩,
   .regular ⟨.polynomial 41,[4],⟨areaIndex (1,2,5),true,(197997/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,3,5, false⟩,[188, 44, 232, 248, 9, 226, 2],⟨areaIndex (3,5,6),true,(432137/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(432137/1000000)⟩, ⟨areaIndex (1,2,5),true,(197997/500000)⟩, ⟨areaIndex (3,6,9),true,(76723/250000)⟩,
   ⟨areaIndex (3,5,9),true,(422791/1000000)⟩, ⟨areaIndex (2,5,9),true,(18377/50000)⟩, ⟨areaIndex (1,3,9),true,(194103/500000)⟩,
   ⟨areaIndex (1,2,3),true,(197997/500000)⟩, ⟨areaIndex (0,5,9),true,(76049/200000)⟩, ⟨areaIndex (0,4,9),true,(409141/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(185751/500000)⟩, ⟨areaIndex (0,3,5),true,(189089/500000)⟩, ⟨areaIndex (4,8,9),true,(30083/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[186, 13, 44, 243, 35, 225, 221],⟨areaIndex (1,7,8),true,(58437/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[187, 14, 45, 244, 35, 6, 221],⟨areaIndex (1,8,9),true,(366987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[188, 15, 46, 245, 39, 205, 30],⟨areaIndex (6,7,8),true,(129263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,9, false⟩,[189, 16, 47, 246, 236, 5, 30],⟨areaIndex (6,8,9),true,(34731/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[186, 218, 229, 27, 102, 22, 247],⟨areaIndex (0,7,8),true,(2179/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[187, 219, 230, 28, 6, 130],⟨areaIndex (2,5,7),false,(610849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[188, 220, 231, 29, 31, 218, 211],⟨areaIndex (4,5,7),true,(124223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[188, 218, 230, 28, 22, 213, 203],⟨areaIndex (7,8,9),true,(106089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 6,1,9, false⟩,[186, 8, 230, 234, 13, 228],⟨areaIndex (1,6,9),true,(25411/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[183, 20, 7, 232, 259, 250, 16],⟨areaIndex (0,5,8),true,(122871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[125, 38, 229, 232, 239, 14, 216],⟨areaIndex (2,6,9),true,(123807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[184, 201, 9, 35, 43, 4, 207],⟨areaIndex (4,7,8),true,(3537/25000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(3537/25000)⟩, ⟨areaIndex (2,6,9),true,(123807/1000000)⟩, ⟨areaIndex (0,5,8),true,(122871/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(25411/250000)⟩, ⟨areaIndex (7,8,9),true,(106089/1000000)⟩, ⟨areaIndex (4,5,7),true,(124223/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(610849/1000000)⟩, ⟨areaIndex (0,7,8),true,(2179/20000)⟩, ⟨areaIndex (6,8,9),true,(34731/200000)⟩,
   ⟨areaIndex (6,7,8),true,(129263/1000000)⟩, ⟨areaIndex (1,8,9),true,(366987/1000000)⟩, ⟨areaIndex (1,7,8),true,(58437/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[137, 34, 52, 226, 200, 198],⟨areaIndex (0,5,7),false,(10869/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[182, 209, 213, 174, 49, 225, 17],⟨areaIndex (2,5,7),true,(353077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[183, 210, 214, 175, 44, 40, 3],⟨areaIndex (2,6,7),true,(38947/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[184, 211, 215, 176, 28, 212, 205],⟨areaIndex (5,7,8),true,(25617/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,6, false⟩,[184, 28, 216, 38, 35, 253, 249],⟨areaIndex (0,6,7),true,(25503/250000)⟩⟩, .regular ⟨.polynomial 44,[218, 1],⟨areaIndex (2,3,5),true,(351159/500000)⟩⟩,
   .regular ⟨.polynomial 45,[267, 1, 237],⟨areaIndex (0,1,7),true,(72003/250000)⟩⟩, .regular ⟨.polynomial 46,[268, 252, 10],⟨areaIndex (0,1,9),true,(71911/250000)⟩⟩,
   .regular ⟨.polynomial 47,[259, 15, 8],⟨areaIndex (0,4,7),true,(34343/100000)⟩⟩, .regular ⟨.polynomial 48,[244, 20, 9],⟨areaIndex (1,4,7),true,(117057/250000)⟩⟩,
   .regular ⟨.polynomial 3,[147, 236, 8],⟨areaIndex (3,5,7),false,(460923/1000000)⟩⟩, .regular ⟨.polynomial 49,[237, 8, 226],⟨areaIndex (2,3,6),true,(85447/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(85447/250000)⟩, ⟨areaIndex (3,5,7),false,(460923/1000000)⟩, ⟨areaIndex (1,4,7),true,(117057/250000)⟩,
   ⟨areaIndex (0,4,7),true,(34343/100000)⟩, ⟨areaIndex (0,1,9),true,(71911/250000)⟩, ⟨areaIndex (0,1,7),true,(72003/250000)⟩,
   ⟨areaIndex (2,3,5),true,(351159/500000)⟩, ⟨areaIndex (0,6,7),true,(25503/250000)⟩, ⟨areaIndex (5,7,8),true,(25617/250000)⟩,
   ⟨areaIndex (2,6,7),true,(38947/250000)⟩, ⟨areaIndex (2,5,7),true,(353077/1000000)⟩, ⟨areaIndex (0,5,7),false,(10869/20000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 51,[225, 224, 16],⟨areaIndex (3,8,9),true,(292089/1000000)⟩⟩, .regular ⟨.polynomial 52,[219, 9, 22],⟨areaIndex (5,6,7),true,(324731/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[220, 216, 22],⟨areaIndex (5,6,9),true,(71931/200000)⟩⟩, .regular ⟨.polynomial 4,[244, 237, 3, 239, 152],⟨areaIndex (2,4,6),true,(18457/125000)⟩⟩,
   .regular ⟨.polynomial 9,[278, 21, 269, 249, 15],⟨areaIndex (1,4,5),true,(140021/1000000)⟩⟩, .regular ⟨.polynomial 54,[30, 13, 250, 237, 23],⟨areaIndex (1,5,8),true,(86043/500000)⟩⟩,
   .regular ⟨.polynomial 10,[255, 16, 251, 244, 7],⟨areaIndex (1,2,7),true,(211267/1000000)⟩⟩, .regular ⟨.polynomial 10,[256, 17, 252, 245, 197],⟨areaIndex (3,5,7),true,(191689/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[240, 41, 222, 277, 36, 275, 218],⟨areaIndex (2,8,9),true,(91867/500000)⟩⟩, .regular ⟨.polynomial 17,[260, 266, 36, 282, 38, 270, 206],⟨areaIndex (0,3,6),true,(36903/250000)⟩⟩,
   .regular ⟨.polynomial 56,[40, 24, 16, 132, 35, 277, 212],⟨areaIndex (0,2,8),true,(88793/500000)⟩⟩, .regular ⟨.polynomial 57,[38, 133, 255, 278, 40, 25, 213],⟨areaIndex (0,8,9),true,(16829/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(16829/100000)⟩, ⟨areaIndex (0,2,8),true,(88793/500000)⟩, ⟨areaIndex (0,3,6),true,(36903/250000)⟩,
   ⟨areaIndex (2,8,9),true,(91867/500000)⟩, ⟨areaIndex (3,5,7),true,(191689/1000000)⟩, ⟨areaIndex (1,2,7),true,(211267/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(86043/500000)⟩, ⟨areaIndex (1,4,5),true,(140021/1000000)⟩, ⟨areaIndex (2,4,6),true,(18457/125000)⟩,
   ⟨areaIndex (5,6,9),true,(71931/200000)⟩, ⟨areaIndex (5,6,7),true,(324731/1000000)⟩, ⟨areaIndex (3,8,9),true,(292089/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 20,[15, 249, 232, 281, 44, 250, 160],⟨areaIndex (0,7,9),true,(80237/500000)⟩⟩, .regular ⟨.polynomial 21,[258, 250, 49, 43, 257, 251, 162],⟨areaIndex (1,7,9),true,(202769/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 251, 50, 14, 11, 252, 163],⟨areaIndex (6,7,9),true,(122349/1000000)⟩⟩, .regular ⟨.polynomial 60,[267, 229, 169, 9, 44, 236, 213],⟨areaIndex (3,5,8),true,(8283/50000)⟩⟩,
   .regular ⟨.polynomial 25,[245, 246, 252, 240, 22, 236, 164],⟨areaIndex (5,7,9),true,(138573/1000000)⟩⟩, .regular ⟨.polynomial 26,[258, 231, 246, 8, 253, 16, 166],⟨areaIndex (4,8,9),true,(151207/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[285, 32, 2],⟨areaIndex (0,3,5),true,(381531/1000000)⟩⟩, .regular ⟨.polynomial 29,[205, 6, 243],⟨areaIndex (0,3,9),true,(186561/500000)⟩⟩,
   .regular ⟨.polynomial 30,[283, 8, 2],⟨areaIndex (0,4,9),true,(412497/1000000)⟩⟩, .regular ⟨.polynomial 61,[35, 9, 235],⟨areaIndex (0,5,9),true,(384161/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 271, 260],⟨areaIndex (1,2,3),true,(397267/1000000)⟩⟩, .regular ⟨.polynomial 33,[272, 9, 247],⟨areaIndex (1,3,9),true,(388769/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(388769/1000000)⟩, ⟨areaIndex (1,2,3),true,(397267/1000000)⟩, ⟨areaIndex (0,5,9),true,(384161/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(412497/1000000)⟩, ⟨areaIndex (0,3,9),true,(186561/500000)⟩, ⟨areaIndex (0,3,5),true,(381531/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(151207/1000000)⟩, ⟨areaIndex (5,7,9),true,(138573/1000000)⟩, ⟨areaIndex (3,5,8),true,(8283/50000)⟩,
   ⟨areaIndex (6,7,9),true,(122349/1000000)⟩, ⟨areaIndex (1,7,9),true,(202769/1000000)⟩, ⟨areaIndex (0,7,9),true,(80237/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 36,[256, 15, 238],⟨areaIndex (2,5,9),true,(184867/500000)⟩⟩, .regular ⟨.polynomial 38,[17, 249, 8],⟨areaIndex (3,5,9),true,(211631/500000)⟩⟩,
   .regular ⟨.polynomial 62,[253, 250, 11],⟨areaIndex (3,6,9),true,(308349/1000000)⟩⟩, .regular ⟨.polynomial 41,[4],⟨areaIndex (1,2,5),true,(397267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,3,5, false⟩,[241, 43, 285, 301, 9, 279, 2],⟨areaIndex (3,5,6),true,(108639/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[239, 13, 43, 296, 305, 6, 1],⟨areaIndex (1,2,8),true,(3969/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[240, 14, 44, 297, 35, 279, 275],⟨areaIndex (1,7,8),true,(117299/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[241, 15, 45, 298, 35, 7, 275],⟨areaIndex (1,8,9),true,(46033/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[242, 16, 46, 299, 39, 259, 30],⟨areaIndex (6,7,8),true,(25999/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,9, false⟩,[243, 17, 47, 300, 290, 6, 30],⟨areaIndex (6,8,9),true,(87647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[240, 272, 283, 27, 156, 23, 301],⟨areaIndex (0,7,8),true,(109113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[241, 273, 284, 28, 7, 184],⟨areaIndex (2,5,7),false,(305339/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(305339/500000)⟩, ⟨areaIndex (0,7,8),true,(109113/1000000)⟩, ⟨areaIndex (6,8,9),true,(87647/500000)⟩,
   ⟨areaIndex (6,7,8),true,(25999/200000)⟩, ⟨areaIndex (1,8,9),true,(46033/125000)⟩, ⟨areaIndex (1,7,8),true,(117299/500000)⟩,
   ⟨areaIndex (1,2,8),true,(3969/20000)⟩, ⟨areaIndex (3,5,6),true,(108639/250000)⟩, ⟨areaIndex (1,2,5),true,(397267/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(308349/1000000)⟩, ⟨areaIndex (3,5,9),true,(211631/500000)⟩, ⟨areaIndex (2,5,9),true,(184867/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[242, 274, 285, 29, 31, 272, 265],⟨areaIndex (4,5,7),true,(62113/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[242, 272, 284, 7, 23, 267, 257],⟨areaIndex (7,8,9),true,(106157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 6,1,9, false⟩,[240, 9, 284, 288, 14, 282],⟨areaIndex (1,6,9),true,(101697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[237, 21, 7, 286, 313, 304, 17],⟨areaIndex (0,5,8),true,(61639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[179, 38, 283, 286, 293, 15, 270],⟨areaIndex (2,6,9),true,(124053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[238, 255, 9, 35, 43, 4, 261],⟨areaIndex (4,7,8),true,(14193/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[191, 34, 52, 280, 254, 252],⟨areaIndex (0,5,7),false,(543421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[236, 263, 267, 228, 49, 279, 18],⟨areaIndex (2,5,7),true,(353631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[237, 264, 268, 229, 44, 40, 3],⟨areaIndex (2,6,7),true,(156393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[238, 265, 269, 230, 29, 266, 259],⟨areaIndex (5,7,8),true,(6421/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,6, false⟩,[238, 29, 270, 38, 36, 307, 303],⟨areaIndex (0,6,7),true,(20459/200000)⟩⟩, .regular ⟨.polynomial 44,[272, 1],⟨areaIndex (2,3,5),true,(351293/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(351293/500000)⟩, ⟨areaIndex (0,6,7),true,(20459/200000)⟩, ⟨areaIndex (5,7,8),true,(6421/62500)⟩,
   ⟨areaIndex (2,6,7),true,(156393/1000000)⟩, ⟨areaIndex (2,5,7),true,(353631/1000000)⟩, ⟨areaIndex (0,5,7),false,(543421/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(14193/100000)⟩, ⟨areaIndex (2,6,9),true,(124053/1000000)⟩, ⟨areaIndex (0,5,8),true,(61639/500000)⟩,
   ⟨areaIndex (1,6,9),true,(101697/1000000)⟩, ⟨areaIndex (7,8,9),true,(106157/1000000)⟩, ⟨areaIndex (4,5,7),true,(62113/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 45,[321, 1, 291],⟨areaIndex (0,1,7),true,(57659/200000)⟩⟩, .regular ⟨.polynomial 46,[322, 306, 10],⟨areaIndex (0,1,9),true,(287697/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[313, 15, 8],⟨areaIndex (0,4,7),true,(344043/1000000)⟩⟩, .regular ⟨.polynomial 48,[298, 20, 9],⟨areaIndex (1,4,7),true,(58691/125000)⟩⟩,
   .regular ⟨.polynomial 3,[201, 290, 8],⟨areaIndex (3,5,7),false,(460369/1000000)⟩⟩, .regular ⟨.polynomial 49,[291, 8, 280],⟨areaIndex (2,3,6),true,(342393/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[279, 278, 16],⟨areaIndex (3,8,9),true,(292157/1000000)⟩⟩, .regular ⟨.polynomial 52,[273, 9, 22],⟨areaIndex (5,6,7),true,(325731/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[274, 270, 22],⟨areaIndex (5,6,9),true,(180647/500000)⟩⟩, .regular ⟨.polynomial 4,[298, 291, 3, 293, 206],⟨areaIndex (2,4,6),true,(73921/500000)⟩⟩,
   .regular ⟨.polynomial 9,[332, 21, 323, 303, 15],⟨areaIndex (1,4,5),true,(140029/1000000)⟩⟩, .regular ⟨.polynomial 54,[31, 13, 304, 291, 23],⟨areaIndex (1,5,8),true,(86261/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(86261/500000)⟩, ⟨areaIndex (1,4,5),true,(140029/1000000)⟩, ⟨areaIndex (2,4,6),true,(73921/500000)⟩,
   ⟨areaIndex (5,6,9),true,(180647/500000)⟩, ⟨areaIndex (5,6,7),true,(325731/1000000)⟩, ⟨areaIndex (3,8,9),true,(292157/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(342393/1000000)⟩, ⟨areaIndex (3,5,7),false,(460369/1000000)⟩, ⟨areaIndex (1,4,7),true,(58691/125000)⟩,
   ⟨areaIndex (0,4,7),true,(344043/1000000)⟩, ⟨areaIndex (0,1,9),true,(287697/1000000)⟩, ⟨areaIndex (0,1,7),true,(57659/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 10,[309, 16, 305, 298, 7],⟨areaIndex (1,2,7),true,(211633/1000000)⟩⟩, .regular ⟨.polynomial 10,[310, 17, 306, 299, 251],⟨areaIndex (3,5,7),true,(19179/100000)⟩⟩,
   .regular ⟨.polynomial 16,[294, 42, 276, 331, 37, 329, 272],⟨areaIndex (2,8,9),true,(184303/1000000)⟩⟩, .regular ⟨.polynomial 17,[314, 320, 37, 336, 39, 324, 260],⟨areaIndex (0,3,6),true,(147713/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[41, 24, 16, 186, 36, 331, 266],⟨areaIndex (0,2,8),true,(89031/500000)⟩⟩, .regular ⟨.polynomial 57,[39, 187, 309, 332, 41, 25, 267],⟨areaIndex (0,8,9),true,(8429/50000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 303, 286, 335, 45, 304, 214],⟨areaIndex (0,7,9),true,(80493/500000)⟩⟩, .regular ⟨.polynomial 21,[312, 304, 50, 44, 311, 305, 216],⟨areaIndex (1,7,9),true,(101507/500000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 305, 51, 14, 11, 306, 217],⟨areaIndex (6,7,9),true,(30689/250000)⟩⟩, .regular ⟨.polynomial 60,[321, 283, 223, 9, 45, 290, 267],⟨areaIndex (3,5,8),true,(41469/250000)⟩⟩,
   .regular ⟨.polynomial 25,[299, 300, 306, 294, 22, 290, 218],⟨areaIndex (5,7,9),true,(8663/62500)⟩⟩, .regular ⟨.polynomial 26,[312, 285, 300, 8, 307, 16, 220],⟨areaIndex (4,8,9),true,(75643/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(75643/500000)⟩, ⟨areaIndex (5,7,9),true,(8663/62500)⟩, ⟨areaIndex (3,5,8),true,(41469/250000)⟩,
   ⟨areaIndex (6,7,9),true,(30689/250000)⟩, ⟨areaIndex (1,7,9),true,(101507/500000)⟩, ⟨areaIndex (0,7,9),true,(80493/500000)⟩,
   ⟨areaIndex (0,8,9),true,(8429/50000)⟩, ⟨areaIndex (0,2,8),true,(89031/500000)⟩, ⟨areaIndex (0,3,6),true,(147713/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(184303/1000000)⟩, ⟨areaIndex (3,5,7),true,(19179/100000)⟩, ⟨areaIndex (1,2,7),true,(211633/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[339, 32, 2],⟨areaIndex (0,3,5),true,(191077/500000)⟩⟩, .regular ⟨.polynomial 29,[259, 6, 297],⟨areaIndex (0,3,9),true,(186817/500000)⟩⟩,
   .regular ⟨.polynomial 30,[337, 8, 2],⟨areaIndex (0,4,9),true,(206433/500000)⟩⟩, .regular ⟨.polynomial 61,[35, 9, 289],⟨areaIndex (0,5,9),true,(192429/500000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 325, 314],⟨areaIndex (1,2,3),true,(397633/1000000)⟩⟩, .regular ⟨.polynomial 33,[326, 9, 301],⟨areaIndex (1,3,9),true,(194507/500000)⟩⟩,
   .regular ⟨.polynomial 36,[310, 15, 292],⟨areaIndex (2,5,9),true,(370303/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 303, 8],⟨areaIndex (3,5,9),true,(211699/500000)⟩⟩,
   .regular ⟨.polynomial 62,[307, 304, 11],⟨areaIndex (3,6,9),true,(77189/250000)⟩⟩, .regular ⟨.polynomial 41,[4],⟨areaIndex (1,2,5),true,(397633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,3,5, false⟩,[295, 43, 339, 355, 9, 333, 2],⟨areaIndex (3,5,6),true,(435013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[293, 13, 43, 350, 359, 6, 1],⟨areaIndex (1,2,8),true,(7951/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(7951/40000)⟩, ⟨areaIndex (3,5,6),true,(435013/1000000)⟩, ⟨areaIndex (1,2,5),true,(397633/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(77189/250000)⟩, ⟨areaIndex (3,5,9),true,(211699/500000)⟩, ⟨areaIndex (2,5,9),true,(370303/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(194507/500000)⟩, ⟨areaIndex (1,2,3),true,(397633/1000000)⟩, ⟨areaIndex (0,5,9),true,(192429/500000)⟩,
   ⟨areaIndex (0,4,9),true,(206433/500000)⟩, ⟨areaIndex (0,3,9),true,(186817/500000)⟩, ⟨areaIndex (0,3,5),true,(191077/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[294, 14, 44, 351, 35, 333, 329],⟨areaIndex (1,7,8),true,(234741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[295, 15, 45, 352, 35, 7, 329],⟨areaIndex (1,8,9),true,(368413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[296, 16, 46, 353, 39, 313, 30],⟨areaIndex (6,7,8),true,(130223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,9, false⟩,[297, 17, 47, 354, 344, 6, 30],⟨areaIndex (6,8,9),true,(2197/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[294, 326, 337, 27, 210, 23, 355],⟨areaIndex (0,7,8),true,(13647/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[295, 327, 338, 28, 7, 238],⟨areaIndex (2,5,7),false,(610629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[296, 328, 339, 29, 31, 326, 319],⟨areaIndex (4,5,7),true,(124227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[296, 326, 338, 7, 23, 321, 311],⟨areaIndex (7,8,9),true,(53093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 6,1,9, false⟩,[294, 9, 338, 342, 14, 336],⟨areaIndex (1,6,9),true,(2543/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[291, 21, 7, 340, 367, 358, 17],⟨areaIndex (0,5,8),true,(2467/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[233, 38, 337, 340, 347, 15, 324],⟨areaIndex (2,6,9),true,(124117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[292, 309, 9, 35, 43, 4, 315],⟨areaIndex (4,7,8),true,(142063/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(142063/1000000)⟩, ⟨areaIndex (2,6,9),true,(124117/1000000)⟩, ⟨areaIndex (0,5,8),true,(2467/20000)⟩,
   ⟨areaIndex (1,6,9),true,(2543/25000)⟩, ⟨areaIndex (7,8,9),true,(53093/500000)⟩, ⟨areaIndex (4,5,7),true,(124227/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(610629/1000000)⟩, ⟨areaIndex (0,7,8),true,(13647/125000)⟩, ⟨areaIndex (6,8,9),true,(2197/12500)⟩,
   ⟨areaIndex (6,7,8),true,(130223/1000000)⟩, ⟨areaIndex (1,8,9),true,(368413/1000000)⟩, ⟨areaIndex (1,7,8),true,(234741/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[289, 316, 320, 281, 48, 332, 17],⟨areaIndex (2,5,7),true,(353779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[290, 317, 321, 282, 43, 39, 2],⟨areaIndex (2,6,7),true,(78273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[291, 318, 322, 283, 28, 319, 312],⟨areaIndex (5,7,8),true,(20553/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,6, false⟩,[291, 28, 323, 37, 35, 360, 356],⟨areaIndex (0,6,7),true,(20463/200000)⟩⟩,
   .regular ⟨.polynomial 44,[325, 1],⟨areaIndex (2,3,5),true,(140523/200000)⟩⟩, .regular ⟨.polynomial 45,[374, 1, 344],⟨areaIndex (0,1,7),true,(57663/200000)⟩⟩,
   .regular ⟨.polynomial 46,[375, 359, 9],⟨areaIndex (0,1,9),true,(7193/25000)⟩⟩, .regular ⟨.polynomial 47,[366, 14, 7],⟨areaIndex (0,4,7),true,(344239/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[351, 19, 8],⟨areaIndex (1,4,7),true,(117451/250000)⟩⟩, .regular ⟨.polynomial 3,[254, 343, 8],⟨areaIndex (3,5,7),false,(460221/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[344, 8, 333],⟨areaIndex (2,3,6),true,(171273/500000)⟩⟩, .regular ⟨.polynomial 51,[332, 331, 15],⟨areaIndex (3,8,9),true,(146093/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(146093/500000)⟩, ⟨areaIndex (2,3,6),true,(171273/500000)⟩, ⟨areaIndex (3,5,7),false,(460221/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(117451/250000)⟩, ⟨areaIndex (0,4,7),true,(344239/1000000)⟩, ⟨areaIndex (0,1,9),true,(7193/25000)⟩,
   ⟨areaIndex (0,1,7),true,(57663/200000)⟩, ⟨areaIndex (2,3,5),true,(140523/200000)⟩, ⟨areaIndex (0,6,7),true,(20463/200000)⟩,
   ⟨areaIndex (5,7,8),true,(20553/200000)⟩, ⟨areaIndex (2,6,7),true,(78273/500000)⟩, ⟨areaIndex (2,5,7),true,(353779/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 52,[326, 9, 21],⟨areaIndex (5,6,7),true,(81497/250000)⟩⟩, .regular ⟨.polynomial 53,[327, 323, 21],⟨areaIndex (5,6,9),true,(2261/6250)⟩⟩,
   .regular ⟨.polynomial 4,[351, 344, 3, 346, 259],⟨areaIndex (2,4,6),true,(147889/1000000)⟩⟩, .regular ⟨.polynomial 54,[29, 12, 356, 343, 21],⟨areaIndex (1,5,8),true,(21577/125000)⟩⟩,
   .regular ⟨.polynomial 10,[361, 15, 357, 350, 6],⟨areaIndex (1,2,7),true,(211731/1000000)⟩⟩, .regular ⟨.polynomial 10,[362, 16, 358, 351, 303],⟨areaIndex (3,5,7),true,(191817/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[346, 40, 328, 383, 35, 381, 324],⟨areaIndex (2,8,9),true,(36893/200000)⟩⟩, .regular ⟨.polynomial 17,[366, 372, 35, 388, 37, 376, 312],⟨areaIndex (0,3,6),true,(591/4000)⟩⟩,
   .regular ⟨.polynomial 56,[39, 22, 15, 238, 34, 383, 318],⟨areaIndex (0,2,8),true,(89087/500000)⟩⟩, .regular ⟨.polynomial 57,[37, 239, 361, 384, 39, 23, 319],⟨areaIndex (0,8,9),true,(168657/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 355, 338, 387, 43, 356, 266],⟨areaIndex (0,7,9),true,(161059/1000000)⟩⟩, .regular ⟨.polynomial 21,[364, 356, 48, 42, 363, 357, 268],⟨areaIndex (1,7,9),true,(101543/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(101543/500000)⟩, ⟨areaIndex (0,7,9),true,(161059/1000000)⟩, ⟨areaIndex (0,8,9),true,(168657/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(89087/500000)⟩, ⟨areaIndex (0,3,6),true,(591/4000)⟩, ⟨areaIndex (2,8,9),true,(36893/200000)⟩,
   ⟨areaIndex (3,5,7),true,(191817/1000000)⟩, ⟨areaIndex (1,2,7),true,(211731/1000000)⟩, ⟨areaIndex (1,5,8),true,(21577/125000)⟩,
   ⟨areaIndex (2,4,6),true,(147889/1000000)⟩, ⟨areaIndex (5,6,9),true,(2261/6250)⟩, ⟨areaIndex (5,6,7),true,(81497/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 59,[11, 357, 49, 13, 10, 358, 269],⟨areaIndex (6,7,9),true,(61433/500000)⟩⟩, .regular ⟨.polynomial 60,[373, 335, 275, 9, 43, 342, 319],⟨areaIndex (3,5,8),true,(33187/200000)⟩⟩,
   .regular ⟨.polynomial 25,[351, 352, 358, 346, 21, 342, 270],⟨areaIndex (5,7,9),true,(138611/1000000)⟩⟩, .regular ⟨.polynomial 26,[364, 337, 352, 8, 359, 15, 272],⟨areaIndex (4,8,9),true,(9457/62500)⟩⟩,
   .regular ⟨.polynomial 28,[391, 30, 2],⟨areaIndex (0,3,5),true,(76457/200000)⟩⟩, .regular ⟨.polynomial 29,[311, 6, 349],⟨areaIndex (0,3,9),true,(373707/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[389, 8, 2],⟨areaIndex (0,4,9),true,(412969/1000000)⟩⟩, .regular ⟨.polynomial 61,[33, 9, 341],⟨areaIndex (0,5,9),true,(385007/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 377, 366],⟨areaIndex (1,2,3),true,(397731/1000000)⟩⟩, .regular ⟨.polynomial 33,[378, 9, 353],⟨areaIndex (1,3,9),true,(194543/500000)⟩⟩,
   .regular ⟨.polynomial 36,[362, 15, 344],⟨areaIndex (2,5,9),true,(74093/200000)⟩⟩, .regular ⟨.polynomial 38,[17, 355, 8],⟨areaIndex (3,5,9),true,(105857/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(105857/250000)⟩, ⟨areaIndex (2,5,9),true,(74093/200000)⟩, ⟨areaIndex (1,3,9),true,(194543/500000)⟩,
   ⟨areaIndex (1,2,3),true,(397731/1000000)⟩, ⟨areaIndex (0,5,9),true,(385007/1000000)⟩, ⟨areaIndex (0,4,9),true,(412969/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(373707/1000000)⟩, ⟨areaIndex (0,3,5),true,(76457/200000)⟩, ⟨areaIndex (4,8,9),true,(9457/62500)⟩,
   ⟨areaIndex (5,7,9),true,(138611/1000000)⟩, ⟨areaIndex (3,5,8),true,(33187/200000)⟩, ⟨areaIndex (6,7,9),true,(61433/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 62,[359, 356, 11],⟨areaIndex (3,6,9),true,(154433/500000)⟩⟩, .regular ⟨.polynomial 41,[4],⟨areaIndex (1,2,5),true,(397731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,3,5, false⟩,[347, 41, 391, 407, 9, 385, 2],⟨areaIndex (3,5,6),true,(435109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[345, 13, 41, 402, 411, 6, 1],⟨areaIndex (1,2,8),true,(39769/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[346, 14, 42, 403, 34, 385, 381],⟨areaIndex (1,7,8),true,(46953/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[347, 15, 43, 404, 34, 7, 381],⟨areaIndex (1,8,9),true,(184227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[348, 16, 44, 405, 38, 365, 29],⟨areaIndex (6,7,8),true,(32567/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,9, false⟩,[349, 17, 45, 406, 396, 6, 29],⟨areaIndex (6,8,9),true,(43969/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[346, 378, 389, 27, 262, 23, 407],⟨areaIndex (0,7,8),true,(109191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[347, 379, 390, 28, 7, 290],⟨areaIndex (2,5,7),false,(76327/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[347, 377, 389, 6, 22, 372, 362],⟨areaIndex (7,8,9),true,(21239/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 6,1,9, false⟩,[345, 8, 389, 393, 13, 387],⟨areaIndex (1,6,9),true,(50863/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(50863/500000)⟩, ⟨areaIndex (7,8,9),true,(21239/200000)⟩, ⟨areaIndex (2,5,7),false,(76327/125000)⟩,
   ⟨areaIndex (0,7,8),true,(109191/1000000)⟩, ⟨areaIndex (6,8,9),true,(43969/250000)⟩, ⟨areaIndex (6,7,8),true,(32567/250000)⟩,
   ⟨areaIndex (1,8,9),true,(184227/500000)⟩, ⟨areaIndex (1,7,8),true,(46953/200000)⟩, ⟨areaIndex (1,2,8),true,(39769/200000)⟩,
   ⟨areaIndex (3,5,6),true,(435109/1000000)⟩, ⟨areaIndex (1,2,5),true,(397731/1000000)⟩, ⟨areaIndex (3,6,9),true,(154433/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[342, 20, 6, 391, 418, 409, 16],⟨areaIndex (0,5,8),true,(61683/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[284, 36, 388, 391, 398, 14, 375],⟨areaIndex (2,6,9),true,(24827/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[343, 360, 8, 34, 41, 55, 366],⟨areaIndex (4,7,8),true,(142091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[340, 367, 371, 332, 46, 383, 16],⟨areaIndex (2,5,7),true,(70763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[341, 368, 372, 333, 41, 37, 2],⟨areaIndex (2,6,7),true,(78293/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[342, 369, 373, 334, 27, 370, 363],⟨areaIndex (5,7,8),true,(102773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,6, false⟩,[342, 27, 374, 36, 34, 411, 407],⟨areaIndex (0,6,7),true,(102321/1000000)⟩⟩, .regular ⟨.polynomial 44,[376, 1],⟨areaIndex (2,3,5),true,(702623/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[425, 409, 8],⟨areaIndex (0,1,9),true,(143863/500000)⟩⟩, .regular ⟨.polynomial 47,[416, 12, 6],⟨areaIndex (0,4,7),true,(172141/500000)⟩⟩,
   .regular ⟨.polynomial 48,[401, 17, 7],⟨areaIndex (1,4,7),true,(14683/31250)⟩⟩, .regular ⟨.polynomial 3,[304, 393, 7],⟨areaIndex (3,5,7),false,(92037/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(92037/200000)⟩, ⟨areaIndex (1,4,7),true,(14683/31250)⟩, ⟨areaIndex (0,4,7),true,(172141/500000)⟩,
   ⟨areaIndex (0,1,9),true,(143863/500000)⟩, ⟨areaIndex (2,3,5),true,(702623/1000000)⟩, ⟨areaIndex (0,6,7),true,(102321/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(102773/1000000)⟩, ⟨areaIndex (2,6,7),true,(78293/500000)⟩, ⟨areaIndex (2,5,7),true,(70763/200000)⟩,
   ⟨areaIndex (4,7,8),true,(142091/1000000)⟩, ⟨areaIndex (2,6,9),true,(24827/200000)⟩, ⟨areaIndex (0,5,8),true,(61683/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 49,[394, 7, 383],⟨areaIndex (2,3,6),true,(171293/500000)⟩⟩, .regular ⟨.polynomial 51,[382, 381, 14],⟨areaIndex (3,8,9),true,(58439/200000)⟩⟩,
   .regular ⟨.polynomial 52,[376, 8, 19],⟨areaIndex (5,6,7),true,(326041/1000000)⟩⟩, .regular ⟨.polynomial 53,[377, 373, 19],⟨areaIndex (5,6,9),true,(90469/250000)⟩⟩,
   .regular ⟨.polynomial 4,[401, 394, 3, 396, 309],⟨areaIndex (2,4,6),true,(147901/1000000)⟩⟩, .regular ⟨.polynomial 54,[27, 11, 406, 393, 19],⟨areaIndex (1,5,8),true,(86321/500000)⟩⟩,
   .regular ⟨.polynomial 10,[411, 14, 407, 400, 6],⟨areaIndex (1,2,7),true,(42351/200000)⟩⟩, .regular ⟨.polynomial 10,[412, 15, 408, 401, 353],⟨areaIndex (3,5,7),true,(11989/62500)⟩⟩,
   .regular ⟨.polynomial 16,[396, 38, 378, 433, 33, 431, 374],⟨areaIndex (2,8,9),true,(369/2000)⟩⟩, .regular ⟨.polynomial 17,[416, 422, 33, 438, 35, 426, 362],⟨areaIndex (0,3,6),true,(1847/12500)⟩⟩,
   .regular ⟨.polynomial 56,[37, 21, 14, 288, 32, 433, 368],⟨areaIndex (0,2,8),true,(178203/1000000)⟩⟩, .regular ⟨.polynomial 57,[35, 289, 411, 434, 37, 22, 369],⟨areaIndex (0,8,9),true,(42169/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(42169/250000)⟩, ⟨areaIndex (0,2,8),true,(178203/1000000)⟩, ⟨areaIndex (0,3,6),true,(1847/12500)⟩,
   ⟨areaIndex (2,8,9),true,(369/2000)⟩, ⟨areaIndex (3,5,7),true,(11989/62500)⟩, ⟨areaIndex (1,2,7),true,(42351/200000)⟩,
   ⟨areaIndex (1,5,8),true,(86321/500000)⟩, ⟨areaIndex (2,4,6),true,(147901/1000000)⟩, ⟨areaIndex (5,6,9),true,(90469/250000)⟩,
   ⟨areaIndex (5,6,7),true,(326041/1000000)⟩, ⟨areaIndex (3,8,9),true,(58439/200000)⟩, ⟨areaIndex (2,3,6),true,(171293/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 20,[14, 405, 388, 437, 41, 406, 316],⟨areaIndex (0,7,9),true,(80539/500000)⟩⟩, .regular ⟨.polynomial 21,[414, 406, 46, 40, 413, 407, 318],⟨areaIndex (1,7,9),true,(101551/500000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 407, 47, 13, 10, 408, 319],⟨areaIndex (6,7,9),true,(122891/1000000)⟩⟩, .regular ⟨.polynomial 60,[423, 385, 325, 9, 41, 392, 369],⟨areaIndex (3,5,8),true,(2593/15625)⟩⟩,
   .regular ⟨.polynomial 25,[401, 402, 408, 396, 20, 392, 320],⟨areaIndex (5,7,9),true,(34653/250000)⟩⟩, .regular ⟨.polynomial 26,[414, 387, 402, 8, 409, 15, 322],⟨areaIndex (4,8,9),true,(75659/500000)⟩⟩,
   .regular ⟨.polynomial 28,[441, 29, 2],⟨areaIndex (0,3,5),true,(191159/500000)⟩⟩, .regular ⟨.polynomial 29,[361, 6, 399],⟨areaIndex (0,3,9),true,(186863/500000)⟩⟩,
   .regular ⟨.polynomial 30,[439, 8, 2],⟨areaIndex (0,4,9),true,(206497/500000)⟩⟩, .regular ⟨.polynomial 61,[32, 9, 391],⟨areaIndex (0,5,9),true,(192521/500000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 427, 416],⟨areaIndex (1,2,3),true,(79551/200000)⟩⟩, .regular ⟨.polynomial 33,[428, 9, 403],⟨areaIndex (1,3,9),true,(194551/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(194551/500000)⟩, ⟨areaIndex (1,2,3),true,(79551/200000)⟩, ⟨areaIndex (0,5,9),true,(192521/500000)⟩,
   ⟨areaIndex (0,4,9),true,(206497/500000)⟩, ⟨areaIndex (0,3,9),true,(186863/500000)⟩, ⟨areaIndex (0,3,5),true,(191159/500000)⟩,
   ⟨areaIndex (4,8,9),true,(75659/500000)⟩, ⟨areaIndex (5,7,9),true,(34653/250000)⟩, ⟨areaIndex (3,5,8),true,(2593/15625)⟩,
   ⟨areaIndex (6,7,9),true,(122891/1000000)⟩, ⟨areaIndex (1,7,9),true,(101551/500000)⟩, ⟨areaIndex (0,7,9),true,(80539/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 36,[412, 15, 394],⟨areaIndex (2,5,9),true,(741/2000)⟩⟩, .regular ⟨.polynomial 38,[17, 405, 8],⟨areaIndex (3,5,9),true,(105859/250000)⟩⟩,
   .regular ⟨.polynomial 62,[409, 406, 11],⟨areaIndex (3,6,9),true,(308891/1000000)⟩⟩, .regular ⟨.polynomial 41,[4],⟨areaIndex (1,2,5),true,(79551/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 6,3,5, false⟩,[397, 40, 441, 457, 9, 435, 2],⟨areaIndex (3,5,6),true,(217567/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[395, 13, 40, 452, 461, 6, 1],⟨areaIndex (1,2,8),true,(198861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[396, 14, 41, 453, 33, 6, 430],⟨areaIndex (1,8,9),true,(368463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[397, 15, 42, 454, 36, 414, 28],⟨areaIndex (6,7,8),true,(65139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,9, false⟩,[398, 16, 43, 455, 445, 5, 28],⟨areaIndex (6,8,9),true,(5497/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[395, 427, 438, 26, 311, 22, 456],⟨areaIndex (0,7,8),true,(21839/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[396, 428, 439, 27, 6, 339],⟨areaIndex (2,5,7),false,(610613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[396, 426, 438, 5, 21, 421, 411],⟨areaIndex (7,8,9),true,(106197/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(106197/1000000)⟩, ⟨areaIndex (2,5,7),false,(610613/1000000)⟩, ⟨areaIndex (0,7,8),true,(21839/200000)⟩,
   ⟨areaIndex (6,8,9),true,(5497/31250)⟩, ⟨areaIndex (6,7,8),true,(65139/500000)⟩, ⟨areaIndex (1,8,9),true,(368463/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(198861/1000000)⟩, ⟨areaIndex (3,5,6),true,(217567/500000)⟩, ⟨areaIndex (1,2,5),true,(79551/200000)⟩,
   ⟨areaIndex (3,6,9),true,(308891/1000000)⟩, ⟨areaIndex (3,5,9),true,(105859/250000)⟩, ⟨areaIndex (2,5,9),true,(741/2000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 6,1,9, false⟩,[394, 7, 438, 442, 12, 436],⟨areaIndex (1,6,9),true,(3179/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[391, 19, 6, 440, 467, 458, 15],⟨areaIndex (0,5,8),true,(123369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[333, 35, 437, 440, 447, 13, 424],⟨areaIndex (2,6,9),true,(124139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[392, 409, 8, 33, 40, 104, 415],⟨areaIndex (4,7,8),true,(142097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[389, 416, 420, 381, 44, 432, 15],⟨areaIndex (2,5,7),true,(353823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[390, 417, 421, 382, 40, 36, 2],⟨areaIndex (2,6,7),true,(39149/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[391, 418, 422, 383, 26, 419, 412],⟨areaIndex (5,7,8),true,(4111/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,6, false⟩,[391, 26, 423, 35, 33, 460, 456],⟨areaIndex (0,6,7),true,(102323/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[425, 1],⟨areaIndex (2,3,5),true,(5621/8000)⟩⟩, .regular ⟨.polynomial 46,[474, 458, 8],⟨areaIndex (0,1,9),true,(17983/62500)⟩⟩,
   .regular ⟨.polynomial 47,[465, 12, 6],⟨areaIndex (0,4,7),true,(86073/250000)⟩⟩, .regular ⟨.polynomial 3,[352, 441, 6],⟨areaIndex (3,5,7),false,(460177/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(460177/1000000)⟩, ⟨areaIndex (0,4,7),true,(86073/250000)⟩, ⟨areaIndex (0,1,9),true,(17983/62500)⟩,
   ⟨areaIndex (2,3,5),true,(5621/8000)⟩, ⟨areaIndex (0,6,7),true,(102323/1000000)⟩, ⟨areaIndex (5,7,8),true,(4111/40000)⟩,
   ⟨areaIndex (2,6,7),true,(39149/250000)⟩, ⟨areaIndex (2,5,7),true,(353823/1000000)⟩, ⟨areaIndex (4,7,8),true,(142097/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(124139/1000000)⟩, ⟨areaIndex (0,5,8),true,(123369/1000000)⟩, ⟨areaIndex (1,6,9),true,(3179/31250)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 49,[442, 6, 431],⟨areaIndex (2,3,6),true,(85649/250000)⟩⟩, .regular ⟨.polynomial 51,[430, 429, 13],⟨areaIndex (3,8,9),true,(292197/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[424, 7, 18],⟨areaIndex (5,6,7),true,(326053/1000000)⟩⟩, .regular ⟨.polynomial 53,[425, 421, 18],⟨areaIndex (5,6,9),true,(22619/62500)⟩⟩,
   .regular ⟨.polynomial 4,[449, 442, 3, 444, 357],⟨areaIndex (2,4,6),true,(2311/15625)⟩⟩, .regular ⟨.polynomial 54,[25, 10, 454, 441, 18],⟨areaIndex (1,5,8),true,(21581/125000)⟩⟩,
   .regular ⟨.polynomial 10,[459, 13, 455, 448, 6],⟨areaIndex (1,2,7),true,(2647/12500)⟩⟩, .regular ⟨.polynomial 10,[460, 14, 456, 449, 401],⟨areaIndex (3,5,7),true,(7673/40000)⟩⟩,
   .regular ⟨.polynomial 16,[444, 36, 426, 481, 31, 479, 422],⟨areaIndex (2,8,9),true,(46127/250000)⟩⟩, .regular ⟨.polynomial 17,[464, 470, 31, 486, 33, 474, 410],⟨areaIndex (0,3,6),true,(147763/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[32, 336, 458, 481, 34, 20, 416],⟨areaIndex (0,8,9),true,(4217/25000)⟩⟩, .regular ⟨.polynomial 20,[12, 452, 435, 484, 38, 453, 363],⟨areaIndex (0,7,9),true,(80541/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(80541/500000)⟩, ⟨areaIndex (0,8,9),true,(4217/25000)⟩, ⟨areaIndex (0,3,6),true,(147763/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(46127/250000)⟩, ⟨areaIndex (3,5,7),true,(7673/40000)⟩, ⟨areaIndex (1,2,7),true,(2647/12500)⟩,
   ⟨areaIndex (1,5,8),true,(21581/125000)⟩, ⟨areaIndex (2,4,6),true,(2311/15625)⟩, ⟨areaIndex (5,6,9),true,(22619/62500)⟩,
   ⟨areaIndex (5,6,7),true,(326053/1000000)⟩, ⟨areaIndex (3,8,9),true,(292197/1000000)⟩, ⟨areaIndex (2,3,6),true,(85649/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 21,[461, 453, 43, 37, 460, 454, 365],⟨areaIndex (1,7,9),true,(101553/500000)⟩⟩, .regular ⟨.polynomial 59,[10, 454, 44, 12, 9, 455, 366],⟨areaIndex (6,7,9),true,(122897/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[470, 432, 372, 8, 38, 439, 416],⟨areaIndex (3,5,8),true,(41489/250000)⟩⟩, .regular ⟨.polynomial 25,[448, 449, 455, 443, 18, 439, 367],⟨areaIndex (5,7,9),true,(138613/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[461, 434, 449, 7, 456, 14, 369],⟨areaIndex (4,8,9),true,(3783/25000)⟩⟩, .regular ⟨.polynomial 29,[407, 5, 445],⟨areaIndex (0,3,9),true,(37373/100000)⟩⟩,
   .regular ⟨.polynomial 61,[28, 7, 436],⟨areaIndex (0,5,9),true,(385049/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 472, 461],⟨areaIndex (1,2,3),true,(1243/3125)⟩⟩,
   .regular ⟨.polynomial 33,[473, 7, 448],⟨areaIndex (1,3,9),true,(194553/500000)⟩⟩, .regular ⟨.polynomial 36,[457, 12, 439],⟨areaIndex (2,5,9),true,(92627/250000)⟩⟩,
   .regular ⟨.polynomial 62,[453, 450, 8],⟨areaIndex (3,6,9),true,(308897/1000000)⟩⟩, .regular ⟨.polynomial 41,[3],⟨areaIndex (1,2,5),true,(1243/3125)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(1243/3125)⟩, ⟨areaIndex (3,6,9),true,(308897/1000000)⟩, ⟨areaIndex (2,5,9),true,(92627/250000)⟩,
   ⟨areaIndex (1,3,9),true,(194553/500000)⟩, ⟨areaIndex (1,2,3),true,(1243/3125)⟩, ⟨areaIndex (0,5,9),true,(385049/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(37373/100000)⟩, ⟨areaIndex (4,8,9),true,(3783/25000)⟩, ⟨areaIndex (5,7,9),true,(138613/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(41489/250000)⟩, ⟨areaIndex (6,7,9),true,(122897/1000000)⟩, ⟨areaIndex (1,7,9),true,(101553/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[438, 9, 34, 495, 26, 3, 472],⟨areaIndex (1,8,9),true,(184233/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[439, 10, 35, 496, 29, 456, 22],⟨areaIndex (6,7,8),true,(3257/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,9, false⟩,[440, 11, 36, 497, 487, 3, 22],⟨areaIndex (6,8,9),true,(17591/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[437, 469, 480, 20, 3, 380],⟨areaIndex (2,5,7),false,(152653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[430, 11, 3, 479, 506, 497, 9],⟨areaIndex (0,5,8),true,(12337/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[372, 26, 476, 479, 486, 7, 463],⟨areaIndex (2,6,9),true,(6207/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[431, 448, 5, 24, 486, 463, 388],⟨areaIndex (3,4,8),true,(92653/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[428, 455, 459, 420, 34, 471, 9],⟨areaIndex (2,5,7),true,(11057/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[429, 456, 460, 421, 31, 27, 2],⟨areaIndex (2,6,7),true,(78299/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[430, 457, 461, 422, 18, 458, 451],⟨areaIndex (5,7,8),true,(12847/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,6, false⟩,[430, 18, 462, 26, 24, 499, 495],⟨areaIndex (0,6,7),true,(25581/250000)⟩⟩, .regular ⟨.polynomial 44,[464, 1],⟨areaIndex (2,3,5),true,(351313/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(351313/500000)⟩, ⟨areaIndex (0,6,7),true,(25581/250000)⟩, ⟨areaIndex (5,7,8),true,(12847/125000)⟩,
   ⟨areaIndex (2,6,7),true,(78299/500000)⟩, ⟨areaIndex (2,5,7),true,(11057/31250)⟩, ⟨areaIndex (3,4,8),true,(92653/500000)⟩,
   ⟨areaIndex (2,6,9),true,(6207/50000)⟩, ⟨areaIndex (0,5,8),true,(12337/100000)⟩, ⟨areaIndex (2,5,7),false,(152653/250000)⟩,
   ⟨areaIndex (6,8,9),true,(17591/100000)⟩, ⟨areaIndex (6,7,8),true,(3257/25000)⟩, ⟨areaIndex (1,8,9),true,(184233/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 63,[507, 503, 5],⟨areaIndex (0,3,4),true,(185653/500000)⟩⟩, .regular ⟨.polynomial 64,[488, 12, 20],⟨areaIndex (1,4,9),true,(306393/500000)⟩⟩,
   .regular ⟨.polynomial 3,[391, 480, 6],⟨areaIndex (3,5,7),false,(28761/62500)⟩⟩, .regular ⟨.polynomial 49,[481, 6, 470],⟨areaIndex (2,3,6),true,(171299/500000)⟩⟩,
   .regular ⟨.polynomial 52,[462, 6, 14],⟨areaIndex (5,6,7),true,(40757/125000)⟩⟩, .regular ⟨.polynomial 53,[463, 459, 14],⟨areaIndex (5,6,9),true,(36191/100000)⟩⟩,
   .regular ⟨.polynomial 4,[487, 480, 2, 482, 395],⟨areaIndex (2,4,6),true,(29581/200000)⟩⟩, .regular ⟨.polynomial 54,[19, 9, 492, 479, 15],⟨areaIndex (1,5,8),true,(3453/20000)⟩⟩,
   .regular ⟨.polynomial 10,[497, 12, 493, 486, 5],⟨areaIndex (1,2,7),true,(211761/1000000)⟩⟩, .regular ⟨.polynomial 10,[498, 13, 494, 487, 439],⟨areaIndex (3,5,7),true,(95913/500000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 517, 12, 519, 482, 436, 460],⟨areaIndex (2,7,8),true,(151797/1000000)⟩⟩, .regular ⟨.polynomial 16,[483, 29, 465, 520, 25, 518, 461],⟨areaIndex (2,8,9),true,(18451/100000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(18451/100000)⟩, ⟨areaIndex (2,7,8),true,(151797/1000000)⟩, ⟨areaIndex (3,5,7),true,(95913/500000)⟩,
   ⟨areaIndex (1,2,7),true,(211761/1000000)⟩, ⟨areaIndex (1,5,8),true,(3453/20000)⟩, ⟨areaIndex (2,4,6),true,(29581/200000)⟩,
   ⟨areaIndex (5,6,9),true,(36191/100000)⟩, ⟨areaIndex (5,6,7),true,(40757/125000)⟩, ⟨areaIndex (2,3,6),true,(171299/500000)⟩,
   ⟨areaIndex (3,5,7),false,(28761/62500)⟩, ⟨areaIndex (1,4,9),true,(306393/500000)⟩, ⟨areaIndex (0,3,4),true,(185653/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 56,[28, 19, 12, 374, 24, 519, 454],⟨areaIndex (0,2,8),true,(44553/250000)⟩⟩, .regular ⟨.polynomial 21,[498, 490, 33, 29, 497, 491, 402],⟨areaIndex (1,7,9),true,(203107/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 491, 34, 10, 8, 492, 403],⟨areaIndex (6,7,9),true,(61449/500000)⟩⟩, .regular ⟨.polynomial 60,[507, 469, 409, 7, 30, 476, 453],⟨areaIndex (3,5,8),true,(165957/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[523, 23, 0],⟨areaIndex (0,3,5),true,(382327/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 506, 495],⟨areaIndex (1,2,3),true,(397761/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[507, 4, 482],⟨areaIndex (1,3,9),true,(389107/1000000)⟩⟩, .regular ⟨.polynomial 65,[497, 8, 484],⟨areaIndex (2,3,8),true,(337797/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[492, 8, 474],⟨areaIndex (2,5,9),true,(37051/100000)⟩⟩, .regular ⟨.polynomial 38,[11, 485, 41],⟨areaIndex (3,5,9),true,(423439/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[489, 486, 7],⟨areaIndex (3,6,9),true,(154449/500000)⟩⟩, .regular ⟨.polynomial 41,[5],⟨areaIndex (1,2,5),true,(397761/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(397761/1000000)⟩, ⟨areaIndex (3,6,9),true,(154449/500000)⟩, ⟨areaIndex (3,5,9),true,(423439/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(37051/100000)⟩, ⟨areaIndex (2,3,8),true,(337797/1000000)⟩, ⟨areaIndex (1,3,9),true,(389107/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(397761/1000000)⟩, ⟨areaIndex (0,3,5),true,(382327/1000000)⟩, ⟨areaIndex (3,5,8),true,(165957/1000000)⟩,
   ⟨areaIndex (6,7,9),true,(61449/500000)⟩, ⟨areaIndex (1,7,9),true,(203107/1000000)⟩, ⟨areaIndex (0,2,8),true,(44553/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 6,3,4, false⟩,[477, 71, 521, 537, 23, 516, 418],⟨areaIndex (3,4,6),true,(23339/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 6,3,5, false⟩,[478, 72, 522, 538, 8, 516, 3],⟨areaIndex (3,5,6),true,(21757/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,6,7, false⟩,[476, 10, 33, 533, 27, 493, 21],⟨areaIndex (6,7,8),true,(130281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,6,9, false⟩,[477, 11, 34, 534, 524, 4, 21],⟨areaIndex (6,8,9),true,(175911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[474, 506, 517, 19, 390, 15, 535],⟨areaIndex (0,7,8),true,(109197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[462, 489, 493, 454, 29, 505, 8],⟨areaIndex (2,5,7),true,(14153/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[463, 490, 494, 455, 26, 23, 36],⟨areaIndex (2,6,7),true,(156599/1000000)⟩⟩, .regular ⟨.polynomial 66,[38, 2, 33],⟨areaIndex (0,5,7),true,(335343/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[421, 510, 2],⟨areaIndex (3,5,7),false,(18407/40000)⟩⟩, .regular ⟨.polynomial 49,[511, 2, 500],⟨areaIndex (2,3,6),true,(342599/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[492, 36, 7],⟨areaIndex (5,6,7),true,(326057/1000000)⟩⟩, .regular ⟨.polynomial 53,[493, 489, 7],⟨areaIndex (5,6,9),true,(361911/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(361911/1000000)⟩, ⟨areaIndex (5,6,7),true,(326057/1000000)⟩, ⟨areaIndex (2,3,6),true,(342599/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(18407/40000)⟩, ⟨areaIndex (0,5,7),true,(335343/1000000)⟩, ⟨areaIndex (2,6,7),true,(156599/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(14153/40000)⟩, ⟨areaIndex (0,7,8),true,(109197/1000000)⟩, ⟨areaIndex (6,8,9),true,(175911/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(130281/1000000)⟩, ⟨areaIndex (3,5,6),true,(21757/50000)⟩, ⟨areaIndex (3,4,6),true,(23339/62500)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 67,[550, 36, 19, 12, 478],⟨areaIndex (0,2,5),true,(219577/1000000)⟩⟩, .regular ⟨.polynomial 10,[526, 7, 522, 515, 4],⟨areaIndex (1,2,7),true,(105881/500000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 400, 522, 545, 19, 45, 480],⟨areaIndex (0,8,9),true,(84341/500000)⟩⟩, .regular ⟨.polynomial 59,[4, 516, 59, 5, 3, 517, 428],⟨areaIndex (6,7,9),true,(122899/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[47, 1, 494],⟨areaIndex (0,5,9),true,(96263/250000)⟩⟩, .regular ⟨.polynomial 31,[3, 530, 519],⟨areaIndex (1,2,3),true,(198881/500000)⟩⟩,
   .regular ⟨.polynomial 62,[509, 506, 2],⟨areaIndex (3,6,9),true,(308899/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(308899/1000000)⟩, ⟨areaIndex (1,2,3),true,(198881/500000)⟩, ⟨areaIndex (0,5,9),true,(96263/250000)⟩,
   ⟨areaIndex (6,7,9),true,(122899/1000000)⟩, ⟨areaIndex (0,8,9),true,(84341/500000)⟩, ⟨areaIndex (1,2,7),true,(105881/500000)⟩,
   ⟨areaIndex (0,2,5),true,(219577/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(219577/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(335343/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(96263/250000)⟩, ⟨areaIndex (0,6,7),true,(25581/250000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(109197/1000000)⟩, ⟨areaIndex (1,2,3),true,(198881/500000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(105881/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(389107/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(306393/500000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(3453/20000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(203107/1000000)⟩, ⟨areaIndex (1,8,9),true,(184233/500000)⟩,
   ⟨areaIndex (2,3,6),true,(342599/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(337797/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(23339/62500)⟩,
   ⟨areaIndex (3,5,6),true,(21757/50000)⟩, ⟨areaIndex (3,6,9),true,(308899/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(292197/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmplhStage0
