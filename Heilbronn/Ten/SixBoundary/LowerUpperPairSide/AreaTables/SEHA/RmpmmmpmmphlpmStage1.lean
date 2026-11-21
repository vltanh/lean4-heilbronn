module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpHLpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(213019/1000000)), ((21139/200000),(195651/500000)), ((59597/100000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(20511/31250)), ((226711/250000),(1)), ((118337/1000000),(185957/500000)), ((420239/1000000),(380137/500000)), ((788513/1000000),(881851/1000000)), ((7297/20000),(683183/1000000)), ((17323/50000),(297307/500000)), ((381311/1000000),(28441/40000)), ((788513/1000000),(1)), ((119863/1000000),(8687/20000))]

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
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) false,
   Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (0,6,7) false,
   Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false, Bracket.fact (2,6,7) false,
   Bracket.fact (3,5,6) true, Bracket.fact (4,6,7) true, Bracket.fact (4,8,9) true,
   Bracket.fact (5,6,7) true, Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) true,
   Bracket.fact (5,6,9) true, Bracket.fact (5,7,9) false, Bracket.fact (6,7,9) false,
   Bracket.fact (0,6,8) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(166469242719/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(806805291/1000000000)⟩, ⟨areaIndex (3,5,7),false,(561818291/1000000000)⟩,
   ⟨areaIndex (3,4,9),false,(99530659713/200000000000)⟩, ⟨areaIndex (2,3,5),false,(94457479/100000000)⟩, ⟨areaIndex (2,3,4),false,(117669201/200000000)⟩,
   ⟨areaIndex (1,5,9),false,(3760854493/4000000000)⟩, ⟨areaIndex (1,5,7),false,(169673005437/200000000000)⟩, ⟨areaIndex (1,4,9),false,(42994856361/50000000000)⟩,
   ⟨areaIndex (1,4,7),false,(671422159/1000000000)⟩, ⟨areaIndex (1,4,5),false,(20511/31250)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,8),false,(261670891059/500000000000)⟩,
   ⟨areaIndex (0,5,7),false,(776149693587/1000000000000)⟩, ⟨areaIndex (0,4,7),false,(339964912201/500000000000)⟩, ⟨areaIndex (0,4,5),false,(18052490007/31250000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(34183234233/40000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(888647463/4000000000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(4575170483/12500000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(394573505267/500000000000)⟩, ⟨areaIndex (1,3,4),true,(7365953/20000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(10358911959/31250000000)⟩, ⟨areaIndex (0,2,7),true,(240518436109/1000000000000)⟩, ⟨areaIndex (0,2,5),true,(1653995541/4000000000)⟩,
   ⟨areaIndex (0,2,4),true,(110536268783/200000000000)⟩, ⟨areaIndex (0,1,9),true,(94513533719/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(30101858671/250000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(7005143639/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (166469242719/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (806805291/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (561818291/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (99530659713/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (94457479/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (117669201/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (3760854493/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (42994856361/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (671422159/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (20511/31250) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (36016456467/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (261670891059/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (776149693587/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (339964912201/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (18052490007/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (34183234233/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (888647463/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (4575170483/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (394573505267/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (7365953/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (10358911959/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (240518436109/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (1653995541/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (110536268783/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (94513533719/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (30101858671/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (7005143639/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,1,2,3,6⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 3 2 5 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 6 1 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 2 0 3 5 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 4 3 5 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 7 0 3 5 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 3 1 5 7 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 3 4 5 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 0 3 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 3 4 0 5 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 4 7 2 3 5 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 7 0 1 3 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 5 7 0 1 4 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 5 9 1 2 3 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 9 0 2 3 4

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 9 2 3 4 5

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,3,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,2,3,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,2,4,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,3,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,4,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,3,4,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,3,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,5,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,5,8,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (3,5,7,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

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

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,3,4) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,5,8) 6

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (1,2,3) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,2,5) 6

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,3,4) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,4,7) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,5,8) 6

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (2,3,5) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (2,5,9) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,0,1,6,7⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 0 6 1 4 5 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 0 8 1 2 3 5

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 0 8 1 3 5 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 0 8 1 3 5 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 1 5 0 3 4 6

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 2 3 0 5 7 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 5 9 0 1 3 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,4,7,8)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,5,6,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,5,7,8)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (1,3,4,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (3,4,7,9)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .fan (2,3,4) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (3,8,9) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 0 6 1 3 5 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 8 9 2 3 4 5

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨7,0,1,2,5⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[70, 67, 45],⟨areaIndex (0,2,3),true,(213259/500000)⟩⟩, .regular ⟨.polynomial 1,[55, 46, 54, 47, 16],⟨areaIndex (3,5,7),true,(159/800)⟩⟩,
   .regular ⟨.polynomial 2,[48, 37, 46, 39, 7],⟨areaIndex (3,5,9),true,(171901/500000)⟩⟩, .regular ⟨.polynomial 3,[71, 28, 64, 0, 19],⟨areaIndex (3,5,8),true,(36463/200000)⟩⟩,
   .regular ⟨.polynomial 4,[66, 29, 65, 30, 20],⟨areaIndex (5,7,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 5,[59, 46, 55, 51, 18],⟨areaIndex (3,5,6),true,(7111/40000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 4, 55, 43, 17],⟨areaIndex (4,5,7),true,(2773/20000)⟩⟩, .regular ⟨.polynomial 7,[82, 5, 69, 60, 14],⟨areaIndex (0,3,7),true,(52143/500000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 34, 70, 41, 10],⟨areaIndex (0,7,9),true,(132143/1000000)⟩⟩, .regular ⟨.polynomial 9,[71, 37, 0, 2, 28],⟨areaIndex (5,7,9),true,(12187/100000)⟩⟩,
   .regular ⟨.polynomial 10,[63, 0, 59, 43, 12],⟨areaIndex (1,7,9),true,(67527/500000)⟩⟩, .regular ⟨.polynomial 11,[60, 39, 0, 4, 20],⟨areaIndex (5,7,9),true,(7751/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(7751/62500)⟩, ⟨areaIndex (1,7,9),true,(67527/500000)⟩, ⟨areaIndex (5,7,9),true,(12187/100000)⟩,
   ⟨areaIndex (0,7,9),true,(132143/1000000)⟩, ⟨areaIndex (0,3,7),true,(52143/500000)⟩, ⟨areaIndex (4,5,7),true,(2773/20000)⟩,
   ⟨areaIndex (3,5,6),true,(7111/40000)⟩, ⟨areaIndex (5,7,8),true,(25703/250000)⟩, ⟨areaIndex (3,5,8),true,(36463/200000)⟩,
   ⟨areaIndex (3,5,9),true,(171901/500000)⟩, ⟨areaIndex (3,5,7),true,(159/800)⟩, ⟨areaIndex (0,2,3),true,(213259/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[57, 36, 50, 46, 12],⟨areaIndex (2,7,8),true,(103911/1000000)⟩⟩, .regular ⟨.polynomial 13,[86, 52, 73, 69, 19],⟨areaIndex (0,2,9),true,(24173/250000)⟩⟩,
   .regular ⟨.polynomial 14,[54, 79, 39, 13, 53, 80, 35],⟨areaIndex (2,8,9),true,(104029/1000000)⟩⟩, .regular ⟨.polynomial 15,[70, 78, 52, 91, 69, 79, 25],⟨areaIndex (0,3,6),true,(88589/500000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 96, 77, 74, 82, 73, 37],⟨areaIndex (1,2,8),true,(68593/500000)⟩⟩, .regular ⟨.polynomial 17,[42, 72, 49, 69, 14, 68, 25],⟨areaIndex (3,5,8),true,(195771/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0, 93, 79, 71, 84, 67, 39],⟨areaIndex (1,7,8),true,(64797/500000)⟩⟩, .regular ⟨.polynomial 19,[68, 63, 7, 77, 66, 64, 23],⟨areaIndex (1,7,9),true,(173289/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 64, 48, 66, 50, 65, 25],⟨areaIndex (5,7,9),true,(83367/500000)⟩⟩, .regular ⟨.polynomial 21,[87, 60, 53, 92, 86, 61, 25],⟨areaIndex (0,8,9),true,(88537/500000)⟩⟩,
   .regular ⟨.polynomial 22,[83, 57, 47, 91, 0, 59, 38],⟨areaIndex (3,4,8),true,(142179/1000000)⟩⟩, .regular ⟨.polynomial 23,[69, 51, 62, 59, 67, 16, 24],⟨areaIndex (2,4,7),true,(128139/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(128139/1000000)⟩, ⟨areaIndex (3,4,8),true,(142179/1000000)⟩, ⟨areaIndex (0,8,9),true,(88537/500000)⟩,
   ⟨areaIndex (5,7,9),true,(83367/500000)⟩, ⟨areaIndex (1,7,9),true,(173289/1000000)⟩, ⟨areaIndex (1,7,8),true,(64797/500000)⟩,
   ⟨areaIndex (3,5,8),true,(195771/1000000)⟩, ⟨areaIndex (1,2,8),true,(68593/500000)⟩, ⟨areaIndex (0,3,6),true,(88589/500000)⟩,
   ⟨areaIndex (2,8,9),true,(104029/1000000)⟩, ⟨areaIndex (0,2,9),true,(24173/250000)⟩, ⟨areaIndex (2,7,8),true,(103911/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[103, 19, 90, 73, 98, 22, 42],⟨areaIndex (1,3,8),true,(16207/125000)⟩⟩, .regular ⟨.polynomial 25,[103, 20, 76, 87, 99, 18, 32],⟨areaIndex (0,4,8),true,(3383/31250)⟩⟩,
   .regular ⟨.polynomial 26,[84, 5, 71, 73, 79, 65, 27],⟨areaIndex (1,2,7),true,(33963/200000)⟩⟩, .regular ⟨.polynomial 27,[26, 55, 96, 65, 99, 60, 32],⟨areaIndex (0,7,9),true,(10359/50000)⟩⟩,
   .regular ⟨.polynomial 28,[65, 66, 71, 61, 74, 56, 33],⟨areaIndex (5,7,9),true,(46621/250000)⟩⟩, .regular ⟨.polynomial 29,[99, 21, 74],⟨areaIndex (0,2,3),true,(109451/250000)⟩⟩,
   .regular ⟨.polynomial 30,[96, 4, 7],⟨areaIndex (0,3,4),true,(68687/200000)⟩⟩, .regular ⟨.polynomial 31,[23, 3, 64],⟨areaIndex (0,3,9),true,(202233/500000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 85, 77],⟨areaIndex (1,2,3),true,(71163/200000)⟩⟩, .regular ⟨.polynomial 33,[16, 84, 75],⟨areaIndex (1,2,4),true,(161593/500000)⟩⟩,
   .regular ⟨.polynomial 34,[87, 14, 67],⟨areaIndex (1,3,9),true,(359289/1000000)⟩⟩, .regular ⟨.polynomial 35,[86, 16, 64],⟨areaIndex (1,4,7),true,(157797/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(157797/500000)⟩, ⟨areaIndex (1,3,9),true,(359289/1000000)⟩, ⟨areaIndex (1,2,4),true,(161593/500000)⟩,
   ⟨areaIndex (1,2,3),true,(71163/200000)⟩, ⟨areaIndex (0,3,9),true,(202233/500000)⟩, ⟨areaIndex (0,3,4),true,(68687/200000)⟩,
   ⟨areaIndex (0,2,3),true,(109451/250000)⟩, ⟨areaIndex (5,7,9),true,(46621/250000)⟩, ⟨areaIndex (0,7,9),true,(10359/50000)⟩,
   ⟨areaIndex (1,2,7),true,(33963/200000)⟩, ⟨areaIndex (0,4,8),true,(3383/31250)⟩, ⟨areaIndex (1,3,8),true,(16207/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[81, 12, 72],⟨areaIndex (2,3,4),true,(314139/1000000)⟩⟩, .regular ⟨.polynomial 37,[82, 24, 71],⟨areaIndex (2,3,8),true,(289911/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[78, 25, 33],⟨areaIndex (2,5,7),true,(299723/1000000)⟩⟩, .regular ⟨.polynomial 39,[79, 24, 64],⟨areaIndex (2,5,9),true,(290029/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[38, 73, 11],⟨areaIndex (3,5,9),true,(239117/500000)⟩⟩, .regular ⟨.polynomial 41,[8],⟨areaIndex (1,2,5),true,(71163/200000)⟩⟩,
   .regular ⟨.polynomial 42,[79],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[64, 37, 106, 27, 123, 10, 1],⟨areaIndex (1,2,6),true,(173677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[65, 26, 105, 110, 12, 104],⟨areaIndex (0,8,9),true,(40309/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[66, 27, 106, 111, 120, 98, 94],⟨areaIndex (1,7,8),true,(162601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[67, 28, 107, 112, 119, 11, 93],⟨areaIndex (1,8,9),true,(241791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[67, 78, 110, 111, 122, 11, 96],⟨areaIndex (1,6,7),true,(61043/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(61043/250000)⟩, ⟨areaIndex (1,8,9),true,(241791/1000000)⟩, ⟨areaIndex (1,7,8),true,(162601/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(40309/200000)⟩, ⟨areaIndex (1,2,6),true,(173677/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(71163/200000)⟩, ⟨areaIndex (3,5,9),true,(239117/500000)⟩, ⟨areaIndex (2,5,9),true,(290029/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(299723/1000000)⟩, ⟨areaIndex (2,3,8),true,(289911/1000000)⟩, ⟨areaIndex (2,3,4),true,(314139/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[68, 79, 111, 112, 122, 99, 96],⟨areaIndex (1,6,8),true,(122943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[66, 76, 108, 112, 111, 44],⟨areaIndex (5,6,7),true,(35399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[66, 75, 5, 111, 19, 87, 85],⟨areaIndex (3,4,8),true,(178423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[67, 76, 6, 112, 119, 10],⟨areaIndex (3,5,8),true,(22493/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[68, 77, 7, 113, 114, 23],⟨areaIndex (5,7,8),true,(66223/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[68, 98, 106, 26, 66, 64],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[69, 99, 107, 27, 106, 97, 91],⟨areaIndex (4,5,7),true,(84877/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[67, 4, 106, 30, 131, 39, 119],⟨areaIndex (0,6,8),true,(25967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[2, 6, 8, 106, 133, 118],⟨areaIndex (0,5,6),true,(46883/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[3, 4, 11, 105, 3],⟨areaIndex (1,5,8),false,(533719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[4, 5, 12, 106, 114, 18, 96],⟨areaIndex (2,8,9),true,(16457/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[1, 86, 10, 109, 114, 96, 8],⟨areaIndex (3,4,6),true,(31171/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(31171/200000)⟩, ⟨areaIndex (2,8,9),true,(16457/125000)⟩, ⟨areaIndex (1,5,8),false,(533719/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(46883/500000)⟩, ⟨areaIndex (0,6,8),true,(25967/250000)⟩, ⟨areaIndex (4,5,7),true,(84877/500000)⟩,
   ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (5,7,8),true,(66223/500000)⟩, ⟨areaIndex (3,5,8),true,(22493/100000)⟩,
   ⟨areaIndex (3,4,8),true,(178423/1000000)⟩, ⟨areaIndex (5,6,7),true,(35399/250000)⟩, ⟨areaIndex (1,6,8),true,(122943/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 6,5,7, true⟩,[2, 87, 11, 110, 109, 7],⟨areaIndex (5,6,7),true,(144007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[67, 86, 14, 109, 25, 6, 89],⟨areaIndex (4,7,8),true,(33689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[19, 60, 23, 107, 84, 83],⟨areaIndex (0,5,7),false,(191763/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[20, 61, 24, 108, 77, 75, 115],⟨areaIndex (1,4,7),false,(16011/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[21, 12, 104, 26, 144, 143, 141],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[68, 93, 98, 101, 35, 137, 51],⟨areaIndex (0,2,7),true,(245651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[69, 94, 99, 102, 33, 32, 122],⟨areaIndex (1,2,7),true,(18513/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[70, 95, 100, 103, 113, 110, 27],⟨areaIndex (2,5,7),true,(384719/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[102, 15],⟨areaIndex (2,3,5),true,(91537/125000)⟩⟩, .regular ⟨.polynomial 0,[3, 61, 114],⟨areaIndex (0,2,3),true,(442937/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[136, 44, 19],⟨areaIndex (0,3,4),true,(379679/1000000)⟩⟩, .regular ⟨.polynomial 45,[14, 15, 98],⟨areaIndex (0,5,8),true,(145317/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(145317/500000)⟩, ⟨areaIndex (0,3,4),true,(379679/1000000)⟩, ⟨areaIndex (0,2,3),true,(442937/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(91537/125000)⟩, ⟨areaIndex (2,5,7),true,(384719/1000000)⟩, ⟨areaIndex (1,2,7),true,(18513/100000)⟩,
   ⟨areaIndex (0,2,7),true,(245651/1000000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (1,4,7),false,(16011/25000)⟩,
   ⟨areaIndex (0,5,7),false,(191763/250000)⟩, ⟨areaIndex (4,7,8),true,(33689/250000)⟩, ⟨areaIndex (5,6,7),true,(144007/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[5, 125, 117],⟨areaIndex (1,2,3),true,(37113/100000)⟩⟩, .regular ⟨.polynomial 47,[29, 123, 114],⟨areaIndex (1,2,5),true,(359677/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[49, 125, 23],⟨areaIndex (1,3,4),true,(401079/1000000)⟩⟩, .regular ⟨.polynomial 49,[126, 29, 13],⟨areaIndex (1,4,7),true,(390357/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[126, 27, 103],⟨areaIndex (1,5,8),true,(308943/1000000)⟩⟩, .regular ⟨.polynomial 51,[34, 122, 9],⟨areaIndex (3,5,7),false,(429281/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[118, 19, 103],⟨areaIndex (2,5,9),true,(39707/125000)⟩⟩, .regular ⟨.polynomial 53,[159, 139, 156, 65, 101],⟨areaIndex (0,1,9),true,(94771/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[5, 125, 133, 43, 95],⟨areaIndex (3,4,7),true,(95843/1000000)⟩⟩, .regular ⟨.polynomial 1,[135, 126, 134, 12, 96],⟨areaIndex (3,5,7),true,(101941/500000)⟩⟩,
   .regular ⟨.polynomial 55,[159, 21, 144, 132, 28],⟨areaIndex (0,5,6),true,(23509/250000)⟩⟩, .regular ⟨.polynomial 4,[145, 108, 11, 54, 99],⟨areaIndex (5,7,8),true,(134911/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(134911/1000000)⟩, ⟨areaIndex (0,5,6),true,(23509/250000)⟩, ⟨areaIndex (3,5,7),true,(101941/500000)⟩,
   ⟨areaIndex (3,4,7),true,(95843/1000000)⟩, ⟨areaIndex (0,1,9),true,(94771/1000000)⟩, ⟨areaIndex (2,5,9),true,(39707/125000)⟩,
   ⟨areaIndex (3,5,7),false,(429281/1000000)⟩, ⟨areaIndex (1,5,8),true,(308943/1000000)⟩, ⟨areaIndex (1,4,7),true,(390357/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(401079/1000000)⟩, ⟨areaIndex (1,2,5),true,(359677/1000000)⟩, ⟨areaIndex (1,2,3),true,(37113/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[138, 109, 7, 43, 90],⟨areaIndex (3,5,8),true,(235199/1000000)⟩⟩, .regular ⟨.polynomial 57,[138, 17, 134, 130, 7],⟨areaIndex (1,2,7),true,(46739/200000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 7, 146, 142, 92],⟨areaIndex (0,2,9),true,(12583/125000)⟩⟩, .regular ⟨.polynomial 58,[32, 163, 136, 151, 11, 4, 97],⟨areaIndex (0,6,7),true,(178313/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[15, 16, 19, 23, 14, 154, 99],⟨areaIndex (0,2,8),true,(54357/250000)⟩⟩, .regular ⟨.polynomial 60,[7, 24, 138, 155, 142, 17, 100],⟨areaIndex (0,7,8),true,(113281/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[49, 25, 137, 156, 55, 18, 101],⟨areaIndex (0,8,9),true,(219433/1000000)⟩⟩, .regular ⟨.polynomial 62,[20, 141, 31, 168, 155, 145, 101],⟨areaIndex (0,3,6),true,(187697/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[154, 136, 63, 22, 152, 137, 49],⟨areaIndex (0,7,9),true,(233389/1000000)⟩⟩, .regular ⟨.polynomial 19,[142, 137, 64, 20, 140, 138, 50],⟨areaIndex (1,7,9),true,(109313/500000)⟩⟩,
   .regular ⟨.polynomial 23,[25, 122, 15, 13, 138, 39, 95],⟨areaIndex (2,4,7),true,(70857/500000)⟩⟩, .regular ⟨.polynomial 25,[173, 11, 146, 157, 30, 40, 41],⟨areaIndex (0,4,8),true,(3793/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(3793/31250)⟩, ⟨areaIndex (2,4,7),true,(70857/500000)⟩, ⟨areaIndex (1,7,9),true,(109313/500000)⟩,
   ⟨areaIndex (0,7,9),true,(233389/1000000)⟩, ⟨areaIndex (0,3,6),true,(187697/1000000)⟩, ⟨areaIndex (0,8,9),true,(219433/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(113281/1000000)⟩, ⟨areaIndex (0,2,8),true,(54357/250000)⟩, ⟨areaIndex (0,6,7),true,(178313/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(12583/125000)⟩, ⟨areaIndex (1,2,7),true,(46739/200000)⟩, ⟨areaIndex (3,5,8),true,(235199/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 64,[175, 121, 162, 143, 31, 55, 112],⟨areaIndex (1,3,8),true,(146319/1000000)⟩⟩, .regular ⟨.polynomial 28,[134, 135, 140, 130, 28, 125, 102],⟨areaIndex (5,7,9),true,(192537/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[164, 2, 47],⟨areaIndex (0,3,4),true,(392799/1000000)⟩⟩, .regular ⟨.polynomial 65,[3, 9, 37],⟨areaIndex (0,4,7),true,(369413/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[17, 44, 127],⟨areaIndex (0,5,8),true,(36363/125000)⟩⟩, .regular ⟨.polynomial 67,[38, 11, 17],⟨areaIndex (0,5,8),false,(25943/50000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 155, 147],⟨areaIndex (1,2,3),true,(83939/200000)⟩⟩, .regular ⟨.polynomial 68,[6, 154, 52],⟨areaIndex (1,3,4),true,(208871/500000)⟩⟩,
   .regular ⟨.polynomial 34,[157, 10, 137],⟨areaIndex (1,3,9),true,(202313/500000)⟩⟩, .regular ⟨.polynomial 36,[150, 10, 24],⟨areaIndex (2,3,4),true,(330557/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[25, 139, 134],⟨areaIndex (3,4,9),true,(281843/1000000)⟩⟩, .regular ⟨.polynomial 40,[25, 140, 9],⟨areaIndex (3,5,9),true,(489419/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(489419/1000000)⟩, ⟨areaIndex (3,4,9),true,(281843/1000000)⟩, ⟨areaIndex (2,3,4),true,(330557/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(202313/500000)⟩, ⟨areaIndex (1,3,4),true,(208871/500000)⟩, ⟨areaIndex (1,2,3),true,(83939/200000)⟩,
   ⟨areaIndex (0,5,8),false,(25943/50000)⟩, ⟨areaIndex (0,5,8),true,(36363/125000)⟩, ⟨areaIndex (0,4,7),true,(369413/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(392799/1000000)⟩, ⟨areaIndex (5,7,9),true,(192537/1000000)⟩, ⟨areaIndex (1,3,8),true,(146319/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[131, 150, 12, 19, 15, 146, 136],⟨areaIndex (7,8,9),true,(108277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[130, 24, 8, 175, 184, 162, 158],⟨areaIndex (1,7,8),true,(40957/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[131, 25, 9, 176, 30, 5, 157],⟨areaIndex (1,8,9),true,(130251/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[131, 142, 28, 175, 186, 35, 160],⟨areaIndex (1,6,7),true,(64173/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[132, 143, 29, 176, 47, 163, 35],⟨areaIndex (1,6,8),true,(4033/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[11, 140, 57, 30, 175, 29],⟨areaIndex (5,6,7),true,(74421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[130, 139, 23, 13, 15, 151, 7],⟨areaIndex (3,4,8),true,(37419/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[131, 140, 24, 14, 15, 60, 143],⟨areaIndex (4,7,8),true,(141343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[132, 141, 25, 15, 178, 18],⟨areaIndex (5,7,8),true,(136969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[132, 162, 170, 31, 13, 11],⟨areaIndex (3,4,7),true,(25069/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[54, 2, 8, 169, 194, 182, 30],⟨areaIndex (0,6,8),true,(26347/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[65, 5, 7, 169, 196, 181],⟨areaIndex (0,5,6),true,(94579/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(94579/1000000)⟩, ⟨areaIndex (0,6,8),true,(26347/250000)⟩, ⟨areaIndex (3,4,7),true,(25069/250000)⟩,
   ⟨areaIndex (5,7,8),true,(136969/1000000)⟩, ⟨areaIndex (4,7,8),true,(141343/1000000)⟩, ⟨areaIndex (3,4,8),true,(37419/200000)⟩,
   ⟨areaIndex (5,6,7),true,(74421/500000)⟩, ⟨areaIndex (1,6,8),true,(4033/31250)⟩, ⟨areaIndex (1,6,7),true,(64173/250000)⟩,
   ⟨areaIndex (1,8,9),true,(130251/500000)⟩, ⟨areaIndex (1,7,8),true,(40957/250000)⟩, ⟨areaIndex (7,8,9),true,(108277/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[66, 3, 10, 43, 66],⟨areaIndex (1,5,8),false,(527969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[67, 4, 11, 44, 177, 42, 159],⟨areaIndex (2,8,9),true,(137409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[1, 149, 9, 172, 18, 159, 7],⟨areaIndex (3,4,6),true,(20847/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[129, 148, 12, 46, 19, 160, 16],⟨areaIndex (3,4,8),true,(46793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[130, 149, 13, 47, 48, 69, 152],⟨areaIndex (4,7,8),true,(71839/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[82, 43, 57, 170, 205, 204, 202],⟨areaIndex (0,1,7),true,(126191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[83, 44, 58, 171, 148, 147],⟨areaIndex (0,5,7),false,(766463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[130, 155, 160, 9, 58, 170, 48],⟨areaIndex (2,5,7),true,(51147/125000)⟩⟩,
   .regular ⟨.polynomial 43,[162, 11],⟨areaIndex (2,3,5),true,(736819/1000000)⟩⟩, .regular ⟨.polynomial 44,[195, 33, 5],⟨areaIndex (0,3,4),true,(100387/250000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 11, 157],⟨areaIndex (0,5,8),true,(292967/1000000)⟩⟩, .regular ⟨.polynomial 48,[34, 182, 7],⟨areaIndex (1,3,4),true,(426491/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(426491/1000000)⟩, ⟨areaIndex (0,5,8),true,(292967/1000000)⟩, ⟨areaIndex (0,3,4),true,(100387/250000)⟩,
   ⟨areaIndex (2,3,5),true,(736819/1000000)⟩, ⟨areaIndex (2,5,7),true,(51147/125000)⟩, ⟨areaIndex (0,5,7),false,(766463/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(126191/1000000)⟩, ⟨areaIndex (4,7,8),true,(71839/500000)⟩, ⟨areaIndex (3,4,8),true,(46793/250000)⟩,
   ⟨areaIndex (3,4,6),true,(20847/125000)⟩, ⟨areaIndex (2,8,9),true,(137409/1000000)⟩, ⟨areaIndex (1,5,8),false,(527969/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 49,[183, 22, 7],⟨areaIndex (1,4,7),true,(200253/500000)⟩⟩, .regular ⟨.polynomial 50,[183, 20, 160],⟨areaIndex (1,5,8),true,(19691/62500)⟩⟩,
   .regular ⟨.polynomial 70,[179, 39, 16],⟨areaIndex (2,3,4),true,(33499/100000)⟩⟩, .regular ⟨.polynomial 51,[92, 180, 7],⟨areaIndex (3,5,7),false,(50603/125000)⟩⟩,
   .regular ⟨.polynomial 52,[176, 14, 161],⟨areaIndex (2,5,9),true,(323409/1000000)⟩⟩, .regular ⟨.polynomial 71,[171, 170, 28],⟨areaIndex (3,8,9),true,(294277/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[218, 198, 215, 51, 160],⟨areaIndex (0,1,9),true,(5953/62500)⟩⟩, .regular ⟨.polynomial 54,[7, 184, 192, 4, 154],⟨areaIndex (3,4,7),true,(51021/500000)⟩⟩,
   .regular ⟨.polynomial 1,[194, 185, 193, 11, 155],⟨areaIndex (3,5,7),true,(25561/125000)⟩⟩, .regular ⟨.polynomial 4,[203, 166, 10, 43, 157],⟨areaIndex (5,7,8),true,(6871/50000)⟩⟩,
   .regular ⟨.polynomial 56,[196, 167, 8, 34, 148],⟨areaIndex (3,5,8),true,(30257/125000)⟩⟩, .regular ⟨.polynomial 57,[196, 15, 192, 188, 7],⟨areaIndex (1,2,7),true,(31679/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(31679/125000)⟩, ⟨areaIndex (3,5,8),true,(30257/125000)⟩, ⟨areaIndex (5,7,8),true,(6871/50000)⟩,
   ⟨areaIndex (3,5,7),true,(25561/125000)⟩, ⟨areaIndex (3,4,7),true,(51021/500000)⟩, ⟨areaIndex (0,1,9),true,(5953/62500)⟩,
   ⟨areaIndex (3,8,9),true,(294277/1000000)⟩, ⟨areaIndex (2,5,9),true,(323409/1000000)⟩, ⟨areaIndex (3,5,7),false,(50603/125000)⟩,
   ⟨areaIndex (2,3,4),true,(33499/100000)⟩, ⟨areaIndex (1,5,8),true,(19691/62500)⟩, ⟨areaIndex (1,4,7),true,(200253/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 13,[5, 7, 204, 200, 150],⟨areaIndex (0,2,9),true,(3169/31250)⟩⟩, .regular ⟨.polynomial 72,[37, 221, 192, 53, 40, 25, 156],⟨areaIndex (0,6,9),true,(216171/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[5, 81, 195, 212, 199, 15, 157],⟨areaIndex (0,7,8),true,(56781/500000)⟩⟩, .regular ⟨.polynomial 61,[39, 82, 194, 213, 42, 16, 158],⟨areaIndex (0,8,9),true,(117417/500000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 198, 25, 225, 212, 202, 158],⟨areaIndex (0,3,6),true,(192343/1000000)⟩⟩, .regular ⟨.polynomial 19,[198, 193, 51, 46, 196, 194, 106],⟨areaIndex (1,7,9),true,(57853/250000)⟩⟩,
   .regular ⟨.polynomial 23,[21, 178, 13, 10, 194, 95, 151],⟨areaIndex (2,4,7),true,(145403/1000000)⟩⟩, .regular ⟨.polynomial 25,[229, 9, 202, 213, 86, 96, 97],⟨areaIndex (0,4,8),true,(609/5000)⟩⟩,
   .regular ⟨.polynomial 64,[231, 177, 218, 199, 87, 44, 168],⟨areaIndex (1,3,8),true,(147603/1000000)⟩⟩, .regular ⟨.polynomial 28,[190, 191, 196, 186, 24, 181, 158],⟨areaIndex (5,7,9),true,(48313/250000)⟩⟩,
   .regular ⟨.polynomial 73,[19, 179, 191, 32, 197, 16, 111],⟨areaIndex (4,8,9),true,(175867/1000000)⟩⟩, .regular ⟨.polynomial 30,[221, 3, 31],⟨areaIndex (0,3,4),true,(100493/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(100493/250000)⟩, ⟨areaIndex (4,8,9),true,(175867/1000000)⟩, ⟨areaIndex (5,7,9),true,(48313/250000)⟩,
   ⟨areaIndex (1,3,8),true,(147603/1000000)⟩, ⟨areaIndex (0,4,8),true,(609/5000)⟩, ⟨areaIndex (2,4,7),true,(145403/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(57853/250000)⟩, ⟨areaIndex (0,3,6),true,(192343/1000000)⟩, ⟨areaIndex (0,8,9),true,(117417/500000)⟩,
   ⟨areaIndex (0,7,8),true,(56781/500000)⟩, ⟨areaIndex (0,6,9),true,(216171/1000000)⟩, ⟨areaIndex (0,2,9),true,(3169/31250)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 67,[29, 9, 14],⟨areaIndex (0,5,8),false,(515481/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 210, 202],⟨areaIndex (1,2,3),true,(54929/125000)⟩⟩,
   .regular ⟨.polynomial 68,[5, 209, 34],⟨areaIndex (1,3,4),true,(17111/40000)⟩⟩, .regular ⟨.polynomial 34,[212, 9, 192],⟨areaIndex (1,3,9),true,(104353/250000)⟩⟩,
   .regular ⟨.polynomial 36,[205, 9, 20],⟨areaIndex (2,3,4),true,(68089/200000)⟩⟩, .regular ⟨.polynomial 69,[21, 194, 189],⟨areaIndex (3,4,9),true,(144021/500000)⟩⟩,
   .regular ⟨.polynomial 40,[21, 195, 8],⟨areaIndex (3,5,9),true,(24537/50000)⟩⟩, .regular ⟨.polynomial 41,[5],⟨areaIndex (1,2,5),true,(54929/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[185, 21, 33, 230, 244, 6, 0],⟨areaIndex (1,2,8),true,(244921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[186, 22, 34, 231, 39, 218, 214],⟨areaIndex (1,7,8),true,(165633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[187, 23, 35, 232, 27, 6, 213],⟨areaIndex (1,8,9),true,(33219/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[187, 198, 47, 231, 41, 34, 216],⟨areaIndex (1,6,7),true,(262513/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(262513/1000000)⟩, ⟨areaIndex (1,8,9),true,(33219/125000)⟩, ⟨areaIndex (1,7,8),true,(165633/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(244921/1000000)⟩, ⟨areaIndex (1,2,5),true,(54929/125000)⟩, ⟨areaIndex (3,5,9),true,(24537/50000)⟩,
   ⟨areaIndex (3,4,9),true,(144021/500000)⟩, ⟨areaIndex (2,3,4),true,(68089/200000)⟩, ⟨areaIndex (1,3,9),true,(104353/250000)⟩,
   ⟨areaIndex (1,3,4),true,(17111/40000)⟩, ⟨areaIndex (1,2,3),true,(54929/125000)⟩, ⟨areaIndex (0,5,8),false,(515481/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[188, 199, 48, 232, 103, 219, 34],⟨areaIndex (1,6,8),true,(3251/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[12, 196, 50, 49, 231, 27],⟨areaIndex (5,6,7),true,(7521/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[186, 195, 22, 39, 14, 207, 8],⟨areaIndex (3,4,8),true,(19057/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[187, 196, 23, 40, 233, 17],⟨areaIndex (5,7,8),true,(68829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[187, 217, 225, 28, 13, 11],⟨areaIndex (3,4,7),true,(20589/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[187, 215, 224, 8, 23, 211, 201],⟨areaIndex (7,8,9),true,(10959/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[182, 19, 7, 225, 250, 238, 28],⟨areaIndex (0,6,8),true,(106321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[121, 5, 7, 225, 252, 237],⟨areaIndex (0,5,6),true,(23689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[122, 4, 10, 42, 122],⟨areaIndex (1,5,8),false,(21019/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[123, 5, 11, 43, 233, 40, 215],⟨areaIndex (2,8,9),true,(17381/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[1, 205, 9, 228, 19, 215, 7],⟨areaIndex (3,4,6),true,(169517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[185, 204, 12, 45, 20, 216, 17],⟨areaIndex (3,4,8),true,(19147/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(19147/100000)⟩, ⟨areaIndex (3,4,6),true,(169517/1000000)⟩, ⟨areaIndex (2,8,9),true,(17381/125000)⟩,
   ⟨areaIndex (1,5,8),false,(21019/40000)⟩, ⟨areaIndex (0,5,6),true,(23689/250000)⟩, ⟨areaIndex (0,6,8),true,(106321/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(10959/100000)⟩, ⟨areaIndex (3,4,7),true,(20589/200000)⟩, ⟨areaIndex (5,7,8),true,(68829/500000)⟩,
   ⟨areaIndex (3,4,8),true,(19057/100000)⟩, ⟨areaIndex (5,6,7),true,(7521/50000)⟩, ⟨areaIndex (1,6,8),true,(3251/25000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[186, 205, 13, 46, 47, 125, 208],⟨areaIndex (4,7,8),true,(145111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[138, 40, 53, 226, 261, 260, 258],⟨areaIndex (0,1,7),true,(128301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[139, 41, 54, 227, 204, 203],⟨areaIndex (0,5,7),false,(766393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[186, 211, 216, 10, 54, 226, 46],⟨areaIndex (2,5,7),true,(3309/8000)⟩⟩,
   .regular ⟨.polynomial 43,[218, 12],⟨areaIndex (2,3,5),true,(184377/250000)⟩⟩, .regular ⟨.polynomial 44,[251, 33, 5],⟨areaIndex (0,3,4),true,(40627/100000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 11, 213],⟨areaIndex (0,5,8),true,(294077/1000000)⟩⟩, .regular ⟨.polynomial 48,[34, 238, 7],⟨areaIndex (1,3,4),true,(432073/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[239, 22, 7],⟨areaIndex (1,4,7),true,(12617/31250)⟩⟩, .regular ⟨.polynomial 50,[239, 20, 216],⟨areaIndex (1,5,8),true,(7901/25000)⟩⟩,
   .regular ⟨.polynomial 70,[235, 39, 17],⟨areaIndex (2,3,4),true,(85337/250000)⟩⟩, .regular ⟨.polynomial 51,[148, 236, 7],⟨areaIndex (3,5,7),false,(3203/8000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(3203/8000)⟩, ⟨areaIndex (2,3,4),true,(85337/250000)⟩, ⟨areaIndex (1,5,8),true,(7901/25000)⟩,
   ⟨areaIndex (1,4,7),true,(12617/31250)⟩, ⟨areaIndex (1,3,4),true,(432073/1000000)⟩, ⟨areaIndex (0,5,8),true,(294077/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(40627/100000)⟩, ⟨areaIndex (2,3,5),true,(184377/250000)⟩, ⟨areaIndex (2,5,7),true,(3309/8000)⟩,
   ⟨areaIndex (0,5,7),false,(766393/1000000)⟩, ⟨areaIndex (0,1,7),true,(128301/1000000)⟩, ⟨areaIndex (4,7,8),true,(145111/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 52,[232, 14, 217],⟨areaIndex (2,5,9),true,(40631/125000)⟩⟩, .regular ⟨.polynomial 71,[227, 226, 19],⟨areaIndex (3,8,9),true,(29559/100000)⟩⟩,
   .regular ⟨.polynomial 53,[274, 254, 271, 49, 216],⟨areaIndex (0,1,9),true,(95337/1000000)⟩⟩, .regular ⟨.polynomial 54,[7, 240, 248, 4, 210],⟨areaIndex (3,4,7),true,(51821/500000)⟩⟩,
   .regular ⟨.polynomial 1,[250, 241, 249, 11, 211],⟨areaIndex (3,5,7),true,(10229/50000)⟩⟩, .regular ⟨.polynomial 4,[259, 222, 10, 43, 213],⟨areaIndex (5,7,8),true,(68951/500000)⟩⟩,
   .regular ⟨.polynomial 56,[252, 223, 8, 35, 204],⟨areaIndex (3,5,8),true,(243013/1000000)⟩⟩, .regular ⟨.polynomial 57,[252, 15, 248, 244, 7],⟨areaIndex (1,2,7),true,(257281/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 7, 260, 256, 206],⟨areaIndex (0,2,9),true,(20321/200000)⟩⟩, .regular ⟨.polynomial 72,[38, 277, 248, 52, 41, 25, 212],⟨areaIndex (0,6,9),true,(13803/62500)⟩⟩,
   .regular ⟨.polynomial 59,[44, 15, 17, 137, 38, 268, 213],⟨areaIndex (0,2,8),true,(247027/1000000)⟩⟩, .regular ⟨.polynomial 60,[6, 138, 252, 269, 256, 16, 214],⟨areaIndex (0,7,8),true,(4547/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(4547/40000)⟩, ⟨areaIndex (0,2,8),true,(247027/1000000)⟩, ⟨areaIndex (0,6,9),true,(13803/62500)⟩,
   ⟨areaIndex (0,2,9),true,(20321/200000)⟩, ⟨areaIndex (1,2,7),true,(257281/1000000)⟩, ⟨areaIndex (3,5,8),true,(243013/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(68951/500000)⟩, ⟨areaIndex (3,5,7),true,(10229/50000)⟩, ⟨areaIndex (3,4,7),true,(51821/500000)⟩,
   ⟨areaIndex (0,1,9),true,(95337/1000000)⟩, ⟨areaIndex (3,8,9),true,(29559/100000)⟩, ⟨areaIndex (2,5,9),true,(40631/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 61,[41, 139, 251, 270, 44, 17, 215],⟨areaIndex (0,8,9),true,(11961/50000)⟩⟩, .regular ⟨.polynomial 62,[19, 255, 26, 282, 269, 259, 215],⟨areaIndex (0,3,6),true,(967/5000)⟩⟩,
   .regular ⟨.polynomial 19,[255, 250, 52, 48, 253, 251, 163],⟨areaIndex (1,7,9),true,(58987/250000)⟩⟩, .regular ⟨.polynomial 23,[22, 235, 14, 11, 251, 152, 208],⟨areaIndex (2,4,7),true,(29267/200000)⟩⟩,
   .regular ⟨.polynomial 25,[286, 10, 259, 270, 143, 153, 154],⟨areaIndex (0,4,8),true,(121881/1000000)⟩⟩, .regular ⟨.polynomial 64,[288, 234, 275, 256, 144, 46, 225],⟨areaIndex (1,3,8),true,(73877/500000)⟩⟩,
   .regular ⟨.polynomial 28,[247, 248, 253, 243, 25, 238, 215],⟨areaIndex (5,7,9),true,(193361/1000000)⟩⟩, .regular ⟨.polynomial 73,[20, 236, 248, 33, 254, 17, 168],⟨areaIndex (4,8,9),true,(22157/125000)⟩⟩,
   .regular ⟨.polynomial 30,[278, 3, 32],⟨areaIndex (0,3,4),true,(406351/1000000)⟩⟩, .regular ⟨.polynomial 67,[30, 9, 15],⟨areaIndex (0,5,8),false,(8044/15625)⟩⟩,
   .regular ⟨.polynomial 32,[14, 267, 259],⟨areaIndex (1,2,3),true,(443281/1000000)⟩⟩, .regular ⟨.polynomial 68,[5, 266, 35],⟨areaIndex (1,3,4),true,(13507/31250)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(13507/31250)⟩, ⟨areaIndex (1,2,3),true,(443281/1000000)⟩, ⟨areaIndex (0,5,8),false,(8044/15625)⟩,
   ⟨areaIndex (0,3,4),true,(406351/1000000)⟩, ⟨areaIndex (4,8,9),true,(22157/125000)⟩, ⟨areaIndex (5,7,9),true,(193361/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(73877/500000)⟩, ⟨areaIndex (0,4,8),true,(121881/1000000)⟩, ⟨areaIndex (2,4,7),true,(29267/200000)⟩,
   ⟨areaIndex (1,7,9),true,(58987/250000)⟩, ⟨areaIndex (0,3,6),true,(967/5000)⟩, ⟨areaIndex (0,8,9),true,(11961/50000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 34,[269, 9, 249],⟨areaIndex (1,3,9),true,(105487/250000)⟩⟩, .regular ⟨.polynomial 36,[262, 9, 21],⟨areaIndex (2,3,4),true,(342977/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[22, 251, 246],⟨areaIndex (3,4,9),true,(144821/500000)⟩⟩, .regular ⟨.polynomial 40,[22, 252, 8],⟨areaIndex (3,5,9),true,(490941/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[5],⟨areaIndex (1,2,5),true,(443281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[242, 22, 34, 287, 301, 6, 0],⟨areaIndex (1,2,8),true,(4941/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[243, 23, 35, 288, 40, 275, 271],⟨areaIndex (1,7,8),true,(166251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[244, 24, 36, 289, 28, 6, 270],⟨areaIndex (1,8,9),true,(66931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[244, 255, 48, 288, 42, 35, 273],⟨areaIndex (1,6,7),true,(33069/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[245, 256, 49, 289, 160, 276, 35],⟨areaIndex (1,6,8),true,(65099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[12, 253, 51, 50, 288, 28],⟨areaIndex (5,6,7),true,(150751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[243, 252, 22, 40, 14, 264, 8],⟨areaIndex (3,4,8),true,(191813/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(191813/1000000)⟩, ⟨areaIndex (5,6,7),true,(150751/1000000)⟩, ⟨areaIndex (1,6,8),true,(65099/500000)⟩,
   ⟨areaIndex (1,6,7),true,(33069/125000)⟩, ⟨areaIndex (1,8,9),true,(66931/250000)⟩, ⟨areaIndex (1,7,8),true,(166251/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(4941/20000)⟩, ⟨areaIndex (1,2,5),true,(443281/1000000)⟩, ⟨areaIndex (3,5,9),true,(490941/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(144821/500000)⟩, ⟨areaIndex (2,3,4),true,(342977/1000000)⟩, ⟨areaIndex (1,3,9),true,(105487/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[244, 253, 23, 41, 290, 17],⟨areaIndex (5,7,8),true,(68969/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[244, 274, 282, 29, 164, 26, 295],⟨areaIndex (0,7,8),true,(22943/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[245, 275, 283, 30, 14, 12],⟨areaIndex (3,4,7),true,(103881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[245, 273, 282, 9, 24, 269, 259],⟨areaIndex (7,8,9),true,(55067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[240, 20, 8, 283, 308, 296, 30],⟨areaIndex (0,6,8),true,(106827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[179, 6, 8, 283, 310, 295],⟨areaIndex (0,5,6),true,(94793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[180, 5, 11, 44, 180],⟨areaIndex (1,5,8),false,(524577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[181, 6, 12, 45, 291, 42, 273],⟨areaIndex (2,8,9),true,(34887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[1, 263, 10, 286, 20, 273, 8],⟨areaIndex (3,4,6),true,(170657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[243, 262, 13, 47, 21, 274, 18],⟨areaIndex (3,4,8),true,(48163/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[244, 263, 14, 48, 49, 183, 266],⟨areaIndex (4,7,8),true,(18199/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[196, 42, 55, 284, 319, 318, 316],⟨areaIndex (0,1,7),true,(25737/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(25737/200000)⟩, ⟨areaIndex (4,7,8),true,(18199/125000)⟩, ⟨areaIndex (3,4,8),true,(48163/250000)⟩,
   ⟨areaIndex (3,4,6),true,(170657/1000000)⟩, ⟨areaIndex (2,8,9),true,(34887/250000)⟩, ⟨areaIndex (1,5,8),false,(524577/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(94793/1000000)⟩, ⟨areaIndex (0,6,8),true,(106827/1000000)⟩, ⟨areaIndex (7,8,9),true,(55067/500000)⟩,
   ⟨areaIndex (3,4,7),true,(103881/1000000)⟩, ⟨areaIndex (0,7,8),true,(22943/200000)⟩, ⟨areaIndex (5,7,8),true,(68969/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[197, 43, 56, 285, 262, 261],⟨areaIndex (0,5,7),false,(383191/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[244, 269, 274, 10, 56, 284, 48],⟨areaIndex (2,5,7),true,(20739/50000)⟩⟩,
   .regular ⟨.polynomial 43,[276, 13],⟨areaIndex (2,3,5),true,(184447/250000)⟩⟩, .regular ⟨.polynomial 44,[309, 34, 5],⟨areaIndex (0,3,4),true,(407533/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 11, 271],⟨areaIndex (0,5,8),true,(14731/50000)⟩⟩, .regular ⟨.polynomial 48,[35, 296, 7],⟨areaIndex (1,3,4),true,(216703/500000)⟩⟩,
   .regular ⟨.polynomial 49,[297, 23, 7],⟨areaIndex (1,4,7),true,(404843/1000000)⟩⟩, .regular ⟨.polynomial 50,[297, 21, 274],⟨areaIndex (1,5,8),true,(158099/500000)⟩⟩,
   .regular ⟨.polynomial 70,[293, 40, 17],⟨areaIndex (2,3,4),true,(21451/62500)⟩⟩, .regular ⟨.polynomial 51,[206, 294, 7],⟨areaIndex (3,5,7),false,(19961/50000)⟩⟩,
   .regular ⟨.polynomial 52,[290, 14, 275],⟨areaIndex (2,5,9),true,(81387/250000)⟩⟩, .regular ⟨.polynomial 71,[285, 284, 19],⟨areaIndex (3,8,9),true,(148067/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(148067/500000)⟩, ⟨areaIndex (2,5,9),true,(81387/250000)⟩, ⟨areaIndex (3,5,7),false,(19961/50000)⟩,
   ⟨areaIndex (2,3,4),true,(21451/62500)⟩, ⟨areaIndex (1,5,8),true,(158099/500000)⟩, ⟨areaIndex (1,4,7),true,(404843/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(216703/500000)⟩, ⟨areaIndex (0,5,8),true,(14731/50000)⟩, ⟨areaIndex (0,3,4),true,(407533/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(184447/250000)⟩, ⟨areaIndex (2,5,7),true,(20739/50000)⟩, ⟨areaIndex (0,5,7),false,(383191/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 53,[332, 312, 329, 51, 274],⟨areaIndex (0,1,9),true,(298/3125)⟩⟩, .regular ⟨.polynomial 54,[7, 298, 306, 4, 268],⟨areaIndex (3,4,7),true,(104071/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[308, 299, 307, 11, 269],⟨areaIndex (3,5,7),true,(102309/500000)⟩⟩, .regular ⟨.polynomial 4,[317, 280, 10, 44, 271],⟨areaIndex (5,7,8),true,(69029/500000)⟩⟩,
   .regular ⟨.polynomial 56,[310, 281, 8, 36, 262],⟨areaIndex (3,5,8),true,(243163/1000000)⟩⟩, .regular ⟨.polynomial 57,[310, 15, 306, 302, 7],⟨areaIndex (1,2,7),true,(51659/200000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 7, 318, 314, 264],⟨areaIndex (0,2,9),true,(3177/31250)⟩⟩, .regular ⟨.polynomial 72,[39, 335, 306, 53, 42, 25, 270],⟨areaIndex (0,6,9),true,(222057/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[45, 15, 17, 195, 39, 326, 271],⟨areaIndex (0,2,8),true,(248803/1000000)⟩⟩, .regular ⟨.polynomial 61,[41, 196, 308, 327, 44, 16, 272],⟨areaIndex (0,8,9),true,(240819/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 312, 25, 339, 326, 316, 272],⟨areaIndex (0,3,6),true,(193741/1000000)⟩⟩, .regular ⟨.polynomial 19,[312, 307, 52, 48, 310, 308, 220],⟨areaIndex (1,7,9),true,(236821/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(236821/1000000)⟩, ⟨areaIndex (0,3,6),true,(193741/1000000)⟩, ⟨areaIndex (0,8,9),true,(240819/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(248803/1000000)⟩, ⟨areaIndex (0,6,9),true,(222057/1000000)⟩, ⟨areaIndex (0,2,9),true,(3177/31250)⟩,
   ⟨areaIndex (1,2,7),true,(51659/200000)⟩, ⟨areaIndex (3,5,8),true,(243163/1000000)⟩, ⟨areaIndex (5,7,8),true,(69029/500000)⟩,
   ⟨areaIndex (3,5,7),true,(102309/500000)⟩, ⟨areaIndex (3,4,7),true,(104071/1000000)⟩, ⟨areaIndex (0,1,9),true,(298/3125)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 23,[21, 292, 13, 10, 308, 209, 265],⟨areaIndex (2,4,7),true,(36651/250000)⟩⟩, .regular ⟨.polynomial 25,[343, 9, 316, 327, 200, 210, 211],⟨areaIndex (0,4,8),true,(30477/250000)⟩⟩,
   .regular ⟨.polynomial 64,[345, 291, 332, 313, 201, 46, 282],⟨areaIndex (1,3,8),true,(147777/1000000)⟩⟩, .regular ⟨.polynomial 28,[304, 305, 310, 300, 24, 295, 272],⟨areaIndex (5,7,9),true,(38681/200000)⟩⟩,
   .regular ⟨.polynomial 73,[19, 293, 305, 32, 311, 16, 225],⟨areaIndex (4,8,9),true,(88867/500000)⟩⟩, .regular ⟨.polynomial 67,[28, 39, 13],⟨areaIndex (0,5,8),false,(513609/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 323, 315],⟨areaIndex (1,2,3),true,(88859/200000)⟩⟩, .regular ⟨.polynomial 68,[4, 322, 33],⟨areaIndex (1,3,4),true,(433429/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[325, 8, 305],⟨areaIndex (1,3,9),true,(422821/1000000)⟩⟩, .regular ⟨.polynomial 36,[318, 8, 19],⟨areaIndex (2,3,4),true,(13747/40000)⟩⟩,
   .regular ⟨.polynomial 69,[20, 307, 302],⟨areaIndex (3,4,9),true,(290071/1000000)⟩⟩, .regular ⟨.polynomial 40,[20, 308, 7],⟨areaIndex (3,5,9),true,(491023/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(491023/1000000)⟩, ⟨areaIndex (3,4,9),true,(290071/1000000)⟩, ⟨areaIndex (2,3,4),true,(13747/40000)⟩,
   ⟨areaIndex (1,3,9),true,(422821/1000000)⟩, ⟨areaIndex (1,3,4),true,(433429/1000000)⟩, ⟨areaIndex (1,2,3),true,(88859/200000)⟩,
   ⟨areaIndex (0,5,8),false,(513609/1000000)⟩, ⟨areaIndex (4,8,9),true,(88867/500000)⟩, ⟨areaIndex (5,7,9),true,(38681/200000)⟩,
   ⟨areaIndex (1,3,8),true,(147777/1000000)⟩, ⟨areaIndex (0,4,8),true,(30477/250000)⟩, ⟨areaIndex (2,4,7),true,(36651/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 41,[5],⟨areaIndex (1,2,5),true,(88859/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[298, 20, 32, 343, 357, 6, 0],⟨areaIndex (1,2,8),true,(247713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[299, 21, 33, 344, 38, 331, 327],⟨areaIndex (1,7,8),true,(166363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[300, 22, 34, 345, 26, 6, 326],⟨areaIndex (1,8,9),true,(26823/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[300, 311, 46, 344, 40, 33, 329],⟨areaIndex (1,6,7),true,(265009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[301, 312, 47, 345, 216, 332, 33],⟨areaIndex (1,6,8),true,(8139/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[12, 309, 49, 48, 344, 26],⟨areaIndex (5,6,7),true,(18893/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[299, 308, 21, 38, 345, 15],⟨areaIndex (5,7,8),true,(17259/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[299, 329, 337, 26, 219, 23, 350],⟨areaIndex (0,7,8),true,(114953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[300, 330, 338, 27, 13, 11],⟨areaIndex (3,4,7),true,(13017/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[300, 328, 337, 8, 22, 324, 314],⟨areaIndex (7,8,9),true,(55119/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[295, 18, 7, 338, 363, 351, 27],⟨areaIndex (0,6,8),true,(106957/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(106957/1000000)⟩, ⟨areaIndex (7,8,9),true,(55119/500000)⟩, ⟨areaIndex (3,4,7),true,(13017/125000)⟩,
   ⟨areaIndex (0,7,8),true,(114953/1000000)⟩, ⟨areaIndex (5,7,8),true,(17259/125000)⟩, ⟨areaIndex (5,6,7),true,(18893/125000)⟩,
   ⟨areaIndex (1,6,8),true,(8139/62500)⟩, ⟨areaIndex (1,6,7),true,(265009/1000000)⟩, ⟨areaIndex (1,8,9),true,(26823/100000)⟩,
   ⟨areaIndex (1,7,8),true,(166363/1000000)⟩, ⟨areaIndex (1,2,8),true,(247713/1000000)⟩, ⟨areaIndex (1,2,5),true,(88859/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[234, 5, 7, 338, 365, 350],⟨areaIndex (0,5,6),true,(94837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[235, 5, 10, 41, 235],⟨areaIndex (1,5,8),false,(524331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[236, 6, 11, 42, 346, 39, 328],⟨areaIndex (2,8,9),true,(873/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[1, 318, 9, 341, 19, 328, 53],⟨areaIndex (3,4,6),true,(10691/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[298, 317, 12, 44, 20, 329, 17],⟨areaIndex (3,4,8),true,(48237/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[299, 318, 13, 45, 46, 238, 321],⟨areaIndex (4,7,8),true,(72871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[251, 39, 52, 339, 374, 373, 371],⟨areaIndex (0,1,7),true,(25757/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[252, 40, 53, 340, 317, 316],⟨areaIndex (0,5,7),false,(383189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[299, 324, 329, 10, 53, 339, 45],⟨areaIndex (2,5,7),true,(83029/200000)⟩⟩, .regular ⟨.polynomial 43,[331, 13],⟨areaIndex (2,3,5),true,(368961/500000)⟩⟩,
   .regular ⟨.polynomial 44,[364, 32, 5],⟨areaIndex (0,3,4),true,(25491/62500)⟩⟩, .regular ⟨.polynomial 45,[10, 11, 326],⟨areaIndex (0,5,8),true,(147397/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(147397/500000)⟩, ⟨areaIndex (0,3,4),true,(25491/62500)⟩, ⟨areaIndex (2,3,5),true,(368961/500000)⟩,
   ⟨areaIndex (2,5,7),true,(83029/200000)⟩, ⟨areaIndex (0,5,7),false,(383189/500000)⟩, ⟨areaIndex (0,1,7),true,(25757/200000)⟩,
   ⟨areaIndex (4,7,8),true,(72871/500000)⟩, ⟨areaIndex (3,4,8),true,(48237/250000)⟩, ⟨areaIndex (3,4,6),true,(10691/62500)⟩,
   ⟨areaIndex (2,8,9),true,(873/6250)⟩, ⟨areaIndex (1,5,8),false,(524331/1000000)⟩, ⟨areaIndex (0,5,6),true,(94837/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 48,[33, 351, 7],⟨areaIndex (1,3,4),true,(17349/40000)⟩⟩, .regular ⟨.polynomial 49,[352, 22, 7],⟨areaIndex (1,4,7),true,(81021/200000)⟩⟩,
   .regular ⟨.polynomial 50,[352, 20, 329],⟨areaIndex (1,5,8),true,(4941/15625)⟩⟩, .regular ⟨.polynomial 70,[348, 38, 17],⟨areaIndex (2,3,4),true,(17187/50000)⟩⟩,
   .regular ⟨.polynomial 51,[261, 349, 7],⟨areaIndex (3,5,7),false,(79771/200000)⟩⟩, .regular ⟨.polynomial 52,[345, 14, 330],⟨areaIndex (2,5,9),true,(4071/12500)⟩⟩,
   .regular ⟨.polynomial 71,[340, 339, 19],⟨areaIndex (3,8,9),true,(148119/500000)⟩⟩, .regular ⟨.polynomial 53,[387, 367, 384, 48, 329],⟨areaIndex (0,1,9),true,(95367/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 353, 361, 4, 323],⟨areaIndex (3,4,7),true,(13023/125000)⟩⟩, .regular ⟨.polynomial 1,[363, 354, 362, 11, 324],⟨areaIndex (3,5,7),true,(51159/250000)⟩⟩,
   .regular ⟨.polynomial 4,[372, 335, 10, 42, 326],⟨areaIndex (5,7,8),true,(138111/1000000)⟩⟩, .regular ⟨.polynomial 56,[365, 336, 8, 35, 317],⟨areaIndex (3,5,8),true,(60801/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(60801/250000)⟩, ⟨areaIndex (5,7,8),true,(138111/1000000)⟩, ⟨areaIndex (3,5,7),true,(51159/250000)⟩,
   ⟨areaIndex (3,4,7),true,(13023/125000)⟩, ⟨areaIndex (0,1,9),true,(95367/1000000)⟩, ⟨areaIndex (3,8,9),true,(148119/500000)⟩,
   ⟨areaIndex (2,5,9),true,(4071/12500)⟩, ⟨areaIndex (3,5,7),false,(79771/200000)⟩, ⟨areaIndex (2,3,4),true,(17187/50000)⟩,
   ⟨areaIndex (1,5,8),true,(4941/15625)⟩, ⟨areaIndex (1,4,7),true,(81021/200000)⟩, ⟨areaIndex (1,3,4),true,(17349/40000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 57,[365, 15, 361, 357, 7],⟨areaIndex (1,2,7),true,(32327/125000)⟩⟩, .regular ⟨.polynomial 13,[5, 7, 373, 369, 319],⟨areaIndex (0,2,9),true,(1271/12500)⟩⟩,
   .regular ⟨.polynomial 72,[38, 390, 361, 51, 41, 25, 325],⟨areaIndex (0,6,9),true,(111203/500000)⟩⟩, .regular ⟨.polynomial 59,[44, 15, 17, 250, 38, 381, 326],⟨areaIndex (0,2,8),true,(62323/250000)⟩⟩,
   .regular ⟨.polynomial 61,[40, 251, 363, 382, 43, 16, 327],⟨areaIndex (0,8,9),true,(120581/500000)⟩⟩, .regular ⟨.polynomial 62,[18, 367, 25, 394, 381, 371, 327],⟨areaIndex (0,3,6),true,(193843/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[367, 362, 50, 47, 365, 363, 275],⟨areaIndex (1,7,9),true,(237059/1000000)⟩⟩, .regular ⟨.polynomial 23,[21, 347, 13, 10, 363, 264, 320],⟨areaIndex (2,4,7),true,(73341/500000)⟩⟩,
   .regular ⟨.polynomial 25,[398, 9, 371, 382, 255, 265, 266],⟨areaIndex (0,4,8),true,(121917/1000000)⟩⟩, .regular ⟨.polynomial 64,[400, 346, 387, 368, 256, 45, 337],⟨areaIndex (1,3,8),true,(147787/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[359, 360, 365, 355, 24, 350, 327],⟨areaIndex (5,7,9),true,(96713/500000)⟩⟩, .regular ⟨.polynomial 73,[19, 348, 360, 32, 366, 16, 280],⟨areaIndex (4,8,9),true,(88923/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(88923/500000)⟩, ⟨areaIndex (5,7,9),true,(96713/500000)⟩, ⟨areaIndex (1,3,8),true,(147787/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(121917/1000000)⟩, ⟨areaIndex (2,4,7),true,(73341/500000)⟩, ⟨areaIndex (1,7,9),true,(237059/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(193843/1000000)⟩, ⟨areaIndex (0,8,9),true,(120581/500000)⟩, ⟨areaIndex (0,2,8),true,(62323/250000)⟩,
   ⟨areaIndex (0,6,9),true,(111203/500000)⟩, ⟨areaIndex (0,2,9),true,(1271/12500)⟩, ⟨areaIndex (1,2,7),true,(32327/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 67,[28, 39, 13],⟨areaIndex (0,5,8),false,(256657/500000)⟩⟩, .regular ⟨.polynomial 32,[12, 378, 370],⟨areaIndex (1,2,3),true,(55577/125000)⟩⟩,
   .regular ⟨.polynomial 68,[4, 377, 33],⟨areaIndex (1,3,4),true,(86747/200000)⟩⟩, .regular ⟨.polynomial 34,[380, 8, 360],⟨areaIndex (1,3,9),true,(423059/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[373, 8, 19],⟨areaIndex (2,3,4),true,(171933/500000)⟩⟩, .regular ⟨.polynomial 69,[20, 362, 357],⟨areaIndex (3,4,9),true,(36273/125000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 363, 7],⟨areaIndex (3,5,9),true,(245531/500000)⟩⟩, .regular ⟨.polynomial 41,[5],⟨areaIndex (1,2,5),true,(55577/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[353, 20, 32, 398, 412, 6, 0],⟨areaIndex (1,2,8),true,(61981/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[354, 21, 33, 399, 38, 386, 382],⟨areaIndex (1,7,8),true,(166393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[355, 22, 34, 400, 26, 6, 381],⟨areaIndex (1,8,9),true,(268379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[355, 366, 46, 399, 40, 33, 384],⟨areaIndex (1,6,7),true,(265141/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,6,7),true,(265141/1000000)⟩, ⟨areaIndex (1,8,9),true,(268379/1000000)⟩, ⟨areaIndex (1,7,8),true,(166393/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(61981/250000)⟩, ⟨areaIndex (1,2,5),true,(55577/125000)⟩, ⟨areaIndex (3,5,9),true,(245531/500000)⟩,
   ⟨areaIndex (3,4,9),true,(36273/125000)⟩, ⟨areaIndex (2,3,4),true,(171933/500000)⟩, ⟨areaIndex (1,3,9),true,(423059/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(86747/200000)⟩, ⟨areaIndex (1,2,3),true,(55577/125000)⟩, ⟨areaIndex (0,5,8),false,(256657/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[356, 367, 47, 400, 271, 387, 33],⟨areaIndex (1,6,8),true,(32557/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[12, 364, 49, 48, 399, 26],⟨areaIndex (5,6,7),true,(37813/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[354, 363, 21, 38, 400, 15],⟨areaIndex (5,7,8),true,(69059/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[354, 384, 392, 26, 274, 23, 405],⟨areaIndex (0,7,8),true,(115019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[355, 385, 393, 27, 13, 11],⟨areaIndex (3,4,7),true,(104203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[355, 383, 392, 8, 22, 379, 369],⟨areaIndex (7,8,9),true,(110267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[350, 18, 7, 393, 418, 406, 27],⟨areaIndex (0,6,8),true,(21399/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[289, 5, 7, 393, 420, 405],⟨areaIndex (0,5,6),true,(94849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[290, 5, 10, 41, 290],⟨areaIndex (1,5,8),false,(104851/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[291, 6, 11, 42, 401, 39, 383],⟨areaIndex (2,8,9),true,(27943/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[1, 373, 9, 396, 19, 383, 53],⟨areaIndex (3,4,6),true,(85587/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[353, 372, 12, 44, 20, 384, 17],⟨areaIndex (3,4,8),true,(96511/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(96511/500000)⟩, ⟨areaIndex (3,4,6),true,(85587/500000)⟩, ⟨areaIndex (2,8,9),true,(27943/200000)⟩,
   ⟨areaIndex (1,5,8),false,(104851/200000)⟩, ⟨areaIndex (0,5,6),true,(94849/1000000)⟩, ⟨areaIndex (0,6,8),true,(21399/200000)⟩,
   ⟨areaIndex (7,8,9),true,(110267/1000000)⟩, ⟨areaIndex (3,4,7),true,(104203/1000000)⟩, ⟨areaIndex (0,7,8),true,(115019/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(69059/500000)⟩, ⟨areaIndex (5,6,7),true,(37813/250000)⟩, ⟨areaIndex (1,6,8),true,(32557/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[354, 373, 13, 45, 46, 293, 376],⟨areaIndex (4,7,8),true,(7289/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[306, 39, 52, 394, 429, 428, 426],⟨areaIndex (0,1,7),true,(8051/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[307, 40, 53, 395, 372, 371],⟨areaIndex (0,5,7),false,(95797/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[354, 379, 384, 10, 53, 394, 45],⟨areaIndex (2,5,7),true,(415253/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[386, 13],⟨areaIndex (2,3,5),true,(46123/62500)⟩⟩, .regular ⟨.polynomial 44,[419, 32, 5],⟨areaIndex (0,3,4),true,(407939/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 11, 381],⟨areaIndex (0,5,8),true,(73711/250000)⟩⟩, .regular ⟨.polynomial 48,[33, 406, 7],⟨areaIndex (1,3,4),true,(433809/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[407, 22, 7],⟨areaIndex (1,4,7),true,(405173/1000000)⟩⟩, .regular ⟨.polynomial 50,[407, 20, 384],⟨areaIndex (1,5,8),true,(79057/250000)⟩⟩,
   .regular ⟨.polynomial 70,[403, 38, 17],⟨areaIndex (2,3,4),true,(68777/200000)⟩⟩, .regular ⟨.polynomial 51,[316, 404, 7],⟨areaIndex (3,5,7),false,(398747/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(398747/1000000)⟩, ⟨areaIndex (2,3,4),true,(68777/200000)⟩, ⟨areaIndex (1,5,8),true,(79057/250000)⟩,
   ⟨areaIndex (1,4,7),true,(405173/1000000)⟩, ⟨areaIndex (1,3,4),true,(433809/1000000)⟩, ⟨areaIndex (0,5,8),true,(73711/250000)⟩,
   ⟨areaIndex (0,3,4),true,(407939/1000000)⟩, ⟨areaIndex (2,3,5),true,(46123/62500)⟩, ⟨areaIndex (2,5,7),true,(415253/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(95797/125000)⟩, ⟨areaIndex (0,1,7),true,(8051/62500)⟩, ⟨areaIndex (4,7,8),true,(7289/50000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 52,[400, 14, 385],⟨areaIndex (2,5,9),true,(65143/200000)⟩⟩, .regular ⟨.polynomial 71,[395, 394, 19],⟨areaIndex (3,8,9),true,(296267/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[442, 422, 439, 48, 384],⟨areaIndex (0,1,9),true,(95369/1000000)⟩⟩, .regular ⟨.polynomial 54,[7, 408, 416, 4, 378],⟨areaIndex (3,4,7),true,(20843/200000)⟩⟩,
   .regular ⟨.polynomial 1,[418, 409, 417, 11, 379],⟨areaIndex (3,5,7),true,(102321/500000)⟩⟩, .regular ⟨.polynomial 4,[427, 390, 10, 42, 381],⟨areaIndex (5,7,8),true,(138129/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[420, 391, 8, 35, 372],⟨areaIndex (3,5,8),true,(243219/1000000)⟩⟩, .regular ⟨.polynomial 57,[420, 15, 416, 412, 7],⟨areaIndex (1,2,7),true,(258711/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 7, 428, 424, 374],⟨areaIndex (0,2,9),true,(25421/250000)⟩⟩, .regular ⟨.polynomial 72,[38, 445, 416, 51, 41, 25, 380],⟨areaIndex (0,6,9),true,(222509/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[44, 15, 17, 305, 38, 436, 381],⟨areaIndex (0,2,8),true,(49889/200000)⟩⟩, .regular ⟨.polynomial 61,[40, 306, 418, 437, 43, 16, 382],⟨areaIndex (0,8,9),true,(120629/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(120629/500000)⟩, ⟨areaIndex (0,2,8),true,(49889/200000)⟩, ⟨areaIndex (0,6,9),true,(222509/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(25421/250000)⟩, ⟨areaIndex (1,2,7),true,(258711/1000000)⟩, ⟨areaIndex (3,5,8),true,(243219/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(138129/1000000)⟩, ⟨areaIndex (3,5,7),true,(102321/500000)⟩, ⟨areaIndex (3,4,7),true,(20843/200000)⟩,
   ⟨areaIndex (0,1,9),true,(95369/1000000)⟩, ⟨areaIndex (3,8,9),true,(296267/1000000)⟩, ⟨areaIndex (2,5,9),true,(65143/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 62,[18, 422, 25, 449, 436, 426, 382],⟨areaIndex (0,3,6),true,(193871/1000000)⟩⟩, .regular ⟨.polynomial 19,[422, 417, 50, 47, 420, 418, 330],⟨areaIndex (1,7,9),true,(118569/500000)⟩⟩,
   .regular ⟨.polynomial 23,[21, 402, 13, 10, 418, 319, 375],⟨areaIndex (2,4,7),true,(29341/200000)⟩⟩, .regular ⟨.polynomial 25,[453, 9, 426, 437, 310, 320, 321],⟨areaIndex (0,4,8),true,(381/3125)⟩⟩,
   .regular ⟨.polynomial 64,[455, 401, 442, 423, 311, 45, 392],⟨areaIndex (1,3,8),true,(147791/1000000)⟩⟩, .regular ⟨.polynomial 28,[414, 415, 420, 410, 24, 405, 382],⟨areaIndex (5,7,9),true,(96717/500000)⟩⟩,
   .regular ⟨.polynomial 73,[19, 403, 415, 32, 421, 16, 335],⟨areaIndex (4,8,9),true,(177877/1000000)⟩⟩, .regular ⟨.polynomial 67,[28, 39, 13],⟨areaIndex (0,5,8),false,(128307/250000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 433, 425],⟨areaIndex (1,2,3),true,(444711/1000000)⟩⟩, .regular ⟨.polynomial 68,[4, 432, 33],⟨areaIndex (1,3,4),true,(433813/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[435, 8, 415],⟨areaIndex (1,3,9),true,(211569/500000)⟩⟩, .regular ⟨.polynomial 36,[428, 8, 19],⟨areaIndex (2,3,4),true,(4299/12500)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(4299/12500)⟩, ⟨areaIndex (1,3,9),true,(211569/500000)⟩, ⟨areaIndex (1,3,4),true,(433813/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(444711/1000000)⟩, ⟨areaIndex (0,5,8),false,(128307/250000)⟩, ⟨areaIndex (4,8,9),true,(177877/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(96717/500000)⟩, ⟨areaIndex (1,3,8),true,(147791/1000000)⟩, ⟨areaIndex (0,4,8),true,(381/3125)⟩,
   ⟨areaIndex (2,4,7),true,(29341/200000)⟩, ⟨areaIndex (1,7,9),true,(118569/500000)⟩, ⟨areaIndex (0,3,6),true,(193871/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 69,[20, 417, 412],⟨areaIndex (3,4,9),true,(58043/200000)⟩⟩, .regular ⟨.polynomial 40,[20, 418, 7],⟨areaIndex (3,5,9),true,(122769/250000)⟩⟩,
   .regular ⟨.polynomial 41,[5],⟨areaIndex (1,2,5),true,(444711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[408, 20, 32, 453, 467, 6, 0],⟨areaIndex (1,2,8),true,(123993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[409, 21, 33, 454, 38, 441, 437],⟨areaIndex (1,7,8),true,(83201/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[410, 22, 34, 455, 26, 6, 436],⟨areaIndex (1,8,9),true,(10737/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[410, 421, 46, 454, 40, 33, 439],⟨areaIndex (1,6,7),true,(265179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[11, 418, 48, 47, 453, 25],⟨areaIndex (5,6,7),true,(37821/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[408, 417, 20, 37, 454, 14],⟨areaIndex (5,7,8),true,(138131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[408, 438, 446, 25, 328, 22, 459],⟨areaIndex (0,7,8),true,(115039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[409, 439, 447, 26, 12, 10],⟨areaIndex (3,4,7),true,(5211/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[409, 437, 446, 7, 21, 433, 423],⟨areaIndex (7,8,9),true,(27569/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(27569/250000)⟩, ⟨areaIndex (3,4,7),true,(5211/50000)⟩, ⟨areaIndex (0,7,8),true,(115039/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(138131/1000000)⟩, ⟨areaIndex (5,6,7),true,(37821/250000)⟩, ⟨areaIndex (1,6,7),true,(265179/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(10737/40000)⟩, ⟨areaIndex (1,7,8),true,(83201/500000)⟩, ⟨areaIndex (1,2,8),true,(123993/500000)⟩,
   ⟨areaIndex (1,2,5),true,(444711/1000000)⟩, ⟨areaIndex (3,5,9),true,(122769/250000)⟩, ⟨areaIndex (3,4,9),true,(58043/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[404, 17, 6, 447, 472, 460, 26],⟨areaIndex (0,6,8),true,(53503/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[343, 5, 6, 447, 474, 459],⟨areaIndex (0,5,6),true,(94853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[344, 5, 9, 40, 344],⟨areaIndex (1,5,8),false,(524233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[345, 6, 10, 41, 455, 38, 437],⟨areaIndex (2,8,9),true,(5589/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[1, 427, 63, 450, 18, 437, 52],⟨areaIndex (3,4,6),true,(34241/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[407, 426, 11, 43, 19, 438, 16],⟨areaIndex (3,4,8),true,(193041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,5, false⟩,[408, 427, 12, 44, 456, 16],⟨areaIndex (3,5,8),true,(30403/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[409, 428, 13, 45, 46, 348, 431],⟨areaIndex (4,7,8),true,(14579/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[361, 39, 52, 449, 484, 483, 481],⟨areaIndex (0,1,7),true,(64413/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[362, 40, 53, 450, 427, 426],⟨areaIndex (0,5,7),false,(6131/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[409, 434, 439, 11, 53, 449, 45],⟨areaIndex (2,5,7),true,(415283/1000000)⟩⟩, .regular ⟨.polynomial 43,[441, 14],⟨areaIndex (2,3,5),true,(737981/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(737981/1000000)⟩, ⟨areaIndex (2,5,7),true,(415283/1000000)⟩, ⟨areaIndex (0,5,7),false,(6131/8000)⟩,
   ⟨areaIndex (0,1,7),true,(64413/500000)⟩, ⟨areaIndex (4,7,8),true,(14579/100000)⟩, ⟨areaIndex (3,5,8),true,(30403/125000)⟩,
   ⟨areaIndex (3,4,8),true,(193041/1000000)⟩, ⟨areaIndex (3,4,6),true,(34241/200000)⟩, ⟨areaIndex (2,8,9),true,(5589/40000)⟩,
   ⟨areaIndex (1,5,8),false,(524233/1000000)⟩, ⟨areaIndex (0,5,6),true,(94853/1000000)⟩, ⟨areaIndex (0,6,8),true,(53503/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 44,[474, 32, 6],⟨areaIndex (0,3,4),true,(407961/1000000)⟩⟩, .regular ⟨.polynomial 45,[11, 12, 436],⟨areaIndex (0,5,8),true,(294859/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[33, 461, 8],⟨areaIndex (1,3,4),true,(54229/125000)⟩⟩, .regular ⟨.polynomial 49,[462, 22, 7],⟨areaIndex (1,4,7),true,(50649/125000)⟩⟩,
   .regular ⟨.polynomial 70,[457, 37, 17],⟨areaIndex (2,3,4),true,(13757/40000)⟩⟩, .regular ⟨.polynomial 51,[370, 458, 6],⟨areaIndex (3,5,7),false,(398717/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[454, 14, 439],⟨areaIndex (2,5,9),true,(13029/40000)⟩⟩, .regular ⟨.polynomial 71,[449, 448, 19],⟨areaIndex (3,8,9),true,(74069/250000)⟩⟩,
   .regular ⟨.polynomial 53,[496, 476, 493, 47, 438],⟨areaIndex (0,1,9),true,(9537/100000)⟩⟩, .regular ⟨.polynomial 54,[6, 462, 470, 4, 432],⟨areaIndex (3,4,7),true,(104223/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[472, 463, 471, 10, 433],⟨areaIndex (3,5,7),true,(204643/1000000)⟩⟩, .regular ⟨.polynomial 4,[481, 444, 9, 41, 435],⟨areaIndex (5,7,8),true,(27627/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(27627/200000)⟩, ⟨areaIndex (3,5,7),true,(204643/1000000)⟩, ⟨areaIndex (3,4,7),true,(104223/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(9537/100000)⟩, ⟨areaIndex (3,8,9),true,(74069/250000)⟩, ⟨areaIndex (2,5,9),true,(13029/40000)⟩,
   ⟨areaIndex (3,5,7),false,(398717/1000000)⟩, ⟨areaIndex (2,3,4),true,(13757/40000)⟩, ⟨areaIndex (1,4,7),true,(50649/125000)⟩,
   ⟨areaIndex (1,3,4),true,(54229/125000)⟩, ⟨areaIndex (0,5,8),true,(294859/1000000)⟩, ⟨areaIndex (0,3,4),true,(407961/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 57,[473, 13, 469, 465, 6],⟨areaIndex (1,2,7),true,(129369/500000)⟩⟩, .regular ⟨.polynomial 72,[35, 497, 468, 48, 38, 23, 432],⟨areaIndex (0,6,9),true,(222539/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[41, 12, 14, 357, 35, 488, 433],⟨areaIndex (0,2,8),true,(24949/100000)⟩⟩, .regular ⟨.polynomial 62,[14, 473, 22, 500, 487, 477, 433],⟨areaIndex (0,3,6),true,(193879/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[473, 468, 46, 43, 471, 469, 381],⟨areaIndex (1,7,9),true,(118581/500000)⟩⟩, .regular ⟨.polynomial 23,[17, 453, 10, 7, 469, 370, 426],⟨areaIndex (2,4,7),true,(146711/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[505, 451, 492, 473, 361, 40, 442],⟨areaIndex (1,3,8),true,(147793/1000000)⟩⟩, .regular ⟨.polynomial 28,[464, 465, 470, 460, 19, 455, 432],⟨areaIndex (5,7,9),true,(48359/250000)⟩⟩,
   .regular ⟨.polynomial 73,[15, 453, 465, 28, 471, 12, 385],⟨areaIndex (4,8,9),true,(88943/500000)⟩⟩, .regular ⟨.polynomial 67,[23, 35, 9],⟨areaIndex (0,5,8),false,(513201/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 483, 475],⟨areaIndex (1,2,3),true,(222369/500000)⟩⟩, .regular ⟨.polynomial 68,[4, 482, 29],⟨areaIndex (1,3,4),true,(216917/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(216917/500000)⟩, ⟨areaIndex (1,2,3),true,(222369/500000)⟩, ⟨areaIndex (0,5,8),false,(513201/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(88943/500000)⟩, ⟨areaIndex (5,7,9),true,(48359/250000)⟩, ⟨areaIndex (1,3,8),true,(147793/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(146711/1000000)⟩, ⟨areaIndex (1,7,9),true,(118581/500000)⟩, ⟨areaIndex (0,3,6),true,(193879/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(24949/100000)⟩, ⟨areaIndex (0,6,9),true,(222539/1000000)⟩, ⟨areaIndex (1,2,7),true,(129369/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 34,[485, 7, 465],⟨areaIndex (1,3,9),true,(211581/500000)⟩⟩, .regular ⟨.polynomial 36,[478, 7, 15],⟨areaIndex (2,3,4),true,(171967/500000)⟩⟩,
   .regular ⟨.polynomial 69,[16, 467, 462],⟨areaIndex (3,4,9),true,(290223/1000000)⟩⟩, .regular ⟨.polynomial 40,[16, 468, 7],⟨areaIndex (3,5,9),true,(491079/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[5],⟨areaIndex (1,2,5),true,(222369/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[458, 34, 27, 503, 517, 6, 0],⟨areaIndex (1,2,8),true,(248003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[459, 35, 28, 504, 33, 491, 487],⟨areaIndex (1,7,8),true,(33281/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[460, 36, 29, 505, 22, 6, 486],⟨areaIndex (1,8,9),true,(268439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[460, 471, 42, 504, 35, 28, 489],⟨areaIndex (1,6,7),true,(265191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[11, 468, 44, 43, 503, 21],⟨areaIndex (5,6,7),true,(75647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[457, 487, 495, 21, 377, 19, 508],⟨areaIndex (0,7,8),true,(23009/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[458, 488, 496, 22, 11, 9],⟨areaIndex (3,4,7),true,(4169/40000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(4169/40000)⟩, ⟨areaIndex (0,7,8),true,(23009/200000)⟩, ⟨areaIndex (5,6,7),true,(75647/500000)⟩,
   ⟨areaIndex (1,6,7),true,(265191/1000000)⟩, ⟨areaIndex (1,8,9),true,(268439/1000000)⟩, ⟨areaIndex (1,7,8),true,(33281/200000)⟩,
   ⟨areaIndex (1,2,8),true,(248003/1000000)⟩, ⟨areaIndex (1,2,5),true,(222369/500000)⟩, ⟨areaIndex (3,5,9),true,(491079/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(290223/1000000)⟩, ⟨areaIndex (2,3,4),true,(171967/500000)⟩, ⟨areaIndex (1,3,9),true,(211581/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[458, 486, 495, 6, 19, 482, 472],⟨areaIndex (7,8,9),true,(110279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[453, 16, 5, 496, 521, 509, 23],⟨areaIndex (0,6,8),true,(107009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[392, 4, 5, 496, 523, 508],⟨areaIndex (0,5,6),true,(47427/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[393, 27, 8, 89, 503, 32, 485],⟨areaIndex (2,8,9),true,(8733/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[454, 473, 8, 90, 16, 485, 13],⟨areaIndex (3,4,8),true,(96523/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,5, false⟩,[455, 474, 9, 91, 503, 13],⟨areaIndex (3,5,8),true,(9729/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[456, 475, 10, 92, 38, 395, 478],⟨areaIndex (4,7,8),true,(145793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[408, 32, 44, 496, 531, 530, 528],⟨areaIndex (0,1,7),true,(32207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[455, 480, 485, 8, 44, 495, 37],⟨areaIndex (2,5,7),true,(103823/250000)⟩⟩, .regular ⟨.polynomial 43,[487, 33],⟨areaIndex (2,3,5),true,(147597/200000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 8, 481],⟨areaIndex (0,5,8),true,(294863/1000000)⟩⟩, .regular ⟨.polynomial 48,[28, 506, 6],⟨areaIndex (1,3,4),true,(433839/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(433839/1000000)⟩, ⟨areaIndex (0,5,8),true,(294863/1000000)⟩, ⟨areaIndex (2,3,5),true,(147597/200000)⟩,
   ⟨areaIndex (2,5,7),true,(103823/250000)⟩, ⟨areaIndex (0,1,7),true,(32207/250000)⟩, ⟨areaIndex (4,7,8),true,(145793/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(9729/40000)⟩, ⟨areaIndex (3,4,8),true,(96523/500000)⟩, ⟨areaIndex (2,8,9),true,(8733/62500)⟩,
   ⟨areaIndex (0,5,6),true,(47427/500000)⟩, ⟨areaIndex (0,6,8),true,(107009/1000000)⟩, ⟨areaIndex (7,8,9),true,(110279/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 49,[507, 17, 5],⟨areaIndex (1,4,7),true,(202599/500000)⟩⟩, .regular ⟨.polynomial 70,[502, 31, 13],⟨areaIndex (2,3,4),true,(5374/15625)⟩⟩,
   .regular ⟨.polynomial 51,[415, 503, 5],⟨areaIndex (3,5,7),false,(99677/250000)⟩⟩, .regular ⟨.polynomial 52,[499, 11, 484],⟨areaIndex (2,5,9),true,(10179/31250)⟩⟩,
   .regular ⟨.polynomial 71,[494, 493, 15],⟨areaIndex (3,8,9),true,(296279/1000000)⟩⟩, .regular ⟨.polynomial 54,[5, 506, 514, 3, 476],⟨areaIndex (3,4,7),true,(52113/500000)⟩⟩,
   .regular ⟨.polynomial 1,[516, 507, 515, 8, 477],⟨areaIndex (3,5,7),true,(51161/250000)⟩⟩, .regular ⟨.polynomial 4,[525, 488, 8, 35, 479],⟨areaIndex (5,7,8),true,(17267/125000)⟩⟩,
   .regular ⟨.polynomial 74,[12, 11, 526, 43, 410],⟨areaIndex (0,2,7),true,(281219/1000000)⟩⟩, .regular ⟨.polynomial 7,[13, 2, 527, 518, 411],⟨areaIndex (0,3,7),true,(13711/125000)⟩⟩,
   .regular ⟨.polynomial 57,[519, 13, 515, 511, 7],⟨areaIndex (1,2,7),true,(129373/500000)⟩⟩, .regular ⟨.polynomial 72,[31, 543, 514, 43, 34, 20, 478],⟨areaIndex (0,6,9),true,(55637/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(55637/250000)⟩, ⟨areaIndex (1,2,7),true,(129373/500000)⟩, ⟨areaIndex (0,3,7),true,(13711/125000)⟩,
   ⟨areaIndex (0,2,7),true,(281219/1000000)⟩, ⟨areaIndex (5,7,8),true,(17267/125000)⟩, ⟨areaIndex (3,5,7),true,(51161/250000)⟩,
   ⟨areaIndex (3,4,7),true,(52113/500000)⟩, ⟨areaIndex (3,8,9),true,(296279/1000000)⟩, ⟨areaIndex (2,5,9),true,(10179/31250)⟩,
   ⟨areaIndex (3,5,7),false,(99677/250000)⟩, ⟨areaIndex (2,3,4),true,(5374/15625)⟩, ⟨areaIndex (1,4,7),true,(202599/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 59,[37, 13, 14, 403, 31, 534, 479],⟨areaIndex (0,2,8),true,(249503/1000000)⟩⟩, .regular ⟨.polynomial 19,[518, 513, 41, 38, 516, 514, 426],⟨areaIndex (1,7,9),true,(237169/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[12, 495, 507, 22, 513, 9, 427],⟨areaIndex (4,8,9),true,(177889/1000000)⟩⟩, .regular ⟨.polynomial 29,[6, 5, 516],⟨areaIndex (0,2,3),true,(483907/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[66, 29, 8],⟨areaIndex (0,5,8),false,(256597/500000)⟩⟩, .regular ⟨.polynomial 32,[6, 526, 518],⟨areaIndex (1,2,3),true,(222373/500000)⟩⟩,
   .regular ⟨.polynomial 34,[527, 4, 507],⟨areaIndex (1,3,9),true,(423169/1000000)⟩⟩, .regular ⟨.polynomial 69,[13, 508, 503],⟨areaIndex (3,4,9),true,(145113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[497, 26, 21, 542, 59, 1, 523],⟨areaIndex (1,8,9),true,(268443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[497, 508, 30, 541, 25, 20, 526],⟨areaIndex (1,6,7),true,(265193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[5, 505, 32, 31, 540, 14],⟨areaIndex (5,6,7),true,(151297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[494, 524, 532, 12, 414, 10, 545],⟨areaIndex (0,7,8),true,(115047/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(115047/1000000)⟩, ⟨areaIndex (5,6,7),true,(151297/1000000)⟩, ⟨areaIndex (1,6,7),true,(265193/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(268443/1000000)⟩, ⟨areaIndex (3,4,9),true,(145113/500000)⟩, ⟨areaIndex (1,3,9),true,(423169/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(222373/500000)⟩, ⟨areaIndex (0,5,8),false,(256597/500000)⟩, ⟨areaIndex (0,2,3),true,(483907/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(177889/1000000)⟩, ⟨areaIndex (1,7,9),true,(237169/1000000)⟩, ⟨areaIndex (0,2,8),true,(249503/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[488, 9, 3, 531, 556, 544, 12],⟨areaIndex (0,6,8),true,(10701/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[427, 2, 3, 531, 558, 543],⟨areaIndex (0,5,6),true,(18971/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[485, 510, 515, 20, 28, 525, 22],⟨areaIndex (2,5,7),true,(83059/200000)⟩⟩, .regular ⟨.polynomial 45,[1, 2, 510],⟨areaIndex (0,5,8),true,(58973/200000)⟩⟩,
   .regular ⟨.polynomial 51,[441, 529, 1],⟨areaIndex (3,5,7),false,(79741/200000)⟩⟩, .regular ⟨.polynomial 4,[547, 510, 1, 57, 501],⟨areaIndex (5,7,8),true,(138137/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[539, 3, 535, 531, 1],⟨areaIndex (1,2,7),true,(64687/250000)⟩⟩, .regular ⟨.polynomial 63,[549, 531, 59, 15, 547, 532, 444],⟨areaIndex (0,7,9),true,(122761/500000)⟩⟩,
   .regular ⟨.polynomial 19,[537, 532, 60, 14, 535, 533, 445],⟨areaIndex (1,7,9),true,(23717/100000)⟩⟩, .regular ⟨.polynomial 32,[2, 542, 534],⟨areaIndex (1,2,3),true,(111187/250000)⟩⟩,
   .regular ⟨.polynomial 34,[543, 1, 523],⟨areaIndex (1,3,9),true,(42317/100000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(42317/100000)⟩, ⟨areaIndex (1,2,3),true,(111187/250000)⟩, ⟨areaIndex (1,7,9),true,(23717/100000)⟩,
   ⟨areaIndex (0,7,9),true,(122761/500000)⟩, ⟨areaIndex (1,2,7),true,(64687/250000)⟩, ⟨areaIndex (5,7,8),true,(138137/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(79741/200000)⟩, ⟨areaIndex (0,5,8),true,(58973/200000)⟩, ⟨areaIndex (2,5,7),true,(83059/200000)⟩,
   ⟨areaIndex (0,5,6),true,(18971/200000)⟩, ⟨areaIndex (0,6,8),true,(10701/100000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(115047/1000000)⟩, ⟨areaIndex (0,7,9),true,(122761/500000)⟩, ⟨areaIndex (1,2,3),true,(111187/250000)⟩,
   ⟨areaIndex (1,3,9),true,(42317/100000)⟩, ⟨areaIndex (1,5,8),true,(79057/250000)⟩, ⟨areaIndex (3,4,9),true,(145113/500000)⟩,
   ⟨areaIndex (5,7,8),true,(138137/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlpmStage1
