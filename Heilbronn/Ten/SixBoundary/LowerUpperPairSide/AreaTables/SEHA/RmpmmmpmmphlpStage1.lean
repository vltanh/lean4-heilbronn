module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpHLp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(213019/1000000)), ((21139/200000),(201211/500000)), ((141329/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(662337/1000000)), ((226711/250000),(1)), ((21133/200000),(387087/1000000)), ((200343/500000),(774649/1000000)), ((788513/1000000),(881851/1000000)), ((72143/200000),(683183/1000000)), ((164547/500000),(598039/1000000)), ((372867/1000000),(14539/20000)), ((788513/1000000),(1)), ((119863/1000000),(461047/1000000))]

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
   Bracket.fact (1,3,8) true, Bracket.fact (0,6,7) false, Bracket.fact (1,6,7) false,
   Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true, Bracket.fact (4,6,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,6,7) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,9) true, Bracket.fact (5,7,9) false, Bracket.fact (6,7,9) false,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (0,6,8) false,
   Bracket.fact (1,6,8) false, Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(166469242719/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(806805291/1000000000)⟩, ⟨areaIndex (3,4,9),false,(99530659713/200000000000)⟩,
   ⟨areaIndex (2,3,5),false,(236856403/250000000)⟩, ⟨areaIndex (2,3,4),false,(591196827/1000000000)⟩, ⟨areaIndex (1,5,9),false,(188607072533/200000000000)⟩,
   ⟨areaIndex (1,5,7),false,(169673005437/200000000000)⟩, ⟨areaIndex (1,4,9),false,(42994856361/50000000000)⟩, ⟨areaIndex (1,4,5),false,(662337/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(582947300169/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(824816688037/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(42335297103/200000000000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(247641979267/500000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(4575170483/12500000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(392901151787/500000000000)⟩, ⟨areaIndex (1,3,4),true,(72367019/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(279/1000)⟩,
   ⟨areaIndex (0,5,7),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(327331706403/1000000000000)⟩,
   ⟨areaIndex (0,2,7),true,(230671022951/1000000000000)⟩, ⟨areaIndex (0,2,5),true,(3922303737/10000000000)⟩, ⟨areaIndex (0,2,4),true,(528557228341/1000000000000)⟩,
   ⟨areaIndex (0,1,9),true,(94513533719/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(119970385859/1000000000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(7005143639/50000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (99530659713/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (236856403/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (591196827/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (188607072533/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (662337/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (582947300169/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (824816688037/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (177093245907/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (42335297103/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (247641979267/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (4575170483/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (392901151787/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (72367019/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (327331706403/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (230671022951/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (3922303737/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (528557228341/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (119970385859/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 3 2 5 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 6 1 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 2 0 3 5 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 4 3 5 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 7 0 3 5 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 3 4 5 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 5 0 3 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 3 4 0 5 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 7 2 3 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 4 9 1 2 3 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 5 7 0 1 4 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 9 0 2 3 4

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 9 1 2 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 9 2 3 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,2,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,2,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,3,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,4,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,3,4,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,3,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (2,5,8,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (3,5,7,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def terms37 : SignedPoly := [((-1),[(0,5,9),(0,1,5)]), ((105741/100000),[(0,5,9)]), ((-105741/100000),[(1,5,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 0 1 2 9 5 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((-1),[(0,5,8),(0,1,5)]), ((1023/1000),[(0,5,8)]), ((-1023/1000),[(1,5,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 8) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-1),[(0,5,7),(0,1,5)]), ((20164/15625),[(0,5,7)]), ((-20164/15625),[(1,5,7)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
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
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((-1),[(0,5,9),(0,1,5)]), ((20164/15625),[(0,5,9)]), ((-20164/15625),[(1,5,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 9) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,5,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,5,8) 6

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (1,2,3) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,2,4) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,3,4) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,3,5) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,5,9) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨0,3,5,7,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 3 0 5 7 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (0,4,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,3,4,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (3,4,7,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (1,5,9) 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (2,3,4) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 0 8 1 2 3 5

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 5 9 0 1 3 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 5 8 0 1 2 3

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (1,5,8,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (0,4,7) 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨0,4,5,6,7⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (0,3,4) 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[63, 60, 42],⟨areaIndex (0,2,3),true,(416671/1000000)⟩⟩, .regular ⟨.polynomial 1,[19, 60, 54],⟨areaIndex (3,5,8),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[75, 45, 66, 53, 22],⟨areaIndex (1,2,5),true,(52731/250000)⟩⟩, .regular ⟨.polynomial 3,[51, 45, 50, 46, 17],⟨areaIndex (3,5,7),true,(99151/500000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 37, 45, 39, 8],⟨areaIndex (3,5,9),true,(5346/15625)⟩⟩, .regular ⟨.polynomial 5,[62, 1, 59, 40, 23],⟨areaIndex (4,5,7),true,(2128/15625)⟩⟩,
   .regular ⟨.polynomial 6,[67, 29, 59, 1, 21],⟨areaIndex (3,5,8),true,(18179/100000)⟩⟩, .regular ⟨.polynomial 7,[61, 30, 60, 31, 22],⟨areaIndex (5,7,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 8,[76, 4, 62, 55, 14],⟨areaIndex (0,3,7),true,(2603/25000)⟩⟩, .regular ⟨.polynomial 9,[51, 31, 45, 41, 9],⟨areaIndex (2,7,8),true,(103911/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[76, 47, 62, 60, 15],⟨areaIndex (0,2,9),true,(48201/500000)⟩⟩, .regular ⟨.polynomial 11,[52, 39, 48, 44, 12],⟨areaIndex (2,4,9),true,(1511/12500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(1511/12500)⟩, ⟨areaIndex (0,2,9),true,(48201/500000)⟩, ⟨areaIndex (2,7,8),true,(103911/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(2603/25000)⟩, ⟨areaIndex (5,7,8),true,(25703/250000)⟩, ⟨areaIndex (3,5,8),true,(18179/100000)⟩,
   ⟨areaIndex (4,5,7),true,(2128/15625)⟩, ⟨areaIndex (3,5,9),true,(5346/15625)⟩, ⟨areaIndex (3,5,7),true,(99151/500000)⟩,
   ⟨areaIndex (1,2,5),true,(52731/250000)⟩, ⟨areaIndex (3,5,8),false,(508137/1000000)⟩, ⟨areaIndex (0,2,3),true,(416671/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50, 70, 35, 11, 49, 71, 30],⟨areaIndex (2,8,9),true,(25747/250000)⟩⟩, .regular ⟨.polynomial 13,[62, 68, 48, 82, 61, 69, 21],⟨areaIndex (0,3,6),true,(871/5000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 87, 67, 65, 73, 11, 32],⟨areaIndex (1,2,8),true,(64969/500000)⟩⟩, .regular ⟨.polynomial 15,[38, 64, 45, 61, 10, 60, 22],⟨areaIndex (3,5,8),true,(48723/250000)⟩⟩,
   .regular ⟨.polynomial 15,[39, 65, 46, 62, 11, 61, 14],⟨areaIndex (1,4,9),true,(20613/62500)⟩⟩, .regular ⟨.polynomial 16,[1, 85, 70, 64, 76, 61, 35],⟨areaIndex (1,7,8),true,(5419/50000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 59, 44, 61, 46, 60, 22],⟨areaIndex (5,7,9),true,(81947/500000)⟩⟩, .regular ⟨.polynomial 18,[78, 56, 49, 83, 77, 57, 22],⟨areaIndex (0,8,9),true,(85139/500000)⟩⟩,
   .regular ⟨.polynomial 19,[73, 53, 43, 82, 0, 55, 35],⟨areaIndex (3,4,8),true,(70511/500000)⟩⟩, .regular ⟨.polynomial 20,[64, 47, 58, 55, 62, 15, 22],⟨areaIndex (2,4,7),true,(25571/200000)⟩⟩,
   .regular ⟨.polynomial 21,[73, 48, 64, 5, 69, 10, 24],⟨areaIndex (1,2,7),true,(136361/1000000)⟩⟩, .regular ⟨.polynomial 22,[94, 15, 68, 77, 90, 17, 29],⟨areaIndex (0,4,8),true,(53993/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(53993/500000)⟩, ⟨areaIndex (1,2,7),true,(136361/1000000)⟩, ⟨areaIndex (2,4,7),true,(25571/200000)⟩,
   ⟨areaIndex (3,4,8),true,(70511/500000)⟩, ⟨areaIndex (0,8,9),true,(85139/500000)⟩, ⟨areaIndex (5,7,9),true,(81947/500000)⟩,
   ⟨areaIndex (1,7,8),true,(5419/50000)⟩, ⟨areaIndex (1,4,9),true,(20613/62500)⟩, ⟨areaIndex (3,5,8),true,(48723/250000)⟩,
   ⟨areaIndex (1,2,8),true,(64969/500000)⟩, ⟨areaIndex (0,3,6),true,(871/5000)⟩, ⟨areaIndex (2,8,9),true,(25747/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[23, 50, 86, 60, 89, 55, 28],⟨areaIndex (0,7,9),true,(200183/1000000)⟩⟩, .regular ⟨.polynomial 24,[76, 6, 73, 61, 22, 56, 28],⟨areaIndex (1,7,9),true,(146103/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[61, 62, 66, 57, 69, 52, 30],⟨areaIndex (5,7,9),true,(11599/62500)⟩⟩, .regular ⟨.polynomial 26,[90, 18, 69],⟨areaIndex (0,2,3),true,(427791/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[87, 4, 7],⟨areaIndex (0,3,4),true,(42751/125000)⟩⟩, .regular ⟨.polynomial 28,[20, 4, 60],⟨areaIndex (0,3,9),true,(397303/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 77, 72],⟨areaIndex (1,2,3),true,(322361/1000000)⟩⟩, .regular ⟨.polynomial 30,[16, 76, 70],⟨areaIndex (1,2,4),true,(157969/500000)⟩⟩,
   .regular ⟨.polynomial 31,[79, 6, 63],⟨areaIndex (1,3,9),true,(332103/1000000)⟩⟩, .regular ⟨.polynomial 32,[78, 15, 60],⟨areaIndex (1,4,7),true,(14719/50000)⟩⟩,
   .regular ⟨.polynomial 33,[76, 12, 68],⟨areaIndex (2,3,4),true,(62771/200000)⟩⟩, .regular ⟨.polynomial 34,[77, 25, 67],⟨areaIndex (2,3,8),true,(289911/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(289911/1000000)⟩, ⟨areaIndex (2,3,4),true,(62771/200000)⟩, ⟨areaIndex (1,4,7),true,(14719/50000)⟩,
   ⟨areaIndex (1,3,9),true,(332103/1000000)⟩, ⟨areaIndex (1,2,4),true,(157969/500000)⟩, ⟨areaIndex (1,2,3),true,(322361/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(397303/1000000)⟩, ⟨areaIndex (0,3,4),true,(42751/125000)⟩, ⟨areaIndex (0,2,3),true,(427791/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(11599/62500)⟩, ⟨areaIndex (1,7,9),true,(146103/1000000)⟩, ⟨areaIndex (0,7,9),true,(200183/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[74, 23, 59],⟨areaIndex (2,5,9),true,(72247/250000)⟩⟩, .regular ⟨.polynomial 36,[33, 68, 10],⟨areaIndex (3,5,9),true,(238443/500000)⟩⟩,
   .support 37 ⟨areaIndex (0,5,9), areaIndex (0,1,5), areaIndex (1,5,9), (105741/100000)⟩ [90, 59] ⟨areaIndex (1,5,9),true,(23077/50000)⟩, .support 38 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [92, 60] ⟨areaIndex (1,5,8),true,(182403/1000000)⟩,
   .regular ⟨.polynomial 39,[9],⟨areaIndex (1,2,5),true,(322361/1000000)⟩⟩, .regular ⟨.polynomial 40,[76],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[60, 26, 95, 101, 12, 94],⟨areaIndex (0,8,9),true,(7971/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[61, 27, 96, 102, 116, 12, 2],⟨areaIndex (1,2,8),true,(94971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[62, 28, 97, 103, 116, 92],⟨areaIndex (1,3,8),true,(15119/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[63, 29, 98, 104, 113, 92, 89],⟨areaIndex (1,7,8),true,(141479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[64, 30, 99, 105, 112, 13, 7],⟨areaIndex (1,8,9),true,(20861/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[64, 78, 22, 38, 120, 16, 97],⟨areaIndex (1,2,7),true,(15133/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(15133/100000)⟩, ⟨areaIndex (1,8,9),true,(20861/100000)⟩, ⟨areaIndex (1,7,8),true,(141479/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(15119/125000)⟩, ⟨areaIndex (1,2,8),true,(94971/500000)⟩, ⟨areaIndex (0,8,9),true,(7971/40000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(322361/1000000)⟩, ⟨areaIndex (1,5,8),true,(182403/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(23077/50000)⟩, ⟨areaIndex (3,5,9),true,(238443/500000)⟩, ⟨areaIndex (2,5,9),true,(72247/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[63, 71, 5, 101, 19, 83, 81],⟨areaIndex (3,4,8),true,(5571/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[64, 72, 6, 102, 110, 11],⟨areaIndex (3,5,8),true,(112251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[65, 73, 7, 103, 104, 23],⟨areaIndex (5,7,8),true,(132161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[65, 93, 98, 3, 63, 61],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[66, 94, 99, 4, 98, 92, 87],⟨areaIndex (4,5,7),true,(84877/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[64, 4, 98, 8, 122, 39, 109],⟨areaIndex (0,6,8),true,(103483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[2, 3, 8, 14, 104, 17, 90],⟨areaIndex (2,8,9),true,(126457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[60, 78, 8, 15, 21, 2, 81],⟨areaIndex (4,7,8),true,(64919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 6, 94, 20, 129, 128, 126],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[59, 83, 88, 91, 29, 122, 46],⟨areaIndex (0,2,7),true,(23909/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[60, 84, 89, 92, 27, 26, 108],⟨areaIndex (1,2,7),true,(44381/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[61, 85, 90, 93, 102, 99, 22],⟨areaIndex (2,5,7),true,(384067/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(384067/1000000)⟩, ⟨areaIndex (1,2,7),true,(44381/250000)⟩, ⟨areaIndex (0,2,7),true,(23909/100000)⟩,
   ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (4,7,8),true,(64919/500000)⟩, ⟨areaIndex (2,8,9),true,(126457/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(103483/1000000)⟩, ⟨areaIndex (4,5,7),true,(84877/500000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩,
   ⟨areaIndex (5,7,8),true,(132161/1000000)⟩, ⟨areaIndex (3,5,8),true,(112251/500000)⟩, ⟨areaIndex (3,4,8),true,(5571/31250)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.support 41 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (20164/15625)⟩ [114, 81] ⟨areaIndex (1,5,7),true,(251763/500000)⟩, .support 42 ⟨areaIndex (0,5,9), areaIndex (0,1,5), areaIndex (1,5,9), (20164/15625)⟩ [113, 82] ⟨areaIndex (1,5,9),true,(251763/500000)⟩,
   .regular ⟨.polynomial 43,[94, 11],⟨areaIndex (2,3,5),true,(732011/1000000)⟩⟩, .regular ⟨.polynomial 0,[5, 54, 105],⟨areaIndex (0,2,3),true,(43621/100000)⟩⟩,
   .regular ⟨.polynomial 44,[119, 10, 89],⟨areaIndex (0,5,8),true,(289483/1000000)⟩⟩, .regular ⟨.polynomial 45,[6, 112, 107],⟨areaIndex (1,2,3),true,(90881/250000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 111, 105],⟨areaIndex (1,2,4),true,(187971/500000)⟩⟩, .regular ⟨.polynomial 47,[22, 112, 18],⟨areaIndex (1,3,4),true,(12257/31250)⟩⟩,
   .regular ⟨.polynomial 48,[26, 110, 8],⟨areaIndex (3,5,7),false,(429933/1000000)⟩⟩, .regular ⟨.polynomial 49,[107, 14, 92],⟨areaIndex (2,5,9),true,(312457/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[143, 122, 140, 59, 89],⟨areaIndex (0,1,9),true,(94737/1000000)⟩⟩, .regular ⟨.polynomial 51,[62, 6, 130, 125, 89],⟨areaIndex (0,7,8),true,(107577/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(107577/1000000)⟩, ⟨areaIndex (0,1,9),true,(94737/1000000)⟩, ⟨areaIndex (2,5,9),true,(312457/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(429933/1000000)⟩, ⟨areaIndex (1,3,4),true,(12257/31250)⟩, ⟨areaIndex (1,2,4),true,(187971/500000)⟩,
   ⟨areaIndex (1,2,3),true,(90881/250000)⟩, ⟨areaIndex (0,5,8),true,(289483/1000000)⟩, ⟨areaIndex (0,2,3),true,(43621/100000)⟩,
   ⟨areaIndex (2,3,5),true,(732011/1000000)⟩, ⟨areaIndex (1,5,9),true,(251763/500000)⟩, ⟨areaIndex (1,5,7),true,(251763/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 52,[144, 22, 131, 120, 90],⟨areaIndex (1,3,8),true,(63357/500000)⟩⟩, .regular ⟨.polynomial 53,[5, 115, 120, 38, 87],⟨areaIndex (3,4,7),true,(47309/500000)⟩⟩,
   .regular ⟨.polynomial 3,[122, 116, 121, 11, 88],⟨areaIndex (3,5,7),true,(40679/200000)⟩⟩, .regular ⟨.polynomial 6,[136, 98, 10, 37, 90],⟨areaIndex (3,5,8),true,(115091/500000)⟩⟩,
   .regular ⟨.polynomial 7,[130, 99, 11, 49, 91],⟨areaIndex (5,7,8),true,(134371/1000000)⟩⟩, .regular ⟨.polynomial 8,[145, 2, 131, 124, 25],⟨areaIndex (0,3,7),true,(2683/25000)⟩⟩,
   .regular ⟨.polynomial 54,[0, 18, 132, 120, 9],⟨areaIndex (0,2,7),true,(245991/1000000)⟩⟩, .regular ⟨.polynomial 55,[126, 19, 18, 121, 10],⟨areaIndex (1,2,7),true,(191997/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 10, 132, 130, 85],⟨areaIndex (0,2,9),true,(9983/100000)⟩⟩, .regular ⟨.polynomial 13,[13, 136, 116, 150, 129, 137, 89],⟨areaIndex (0,3,6),true,(178467/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[136, 123, 55, 18, 134, 124, 40],⟨areaIndex (0,7,9),true,(231573/1000000)⟩⟩, .regular ⟨.polynomial 20,[20, 109, 13, 9, 124, 30, 84],⟨areaIndex (2,4,7),true,(140589/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(140589/1000000)⟩, ⟨areaIndex (0,7,9),true,(231573/1000000)⟩, ⟨areaIndex (0,3,6),true,(178467/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(9983/100000)⟩, ⟨areaIndex (1,2,7),true,(191997/1000000)⟩, ⟨areaIndex (0,2,7),true,(245991/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(2683/25000)⟩, ⟨areaIndex (5,7,8),true,(134371/1000000)⟩, ⟨areaIndex (3,5,8),true,(115091/500000)⟩,
   ⟨areaIndex (3,5,7),true,(40679/200000)⟩, ⟨areaIndex (3,4,7),true,(47309/500000)⟩, ⟨areaIndex (1,3,8),true,(63357/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[155, 7, 129, 138, 27, 31, 32],⟨areaIndex (0,4,8),true,(30321/250000)⟩⟩, .regular ⟨.polynomial 24,[19, 58, 133, 121, 44, 116, 43],⟨areaIndex (1,7,9),true,(23501/125000)⟩⟩,
   .regular ⟨.polynomial 25,[121, 122, 126, 117, 23, 112, 90],⟨areaIndex (5,7,9),true,(47891/250000)⟩⟩, .regular ⟨.polynomial 26,[8, 9, 129],⟨areaIndex (0,2,3),true,(446311/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[147, 3, 39],⟨areaIndex (0,3,4),true,(98139/250000)⟩⟩, .regular ⟨.polynomial 28,[11, 6, 120],⟨areaIndex (0,3,9),true,(431893/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[5, 18, 34],⟨areaIndex (0,4,7),true,(358699/1000000)⟩⟩, .regular ⟨.polynomial 29,[11, 138, 133],⟨areaIndex (1,2,3),true,(377997/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 137, 43],⟨areaIndex (1,3,4),true,(198993/500000)⟩⟩, .regular ⟨.polynomial 31,[140, 7, 124],⟨areaIndex (1,3,9),true,(46751/125000)⟩⟩,
   .regular ⟨.polynomial 33,[136, 10, 20],⟨areaIndex (2,3,4),true,(328207/1000000)⟩⟩, .regular ⟨.polynomial 59,[21, 126, 121],⟨areaIndex (3,4,9),true,(140309/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(140309/500000)⟩, ⟨areaIndex (2,3,4),true,(328207/1000000)⟩, ⟨areaIndex (1,3,9),true,(46751/125000)⟩,
   ⟨areaIndex (1,3,4),true,(198993/500000)⟩, ⟨areaIndex (1,2,3),true,(377997/1000000)⟩, ⟨areaIndex (0,4,7),true,(358699/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(431893/1000000)⟩, ⟨areaIndex (0,3,4),true,(98139/250000)⟩, ⟨areaIndex (0,2,3),true,(446311/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(47891/250000)⟩, ⟨areaIndex (1,7,9),true,(23501/125000)⟩, ⟨areaIndex (0,4,8),true,(30321/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 36,[21, 127, 9],⟨areaIndex (3,5,9),true,(487959/1000000)⟩⟩, .support 38 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [32, 118] ⟨areaIndex (1,5,8),true,(189257/1000000)⟩,
   .regular ⟨.polynomial 39,[6],⟨areaIndex (1,2,5),true,(377997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[117, 23, 34, 158, 9, 151],⟨areaIndex (0,8,9),true,(26923/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[118, 24, 35, 159, 172, 148],⟨areaIndex (1,3,8),true,(127819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[119, 25, 36, 160, 169, 148, 40],⟨areaIndex (1,7,8),true,(143431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[120, 26, 37, 161, 31, 8, 40],⟨areaIndex (1,8,9),true,(45957/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[118, 126, 3, 38, 14, 138, 7],⟨areaIndex (3,4,8),true,(186361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[119, 127, 4, 39, 165, 7],⟨areaIndex (3,5,8),true,(7307/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[120, 128, 5, 40, 14, 52, 131],⟨areaIndex (4,7,8),true,(69929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[121, 129, 6, 41, 160, 19],⟨areaIndex (5,7,8),true,(68169/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[121, 149, 154, 27, 14, 12],⟨areaIndex (3,4,7),true,(48657/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(48657/500000)⟩, ⟨areaIndex (5,7,8),true,(68169/500000)⟩, ⟨areaIndex (4,7,8),true,(69929/500000)⟩,
   ⟨areaIndex (3,5,8),true,(7307/31250)⟩, ⟨areaIndex (3,4,8),true,(186361/1000000)⟩, ⟨areaIndex (1,8,9),true,(45957/200000)⟩,
   ⟨areaIndex (1,7,8),true,(143431/1000000)⟩, ⟨areaIndex (1,3,8),true,(127819/1000000)⟩, ⟨areaIndex (0,8,9),true,(26923/125000)⟩,
   ⟨areaIndex (1,2,5),true,(377997/1000000)⟩, ⟨areaIndex (1,5,8),true,(189257/1000000)⟩, ⟨areaIndex (3,5,9),true,(487959/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[119, 4, 153, 7, 177, 26, 164],⟨areaIndex (0,6,8),true,(52017/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[118, 140, 23, 156, 52, 168, 9],⟨areaIndex (0,7,8),true,(27557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[58, 3, 8, 12, 160, 40, 146],⟨areaIndex (2,8,9),true,(6549/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[69, 36, 51, 153, 184, 183, 181],⟨areaIndex (0,1,7),true,(25227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[114, 138, 143, 4, 20, 45, 162],⟨areaIndex (1,2,7),true,(99567/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[115, 139, 144, 5, 50, 153, 43],⟨areaIndex (2,5,7),true,(405867/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[146, 7],⟨areaIndex (2,3,5),true,(184047/250000)⟩⟩, .regular ⟨.polynomial 44,[170, 6, 140],⟨areaIndex (0,5,8),true,(145017/500000)⟩⟩,
   .regular ⟨.polynomial 45,[3, 163, 158],⟨areaIndex (1,2,3),true,(192567/500000)⟩⟩, .regular ⟨.polynomial 47,[16, 162, 13],⟨areaIndex (1,3,4),true,(20359/50000)⟩⟩,
   .regular ⟨.polynomial 60,[20, 15, 141],⟨areaIndex (1,5,9),true,(256021/500000)⟩⟩, .regular ⟨.polynomial 61,[161, 35, 11],⟨areaIndex (2,3,4),true,(330903/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(330903/1000000)⟩, ⟨areaIndex (1,5,9),true,(256021/500000)⟩, ⟨areaIndex (1,3,4),true,(20359/50000)⟩,
   ⟨areaIndex (1,2,3),true,(192567/500000)⟩, ⟨areaIndex (0,5,8),true,(145017/500000)⟩, ⟨areaIndex (2,3,5),true,(184047/250000)⟩,
   ⟨areaIndex (2,5,7),true,(405867/1000000)⟩, ⟨areaIndex (1,2,7),true,(99567/500000)⟩, ⟨areaIndex (0,1,7),true,(25227/200000)⟩,
   ⟨areaIndex (2,8,9),true,(6549/50000)⟩, ⟨areaIndex (0,7,8),true,(27557/250000)⟩, ⟨areaIndex (0,6,8),true,(52017/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 48,[78, 162, 6],⟨areaIndex (3,5,7),false,(408133/1000000)⟩⟩, .regular ⟨.polynomial 49,[159, 10, 144],⟨areaIndex (2,5,9),true,(15849/50000)⟩⟩,
   .regular ⟨.polynomial 50,[195, 174, 192, 41, 141],⟨areaIndex (0,1,9),true,(23787/250000)⟩⟩, .regular ⟨.polynomial 62,[6, 9, 24, 165, 81],⟨areaIndex (1,2,7),true,(211099/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[196, 19, 183, 172, 142],⟨areaIndex (1,3,8),true,(8033/62500)⟩⟩, .regular ⟨.polynomial 53,[7, 167, 172, 5, 139],⟨areaIndex (3,4,7),true,(98907/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[174, 168, 173, 11, 140],⟨areaIndex (3,5,7),true,(40791/200000)⟩⟩, .regular ⟨.polynomial 6,[188, 150, 11, 30, 142],⟨areaIndex (3,5,8),true,(23413/100000)⟩⟩,
   .regular ⟨.polynomial 7,[182, 151, 12, 41, 143],⟨areaIndex (5,7,8),true,(68229/500000)⟩⟩, .regular ⟨.polynomial 8,[17, 2, 183, 176, 77],⟨areaIndex (0,3,7),true,(54459/500000)⟩⟩,
   .regular ⟨.polynomial 54,[0, 16, 184, 172, 9],⟨areaIndex (0,2,7),true,(66613/250000)⟩⟩, .regular ⟨.polynomial 10,[8, 9, 183, 181, 136],⟨areaIndex (0,2,9),true,(50211/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(50211/500000)⟩, ⟨areaIndex (0,2,7),true,(66613/250000)⟩, ⟨areaIndex (0,3,7),true,(54459/500000)⟩,
   ⟨areaIndex (5,7,8),true,(68229/500000)⟩, ⟨areaIndex (3,5,8),true,(23413/100000)⟩, ⟨areaIndex (3,5,7),true,(40791/200000)⟩,
   ⟨areaIndex (3,4,7),true,(98907/1000000)⟩, ⟨areaIndex (1,3,8),true,(8033/62500)⟩, ⟨areaIndex (1,2,7),true,(211099/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(23787/250000)⟩, ⟨areaIndex (2,5,9),true,(15849/50000)⟩, ⟨areaIndex (3,5,7),false,(408133/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 13,[14, 187, 167, 201, 180, 188, 140],⟨areaIndex (0,3,6),true,(180567/1000000)⟩⟩, .regular ⟨.polynomial 63,[16, 17, 18, 76, 34, 192, 143],⟨areaIndex (0,2,8),true,(223423/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[188, 175, 47, 46, 186, 176, 92],⟨areaIndex (0,7,9),true,(236583/1000000)⟩⟩, .regular ⟨.polynomial 20,[20, 161, 13, 9, 176, 82, 136],⟨areaIndex (2,4,7),true,(71643/500000)⟩⟩,
   .regular ⟨.polynomial 22,[207, 7, 181, 190, 79, 83, 84],⟨areaIndex (0,4,8),true,(121637/1000000)⟩⟩, .regular ⟨.polynomial 24,[20, 50, 185, 173, 38, 168, 95],⟨areaIndex (1,7,9),true,(200673/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[173, 174, 178, 169, 23, 164, 142],⟨areaIndex (5,7,9),true,(192221/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 9, 181],⟨areaIndex (0,2,3),true,(46837/100000)⟩⟩,
   .regular ⟨.polynomial 27,[199, 3, 36],⟨areaIndex (0,3,4),true,(200499/500000)⟩⟩, .regular ⟨.polynomial 28,[11, 6, 172],⟨areaIndex (0,3,9),true,(438501/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[5, 32, 36],⟨areaIndex (0,4,7),true,(371723/1000000)⟩⟩, .regular ⟨.polynomial 29,[19, 190, 185],⟨areaIndex (1,2,3),true,(397099/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(397099/1000000)⟩, ⟨areaIndex (0,4,7),true,(371723/1000000)⟩, ⟨areaIndex (0,3,9),true,(438501/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(200499/500000)⟩, ⟨areaIndex (0,2,3),true,(46837/100000)⟩, ⟨areaIndex (5,7,9),true,(192221/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(200673/1000000)⟩, ⟨areaIndex (0,4,8),true,(121637/1000000)⟩, ⟨areaIndex (2,4,7),true,(71643/500000)⟩,
   ⟨areaIndex (0,7,9),true,(236583/1000000)⟩, ⟨areaIndex (0,2,8),true,(223423/1000000)⟩, ⟨areaIndex (0,3,6),true,(180567/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 58,[19, 189, 40],⟨areaIndex (1,3,4),true,(407889/1000000)⟩⟩, .regular ⟨.polynomial 31,[192, 7, 176],⟨areaIndex (1,3,9),true,(386673/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[188, 10, 20],⟨areaIndex (2,3,4),true,(335193/1000000)⟩⟩, .regular ⟨.polynomial 59,[21, 178, 173],⟨areaIndex (3,4,9),true,(284907/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 179, 9],⟨areaIndex (3,5,9),true,(61147/125000)⟩⟩, .support 38 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [33, 170] ⟨areaIndex (1,5,8),true,(189617/1000000)⟩,
   .regular ⟨.polynomial 39,[6],⟨areaIndex (1,2,5),true,(397099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[169, 23, 35, 210, 9, 203],⟨areaIndex (0,8,9),true,(27229/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[170, 24, 36, 211, 224, 200],⟨areaIndex (1,3,8),true,(128587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[171, 25, 37, 212, 41, 200, 92],⟨areaIndex (1,7,8),true,(18149/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[172, 26, 38, 213, 31, 8, 35],⟨areaIndex (1,8,9),true,(117633/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[170, 178, 3, 39, 14, 190, 7],⟨areaIndex (3,4,8),true,(11799/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(11799/62500)⟩, ⟨areaIndex (1,8,9),true,(117633/500000)⟩, ⟨areaIndex (1,7,8),true,(18149/125000)⟩,
   ⟨areaIndex (1,3,8),true,(128587/1000000)⟩, ⟨areaIndex (0,8,9),true,(27229/125000)⟩, ⟨areaIndex (1,2,5),true,(397099/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(189617/1000000)⟩, ⟨areaIndex (3,5,9),true,(61147/125000)⟩, ⟨areaIndex (3,4,9),true,(284907/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(335193/1000000)⟩, ⟨areaIndex (1,3,9),true,(386673/1000000)⟩, ⟨areaIndex (1,3,4),true,(407889/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[171, 179, 4, 40, 13, 103, 182],⟨areaIndex (4,7,8),true,(141447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[172, 180, 5, 41, 211, 18],⟨areaIndex (5,7,8),true,(68337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[172, 200, 205, 34, 101, 24, 217],⟨areaIndex (0,7,8),true,(1743/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[173, 201, 206, 35, 14, 12],⟨areaIndex (3,4,7),true,(99577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[171, 4, 205, 7, 229, 27, 216],⟨areaIndex (0,6,8),true,(20861/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[109, 3, 7, 11, 211, 39, 197],⟨areaIndex (2,8,9),true,(132239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[120, 35, 48, 204, 235, 234, 232],⟨areaIndex (0,1,7),true,(8001/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[121, 36, 49, 205, 19, 12],⟨areaIndex (1,2,7),true,(218411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[122, 37, 50, 206, 177, 175, 210],⟨areaIndex (1,4,7),false,(316969/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[167, 191, 196, 5, 50, 205, 43],⟨areaIndex (2,5,7),true,(10237/25000)⟩⟩,
   .regular ⟨.polynomial 43,[198, 8],⟨areaIndex (2,3,5),true,(184131/250000)⟩⟩, .regular ⟨.polynomial 44,[222, 6, 192],⟨areaIndex (0,5,8),true,(58061/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(58061/200000)⟩, ⟨areaIndex (2,3,5),true,(184131/250000)⟩, ⟨areaIndex (2,5,7),true,(10237/25000)⟩,
   ⟨areaIndex (1,4,7),false,(316969/500000)⟩, ⟨areaIndex (1,2,7),true,(218411/1000000)⟩, ⟨areaIndex (0,1,7),true,(8001/62500)⟩,
   ⟨areaIndex (2,8,9),true,(132239/1000000)⟩, ⟨areaIndex (0,6,8),true,(20861/200000)⟩, ⟨areaIndex (3,4,7),true,(99577/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(1743/15625)⟩, ⟨areaIndex (5,7,8),true,(68337/500000)⟩, ⟨areaIndex (4,7,8),true,(141447/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 45,[4, 215, 210],⟨areaIndex (1,2,3),true,(404411/1000000)⟩⟩, .regular ⟨.polynomial 47,[16, 214, 13],⟨areaIndex (1,3,4),true,(410371/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[20, 15, 193],⟨areaIndex (1,5,9),true,(517883/1000000)⟩⟩, .regular ⟨.polynomial 61,[213, 35, 11],⟨areaIndex (2,3,4),true,(335863/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[130, 214, 6],⟨areaIndex (3,5,7),false,(10113/25000)⟩⟩, .regular ⟨.polynomial 49,[211, 11, 196],⟨areaIndex (2,5,9),true,(318239/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[247, 226, 244, 42, 193],⟨areaIndex (0,1,9),true,(95219/1000000)⟩⟩, .regular ⟨.polynomial 62,[6, 9, 24, 217, 133],⟨areaIndex (1,2,7),true,(111647/500000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 218, 223, 4, 190],⟨areaIndex (3,4,7),true,(99999/1000000)⟩⟩, .regular ⟨.polynomial 3,[225, 219, 224, 10, 191],⟨areaIndex (3,5,7),true,(51/250)⟩⟩,
   .regular ⟨.polynomial 6,[239, 201, 10, 29, 193],⟨areaIndex (3,5,8),true,(234681/1000000)⟩⟩, .regular ⟨.polynomial 7,[233, 202, 11, 40, 194],⟨areaIndex (5,7,8),true,(68367/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(68367/500000)⟩, ⟨areaIndex (3,5,8),true,(234681/1000000)⟩, ⟨areaIndex (3,5,7),true,(51/250)⟩,
   ⟨areaIndex (3,4,7),true,(99999/1000000)⟩, ⟨areaIndex (1,2,7),true,(111647/500000)⟩, ⟨areaIndex (0,1,9),true,(95219/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(318239/1000000)⟩, ⟨areaIndex (3,5,7),false,(10113/25000)⟩, ⟨areaIndex (2,3,4),true,(335863/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(517883/1000000)⟩, ⟨areaIndex (1,3,4),true,(410371/1000000)⟩, ⟨areaIndex (1,2,3),true,(404411/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 8,[17, 2, 234, 227, 128],⟨areaIndex (0,3,7),true,(27347/250000)⟩⟩, .regular ⟨.polynomial 54,[0, 15, 235, 223, 8],⟨areaIndex (0,2,7),true,(270281/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[7, 8, 234, 232, 187],⟨areaIndex (0,2,9),true,(100573/1000000)⟩⟩, .regular ⟨.polynomial 63,[14, 15, 16, 126, 32, 242, 193],⟨areaIndex (0,2,8),true,(231009/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[238, 225, 45, 44, 236, 226, 142],⟨areaIndex (0,7,9),true,(241581/1000000)⟩⟩, .regular ⟨.polynomial 20,[18, 211, 11, 8, 226, 132, 186],⟨areaIndex (2,4,7),true,(14391/100000)⟩⟩,
   .regular ⟨.polynomial 22,[257, 6, 231, 240, 129, 133, 134],⟨areaIndex (0,4,8),true,(30421/250000)⟩⟩, .regular ⟨.polynomial 64,[259, 210, 246, 16, 130, 38, 202],⟨areaIndex (1,3,8),true,(25793/200000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 49, 236, 224, 37, 219, 146],⟨areaIndex (1,7,9),true,(51749/250000)⟩⟩, .regular ⟨.polynomial 25,[224, 225, 229, 220, 22, 215, 193],⟨areaIndex (5,7,9),true,(96137/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 9, 232],⟨areaIndex (0,2,3),true,(472669/1000000)⟩⟩, .regular ⟨.polynomial 27,[250, 4, 35],⟨areaIndex (0,3,4),true,(100867/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(100867/250000)⟩, ⟨areaIndex (0,2,3),true,(472669/1000000)⟩, ⟨areaIndex (5,7,9),true,(96137/500000)⟩,
   ⟨areaIndex (1,7,9),true,(51749/250000)⟩, ⟨areaIndex (1,3,8),true,(25793/200000)⟩, ⟨areaIndex (0,4,8),true,(30421/250000)⟩,
   ⟨areaIndex (2,4,7),true,(14391/100000)⟩, ⟨areaIndex (0,7,9),true,(241581/1000000)⟩, ⟨areaIndex (0,2,8),true,(231009/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(100573/1000000)⟩, ⟨areaIndex (0,2,7),true,(270281/1000000)⟩, ⟨areaIndex (0,3,7),true,(27347/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[11, 7, 223],⟨areaIndex (0,3,9),true,(443969/1000000)⟩⟩, .regular ⟨.polynomial 57,[6, 34, 36],⟨areaIndex (0,4,7),true,(374683/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 241, 236],⟨areaIndex (1,2,3),true,(204647/500000)⟩⟩, .regular ⟨.polynomial 58,[7, 240, 39],⟨areaIndex (1,3,4),true,(410749/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[243, 7, 227],⟨areaIndex (1,3,9),true,(98249/250000)⟩⟩, .regular ⟨.polynomial 33,[239, 11, 20],⟨areaIndex (2,3,4),true,(336909/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[21, 229, 224],⟨areaIndex (3,4,9),true,(285999/1000000)⟩⟩, .regular ⟨.polynomial 36,[21, 230, 9],⟨areaIndex (3,5,9),true,(244637/500000)⟩⟩,
   .support 38 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [32, 221] ⟨areaIndex (1,5,8),true,(94897/500000)⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (1,2,5),true,(204647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[220, 23, 34, 261, 9, 254],⟨areaIndex (0,8,9),true,(21977/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[221, 24, 35, 262, 40, 250, 142],⟨areaIndex (1,7,8),true,(29143/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(29143/200000)⟩, ⟨areaIndex (0,8,9),true,(21977/100000)⟩, ⟨areaIndex (1,2,5),true,(204647/500000)⟩,
   ⟨areaIndex (1,5,8),true,(94897/500000)⟩, ⟨areaIndex (3,5,9),true,(244637/500000)⟩, ⟨areaIndex (3,4,9),true,(285999/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(336909/1000000)⟩, ⟨areaIndex (1,3,9),true,(98249/250000)⟩, ⟨areaIndex (1,3,4),true,(410749/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(204647/500000)⟩, ⟨areaIndex (0,4,7),true,(374683/1000000)⟩, ⟨areaIndex (0,3,9),true,(443969/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[222, 25, 36, 263, 29, 7, 33],⟨areaIndex (1,8,9),true,(119049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[221, 234, 260, 261, 11, 259],⟨areaIndex (0,6,7),true,(170491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[221, 229, 3, 38, 14, 241, 7],⟨areaIndex (3,4,8),true,(23683/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[222, 230, 4, 39, 13, 154, 233],⟨areaIndex (4,7,8),true,(141929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[223, 231, 5, 40, 262, 18],⟨areaIndex (5,7,8),true,(136751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[223, 251, 256, 33, 152, 25, 268],⟨areaIndex (0,7,8),true,(112569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[224, 252, 257, 34, 14, 12],⟨areaIndex (3,4,7),true,(10019/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[46, 3, 7, 256, 280, 267, 5],⟨areaIndex (0,6,8),true,(6523/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[160, 3, 8, 11, 262, 38, 248],⟨areaIndex (2,8,9),true,(132601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[171, 35, 47, 255, 286, 285, 283],⟨areaIndex (0,1,7),true,(16041/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[172, 36, 48, 256, 19, 12],⟨areaIndex (1,2,7),true,(226749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[173, 37, 49, 257, 228, 226, 261],⟨areaIndex (1,4,7),false,(633717/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(633717/1000000)⟩, ⟨areaIndex (1,2,7),true,(226749/1000000)⟩, ⟨areaIndex (0,1,7),true,(16041/125000)⟩,
   ⟨areaIndex (2,8,9),true,(132601/1000000)⟩, ⟨areaIndex (0,6,8),true,(6523/62500)⟩, ⟨areaIndex (3,4,7),true,(10019/100000)⟩,
   ⟨areaIndex (0,7,8),true,(112569/1000000)⟩, ⟨areaIndex (5,7,8),true,(136751/1000000)⟩, ⟨areaIndex (4,7,8),true,(141929/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(23683/125000)⟩, ⟨areaIndex (0,6,7),true,(170491/1000000)⟩, ⟨areaIndex (1,8,9),true,(119049/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[218, 242, 247, 5, 49, 256, 42],⟨areaIndex (2,5,7),true,(102583/250000)⟩⟩, .regular ⟨.polynomial 43,[249, 8],⟨areaIndex (2,3,5),true,(736601/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[273, 6, 243],⟨areaIndex (0,5,8),true,(4537/15625)⟩⟩, .regular ⟨.polynomial 45,[4, 266, 261],⟨areaIndex (1,2,3),true,(412749/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[32, 265, 13],⟨areaIndex (1,3,4),true,(411429/1000000)⟩⟩, .regular ⟨.polynomial 60,[20, 16, 244],⟨areaIndex (1,5,9),true,(130223/250000)⟩⟩,
   .regular ⟨.polynomial 61,[264, 36, 11],⟨areaIndex (2,3,4),true,(3371/10000)⟩⟩, .regular ⟨.polynomial 48,[181, 265, 6],⟨areaIndex (3,5,7),false,(100917/250000)⟩⟩,
   .regular ⟨.polynomial 49,[262, 11, 247],⟨areaIndex (2,5,9),true,(318601/1000000)⟩⟩, .regular ⟨.polynomial 50,[298, 277, 295, 42, 244],⟨areaIndex (0,1,9),true,(95237/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[6, 9, 24, 268, 184],⟨areaIndex (1,2,7),true,(228697/1000000)⟩⟩, .regular ⟨.polynomial 53,[6, 269, 274, 4, 241],⟨areaIndex (3,4,7),true,(100307/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(100307/1000000)⟩, ⟨areaIndex (1,2,7),true,(228697/1000000)⟩, ⟨areaIndex (0,1,9),true,(95237/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(318601/1000000)⟩, ⟨areaIndex (3,5,7),false,(100917/250000)⟩, ⟨areaIndex (2,3,4),true,(3371/10000)⟩,
   ⟨areaIndex (1,5,9),true,(130223/250000)⟩, ⟨areaIndex (1,3,4),true,(411429/1000000)⟩, ⟨areaIndex (1,2,3),true,(412749/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(4537/15625)⟩, ⟨areaIndex (2,3,5),true,(736601/1000000)⟩, ⟨areaIndex (2,5,7),true,(102583/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 3,[276, 270, 275, 10, 242],⟨areaIndex (3,5,7),true,(20401/100000)⟩⟩, .regular ⟨.polynomial 6,[290, 252, 10, 29, 244],⟨areaIndex (3,5,8),true,(234749/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[284, 253, 11, 40, 245],⟨areaIndex (5,7,8),true,(27353/200000)⟩⟩, .regular ⟨.polynomial 8,[17, 2, 285, 278, 179],⟨areaIndex (0,3,7),true,(54733/500000)⟩⟩,
   .regular ⟨.polynomial 54,[0, 15, 286, 274, 8],⟨areaIndex (0,2,7),true,(271161/1000000)⟩⟩, .regular ⟨.polynomial 10,[7, 8, 285, 283, 238],⟨areaIndex (0,2,9),true,(12577/125000)⟩⟩,
   .regular ⟨.polynomial 63,[14, 15, 16, 177, 32, 293, 244],⟨areaIndex (0,2,8),true,(234633/1000000)⟩⟩, .regular ⟨.polynomial 56,[289, 276, 45, 44, 287, 277, 193],⟨areaIndex (0,7,9),true,(6063/25000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 262, 11, 8, 277, 183, 237],⟨areaIndex (2,4,7),true,(28817/200000)⟩⟩, .regular ⟨.polynomial 22,[308, 6, 282, 291, 180, 184, 185],⟨areaIndex (0,4,8),true,(121689/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[311, 8, 18, 19, 310, 276, 258],⟨areaIndex (1,5,8),true,(191081/1000000)⟩⟩, .regular ⟨.polynomial 64,[311, 262, 298, 17, 182, 39, 254],⟨areaIndex (1,3,8),true,(64647/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(64647/500000)⟩, ⟨areaIndex (1,5,8),true,(191081/1000000)⟩, ⟨areaIndex (0,4,8),true,(121689/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(28817/200000)⟩, ⟨areaIndex (0,7,9),true,(6063/25000)⟩, ⟨areaIndex (0,2,8),true,(234633/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(12577/125000)⟩, ⟨areaIndex (0,2,7),true,(271161/1000000)⟩, ⟨areaIndex (0,3,7),true,(54733/500000)⟩,
   ⟨areaIndex (5,7,8),true,(27353/200000)⟩, ⟨areaIndex (3,5,8),true,(234749/1000000)⟩, ⟨areaIndex (3,5,7),true,(20401/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 24,[20, 50, 288, 276, 38, 271, 198],⟨areaIndex (1,7,9),true,(105019/500000)⟩⟩, .regular ⟨.polynomial 25,[276, 277, 281, 272, 23, 267, 245],⟨areaIndex (5,7,9),true,(96143/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 10, 284],⟨areaIndex (0,2,3),true,(473627/1000000)⟩⟩, .regular ⟨.polynomial 27,[302, 5, 36],⟨areaIndex (0,3,4),true,(404153/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 8, 275],⟨areaIndex (0,3,9),true,(222493/500000)⟩⟩, .regular ⟨.polynomial 57,[7, 35, 37],⟨areaIndex (0,4,7),true,(376187/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 293, 288],⟨areaIndex (1,2,3),true,(414697/1000000)⟩⟩, .regular ⟨.polynomial 58,[7, 292, 40],⟨areaIndex (1,3,4),true,(205879/500000)⟩⟩,
   .regular ⟨.polynomial 31,[295, 7, 279],⟨areaIndex (1,3,9),true,(198019/500000)⟩⟩, .regular ⟨.polynomial 66,[10, 44, 272],⟨areaIndex (1,5,9),true,(522179/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[292, 13, 22],⟨areaIndex (2,3,4),true,(21087/62500)⟩⟩, .regular ⟨.polynomial 59,[23, 282, 277],⟨areaIndex (3,4,9),true,(286307/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(286307/1000000)⟩, ⟨areaIndex (2,3,4),true,(21087/62500)⟩, ⟨areaIndex (1,5,9),true,(522179/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(198019/500000)⟩, ⟨areaIndex (1,3,4),true,(205879/500000)⟩, ⟨areaIndex (1,2,3),true,(414697/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(376187/1000000)⟩, ⟨areaIndex (0,3,9),true,(222493/500000)⟩, ⟨areaIndex (0,3,4),true,(404153/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(473627/1000000)⟩, ⟨areaIndex (5,7,9),true,(96143/500000)⟩, ⟨areaIndex (1,7,9),true,(105019/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 36,[23, 283, 10],⟨areaIndex (3,5,9),true,(30581/62500)⟩⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (1,2,5),true,(414697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[272, 24, 35, 313, 9, 306],⟨areaIndex (0,8,9),true,(110069/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[273, 25, 36, 314, 41, 302, 194],⟨areaIndex (1,7,8),true,(145801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[274, 26, 37, 315, 30, 7, 6],⟨areaIndex (1,8,9),true,(239587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[273, 286, 312, 313, 11, 311],⟨areaIndex (0,6,7),true,(170731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[273, 281, 3, 39, 14, 293, 6],⟨areaIndex (3,4,8),true,(47413/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[274, 282, 4, 40, 13, 206, 285],⟨areaIndex (4,7,8),true,(3553/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[275, 283, 5, 41, 314, 18],⟨areaIndex (5,7,8),true,(136769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[275, 303, 308, 34, 204, 26, 320],⟨areaIndex (0,7,8),true,(56527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[276, 304, 309, 35, 14, 11],⟨areaIndex (3,4,7),true,(10039/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[47, 3, 7, 308, 332, 319, 5],⟨areaIndex (0,6,8),true,(104407/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(104407/1000000)⟩, ⟨areaIndex (3,4,7),true,(10039/100000)⟩, ⟨areaIndex (0,7,8),true,(56527/500000)⟩,
   ⟨areaIndex (5,7,8),true,(136769/1000000)⟩, ⟨areaIndex (4,7,8),true,(3553/25000)⟩, ⟨areaIndex (3,4,8),true,(47413/250000)⟩,
   ⟨areaIndex (0,6,7),true,(170731/1000000)⟩, ⟨areaIndex (1,8,9),true,(239587/1000000)⟩, ⟨areaIndex (1,7,8),true,(145801/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(110069/500000)⟩, ⟨areaIndex (1,2,5),true,(414697/1000000)⟩, ⟨areaIndex (3,5,9),true,(30581/62500)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[212, 3, 8, 25, 314, 39, 300],⟨areaIndex (2,8,9),true,(8293/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[223, 36, 48, 307, 338, 337, 335],⟨areaIndex (0,1,7),true,(128401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[224, 37, 49, 308, 19, 12],⟨areaIndex (1,2,7),true,(57533/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[225, 38, 50, 309, 280, 278, 313],⟨areaIndex (1,4,7),false,(126733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[270, 294, 299, 5, 50, 308, 43],⟨areaIndex (2,5,7),true,(410573/1000000)⟩⟩, .regular ⟨.polynomial 43,[301, 8],⟨areaIndex (2,3,5),true,(736619/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[32, 8, 10],⟨areaIndex (0,4,7),true,(376863/1000000)⟩⟩, .regular ⟨.polynomial 44,[326, 7, 296],⟨areaIndex (0,5,8),true,(290407/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 319, 314],⟨areaIndex (1,2,3),true,(104033/250000)⟩⟩, .regular ⟨.polynomial 47,[33, 318, 14],⟨areaIndex (1,3,4),true,(205973/500000)⟩⟩,
   .regular ⟨.polynomial 60,[35, 17, 297],⟨areaIndex (1,5,9),true,(130917/250000)⟩⟩, .regular ⟨.polynomial 61,[317, 38, 12],⟨areaIndex (2,3,4),true,(13499/40000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(13499/40000)⟩, ⟨areaIndex (1,5,9),true,(130917/250000)⟩, ⟨areaIndex (1,3,4),true,(205973/500000)⟩,
   ⟨areaIndex (1,2,3),true,(104033/250000)⟩, ⟨areaIndex (0,5,8),true,(290407/1000000)⟩, ⟨areaIndex (0,4,7),true,(376863/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(736619/1000000)⟩, ⟨areaIndex (2,5,7),true,(410573/1000000)⟩, ⟨areaIndex (1,4,7),false,(126733/200000)⟩,
   ⟨areaIndex (1,2,7),true,(57533/250000)⟩, ⟨areaIndex (0,1,7),true,(128401/1000000)⟩, ⟨areaIndex (2,8,9),true,(8293/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 48,[234, 318, 7],⟨areaIndex (3,5,7),false,(403427/1000000)⟩⟩, .regular ⟨.polynomial 49,[315, 12, 300],⟨areaIndex (2,5,9),true,(9959/31250)⟩⟩,
   .regular ⟨.polynomial 50,[351, 330, 348, 44, 297],⟨areaIndex (0,1,9),true,(47621/500000)⟩⟩, .regular ⟨.polynomial 68,[335, 333, 8, 334, 295],⟨areaIndex (0,6,7),true,(170839/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 11, 26, 322, 238],⟨areaIndex (1,2,7),true,(57723/250000)⟩⟩, .regular ⟨.polynomial 53,[7, 323, 328, 5, 295],⟨areaIndex (3,4,7),true,(50213/500000)⟩⟩,
   .regular ⟨.polynomial 3,[330, 324, 329, 12, 296],⟨areaIndex (3,5,7),true,(204013/1000000)⟩⟩, .regular ⟨.polynomial 6,[344, 306, 11, 30, 298],⟨areaIndex (3,5,8),true,(117389/500000)⟩⟩,
   .regular ⟨.polynomial 7,[338, 307, 12, 42, 299],⟨areaIndex (5,7,8),true,(136777/1000000)⟩⟩, .regular ⟨.polynomial 8,[19, 2, 339, 332, 233],⟨areaIndex (0,3,7),true,(21897/200000)⟩⟩,
   .regular ⟨.polynomial 54,[0, 17, 340, 328, 9],⟨areaIndex (0,2,7),true,(16963/62500)⟩⟩, .regular ⟨.polynomial 10,[8, 9, 339, 337, 292],⟨areaIndex (0,2,9),true,(50313/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(50313/500000)⟩, ⟨areaIndex (0,2,7),true,(16963/62500)⟩, ⟨areaIndex (0,3,7),true,(21897/200000)⟩,
   ⟨areaIndex (5,7,8),true,(136777/1000000)⟩, ⟨areaIndex (3,5,8),true,(117389/500000)⟩, ⟨areaIndex (3,5,7),true,(204013/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(50213/500000)⟩, ⟨areaIndex (1,2,7),true,(57723/250000)⟩, ⟨areaIndex (0,6,7),true,(170839/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(47621/500000)⟩, ⟨areaIndex (2,5,9),true,(9959/31250)⟩, ⟨areaIndex (3,5,7),false,(403427/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 63,[15, 16, 18, 231, 34, 347, 298],⟨areaIndex (0,2,8),true,(236151/1000000)⟩⟩, .regular ⟨.polynomial 56,[343, 330, 47, 46, 341, 331, 247],⟨areaIndex (0,7,9),true,(242729/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 316, 12, 8, 331, 237, 291],⟨areaIndex (2,4,7),true,(28829/200000)⟩⟩, .regular ⟨.polynomial 22,[362, 6, 336, 345, 234, 238, 239],⟨areaIndex (0,4,8),true,(121691/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[365, 8, 19, 20, 364, 330, 312],⟨areaIndex (1,5,8),true,(38459/200000)⟩⟩, .regular ⟨.polynomial 64,[365, 316, 352, 18, 236, 40, 308],⟨areaIndex (1,3,8),true,(12959/100000)⟩⟩,
   .regular ⟨.polynomial 24,[21, 52, 342, 330, 40, 325, 252],⟨areaIndex (1,7,9),true,(42263/200000)⟩⟩, .regular ⟨.polynomial 25,[330, 331, 335, 326, 25, 321, 299],⟨areaIndex (5,7,9),true,(192289/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 10, 338],⟨areaIndex (0,2,3),true,(473893/1000000)⟩⟩, .regular ⟨.polynomial 27,[356, 5, 38],⟨areaIndex (0,3,4),true,(404343/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 8, 329],⟨areaIndex (0,3,9),true,(222607/500000)⟩⟩, .regular ⟨.polynomial 57,[7, 37, 39],⟨areaIndex (0,4,7),true,(75373/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(75373/200000)⟩, ⟨areaIndex (0,3,9),true,(222607/500000)⟩, ⟨areaIndex (0,3,4),true,(404343/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(473893/1000000)⟩, ⟨areaIndex (5,7,9),true,(192289/1000000)⟩, ⟨areaIndex (1,7,9),true,(42263/200000)⟩,
   ⟨areaIndex (1,3,8),true,(12959/100000)⟩, ⟨areaIndex (1,5,8),true,(38459/200000)⟩, ⟨areaIndex (0,4,8),true,(121691/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(28829/200000)⟩, ⟨areaIndex (0,7,9),true,(242729/1000000)⟩, ⟨areaIndex (0,2,8),true,(236151/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 29,[19, 347, 342],⟨areaIndex (1,2,3),true,(104223/250000)⟩⟩, .regular ⟨.polynomial 58,[7, 346, 42],⟨areaIndex (1,3,4),true,(206121/500000)⟩⟩,
   .regular ⟨.polynomial 31,[349, 7, 333],⟨areaIndex (1,3,9),true,(79463/200000)⟩⟩, .regular ⟨.polynomial 66,[10, 46, 326],⟨areaIndex (1,5,9),true,(262441/500000)⟩⟩,
   .regular ⟨.polynomial 33,[346, 13, 22],⟨areaIndex (2,3,4),true,(337571/1000000)⟩⟩, .regular ⟨.polynomial 59,[23, 336, 331],⟨areaIndex (3,4,9),true,(143213/500000)⟩⟩,
   .regular ⟨.polynomial 36,[23, 337, 10],⟨areaIndex (3,5,9),true,(244651/500000)⟩⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (1,2,5),true,(104223/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[326, 24, 36, 367, 9, 360],⟨areaIndex (0,8,9),true,(220233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[327, 25, 37, 368, 43, 356, 248],⟨areaIndex (1,7,8),true,(145821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[328, 26, 38, 369, 31, 7, 6],⟨areaIndex (1,8,9),true,(240311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[326, 334, 2, 39, 13, 346, 5],⟨areaIndex (3,4,8),true,(4743/25000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(4743/25000)⟩, ⟨areaIndex (1,8,9),true,(240311/1000000)⟩, ⟨areaIndex (1,7,8),true,(145821/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(220233/1000000)⟩, ⟨areaIndex (1,2,5),true,(104223/250000)⟩, ⟨areaIndex (3,5,9),true,(244651/500000)⟩,
   ⟨areaIndex (3,4,9),true,(143213/500000)⟩, ⟨areaIndex (2,3,4),true,(337571/1000000)⟩, ⟨areaIndex (1,5,9),true,(262441/500000)⟩,
   ⟨areaIndex (1,3,9),true,(79463/200000)⟩, ⟨areaIndex (1,3,4),true,(206121/500000)⟩, ⟨areaIndex (1,2,3),true,(104223/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[327, 335, 3, 40, 12, 259, 338],⟨areaIndex (4,7,8),true,(711/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[328, 336, 4, 41, 367, 17],⟨areaIndex (5,7,8),true,(68389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[328, 356, 361, 33, 257, 25, 373],⟨areaIndex (0,7,8),true,(56629/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[329, 357, 362, 34, 13, 10],⟨areaIndex (3,4,7),true,(100479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[48, 3, 6, 361, 385, 372, 36],⟨areaIndex (0,6,8),true,(13053/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[265, 3, 7, 24, 367, 39, 353],⟨areaIndex (2,8,9),true,(132709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[276, 35, 49, 360, 391, 390, 388],⟨areaIndex (0,1,7),true,(64211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[277, 36, 50, 361, 18, 11],⟨areaIndex (1,2,7),true,(231461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[278, 37, 51, 362, 333, 331, 366],⟨areaIndex (1,4,7),false,(12673/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[323, 347, 352, 5, 51, 361, 43],⟨areaIndex (2,5,7),true,(410631/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[354, 8],⟨areaIndex (2,3,5),true,(184157/250000)⟩⟩, .regular ⟨.polynomial 44,[378, 6, 348],⟨areaIndex (0,5,8),true,(36303/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(36303/125000)⟩, ⟨areaIndex (2,3,5),true,(184157/250000)⟩, ⟨areaIndex (2,5,7),true,(410631/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(12673/20000)⟩, ⟨areaIndex (1,2,7),true,(231461/1000000)⟩, ⟨areaIndex (0,1,7),true,(64211/500000)⟩,
   ⟨areaIndex (2,8,9),true,(132709/1000000)⟩, ⟨areaIndex (0,6,8),true,(13053/125000)⟩, ⟨areaIndex (3,4,7),true,(100479/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(56629/500000)⟩, ⟨areaIndex (5,7,8),true,(68389/500000)⟩, ⟨areaIndex (4,7,8),true,(711/5000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 45,[4, 371, 366],⟨areaIndex (1,2,3),true,(417461/1000000)⟩⟩, .regular ⟨.polynomial 47,[31, 370, 13],⟨areaIndex (1,3,4),true,(41231/100000)⟩⟩,
   .regular ⟨.polynomial 60,[33, 15, 349],⟨areaIndex (1,5,9),true,(262803/500000)⟩⟩, .regular ⟨.polynomial 61,[369, 36, 11],⟨areaIndex (2,3,4),true,(42203/125000)⟩⟩,
   .regular ⟨.polynomial 48,[286, 370, 6],⟨areaIndex (3,5,7),false,(403369/1000000)⟩⟩, .regular ⟨.polynomial 49,[367, 11, 352],⟨areaIndex (2,5,9),true,(318709/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[403, 382, 400, 42, 349],⟨areaIndex (0,1,9),true,(95243/1000000)⟩⟩, .regular ⟨.polynomial 62,[6, 9, 23, 373, 289],⟨areaIndex (1,2,7),true,(46349/200000)⟩⟩,
   .regular ⟨.polynomial 53,[6, 374, 379, 4, 346],⟨areaIndex (3,4,7),true,(20099/200000)⟩⟩, .regular ⟨.polynomial 3,[381, 375, 380, 10, 347],⟨areaIndex (3,5,7),true,(102007/500000)⟩⟩,
   .regular ⟨.polynomial 6,[395, 357, 10, 27, 349],⟨areaIndex (3,5,8),true,(234789/1000000)⟩⟩, .regular ⟨.polynomial 7,[389, 358, 11, 39, 350],⟨areaIndex (5,7,8),true,(68391/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(68391/500000)⟩, ⟨areaIndex (3,5,8),true,(234789/1000000)⟩, ⟨areaIndex (3,5,7),true,(102007/500000)⟩,
   ⟨areaIndex (3,4,7),true,(20099/200000)⟩, ⟨areaIndex (1,2,7),true,(46349/200000)⟩, ⟨areaIndex (0,1,9),true,(95243/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(318709/1000000)⟩, ⟨areaIndex (3,5,7),false,(403369/1000000)⟩, ⟨areaIndex (2,3,4),true,(42203/125000)⟩,
   ⟨areaIndex (1,5,9),true,(262803/500000)⟩, ⟨areaIndex (1,3,4),true,(41231/100000)⟩, ⟨areaIndex (1,2,3),true,(417461/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 8,[17, 2, 390, 383, 284],⟨areaIndex (0,3,7),true,(10949/100000)⟩⟩, .regular ⟨.polynomial 54,[0, 15, 391, 379, 8],⟨areaIndex (0,2,7),true,(67867/250000)⟩⟩,
   .regular ⟨.polynomial 63,[13, 14, 15, 281, 30, 397, 348],⟨areaIndex (0,2,8),true,(47351/200000)⟩⟩, .regular ⟨.polynomial 56,[393, 380, 43, 42, 391, 381, 297],⟨areaIndex (0,7,9),true,(242787/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[17, 366, 10, 7, 381, 287, 341],⟨areaIndex (2,4,7),true,(9011/62500)⟩⟩, .regular ⟨.polynomial 22,[412, 5, 386, 395, 284, 288, 289],⟨areaIndex (0,4,8),true,(30423/250000)⟩⟩,
   .regular ⟨.polynomial 65,[415, 7, 17, 18, 414, 380, 362],⟨areaIndex (1,5,8),true,(192773/1000000)⟩⟩, .regular ⟨.polynomial 64,[415, 366, 402, 16, 286, 36, 358],⟨areaIndex (1,3,8),true,(32449/250000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 48, 392, 380, 36, 375, 302],⟨areaIndex (1,7,9),true,(211823/1000000)⟩⟩, .regular ⟨.polynomial 25,[380, 381, 385, 376, 22, 371, 349],⟨areaIndex (5,7,9),true,(19229/100000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 9, 388],⟨areaIndex (0,2,3),true,(236979/500000)⟩⟩, .regular ⟨.polynomial 27,[406, 5, 35],⟨areaIndex (0,3,4),true,(101103/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(101103/250000)⟩, ⟨areaIndex (0,2,3),true,(236979/500000)⟩, ⟨areaIndex (5,7,9),true,(19229/100000)⟩,
   ⟨areaIndex (1,7,9),true,(211823/1000000)⟩, ⟨areaIndex (1,3,8),true,(32449/250000)⟩, ⟨areaIndex (1,5,8),true,(192773/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(30423/250000)⟩, ⟨areaIndex (2,4,7),true,(9011/62500)⟩, ⟨areaIndex (0,7,9),true,(242787/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(47351/200000)⟩, ⟨areaIndex (0,2,7),true,(67867/250000)⟩, ⟨areaIndex (0,3,7),true,(10949/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 28,[11, 8, 379],⟨areaIndex (0,3,9),true,(445277/1000000)⟩⟩, .regular ⟨.polynomial 57,[7, 34, 36],⟨areaIndex (0,4,7),true,(7543/20000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 397, 392],⟨areaIndex (1,2,3),true,(83549/200000)⟩⟩, .regular ⟨.polynomial 58,[7, 396, 39],⟨areaIndex (1,3,4),true,(103129/250000)⟩⟩,
   .regular ⟨.polynomial 31,[399, 7, 383],⟨areaIndex (1,3,9),true,(397823/1000000)⟩⟩, .regular ⟨.polynomial 66,[10, 42, 376],⟨areaIndex (1,5,9),true,(131521/250000)⟩⟩,
   .regular ⟨.polynomial 33,[396, 13, 21],⟨areaIndex (2,3,4),true,(337671/1000000)⟩⟩, .regular ⟨.polynomial 59,[22, 386, 381],⟨areaIndex (3,4,9),true,(57299/200000)⟩⟩,
   .regular ⟨.polynomial 36,[22, 387, 10],⟨areaIndex (3,5,9),true,(61163/125000)⟩⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (1,2,5),true,(83549/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[376, 23, 34, 417, 9, 410],⟨areaIndex (0,8,9),true,(110131/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[377, 24, 35, 418, 40, 406, 298],⟨areaIndex (1,7,8),true,(145827/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(145827/1000000)⟩, ⟨areaIndex (0,8,9),true,(110131/500000)⟩, ⟨areaIndex (1,2,5),true,(83549/200000)⟩,
   ⟨areaIndex (3,5,9),true,(61163/125000)⟩, ⟨areaIndex (3,4,9),true,(57299/200000)⟩, ⟨areaIndex (2,3,4),true,(337671/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(131521/250000)⟩, ⟨areaIndex (1,3,9),true,(397823/1000000)⟩, ⟨areaIndex (1,3,4),true,(103129/250000)⟩,
   ⟨areaIndex (1,2,3),true,(83549/200000)⟩, ⟨areaIndex (0,4,7),true,(7543/20000)⟩, ⟨areaIndex (0,3,9),true,(445277/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[378, 25, 36, 419, 29, 7, 6],⟨areaIndex (1,8,9),true,(60153/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[377, 390, 416, 417, 11, 415],⟨areaIndex (0,6,7),true,(34177/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[377, 385, 3, 38, 14, 397, 6],⟨areaIndex (3,4,8),true,(94877/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[378, 386, 4, 39, 13, 310, 389],⟨areaIndex (4,7,8),true,(142233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[378, 406, 411, 32, 307, 25, 423],⟨areaIndex (0,7,8),true,(113339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[379, 407, 412, 33, 13, 10],⟨areaIndex (3,4,7),true,(100529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[45, 2, 6, 411, 435, 422, 4],⟨areaIndex (0,6,8),true,(104431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[315, 31, 7, 24, 417, 37, 403],⟨areaIndex (2,8,9),true,(26543/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[326, 34, 46, 410, 441, 440, 438],⟨areaIndex (0,1,7),true,(128427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[327, 35, 47, 411, 18, 11],⟨areaIndex (1,2,7),true,(231961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[328, 36, 48, 412, 383, 381, 416],⟨areaIndex (1,4,7),false,(633647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[373, 397, 402, 5, 48, 411, 41],⟨areaIndex (2,5,7),true,(82129/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(82129/200000)⟩, ⟨areaIndex (1,4,7),false,(633647/1000000)⟩, ⟨areaIndex (1,2,7),true,(231961/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(128427/1000000)⟩, ⟨areaIndex (2,8,9),true,(26543/200000)⟩, ⟨areaIndex (0,6,8),true,(104431/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(100529/1000000)⟩, ⟨areaIndex (0,7,8),true,(113339/1000000)⟩, ⟨areaIndex (4,7,8),true,(142233/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(94877/500000)⟩, ⟨areaIndex (0,6,7),true,(34177/200000)⟩, ⟨areaIndex (1,8,9),true,(60153/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 43,[404, 36],⟨areaIndex (2,3,5),true,(92079/125000)⟩⟩, .regular ⟨.polynomial 69,[432, 31, 10],⟨areaIndex (0,3,4),true,(202223/500000)⟩⟩,
   .regular ⟨.polynomial 67,[32, 9, 10],⟨areaIndex (0,4,7),true,(23579/62500)⟩⟩, .regular ⟨.polynomial 44,[430, 8, 400],⟨areaIndex (0,5,8),true,(290431/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[6, 423, 418],⟨areaIndex (1,2,3),true,(417961/1000000)⟩⟩, .regular ⟨.polynomial 47,[33, 422, 14],⟨areaIndex (1,3,4),true,(8251/20000)⟩⟩,
   .regular ⟨.polynomial 60,[35, 17, 401],⟨areaIndex (1,5,9),true,(105277/200000)⟩⟩, .regular ⟨.polynomial 61,[421, 38, 13],⟨areaIndex (2,3,4),true,(67541/200000)⟩⟩,
   .regular ⟨.polynomial 48,[338, 422, 8],⟨areaIndex (3,5,7),false,(80671/200000)⟩⟩, .regular ⟨.polynomial 49,[419, 13, 404],⟨areaIndex (2,5,9),true,(63743/200000)⟩⟩,
   .regular ⟨.polynomial 68,[438, 436, 7, 437, 398],⟨areaIndex (0,6,7),true,(170903/1000000)⟩⟩, .regular ⟨.polynomial 62,[6, 11, 25, 425, 341],⟨areaIndex (1,2,7),true,(116033/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(116033/500000)⟩, ⟨areaIndex (0,6,7),true,(170903/1000000)⟩, ⟨areaIndex (2,5,9),true,(63743/200000)⟩,
   ⟨areaIndex (3,5,7),false,(80671/200000)⟩, ⟨areaIndex (2,3,4),true,(67541/200000)⟩, ⟨areaIndex (1,5,9),true,(105277/200000)⟩,
   ⟨areaIndex (1,3,4),true,(8251/20000)⟩, ⟨areaIndex (1,2,3),true,(417961/1000000)⟩, ⟨areaIndex (0,5,8),true,(290431/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(23579/62500)⟩, ⟨areaIndex (0,3,4),true,(202223/500000)⟩, ⟨areaIndex (2,3,5),true,(92079/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 53,[6, 426, 431, 4, 398],⟨areaIndex (3,4,7),true,(50269/500000)⟩⟩, .regular ⟨.polynomial 6,[446, 408, 9, 28, 400],⟨areaIndex (3,5,8),true,(117397/500000)⟩⟩,
   .regular ⟨.polynomial 7,[440, 409, 10, 40, 401],⟨areaIndex (5,7,8),true,(8549/62500)⟩⟩, .regular ⟨.polynomial 8,[18, 53, 441, 434, 335],⟨areaIndex (0,3,7),true,(109491/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[0, 16, 442, 430, 7],⟨areaIndex (0,2,7),true,(135741/500000)⟩⟩, .regular ⟨.polynomial 63,[12, 13, 16, 332, 31, 448, 399],⟨areaIndex (0,2,8),true,(47397/200000)⟩⟩,
   .regular ⟨.polynomial 56,[444, 431, 44, 43, 442, 432, 348],⟨areaIndex (0,7,9),true,(242801/1000000)⟩⟩, .regular ⟨.polynomial 20,[18, 417, 9, 6, 432, 338, 392],⟨areaIndex (2,4,7),true,(72097/500000)⟩⟩,
   .regular ⟨.polynomial 65,[465, 6, 15, 16, 464, 430, 412],⟨areaIndex (1,5,8),true,(192953/1000000)⟩⟩, .regular ⟨.polynomial 64,[465, 416, 452, 14, 336, 36, 408],⟨areaIndex (1,3,8),true,(64939/500000)⟩⟩,
   .regular ⟨.polynomial 24,[17, 48, 442, 430, 36, 425, 352],⟨areaIndex (1,7,9),true,(212017/1000000)⟩⟩, .regular ⟨.polynomial 25,[430, 431, 435, 426, 22, 421, 399],⟨areaIndex (5,7,9),true,(192291/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(192291/1000000)⟩, ⟨areaIndex (1,7,9),true,(212017/1000000)⟩, ⟨areaIndex (1,3,8),true,(64939/500000)⟩,
   ⟨areaIndex (1,5,8),true,(192953/1000000)⟩, ⟨areaIndex (2,4,7),true,(72097/500000)⟩, ⟨areaIndex (0,7,9),true,(242801/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(47397/200000)⟩, ⟨areaIndex (0,2,7),true,(135741/500000)⟩, ⟨areaIndex (0,3,7),true,(109491/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(8549/62500)⟩, ⟨areaIndex (3,5,8),true,(117397/500000)⟩, ⟨areaIndex (3,4,7),true,(50269/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 26,[7, 8, 438],⟨areaIndex (0,2,3),true,(473973/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 6, 428],⟨areaIndex (0,3,9),true,(111323/250000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 445, 440],⟨areaIndex (1,2,3),true,(209033/500000)⟩⟩, .regular ⟨.polynomial 58,[5, 444, 36],⟨areaIndex (1,3,4),true,(51579/125000)⟩⟩,
   .regular ⟨.polynomial 31,[447, 5, 431],⟨areaIndex (1,3,9),true,(398017/1000000)⟩⟩, .regular ⟨.polynomial 66,[8, 40, 424],⟨areaIndex (1,5,9),true,(105313/200000)⟩⟩,
   .regular ⟨.polynomial 33,[444, 10, 17],⟨areaIndex (2,3,4),true,(84433/250000)⟩⟩, .regular ⟨.polynomial 59,[18, 434, 429],⟨areaIndex (3,4,9),true,(143269/500000)⟩⟩,
   .regular ⟨.polynomial 36,[70, 435, 8],⟨areaIndex (3,5,9),true,(97861/200000)⟩⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (1,2,5),true,(209033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[424, 20, 30, 465, 8, 458],⟨areaIndex (0,8,9),true,(22027/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[425, 21, 31, 466, 38, 454, 346],⟨areaIndex (1,7,8),true,(145829/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(145829/1000000)⟩, ⟨areaIndex (0,8,9),true,(22027/100000)⟩, ⟨areaIndex (1,2,5),true,(209033/500000)⟩,
   ⟨areaIndex (3,5,9),true,(97861/200000)⟩, ⟨areaIndex (3,4,9),true,(143269/500000)⟩, ⟨areaIndex (2,3,4),true,(84433/250000)⟩,
   ⟨areaIndex (1,5,9),true,(105313/200000)⟩, ⟨areaIndex (1,3,9),true,(398017/1000000)⟩, ⟨areaIndex (1,3,4),true,(51579/125000)⟩,
   ⟨areaIndex (1,2,3),true,(209033/500000)⟩, ⟨areaIndex (0,3,9),true,(111323/250000)⟩, ⟨areaIndex (0,2,3),true,(473973/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[426, 22, 32, 467, 77, 7, 6],⟨areaIndex (1,8,9),true,(240729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[424, 432, 2, 33, 35, 444, 5],⟨areaIndex (3,4,8),true,(189773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[425, 433, 3, 34, 35, 357, 436],⟨areaIndex (4,7,8),true,(28449/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[425, 453, 458, 27, 354, 21, 470],⟨areaIndex (0,7,8),true,(113369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[426, 454, 459, 28, 12, 9],⟨areaIndex (3,4,7),true,(100553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[42, 2, 5, 458, 482, 469, 30],⟨areaIndex (0,6,8),true,(104433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[362, 27, 6, 21, 464, 32, 450],⟨areaIndex (2,8,9),true,(33179/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[373, 81, 43, 457, 16, 9],⟨areaIndex (1,2,7),true,(116073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[374, 82, 44, 458, 429, 427, 462],⟨areaIndex (1,4,7),false,(316823/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[419, 443, 448, 4, 44, 457, 35],⟨areaIndex (2,5,7),true,(8213/20000)⟩⟩,
   .regular ⟨.polynomial 43,[450, 31],⟨areaIndex (2,3,5),true,(368317/500000)⟩⟩, .regular ⟨.polynomial 44,[474, 5, 444],⟨areaIndex (0,5,8),true,(290433/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(290433/1000000)⟩, ⟨areaIndex (2,3,5),true,(368317/500000)⟩, ⟨areaIndex (2,5,7),true,(8213/20000)⟩,
   ⟨areaIndex (1,4,7),false,(316823/500000)⟩, ⟨areaIndex (1,2,7),true,(116073/500000)⟩, ⟨areaIndex (2,8,9),true,(33179/250000)⟩,
   ⟨areaIndex (0,6,8),true,(104433/1000000)⟩, ⟨areaIndex (3,4,7),true,(100553/1000000)⟩, ⟨areaIndex (0,7,8),true,(113369/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(28449/200000)⟩, ⟨areaIndex (3,4,8),true,(189773/1000000)⟩, ⟨areaIndex (1,8,9),true,(240729/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 45,[4, 467, 462],⟨areaIndex (1,2,3),true,(209073/500000)⟩⟩, .regular ⟨.polynomial 47,[27, 466, 11],⟨areaIndex (1,3,4),true,(412651/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[29, 13, 445],⟨areaIndex (1,5,9),true,(263341/500000)⟩⟩, .regular ⟨.polynomial 61,[465, 31, 10],⟨areaIndex (2,3,4),true,(337747/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[382, 466, 6],⟨areaIndex (3,5,7),false,(8067/20000)⟩⟩, .regular ⟨.polynomial 49,[463, 10, 448],⟨areaIndex (2,5,9),true,(79679/250000)⟩⟩,
   .regular ⟨.polynomial 62,[5, 8, 20, 468, 384],⟨areaIndex (1,2,7),true,(29023/125000)⟩⟩, .regular ⟨.polynomial 53,[5, 469, 474, 3, 441],⟨areaIndex (3,4,7),true,(100557/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[476, 470, 475, 9, 442],⟨areaIndex (3,5,7),true,(40803/200000)⟩⟩, .regular ⟨.polynomial 6,[490, 452, 9, 24, 444],⟨areaIndex (3,5,8),true,(46959/200000)⟩⟩,
   .regular ⟨.polynomial 7,[484, 453, 10, 34, 445],⟨areaIndex (5,7,8),true,(27357/200000)⟩⟩, .regular ⟨.polynomial 54,[43, 13, 485, 473, 6],⟨areaIndex (0,2,7),true,(271487/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(271487/1000000)⟩, ⟨areaIndex (5,7,8),true,(27357/200000)⟩, ⟨areaIndex (3,5,8),true,(46959/200000)⟩,
   ⟨areaIndex (3,5,7),true,(40803/200000)⟩, ⟨areaIndex (3,4,7),true,(100557/1000000)⟩, ⟨areaIndex (1,2,7),true,(29023/125000)⟩,
   ⟨areaIndex (2,5,9),true,(79679/250000)⟩, ⟨areaIndex (3,5,7),false,(8067/20000)⟩, ⟨areaIndex (2,3,4),true,(337747/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(263341/500000)⟩, ⟨areaIndex (1,3,4),true,(412651/1000000)⟩, ⟨areaIndex (1,2,3),true,(209073/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 56,[486, 473, 36, 35, 484, 474, 390],⟨areaIndex (0,7,9),true,(48561/200000)⟩⟩, .regular ⟨.polynomial 20,[14, 459, 7, 5, 474, 380, 434],⟨areaIndex (2,4,7),true,(72101/500000)⟩⟩,
   .regular ⟨.polynomial 22,[505, 3, 479, 488, 377, 381, 382],⟨areaIndex (0,4,8),true,(121693/1000000)⟩⟩, .regular ⟨.polynomial 64,[507, 458, 494, 12, 378, 30, 450],⟨areaIndex (1,3,8),true,(12991/100000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 48, 478],⟨areaIndex (0,2,3),true,(236989/500000)⟩⟩, .regular ⟨.polynomial 27,[496, 2, 27],⟨areaIndex (0,3,4),true,(202233/500000)⟩⟩,
   .regular ⟨.polynomial 28,[50, 5, 469],⟨areaIndex (0,3,9),true,(27831/62500)⟩⟩, .regular ⟨.polynomial 57,[4, 27, 28],⟨areaIndex (0,4,7),true,(377307/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 487, 482],⟨areaIndex (1,2,3),true,(52273/125000)⟩⟩, .regular ⟨.polynomial 58,[5, 486, 31],⟨areaIndex (1,3,4),true,(412683/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[484, 8, 14],⟨areaIndex (2,3,4),true,(337759/1000000)⟩⟩, .regular ⟨.polynomial 59,[15, 474, 469],⟨areaIndex (3,4,9),true,(286557/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(286557/1000000)⟩, ⟨areaIndex (2,3,4),true,(337759/1000000)⟩, ⟨areaIndex (1,3,4),true,(412683/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(52273/125000)⟩, ⟨areaIndex (0,4,7),true,(377307/1000000)⟩, ⟨areaIndex (0,3,9),true,(27831/62500)⟩,
   ⟨areaIndex (0,3,4),true,(202233/500000)⟩, ⟨areaIndex (0,2,3),true,(236989/500000)⟩, ⟨areaIndex (1,3,8),true,(12991/100000)⟩,
   ⟨areaIndex (0,4,8),true,(121693/1000000)⟩, ⟨areaIndex (2,4,7),true,(72101/500000)⟩, ⟨areaIndex (0,7,9),true,(48561/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 36,[15, 475, 48],⟨areaIndex (3,5,9),true,(244653/500000)⟩⟩, .regular ⟨.polynomial 39,[4],⟨areaIndex (1,2,5),true,(52273/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[464, 16, 26, 505, 7, 498],⟨areaIndex (0,8,9),true,(220273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,7, false⟩,[463, 476, 502, 503, 7, 501],⟨areaIndex (0,6,7),true,(17091/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[463, 471, 1, 28, 10, 483, 4],⟨areaIndex (3,4,8),true,(94891/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[464, 472, 2, 29, 9, 396, 475],⟨areaIndex (4,7,8),true,(569/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[464, 492, 497, 23, 8, 7],⟨areaIndex (3,4,7),true,(100563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[34, 1, 43, 496, 520, 507, 3],⟨areaIndex (0,6,8),true,(52217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[410, 23, 34, 494, 11, 6],⟨areaIndex (1,2,7),true,(116107/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[455, 479, 484, 2, 34, 493, 27],⟨areaIndex (2,5,7),true,(410651/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[486, 23],⟨areaIndex (2,3,5),true,(147327/200000)⟩⟩, .regular ⟨.polynomial 44,[510, 3, 480],⟨areaIndex (0,5,8),true,(145217/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(145217/500000)⟩, ⟨areaIndex (2,3,5),true,(147327/200000)⟩, ⟨areaIndex (2,5,7),true,(410651/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(116107/500000)⟩, ⟨areaIndex (0,6,8),true,(52217/500000)⟩, ⟨areaIndex (3,4,7),true,(100563/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(569/4000)⟩, ⟨areaIndex (3,4,8),true,(94891/500000)⟩, ⟨areaIndex (0,6,7),true,(17091/100000)⟩,
   ⟨areaIndex (0,8,9),true,(220273/1000000)⟩, ⟨areaIndex (1,2,5),true,(52273/125000)⟩, ⟨areaIndex (3,5,9),true,(244653/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 45,[3, 503, 498],⟨areaIndex (1,2,3),true,(209107/500000)⟩⟩, .regular ⟨.polynomial 47,[21, 502, 8],⟨areaIndex (1,3,4),true,(103173/250000)⟩⟩,
   .regular ⟨.polynomial 61,[500, 24, 7],⟨areaIndex (2,3,4),true,(67553/200000)⟩⟩, .regular ⟨.polynomial 62,[2, 5, 13, 501, 417],⟨areaIndex (1,2,7),true,(58057/250000)⟩⟩,
   .regular ⟨.polynomial 53,[2, 502, 507, 1, 474],⟨areaIndex (3,4,7),true,(20113/200000)⟩⟩, .regular ⟨.polynomial 63,[4, 5, 6, 404, 15, 520, 471],⟨areaIndex (0,2,8),true,(118551/500000)⟩⟩,
   .regular ⟨.polynomial 56,[516, 503, 66, 25, 514, 504, 420],⟨areaIndex (0,7,9),true,(121403/500000)⟩⟩, .regular ⟨.polynomial 29,[3, 510, 505],⟨areaIndex (1,2,3),true,(104557/250000)⟩⟩,
   .regular ⟨.polynomial 59,[3, 495, 490],⟨areaIndex (3,4,9),true,(57313/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[479, 507, 512, 5, 408, 3, 524],⟨areaIndex (0,7,8),true,(22677/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(22677/200000)⟩, ⟨areaIndex (3,4,9),true,(57313/200000)⟩, ⟨areaIndex (1,2,3),true,(104557/250000)⟩,
   ⟨areaIndex (0,7,9),true,(121403/500000)⟩, ⟨areaIndex (0,2,8),true,(118551/500000)⟩, ⟨areaIndex (3,4,7),true,(20113/200000)⟩,
   ⟨areaIndex (1,2,7),true,(58057/250000)⟩, ⟨areaIndex (2,3,4),true,(67553/200000)⟩, ⟨areaIndex (1,3,4),true,(103173/250000)⟩,
   ⟨areaIndex (1,2,3),true,(209107/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(145217/500000)⟩, ⟨areaIndex (0,7,8),true,(22677/200000)⟩, ⟨areaIndex (0,7,9),true,(121403/500000)⟩,
   ⟨areaIndex (1,2,3),true,(104557/250000)⟩, ⟨areaIndex (3,4,9),true,(57313/200000)⟩, ⟨areaIndex (3,5,9),true,(244653/500000)⟩,
   ⟨areaIndex (5,7,8),true,(27357/200000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlpStage1
