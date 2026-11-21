module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpHLpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(213019/1000000)), ((21139/200000),(201211/500000)), ((283403/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(10327/15625)), ((226711/250000),(1)), ((21133/200000),(386039/1000000)), ((100321/250000),(774649/1000000)), ((788513/1000000),(881851/1000000)), ((362669/1000000),(683183/1000000)), ((329987/1000000),(149403/250000)), ((186651/500000),(360669/500000)), ((788513/1000000),(1)), ((119863/1000000),(437363/1000000))]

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
   Bracket.fact (1,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (4,6,7) true, Bracket.fact (4,8,9) true, Bracket.fact (3,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (6,7,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true,
   Bracket.fact (0,6,8) false, Bracket.fact (1,6,8) false, Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(166469242719/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(806805291/1000000000)⟩, ⟨areaIndex (3,5,7),false,(563999291/1000000000)⟩,
   ⟨areaIndex (3,4,9),false,(99530659713/200000000000)⟩, ⟨areaIndex (2,3,5),false,(473643521/500000000)⟩, ⟨areaIndex (2,3,4),false,(591058257/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(188106416457/200000000000)⟩, ⟨areaIndex (1,5,7),false,(169673005437/200000000000)⟩, ⟨areaIndex (1,4,9),false,(42994856361/50000000000)⟩,
   ⟨areaIndex (1,4,7),false,(33602411843/50000000000)⟩, ⟨areaIndex (1,4,5),false,(10327/15625)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,8),false,(131495108211/250000000000)⟩,
   ⟨areaIndex (0,5,7),false,(776149693587/1000000000000)⟩, ⟨areaIndex (0,4,7),false,(680786423057/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(9089174799/15625000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(855129348913/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(44195698987/200000000000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(4575170483/12500000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(392901151787/500000000000)⟩, ⟨areaIndex (1,3,4),true,(181556529/500000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(279/1000)⟩,
   ⟨areaIndex (0,5,7),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(2564918169/7812500000)⟩, ⟨areaIndex (0,2,7),true,(46427486271/200000000000)⟩,
   ⟨areaIndex (0,2,4),true,(529729830031/1000000000000)⟩, ⟨areaIndex (0,1,9),true,(94513533719/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(120176913889/1000000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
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
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (563999291/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (473643521/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (591058257/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (188106416457/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (33602411843/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (10327/15625) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5, 10]), ((-1),[0, 10])] (131495108211/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (680786423057/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (9089174799/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (855129348913/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (44195698987/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (392901151787/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (181556529/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (2564918169/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (46427486271/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (529729830031/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (120176913889/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation16 : Relation := .six 0 8 1 3 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 2 0 3 5 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 4 3 5 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 7 0 3 5 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 3 1 5 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 3 4 5 7 9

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

def relation34 : Relation := .affine (1,3,4,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,3,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,4,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,3,4,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,3,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,5,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,5,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (3,5,7,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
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

def relation45 : Relation := .fan (0,3,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (0,5,8) 6

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (1,2,3) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,2,5) 6

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,3,4) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (1,4,7) 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (1,5,8) 6

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (2,3,5) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,5,9) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,0,1,6,7⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 0 6 1 4 5 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 0 8 1 2 3 5

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 0 8 1 3 5 7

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

def relation68 : Relation := .affine (3,4,7,9)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (2,3,4) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (3,8,9) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 0 6 1 3 5 9

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 8 9 2 3 4 5

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨7,0,1,2,5⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73]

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
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[71, 68, 45],⟨areaIndex (0,2,3),true,(418137/1000000)⟩⟩, .regular ⟨.polynomial 1,[56, 46, 55, 47, 16],⟨areaIndex (3,5,7),true,(99151/500000)⟩⟩,
   .regular ⟨.polynomial 2,[48, 37, 46, 39, 7],⟨areaIndex (3,5,9),true,(13689/40000)⟩⟩, .regular ⟨.polynomial 3,[72, 28, 65, 0, 19],⟨areaIndex (3,5,8),true,(36363/200000)⟩⟩,
   .regular ⟨.polynomial 4,[67, 29, 66, 30, 20],⟨areaIndex (5,7,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 5,[60, 46, 55, 51, 18],⟨areaIndex (3,5,6),true,(88687/500000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 4, 55, 43, 17],⟨areaIndex (4,5,7),true,(34621/250000)⟩⟩, .regular ⟨.polynomial 7,[82, 5, 70, 61, 14],⟨areaIndex (0,3,7),true,(13021/125000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 34, 71, 41, 10],⟨areaIndex (0,7,9),true,(32903/250000)⟩⟩, .regular ⟨.polynomial 9,[72, 37, 0, 2, 28],⟨areaIndex (5,7,9),true,(121577/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[64, 0, 59, 43, 12],⟨areaIndex (1,7,9),true,(134483/1000000)⟩⟩, .regular ⟨.polynomial 11,[60, 39, 0, 4, 20],⟨areaIndex (5,7,9),true,(123749/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(123749/1000000)⟩, ⟨areaIndex (1,7,9),true,(134483/1000000)⟩, ⟨areaIndex (5,7,9),true,(121577/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(32903/250000)⟩, ⟨areaIndex (0,3,7),true,(13021/125000)⟩, ⟨areaIndex (4,5,7),true,(34621/250000)⟩,
   ⟨areaIndex (3,5,6),true,(88687/500000)⟩, ⟨areaIndex (5,7,8),true,(25703/250000)⟩, ⟨areaIndex (3,5,8),true,(36363/200000)⟩,
   ⟨areaIndex (3,5,9),true,(13689/40000)⟩, ⟨areaIndex (3,5,7),true,(99151/500000)⟩, ⟨areaIndex (0,2,3),true,(418137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[57, 36, 50, 46, 12],⟨areaIndex (2,7,8),true,(103911/1000000)⟩⟩, .regular ⟨.polynomial 13,[86, 52, 74, 70, 19],⟨areaIndex (0,2,9),true,(96659/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[54, 80, 39, 13, 53, 81, 35],⟨areaIndex (2,8,9),true,(103143/1000000)⟩⟩, .regular ⟨.polynomial 15,[71, 79, 52, 91, 70, 80, 25],⟨areaIndex (0,3,6),true,(174751/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[13, 90, 63, 83, 69, 78, 27],⟨areaIndex (0,8,9),true,(175939/1000000)⟩⟩, .regular ⟨.polynomial 17,[13, 97, 79, 76, 84, 75, 38],⟨areaIndex (1,2,8),true,(68567/500000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 74, 50, 70, 15, 69, 26],⟨areaIndex (3,5,8),true,(195039/1000000)⟩⟩, .regular ⟨.polynomial 19,[0, 94, 81, 73, 86, 68, 40],⟨areaIndex (1,7,8),true,(129443/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[69, 64, 8, 79, 67, 65, 24],⟨areaIndex (1,7,9),true,(86357/500000)⟩⟩, .regular ⟨.polynomial 21,[14, 65, 49, 67, 51, 66, 26],⟨areaIndex (5,7,9),true,(41439/250000)⟩⟩,
   .regular ⟨.polynomial 22,[84, 57, 47, 92, 5, 59, 38],⟨areaIndex (3,4,8),true,(141723/1000000)⟩⟩, .regular ⟨.polynomial 23,[69, 51, 62, 59, 67, 16, 24],⟨areaIndex (2,4,7),true,(3203/25000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(3203/25000)⟩, ⟨areaIndex (3,4,8),true,(141723/1000000)⟩, ⟨areaIndex (5,7,9),true,(41439/250000)⟩,
   ⟨areaIndex (1,7,9),true,(86357/500000)⟩, ⟨areaIndex (1,7,8),true,(129443/1000000)⟩, ⟨areaIndex (3,5,8),true,(195039/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(68567/500000)⟩, ⟨areaIndex (0,8,9),true,(175939/1000000)⟩, ⟨areaIndex (0,3,6),true,(174751/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(103143/1000000)⟩, ⟨areaIndex (0,2,9),true,(96659/1000000)⟩, ⟨areaIndex (2,7,8),true,(103911/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[103, 19, 91, 73, 98, 22, 42],⟨areaIndex (1,3,8),true,(64801/500000)⟩⟩, .regular ⟨.polynomial 25,[103, 20, 76, 88, 99, 18, 32],⟨areaIndex (0,4,8),true,(108237/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[85, 4, 71, 73, 80, 65, 27],⟨areaIndex (1,2,7),true,(42369/250000)⟩⟩, .regular ⟨.polynomial 27,[26, 55, 97, 65, 99, 60, 32],⟨areaIndex (0,7,9),true,(200799/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[65, 66, 71, 61, 74, 56, 33],⟨areaIndex (5,7,9),true,(46407/250000)⟩⟩, .regular ⟨.polynomial 29,[100, 21, 74],⟨areaIndex (0,2,3),true,(85861/200000)⟩⟩,
   .regular ⟨.polynomial 30,[97, 4, 7],⟨areaIndex (0,3,4),true,(4287/12500)⟩⟩, .regular ⟨.polynomial 31,[23, 3, 64],⟨areaIndex (0,3,9),true,(397967/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 86, 77],⟨areaIndex (1,2,3),true,(88869/250000)⟩⟩, .regular ⟨.polynomial 33,[15, 84, 75],⟨areaIndex (1,2,4),true,(161567/500000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 85, 11],⟨areaIndex (1,3,4),true,(14573/40000)⟩⟩, .regular ⟨.polynomial 35,[89, 14, 68],⟨areaIndex (1,3,9),true,(179357/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(179357/500000)⟩, ⟨areaIndex (1,3,4),true,(14573/40000)⟩, ⟨areaIndex (1,2,4),true,(161567/500000)⟩,
   ⟨areaIndex (1,2,3),true,(88869/250000)⟩, ⟨areaIndex (0,3,9),true,(397967/1000000)⟩, ⟨areaIndex (0,3,4),true,(4287/12500)⟩,
   ⟨areaIndex (0,2,3),true,(85861/200000)⟩, ⟨areaIndex (5,7,9),true,(46407/250000)⟩, ⟨areaIndex (0,7,9),true,(200799/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(42369/250000)⟩, ⟨areaIndex (0,4,8),true,(108237/1000000)⟩, ⟨areaIndex (1,3,8),true,(64801/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[87, 16, 65],⟨areaIndex (1,4,7),true,(315443/1000000)⟩⟩, .regular ⟨.polynomial 37,[82, 13, 73],⟨areaIndex (2,3,4),true,(7853/25000)⟩⟩,
   .regular ⟨.polynomial 38,[83, 25, 72],⟨areaIndex (2,3,8),true,(289911/1000000)⟩⟩, .regular ⟨.polynomial 39,[79, 26, 34],⟨areaIndex (2,5,7),true,(299723/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[80, 25, 65],⟨areaIndex (2,5,9),true,(289143/1000000)⟩⟩, .regular ⟨.polynomial 41,[39, 74, 12],⟨areaIndex (3,5,9),true,(47693/100000)⟩⟩,
   .regular ⟨.polynomial 42,[9],⟨areaIndex (1,2,5),true,(88869/250000)⟩⟩, .regular ⟨.polynomial 43,[80],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[65, 38, 108, 28, 124, 11, 1],⟨areaIndex (1,2,6),true,(172849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[66, 26, 107, 112, 13, 106],⟨areaIndex (0,8,9),true,(39897/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[67, 27, 108, 113, 121, 100, 95],⟨areaIndex (1,7,8),true,(162527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[68, 28, 109, 114, 120, 11, 94],⟨areaIndex (1,8,9),true,(241609/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(241609/1000000)⟩, ⟨areaIndex (1,7,8),true,(162527/1000000)⟩, ⟨areaIndex (0,8,9),true,(39897/200000)⟩,
   ⟨areaIndex (1,2,6),true,(172849/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(88869/250000)⟩,
   ⟨areaIndex (3,5,9),true,(47693/100000)⟩, ⟨areaIndex (2,5,9),true,(289143/1000000)⟩, ⟨areaIndex (2,5,7),true,(299723/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(289911/1000000)⟩, ⟨areaIndex (2,3,4),true,(7853/25000)⟩, ⟨areaIndex (1,4,7),true,(315443/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[68, 79, 112, 113, 123, 11, 97],⟨areaIndex (1,6,7),true,(121567/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[69, 80, 113, 114, 123, 100, 97],⟨areaIndex (1,6,8),true,(7671/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[67, 77, 110, 114, 113, 45],⟨areaIndex (5,6,7),true,(70443/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[67, 76, 5, 113, 20, 88, 86],⟨areaIndex (3,4,8),true,(178373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[68, 77, 6, 114, 121, 10],⟨areaIndex (3,5,8),true,(56129/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[69, 78, 7, 115, 116, 24],⟨areaIndex (5,7,8),true,(5287/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[69, 99, 108, 27, 67, 65],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[70, 100, 109, 28, 107, 98, 92],⟨areaIndex (4,5,7),true,(84877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[68, 4, 107, 31, 132, 40, 121],⟨areaIndex (0,6,8),true,(51777/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[2, 6, 8, 107, 134, 120],⟨areaIndex (0,5,6),true,(46843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[3, 4, 11, 106, 3],⟨areaIndex (1,5,8),false,(33379/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[4, 5, 12, 107, 116, 18, 97],⟨areaIndex (2,8,9),true,(26293/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(26293/200000)⟩, ⟨areaIndex (1,5,8),false,(33379/62500)⟩, ⟨areaIndex (0,5,6),true,(46843/500000)⟩,
   ⟨areaIndex (0,6,8),true,(51777/500000)⟩, ⟨areaIndex (4,5,7),true,(84877/500000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩,
   ⟨areaIndex (5,7,8),true,(5287/40000)⟩, ⟨areaIndex (3,5,8),true,(56129/250000)⟩, ⟨areaIndex (3,4,8),true,(178373/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(70443/500000)⟩, ⟨areaIndex (1,6,8),true,(7671/62500)⟩, ⟨areaIndex (1,6,7),true,(121567/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[1, 87, 10, 110, 25, 97, 8],⟨areaIndex (3,4,6),true,(77557/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,5,7, true⟩,[2, 88, 11, 111, 110, 7],⟨areaIndex (5,6,7),true,(143867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[68, 87, 14, 110, 25, 6, 90],⟨areaIndex (4,7,8),true,(16839/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[19, 61, 23, 108, 85, 84],⟨areaIndex (0,5,7),false,(11986/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,4, false⟩,[20, 62, 24, 109, 78, 76, 116],⟨areaIndex (1,4,7),false,(16011/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[21, 12, 105, 26, 145, 144, 142],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[69, 94, 99, 102, 36, 138, 52],⟨areaIndex (0,2,7),true,(239753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,2, false⟩,[70, 95, 100, 103, 34, 33, 124],⟨areaIndex (1,2,7),true,(185057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[71, 96, 101, 104, 114, 111, 27],⟨areaIndex (2,5,7),true,(96041/250000)⟩⟩, .regular ⟨.polynomial 44,[103, 15],⟨areaIndex (2,3,5),true,(29281/40000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 62, 115],⟨areaIndex (0,2,3),true,(436921/1000000)⟩⟩, .regular ⟨.polynomial 45,[138, 45, 19],⟨areaIndex (0,3,4),true,(37961/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(37961/100000)⟩, ⟨areaIndex (0,2,3),true,(436921/1000000)⟩, ⟨areaIndex (2,3,5),true,(29281/40000)⟩,
   ⟨areaIndex (2,5,7),true,(96041/250000)⟩, ⟨areaIndex (1,2,7),true,(185057/1000000)⟩, ⟨areaIndex (0,2,7),true,(239753/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (1,4,7),false,(16011/25000)⟩, ⟨areaIndex (0,5,7),false,(11986/15625)⟩,
   ⟨areaIndex (4,7,8),true,(16839/125000)⟩, ⟨areaIndex (5,6,7),true,(143867/1000000)⟩, ⟨areaIndex (3,4,6),true,(77557/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[14, 15, 99],⟨areaIndex (0,5,8),true,(907/3125)⟩⟩, .regular ⟨.polynomial 47,[5, 127, 118],⟨areaIndex (1,2,3),true,(371057/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[29, 124, 115],⟨areaIndex (1,2,5),true,(358849/1000000)⟩⟩, .regular ⟨.polynomial 49,[50, 126, 23],⟨areaIndex (1,3,4),true,(16039/40000)⟩⟩,
   .regular ⟨.polynomial 50,[127, 29, 13],⟨areaIndex (1,4,7),true,(390239/1000000)⟩⟩, .regular ⟨.polynomial 51,[127, 27, 104],⟨areaIndex (1,5,8),true,(4824/15625)⟩⟩,
   .regular ⟨.polynomial 52,[34, 123, 9],⟨areaIndex (3,5,7),false,(107459/250000)⟩⟩, .regular ⟨.polynomial 53,[119, 19, 104],⟨areaIndex (2,5,9),true,(63493/200000)⟩⟩,
   .regular ⟨.polynomial 54,[160, 141, 157, 66, 102],⟨areaIndex (0,1,9),true,(94767/1000000)⟩⟩, .regular ⟨.polynomial 55,[5, 126, 135, 43, 96],⟨areaIndex (3,4,7),true,(47913/500000)⟩⟩,
   .regular ⟨.polynomial 1,[137, 127, 136, 12, 97],⟨areaIndex (3,5,7),true,(203397/1000000)⟩⟩, .regular ⟨.polynomial 56,[160, 21, 146, 133, 28],⟨areaIndex (0,5,6),true,(94021/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(94021/1000000)⟩, ⟨areaIndex (3,5,7),true,(203397/1000000)⟩, ⟨areaIndex (3,4,7),true,(47913/500000)⟩,
   ⟨areaIndex (0,1,9),true,(94767/1000000)⟩, ⟨areaIndex (2,5,9),true,(63493/200000)⟩, ⟨areaIndex (3,5,7),false,(107459/250000)⟩,
   ⟨areaIndex (1,5,8),true,(4824/15625)⟩, ⟨areaIndex (1,4,7),true,(390239/1000000)⟩, ⟨areaIndex (1,3,4),true,(16039/40000)⟩,
   ⟨areaIndex (1,2,5),true,(358849/1000000)⟩, ⟨areaIndex (1,2,3),true,(371057/1000000)⟩, ⟨areaIndex (0,5,8),true,(907/3125)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 4,[147, 109, 11, 55, 100],⟨areaIndex (5,7,8),true,(26909/200000)⟩⟩, .regular ⟨.polynomial 57,[140, 110, 7, 43, 91],⟨areaIndex (3,5,8),true,(46851/200000)⟩⟩,
   .regular ⟨.polynomial 58,[140, 17, 135, 131, 7],⟨areaIndex (1,2,7),true,(233273/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 7, 148, 144, 93],⟨areaIndex (0,2,9),true,(10061/100000)⟩⟩,
   .regular ⟨.polynomial 59,[32, 164, 137, 153, 11, 4, 98],⟨areaIndex (0,6,7),true,(177053/1000000)⟩⟩, .regular ⟨.polynomial 60,[15, 16, 19, 23, 14, 156, 100],⟨areaIndex (0,2,8),true,(108577/500000)⟩⟩,
   .regular ⟨.polynomial 61,[7, 24, 139, 157, 144, 17, 101],⟨areaIndex (0,7,8),true,(56597/500000)⟩⟩, .regular ⟨.polynomial 16,[49, 25, 138, 158, 55, 18, 102],⟨areaIndex (0,8,9),true,(54747/250000)⟩⟩,
   .regular ⟨.polynomial 62,[20, 142, 31, 169, 157, 147, 102],⟨areaIndex (0,3,6),true,(46453/250000)⟩⟩, .regular ⟨.polynomial 63,[156, 137, 64, 22, 154, 138, 49],⟨areaIndex (0,7,9),true,(11587/50000)⟩⟩,
   .regular ⟨.polynomial 20,[143, 138, 65, 20, 141, 139, 50],⟨areaIndex (1,7,9),true,(10913/50000)⟩⟩, .regular ⟨.polynomial 23,[25, 123, 15, 13, 139, 39, 96],⟨areaIndex (2,4,7),true,(141653/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(141653/1000000)⟩, ⟨areaIndex (1,7,9),true,(10913/50000)⟩, ⟨areaIndex (0,7,9),true,(11587/50000)⟩,
   ⟨areaIndex (0,3,6),true,(46453/250000)⟩, ⟨areaIndex (0,8,9),true,(54747/250000)⟩, ⟨areaIndex (0,7,8),true,(56597/500000)⟩,
   ⟨areaIndex (0,2,8),true,(108577/500000)⟩, ⟨areaIndex (0,6,7),true,(177053/1000000)⟩, ⟨areaIndex (0,2,9),true,(10061/100000)⟩,
   ⟨areaIndex (1,2,7),true,(233273/1000000)⟩, ⟨areaIndex (3,5,8),true,(46851/200000)⟩, ⟨areaIndex (5,7,8),true,(26909/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[174, 11, 147, 159, 30, 40, 41],⟨areaIndex (0,4,8),true,(60657/500000)⟩⟩, .regular ⟨.polynomial 64,[176, 122, 164, 144, 31, 55, 113],⟨areaIndex (1,3,8),true,(146169/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[135, 136, 141, 131, 28, 126, 103],⟨areaIndex (5,7,9),true,(191611/1000000)⟩⟩, .regular ⟨.polynomial 30,[166, 2, 47],⟨areaIndex (0,3,4),true,(392687/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[3, 9, 37],⟨areaIndex (0,4,7),true,(18461/50000)⟩⟩, .regular ⟨.polynomial 66,[17, 44, 128],⟨areaIndex (0,5,8),true,(11623/40000)⟩⟩,
   .regular ⟨.polynomial 67,[38, 11, 17],⟨areaIndex (0,5,8),false,(103873/200000)⟩⟩, .regular ⟨.polynomial 32,[16, 157, 148],⟨areaIndex (1,2,3),true,(419273/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 155, 52],⟨areaIndex (1,3,4),true,(208771/500000)⟩⟩, .regular ⟨.polynomial 35,[159, 10, 138],⟨areaIndex (1,3,9),true,(20213/50000)⟩⟩,
   .regular ⟨.polynomial 37,[151, 10, 24],⟨areaIndex (2,3,4),true,(330479/1000000)⟩⟩, .regular ⟨.polynomial 68,[25, 140, 135],⟨areaIndex (3,4,9),true,(140913/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(140913/500000)⟩, ⟨areaIndex (2,3,4),true,(330479/1000000)⟩, ⟨areaIndex (1,3,9),true,(20213/50000)⟩,
   ⟨areaIndex (1,3,4),true,(208771/500000)⟩, ⟨areaIndex (1,2,3),true,(419273/1000000)⟩, ⟨areaIndex (0,5,8),false,(103873/200000)⟩,
   ⟨areaIndex (0,5,8),true,(11623/40000)⟩, ⟨areaIndex (0,4,7),true,(18461/50000)⟩, ⟨areaIndex (0,3,4),true,(392687/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(191611/1000000)⟩, ⟨areaIndex (1,3,8),true,(146169/1000000)⟩, ⟨areaIndex (0,4,8),true,(60657/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 41,[25, 141, 9],⟨areaIndex (3,5,9),true,(61001/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[132, 151, 12, 19, 15, 147, 137],⟨areaIndex (7,8,9),true,(13511/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[131, 24, 8, 177, 185, 164, 159],⟨areaIndex (1,7,8),true,(81869/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[132, 25, 9, 178, 30, 5, 158],⟨areaIndex (1,8,9),true,(260263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[132, 143, 28, 177, 187, 35, 161],⟨areaIndex (1,6,7),true,(127783/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[133, 144, 29, 178, 47, 164, 35],⟨areaIndex (1,6,8),true,(128773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[11, 141, 57, 30, 177, 29],⟨areaIndex (5,6,7),true,(148627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[131, 140, 23, 13, 15, 152, 7],⟨areaIndex (3,4,8),true,(93503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[132, 141, 24, 14, 15, 60, 144],⟨areaIndex (4,7,8),true,(35321/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[133, 142, 25, 15, 180, 18],⟨areaIndex (5,7,8),true,(136591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[133, 163, 172, 31, 13, 11],⟨areaIndex (3,4,7),true,(100239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,6, true⟩,[54, 2, 8, 170, 195, 184, 30],⟨areaIndex (0,6,8),true,(21041/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(21041/200000)⟩, ⟨areaIndex (3,4,7),true,(100239/1000000)⟩, ⟨areaIndex (5,7,8),true,(136591/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(35321/250000)⟩, ⟨areaIndex (3,4,8),true,(93503/500000)⟩, ⟨areaIndex (5,6,7),true,(148627/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(128773/1000000)⟩, ⟨areaIndex (1,6,7),true,(127783/500000)⟩, ⟨areaIndex (1,8,9),true,(260263/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(81869/500000)⟩, ⟨areaIndex (7,8,9),true,(13511/125000)⟩, ⟨areaIndex (3,5,9),true,(61001/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[65, 5, 7, 170, 197, 183],⟨areaIndex (0,5,6),true,(18911/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[66, 3, 10, 43, 66],⟨areaIndex (1,5,8),false,(528437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[67, 4, 11, 44, 179, 42, 160],⟨areaIndex (2,8,9),true,(137347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[1, 150, 9, 173, 18, 160, 7],⟨areaIndex (3,4,6),true,(8333/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[130, 149, 12, 46, 19, 161, 16],⟨areaIndex (3,4,8),true,(93537/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[131, 150, 13, 47, 48, 69, 153],⟨areaIndex (4,7,8),true,(14363/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[82, 43, 57, 171, 206, 205, 203],⟨areaIndex (0,1,7),true,(126143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[83, 44, 58, 172, 149, 148],⟨areaIndex (0,5,7),false,(383259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[131, 156, 161, 9, 58, 171, 48],⟨areaIndex (2,5,7),true,(204503/500000)⟩⟩, .regular ⟨.polynomial 44,[163, 11],⟨areaIndex (2,3,5),true,(736441/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[197, 33, 5],⟨areaIndex (0,3,4),true,(100347/250000)⟩⟩, .regular ⟨.polynomial 46,[10, 11, 158],⟨areaIndex (0,5,8),true,(7319/25000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(7319/25000)⟩, ⟨areaIndex (0,3,4),true,(100347/250000)⟩, ⟨areaIndex (2,3,5),true,(736441/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(204503/500000)⟩, ⟨areaIndex (0,5,7),false,(383259/500000)⟩, ⟨areaIndex (0,1,7),true,(126143/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(14363/100000)⟩, ⟨areaIndex (3,4,8),true,(93537/500000)⟩, ⟨areaIndex (3,4,6),true,(8333/50000)⟩,
   ⟨areaIndex (2,8,9),true,(137347/1000000)⟩, ⟨areaIndex (1,5,8),false,(528437/1000000)⟩, ⟨areaIndex (0,5,6),true,(18911/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 49,[34, 183, 7],⟨areaIndex (1,3,4),true,(426243/1000000)⟩⟩, .regular ⟨.polynomial 50,[184, 22, 7],⟨areaIndex (1,4,7),true,(25023/62500)⟩⟩,
   .regular ⟨.polynomial 51,[184, 20, 161],⟨areaIndex (1,5,8),true,(314773/1000000)⟩⟩, .regular ⟨.polynomial 69,[180, 39, 16],⟨areaIndex (2,3,4),true,(83723/250000)⟩⟩,
   .regular ⟨.polynomial 52,[92, 181, 7],⟨areaIndex (3,5,7),false,(202497/500000)⟩⟩, .regular ⟨.polynomial 53,[177, 14, 162],⟨areaIndex (2,5,9),true,(323347/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[172, 171, 28],⟨areaIndex (3,8,9),true,(36761/125000)⟩⟩, .regular ⟨.polynomial 54,[219, 200, 216, 51, 161],⟨areaIndex (0,1,9),true,(95241/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 185, 194, 4, 155],⟨areaIndex (3,4,7),true,(25499/250000)⟩⟩, .regular ⟨.polynomial 1,[196, 186, 195, 11, 156],⟨areaIndex (3,5,7),true,(203989/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[205, 167, 10, 43, 158],⟨areaIndex (5,7,8),true,(137067/1000000)⟩⟩, .regular ⟨.polynomial 57,[198, 168, 8, 34, 149],⟨areaIndex (3,5,8),true,(3766/15625)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(3766/15625)⟩, ⟨areaIndex (5,7,8),true,(137067/1000000)⟩, ⟨areaIndex (3,5,7),true,(203989/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(25499/250000)⟩, ⟨areaIndex (0,1,9),true,(95241/1000000)⟩, ⟨areaIndex (3,8,9),true,(36761/125000)⟩,
   ⟨areaIndex (2,5,9),true,(323347/1000000)⟩, ⟨areaIndex (3,5,7),false,(202497/500000)⟩, ⟨areaIndex (2,3,4),true,(83723/250000)⟩,
   ⟨areaIndex (1,5,8),true,(314773/1000000)⟩, ⟨areaIndex (1,4,7),true,(25023/62500)⟩, ⟨areaIndex (1,3,4),true,(426243/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 58,[198, 15, 193, 189, 7],⟨areaIndex (1,2,7),true,(126643/500000)⟩⟩, .regular ⟨.polynomial 13,[5, 7, 206, 202, 151],⟨areaIndex (0,2,9),true,(20273/200000)⟩⟩,
   .regular ⟨.polynomial 71,[37, 222, 193, 53, 40, 25, 157],⟨areaIndex (0,6,9),true,(214673/1000000)⟩⟩, .regular ⟨.polynomial 61,[5, 81, 196, 214, 201, 15, 158],⟨areaIndex (0,7,8),true,(113491/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[39, 82, 195, 215, 42, 16, 159],⟨areaIndex (0,8,9),true,(117249/500000)⟩⟩, .regular ⟨.polynomial 62,[18, 199, 25, 226, 214, 204, 159],⟨areaIndex (0,3,6),true,(190501/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[199, 194, 51, 46, 197, 195, 106],⟨areaIndex (1,7,9),true,(115447/500000)⟩⟩, .regular ⟨.polynomial 23,[21, 179, 13, 10, 195, 95, 152],⟨areaIndex (2,4,7),true,(145333/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[230, 9, 203, 215, 86, 96, 97],⟨areaIndex (0,4,8),true,(6087/50000)⟩⟩, .regular ⟨.polynomial 64,[232, 178, 220, 200, 87, 44, 169],⟨areaIndex (1,3,8),true,(147441/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[191, 192, 197, 187, 24, 182, 159],⟨areaIndex (5,7,9),true,(96153/500000)⟩⟩, .regular ⟨.polynomial 72,[19, 180, 192, 32, 198, 16, 111],⟨areaIndex (4,8,9),true,(175769/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(175769/1000000)⟩, ⟨areaIndex (5,7,9),true,(96153/500000)⟩, ⟨areaIndex (1,3,8),true,(147441/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(6087/50000)⟩, ⟨areaIndex (2,4,7),true,(145333/1000000)⟩, ⟨areaIndex (1,7,9),true,(115447/500000)⟩,
   ⟨areaIndex (0,3,6),true,(190501/1000000)⟩, ⟨areaIndex (0,8,9),true,(117249/500000)⟩, ⟨areaIndex (0,7,8),true,(113491/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(214673/1000000)⟩, ⟨areaIndex (0,2,9),true,(20273/200000)⟩, ⟨areaIndex (1,2,7),true,(126643/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 30,[223, 3, 31],⟨areaIndex (0,3,4),true,(200907/500000)⟩⟩, .regular ⟨.polynomial 67,[29, 9, 14],⟨areaIndex (0,5,8),false,(12899/25000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 212, 203],⟨areaIndex (1,2,3),true,(219643/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 210, 34],⟨areaIndex (1,3,4),true,(85503/200000)⟩⟩,
   .regular ⟨.polynomial 35,[214, 9, 193],⟨areaIndex (1,3,9),true,(208447/500000)⟩⟩, .regular ⟨.polynomial 37,[206, 9, 20],⟨areaIndex (2,3,4),true,(340329/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[21, 195, 190],⟨areaIndex (3,4,9),true,(71999/250000)⟩⟩, .regular ⟨.polynomial 41,[21, 196, 8],⟨areaIndex (3,5,9),true,(97859/200000)⟩⟩,
   .regular ⟨.polynomial 42,[5],⟨areaIndex (1,2,5),true,(219643/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[186, 21, 33, 232, 245, 6, 0],⟨areaIndex (1,2,8),true,(9791/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[187, 22, 34, 233, 39, 220, 215],⟨areaIndex (1,7,8),true,(165581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[188, 23, 35, 234, 27, 6, 214],⟨areaIndex (1,8,9),true,(531/2000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(531/2000)⟩, ⟨areaIndex (1,7,8),true,(165581/1000000)⟩, ⟨areaIndex (1,2,8),true,(9791/40000)⟩,
   ⟨areaIndex (1,2,5),true,(219643/500000)⟩, ⟨areaIndex (3,5,9),true,(97859/200000)⟩, ⟨areaIndex (3,4,9),true,(71999/250000)⟩,
   ⟨areaIndex (2,3,4),true,(340329/1000000)⟩, ⟨areaIndex (1,3,9),true,(208447/500000)⟩, ⟨areaIndex (1,3,4),true,(85503/200000)⟩,
   ⟨areaIndex (1,2,3),true,(219643/500000)⟩, ⟨areaIndex (0,5,8),false,(12899/25000)⟩, ⟨areaIndex (0,3,4),true,(200907/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[188, 199, 47, 233, 41, 34, 217],⟨areaIndex (1,6,7),true,(261503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[189, 200, 48, 234, 103, 220, 34],⟨areaIndex (1,6,8),true,(64869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[12, 197, 50, 49, 233, 27],⟨areaIndex (5,6,7),true,(15021/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[187, 196, 22, 39, 14, 208, 8],⟨areaIndex (3,4,8),true,(47623/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[188, 197, 23, 40, 235, 17],⟨areaIndex (5,7,8),true,(68649/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[188, 218, 227, 28, 13, 11],⟨areaIndex (3,4,7),true,(20579/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[188, 216, 225, 8, 23, 212, 202],⟨areaIndex (7,8,9),true,(13691/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[183, 19, 7, 226, 251, 240, 28],⟨areaIndex (0,6,8),true,(106159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[121, 5, 7, 226, 253, 239],⟨areaIndex (0,5,6),true,(94733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[122, 4, 10, 42, 122],⟨areaIndex (1,5,8),false,(525887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[123, 5, 11, 43, 235, 40, 216],⟨areaIndex (2,8,9),true,(139021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[1, 206, 9, 229, 19, 216, 7],⟨areaIndex (3,4,6),true,(169397/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(169397/1000000)⟩, ⟨areaIndex (2,8,9),true,(139021/1000000)⟩, ⟨areaIndex (1,5,8),false,(525887/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(94733/1000000)⟩, ⟨areaIndex (0,6,8),true,(106159/1000000)⟩, ⟨areaIndex (7,8,9),true,(13691/125000)⟩,
   ⟨areaIndex (3,4,7),true,(20579/200000)⟩, ⟨areaIndex (5,7,8),true,(68649/500000)⟩, ⟨areaIndex (3,4,8),true,(47623/250000)⟩,
   ⟨areaIndex (5,6,7),true,(15021/100000)⟩, ⟨areaIndex (1,6,8),true,(64869/500000)⟩, ⟨areaIndex (1,6,7),true,(261503/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[186, 205, 12, 45, 20, 217, 17],⟨areaIndex (3,4,8),true,(191337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[187, 206, 13, 46, 47, 125, 209],⟨areaIndex (4,7,8),true,(145059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[138, 40, 53, 227, 262, 261, 259],⟨areaIndex (0,1,7),true,(128287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[139, 41, 54, 228, 205, 204],⟨areaIndex (0,5,7),false,(15329/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[187, 212, 217, 10, 54, 227, 46],⟨areaIndex (2,5,7),true,(82703/200000)⟩⟩, .regular ⟨.polynomial 44,[219, 12],⟨areaIndex (2,3,5),true,(184287/250000)⟩⟩,
   .regular ⟨.polynomial 45,[253, 33, 5],⟨areaIndex (0,3,4),true,(406077/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 11, 214],⟨areaIndex (0,5,8),true,(73473/250000)⟩⟩,
   .regular ⟨.polynomial 49,[34, 239, 7],⟨areaIndex (1,3,4),true,(215889/500000)⟩⟩, .regular ⟨.polynomial 50,[240, 22, 7],⟨areaIndex (1,4,7),true,(10091/25000)⟩⟩,
   .regular ⟨.polynomial 51,[240, 20, 217],⟨areaIndex (1,5,8),true,(157869/500000)⟩⟩, .regular ⟨.polynomial 69,[236, 39, 17],⟨areaIndex (2,3,4),true,(85307/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(85307/250000)⟩, ⟨areaIndex (1,5,8),true,(157869/500000)⟩, ⟨areaIndex (1,4,7),true,(10091/25000)⟩,
   ⟨areaIndex (1,3,4),true,(215889/500000)⟩, ⟨areaIndex (0,5,8),true,(73473/250000)⟩, ⟨areaIndex (0,3,4),true,(406077/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(184287/250000)⟩, ⟨areaIndex (2,5,7),true,(82703/200000)⟩, ⟨areaIndex (0,5,7),false,(15329/20000)⟩,
   ⟨areaIndex (0,1,7),true,(128287/1000000)⟩, ⟨areaIndex (4,7,8),true,(145059/1000000)⟩, ⟨areaIndex (3,4,8),true,(191337/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 52,[148, 237, 7],⟨areaIndex (3,5,7),false,(80097/200000)⟩⟩, .regular ⟨.polynomial 53,[233, 14, 218],⟨areaIndex (2,5,9),true,(325021/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[228, 227, 19],⟨areaIndex (3,8,9),true,(36941/125000)⟩⟩, .regular ⟨.polynomial 54,[275, 256, 272, 49, 217],⟨areaIndex (0,1,9),true,(23833/250000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 241, 250, 4, 211],⟨areaIndex (3,4,7),true,(103587/1000000)⟩⟩, .regular ⟨.polynomial 1,[252, 242, 251, 11, 212],⟨areaIndex (3,5,7),true,(51021/250000)⟩⟩,
   .regular ⟨.polynomial 4,[261, 223, 10, 43, 214],⟨areaIndex (5,7,8),true,(27509/200000)⟩⟩, .regular ⟨.polynomial 57,[254, 224, 8, 35, 205],⟨areaIndex (3,5,8),true,(241957/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[254, 15, 249, 245, 7],⟨areaIndex (1,2,7),true,(51437/200000)⟩⟩, .regular ⟨.polynomial 13,[5, 7, 262, 258, 207],⟨areaIndex (0,2,9),true,(50783/500000)⟩⟩,
   .regular ⟨.polynomial 71,[38, 278, 249, 52, 41, 25, 213],⟨areaIndex (0,6,9),true,(219361/1000000)⟩⟩, .regular ⟨.polynomial 60,[44, 15, 17, 137, 38, 270, 214],⟨areaIndex (0,2,8),true,(246851/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(246851/1000000)⟩, ⟨areaIndex (0,6,9),true,(219361/1000000)⟩, ⟨areaIndex (0,2,9),true,(50783/500000)⟩,
   ⟨areaIndex (1,2,7),true,(51437/200000)⟩, ⟨areaIndex (3,5,8),true,(241957/1000000)⟩, ⟨areaIndex (5,7,8),true,(27509/200000)⟩,
   ⟨areaIndex (3,5,7),true,(51021/250000)⟩, ⟨areaIndex (3,4,7),true,(103587/1000000)⟩, ⟨areaIndex (0,1,9),true,(23833/250000)⟩,
   ⟨areaIndex (3,8,9),true,(36941/125000)⟩, ⟨areaIndex (2,5,9),true,(325021/1000000)⟩, ⟨areaIndex (3,5,7),false,(80097/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 61,[6, 138, 253, 271, 258, 16, 215],⟨areaIndex (0,7,8),true,(113607/1000000)⟩⟩, .regular ⟨.polynomial 16,[41, 139, 252, 272, 44, 17, 216],⟨areaIndex (0,8,9),true,(238841/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[19, 256, 26, 283, 271, 261, 216],⟨areaIndex (0,3,6),true,(95773/500000)⟩⟩, .regular ⟨.polynomial 20,[256, 251, 52, 48, 254, 252, 163],⟨areaIndex (1,7,9),true,(235459/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[22, 236, 14, 11, 252, 152, 209],⟨areaIndex (2,4,7),true,(36567/250000)⟩⟩, .regular ⟨.polynomial 25,[287, 10, 260, 272, 143, 153, 154],⟨areaIndex (0,4,8),true,(121821/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[289, 235, 277, 257, 144, 46, 226],⟨areaIndex (1,3,8),true,(36897/250000)⟩⟩, .regular ⟨.polynomial 28,[248, 249, 254, 244, 25, 239, 216],⟨areaIndex (5,7,9),true,(192417/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[20, 237, 249, 33, 255, 17, 168],⟨areaIndex (4,8,9),true,(88607/500000)⟩⟩, .regular ⟨.polynomial 30,[280, 3, 32],⟨areaIndex (0,3,4),true,(203079/500000)⟩⟩,
   .regular ⟨.polynomial 67,[30, 9, 15],⟨areaIndex (0,5,8),false,(257649/500000)⟩⟩, .regular ⟨.polynomial 32,[14, 269, 260],⟨areaIndex (1,2,3),true,(88637/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(88637/200000)⟩, ⟨areaIndex (0,5,8),false,(257649/500000)⟩, ⟨areaIndex (0,3,4),true,(203079/500000)⟩,
   ⟨areaIndex (4,8,9),true,(88607/500000)⟩, ⟨areaIndex (5,7,9),true,(192417/1000000)⟩, ⟨areaIndex (1,3,8),true,(36897/250000)⟩,
   ⟨areaIndex (0,4,8),true,(121821/1000000)⟩, ⟨areaIndex (2,4,7),true,(36567/250000)⟩, ⟨areaIndex (1,7,9),true,(235459/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(95773/500000)⟩, ⟨areaIndex (0,8,9),true,(238841/1000000)⟩, ⟨areaIndex (0,7,8),true,(113607/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 34,[5, 267, 35],⟨areaIndex (1,3,4),true,(17277/40000)⟩⟩, .regular ⟨.polynomial 35,[271, 9, 250],⟨areaIndex (1,3,9),true,(421459/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[263, 9, 21],⟨areaIndex (2,3,4),true,(68571/200000)⟩⟩, .regular ⟨.polynomial 68,[22, 252, 247],⟨areaIndex (3,4,9),true,(289587/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[22, 253, 8],⟨areaIndex (3,5,9),true,(489501/1000000)⟩⟩, .regular ⟨.polynomial 42,[5],⟨areaIndex (1,2,5),true,(88637/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[243, 22, 34, 289, 302, 6, 0],⟨areaIndex (1,2,8),true,(123467/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[244, 23, 35, 290, 40, 277, 272],⟨areaIndex (1,7,8),true,(33241/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[245, 24, 36, 291, 28, 6, 271],⟨areaIndex (1,8,9),true,(267489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[245, 256, 48, 290, 42, 35, 274],⟨areaIndex (1,6,7),true,(65893/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[246, 257, 49, 291, 160, 277, 35],⟨areaIndex (1,6,8),true,(32473/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[12, 254, 51, 50, 290, 28],⟨areaIndex (5,6,7),true,(75269/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(75269/500000)⟩, ⟨areaIndex (1,6,8),true,(32473/250000)⟩, ⟨areaIndex (1,6,7),true,(65893/250000)⟩,
   ⟨areaIndex (1,8,9),true,(267489/1000000)⟩, ⟨areaIndex (1,7,8),true,(33241/200000)⟩, ⟨areaIndex (1,2,8),true,(123467/500000)⟩,
   ⟨areaIndex (1,2,5),true,(88637/200000)⟩, ⟨areaIndex (3,5,9),true,(489501/1000000)⟩, ⟨areaIndex (3,4,9),true,(289587/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(68571/200000)⟩, ⟨areaIndex (1,3,9),true,(421459/1000000)⟩, ⟨areaIndex (1,3,4),true,(17277/40000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[244, 253, 22, 40, 14, 265, 8],⟨areaIndex (3,4,8),true,(191733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[245, 254, 23, 41, 292, 17],⟨areaIndex (5,7,8),true,(68791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[245, 275, 284, 29, 164, 26, 297],⟨areaIndex (0,7,8),true,(28673/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[246, 276, 285, 30, 14, 12],⟨areaIndex (3,4,7),true,(6489/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[246, 274, 283, 9, 24, 270, 260],⟨areaIndex (7,8,9),true,(4403/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[241, 20, 8, 284, 309, 298, 30],⟨areaIndex (0,6,8),true,(53333/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[179, 6, 8, 284, 311, 297],⟨areaIndex (0,5,6),true,(94769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[180, 5, 11, 44, 180],⟨areaIndex (1,5,8),false,(524979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[181, 6, 12, 45, 293, 42, 274],⟨areaIndex (2,8,9),true,(13953/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[1, 264, 10, 287, 20, 274, 8],⟨areaIndex (3,4,6),true,(170531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[244, 263, 13, 47, 21, 275, 18],⟨areaIndex (3,4,8),true,(192507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[245, 264, 14, 48, 49, 183, 267],⟨areaIndex (4,7,8),true,(29109/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(29109/200000)⟩, ⟨areaIndex (3,4,8),true,(192507/1000000)⟩, ⟨areaIndex (3,4,6),true,(170531/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(13953/100000)⟩, ⟨areaIndex (1,5,8),false,(524979/1000000)⟩, ⟨areaIndex (0,5,6),true,(94769/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(53333/500000)⟩, ⟨areaIndex (7,8,9),true,(4403/40000)⟩, ⟨areaIndex (3,4,7),true,(6489/62500)⟩,
   ⟨areaIndex (0,7,8),true,(28673/250000)⟩, ⟨areaIndex (5,7,8),true,(68791/500000)⟩, ⟨areaIndex (3,4,8),true,(191733/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[196, 42, 55, 285, 320, 319, 317],⟨areaIndex (0,1,7),true,(32169/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[197, 43, 56, 286, 263, 262],⟨areaIndex (0,5,7),false,(766439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[245, 270, 275, 10, 56, 285, 48],⟨areaIndex (2,5,7),true,(51837/125000)⟩⟩, .regular ⟨.polynomial 44,[277, 13],⟨areaIndex (2,3,5),true,(92179/125000)⟩⟩,
   .regular ⟨.polynomial 45,[311, 34, 5],⟨areaIndex (0,3,4),true,(12729/31250)⟩⟩, .regular ⟨.polynomial 46,[10, 11, 272],⟨areaIndex (0,5,8),true,(58887/200000)⟩⟩,
   .regular ⟨.polynomial 49,[35, 297, 7],⟨areaIndex (1,3,4),true,(86619/200000)⟩⟩, .regular ⟨.polynomial 50,[298, 23, 7],⟨areaIndex (1,4,7),true,(1619/4000)⟩⟩,
   .regular ⟨.polynomial 51,[298, 21, 275],⟨areaIndex (1,5,8),true,(78973/250000)⟩⟩, .regular ⟨.polynomial 69,[294, 40, 17],⟨areaIndex (2,3,4),true,(85773/250000)⟩⟩,
   .regular ⟨.polynomial 52,[206, 295, 7],⟨areaIndex (3,5,7),false,(49913/125000)⟩⟩, .regular ⟨.polynomial 53,[291, 14, 276],⟨areaIndex (2,5,9),true,(32553/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(32553/100000)⟩, ⟨areaIndex (3,5,7),false,(49913/125000)⟩, ⟨areaIndex (2,3,4),true,(85773/250000)⟩,
   ⟨areaIndex (1,5,8),true,(78973/250000)⟩, ⟨areaIndex (1,4,7),true,(1619/4000)⟩, ⟨areaIndex (1,3,4),true,(86619/200000)⟩,
   ⟨areaIndex (0,5,8),true,(58887/200000)⟩, ⟨areaIndex (0,3,4),true,(12729/31250)⟩, ⟨areaIndex (2,3,5),true,(92179/125000)⟩,
   ⟨areaIndex (2,5,7),true,(51837/125000)⟩, ⟨areaIndex (0,5,7),false,(766439/1000000)⟩, ⟨areaIndex (0,1,7),true,(32169/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 70,[286, 285, 19],⟨areaIndex (3,8,9),true,(11843/40000)⟩⟩, .regular ⟨.polynomial 54,[333, 314, 330, 51, 275],⟨areaIndex (0,1,9),true,(23839/250000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 299, 308, 4, 269],⟨areaIndex (3,4,7),true,(104013/1000000)⟩⟩, .regular ⟨.polynomial 1,[310, 300, 309, 11, 270],⟨areaIndex (3,5,7),true,(102061/500000)⟩⟩,
   .regular ⟨.polynomial 4,[319, 281, 10, 44, 272],⟨areaIndex (5,7,8),true,(137701/1000000)⟩⟩, .regular ⟨.polynomial 57,[312, 282, 8, 36, 263],⟨areaIndex (3,5,8),true,(121053/500000)⟩⟩,
   .regular ⟨.polynomial 58,[312, 15, 307, 303, 7],⟨areaIndex (1,2,7),true,(258221/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 7, 320, 316, 265],⟨areaIndex (0,2,9),true,(50813/500000)⟩⟩,
   .regular ⟨.polynomial 71,[39, 336, 307, 53, 42, 25, 271],⟨areaIndex (0,6,9),true,(44113/200000)⟩⟩, .regular ⟨.polynomial 60,[45, 15, 17, 195, 39, 328, 272],⟨areaIndex (0,2,8),true,(248647/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 196, 309, 329, 44, 16, 273],⟨areaIndex (0,8,9),true,(3757/15625)⟩⟩, .regular ⟨.polynomial 62,[18, 313, 25, 340, 328, 318, 273],⟨areaIndex (0,3,6),true,(95941/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(95941/500000)⟩, ⟨areaIndex (0,8,9),true,(3757/15625)⟩, ⟨areaIndex (0,2,8),true,(248647/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(44113/200000)⟩, ⟨areaIndex (0,2,9),true,(50813/500000)⟩, ⟨areaIndex (1,2,7),true,(258221/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(121053/500000)⟩, ⟨areaIndex (5,7,8),true,(137701/1000000)⟩, ⟨areaIndex (3,5,7),true,(102061/500000)⟩,
   ⟨areaIndex (3,4,7),true,(104013/1000000)⟩, ⟨areaIndex (0,1,9),true,(23839/250000)⟩, ⟨areaIndex (3,8,9),true,(11843/40000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 20,[313, 308, 52, 48, 311, 309, 220],⟨areaIndex (1,7,9),true,(236339/1000000)⟩⟩, .regular ⟨.polynomial 23,[21, 293, 13, 10, 309, 209, 266],⟨areaIndex (2,4,7),true,(73269/500000)⟩⟩,
   .regular ⟨.polynomial 25,[344, 9, 317, 329, 200, 210, 211],⟨areaIndex (0,4,8),true,(121847/1000000)⟩⟩, .regular ⟨.polynomial 64,[346, 292, 334, 314, 201, 46, 283],⟨areaIndex (1,3,8),true,(36903/250000)⟩⟩,
   .regular ⟨.polynomial 28,[305, 306, 311, 301, 24, 296, 273],⟨areaIndex (5,7,9),true,(96231/500000)⟩⟩, .regular ⟨.polynomial 72,[19, 294, 306, 32, 312, 16, 225],⟨areaIndex (4,8,9),true,(88847/500000)⟩⟩,
   .regular ⟨.polynomial 67,[28, 39, 13],⟨areaIndex (0,5,8),false,(257023/500000)⟩⟩, .regular ⟨.polynomial 32,[12, 325, 316],⟨areaIndex (1,2,3),true,(444221/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 323, 33],⟨areaIndex (1,3,4),true,(433119/1000000)⟩⟩, .regular ⟨.polynomial 35,[327, 8, 306],⟨areaIndex (1,3,9),true,(422339/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[319, 8, 19],⟨areaIndex (2,3,4),true,(343551/1000000)⟩⟩, .regular ⟨.polynomial 68,[20, 308, 303],⟨areaIndex (3,4,9),true,(290013/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(290013/1000000)⟩, ⟨areaIndex (2,3,4),true,(343551/1000000)⟩, ⟨areaIndex (1,3,9),true,(422339/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(433119/1000000)⟩, ⟨areaIndex (1,2,3),true,(444221/1000000)⟩, ⟨areaIndex (0,5,8),false,(257023/500000)⟩,
   ⟨areaIndex (4,8,9),true,(88847/500000)⟩, ⟨areaIndex (5,7,9),true,(96231/500000)⟩, ⟨areaIndex (1,3,8),true,(36903/250000)⟩,
   ⟨areaIndex (0,4,8),true,(121847/1000000)⟩, ⟨areaIndex (2,4,7),true,(73269/500000)⟩, ⟨areaIndex (1,7,9),true,(236339/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 41,[20, 309, 7],⟨areaIndex (3,5,9),true,(30599/62500)⟩⟩, .regular ⟨.polynomial 42,[5],⟨areaIndex (1,2,5),true,(444221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[299, 20, 32, 345, 358, 6, 0],⟨areaIndex (1,2,8),true,(123803/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[300, 21, 33, 346, 38, 333, 328],⟨areaIndex (1,7,8),true,(83159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[301, 22, 34, 347, 26, 6, 327],⟨areaIndex (1,8,9),true,(133999/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[301, 312, 46, 346, 40, 33, 330],⟨areaIndex (1,6,7),true,(264033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[302, 313, 47, 347, 216, 333, 33],⟨areaIndex (1,6,8),true,(129917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[12, 310, 49, 48, 346, 26],⟨areaIndex (5,6,7),true,(150943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[300, 309, 21, 38, 347, 15],⟨areaIndex (5,7,8),true,(34429/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[300, 330, 339, 26, 219, 23, 352],⟨areaIndex (0,7,8),true,(28733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[301, 331, 340, 27, 13, 11],⟨areaIndex (3,4,7),true,(52039/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[301, 329, 338, 8, 22, 325, 315],⟨areaIndex (7,8,9),true,(110181/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(110181/1000000)⟩, ⟨areaIndex (3,4,7),true,(52039/500000)⟩, ⟨areaIndex (0,7,8),true,(28733/250000)⟩,
   ⟨areaIndex (5,7,8),true,(34429/250000)⟩, ⟨areaIndex (5,6,7),true,(150943/1000000)⟩, ⟨areaIndex (1,6,8),true,(129917/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(264033/1000000)⟩, ⟨areaIndex (1,8,9),true,(133999/500000)⟩, ⟨areaIndex (1,7,8),true,(83159/500000)⟩,
   ⟨areaIndex (1,2,8),true,(123803/500000)⟩, ⟨areaIndex (1,2,5),true,(444221/1000000)⟩, ⟨areaIndex (3,5,9),true,(30599/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[296, 18, 7, 339, 364, 353, 27],⟨areaIndex (0,6,8),true,(26699/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[234, 5, 7, 339, 366, 352],⟨areaIndex (0,5,6),true,(18963/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[235, 5, 10, 41, 235],⟨areaIndex (1,5,8),false,(131183/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[236, 6, 11, 42, 348, 39, 329],⟨areaIndex (2,8,9),true,(8729/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[1, 319, 9, 342, 19, 329, 53],⟨areaIndex (3,4,6),true,(42729/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[299, 318, 12, 44, 20, 330, 17],⟨areaIndex (3,4,8),true,(241/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[300, 319, 13, 45, 46, 238, 322],⟨areaIndex (4,7,8),true,(4553/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[251, 39, 52, 340, 375, 374, 372],⟨areaIndex (0,1,7),true,(64389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[252, 40, 53, 341, 318, 317],⟨areaIndex (0,5,7),false,(153287/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[300, 325, 330, 10, 53, 340, 45],⟨areaIndex (2,5,7),true,(415067/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[332, 13],⟨areaIndex (2,3,5),true,(368783/500000)⟩⟩, .regular ⟨.polynomial 45,[366, 32, 5],⟨areaIndex (0,3,4),true,(407647/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(407647/1000000)⟩, ⟨areaIndex (2,3,5),true,(368783/500000)⟩, ⟨areaIndex (2,5,7),true,(415067/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(153287/200000)⟩, ⟨areaIndex (0,1,7),true,(64389/500000)⟩, ⟨areaIndex (4,7,8),true,(4553/31250)⟩,
   ⟨areaIndex (3,4,8),true,(241/1250)⟩, ⟨areaIndex (3,4,6),true,(42729/250000)⟩, ⟨areaIndex (2,8,9),true,(8729/62500)⟩,
   ⟨areaIndex (1,5,8),false,(131183/250000)⟩, ⟨areaIndex (0,5,6),true,(18963/200000)⟩, ⟨areaIndex (0,6,8),true,(26699/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 46,[10, 11, 327],⟨areaIndex (0,5,8),true,(294611/1000000)⟩⟩, .regular ⟨.polynomial 49,[33, 352, 7],⟨areaIndex (1,3,4),true,(108353/250000)⟩⟩,
   .regular ⟨.polynomial 50,[353, 22, 7],⟨areaIndex (1,4,7),true,(202507/500000)⟩⟩, .regular ⟨.polynomial 51,[353, 20, 330],⟨areaIndex (1,5,8),true,(315917/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[349, 38, 17],⟨areaIndex (2,3,4),true,(5369/15625)⟩⟩, .regular ⟨.polynomial 52,[261, 350, 7],⟨areaIndex (3,5,7),false,(398933/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[346, 14, 331],⟨areaIndex (2,5,9),true,(10177/31250)⟩⟩, .regular ⟨.polynomial 70,[341, 340, 19],⟨areaIndex (3,8,9),true,(296181/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[388, 369, 385, 48, 330],⟨areaIndex (0,1,9),true,(95363/1000000)⟩⟩, .regular ⟨.polynomial 55,[7, 354, 363, 4, 324],⟨areaIndex (3,4,7),true,(52063/500000)⟩⟩,
   .regular ⟨.polynomial 1,[365, 355, 364, 11, 325],⟨areaIndex (3,5,7),true,(10207/50000)⟩⟩, .regular ⟨.polynomial 4,[374, 336, 10, 42, 327],⟨areaIndex (5,7,8),true,(27551/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(27551/200000)⟩, ⟨areaIndex (3,5,7),true,(10207/50000)⟩, ⟨areaIndex (3,4,7),true,(52063/500000)⟩,
   ⟨areaIndex (0,1,9),true,(95363/1000000)⟩, ⟨areaIndex (3,8,9),true,(296181/1000000)⟩, ⟨areaIndex (2,5,9),true,(10177/31250)⟩,
   ⟨areaIndex (3,5,7),false,(398933/1000000)⟩, ⟨areaIndex (2,3,4),true,(5369/15625)⟩, ⟨areaIndex (1,5,8),true,(315917/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(202507/500000)⟩, ⟨areaIndex (1,3,4),true,(108353/250000)⟩, ⟨areaIndex (0,5,8),true,(294611/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 57,[367, 337, 8, 35, 318],⟨areaIndex (3,5,8),true,(242147/1000000)⟩⟩, .regular ⟨.polynomial 58,[367, 15, 362, 358, 7],⟨areaIndex (1,2,7),true,(258547/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 7, 375, 371, 320],⟨areaIndex (0,2,9),true,(50821/500000)⟩⟩, .regular ⟨.polynomial 71,[38, 391, 362, 51, 41, 25, 326],⟨areaIndex (0,6,9),true,(13807/62500)⟩⟩,
   .regular ⟨.polynomial 60,[44, 15, 17, 250, 38, 383, 327],⟨areaIndex (0,2,8),true,(49829/200000)⟩⟩, .regular ⟨.polynomial 16,[40, 251, 364, 384, 43, 16, 328],⟨areaIndex (0,8,9),true,(240793/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 368, 25, 395, 383, 373, 328],⟨areaIndex (0,3,6),true,(191981/1000000)⟩⟩, .regular ⟨.polynomial 20,[368, 363, 50, 47, 366, 364, 275],⟨areaIndex (1,7,9),true,(236581/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[21, 348, 13, 10, 364, 264, 321],⟨areaIndex (2,4,7),true,(18327/125000)⟩⟩, .regular ⟨.polynomial 25,[399, 9, 372, 384, 255, 265, 266],⟨areaIndex (0,4,8),true,(1904/15625)⟩⟩,
   .regular ⟨.polynomial 64,[401, 347, 389, 369, 256, 45, 338],⟨areaIndex (1,3,8),true,(73811/500000)⟩⟩, .regular ⟨.polynomial 28,[360, 361, 366, 356, 24, 351, 328],⟨areaIndex (5,7,9),true,(192483/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(192483/1000000)⟩, ⟨areaIndex (1,3,8),true,(73811/500000)⟩, ⟨areaIndex (0,4,8),true,(1904/15625)⟩,
   ⟨areaIndex (2,4,7),true,(18327/125000)⟩, ⟨areaIndex (1,7,9),true,(236581/1000000)⟩, ⟨areaIndex (0,3,6),true,(191981/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(240793/1000000)⟩, ⟨areaIndex (0,2,8),true,(49829/200000)⟩, ⟨areaIndex (0,6,9),true,(13807/62500)⟩,
   ⟨areaIndex (0,2,9),true,(50821/500000)⟩, ⟨areaIndex (1,2,7),true,(258547/1000000)⟩, ⟨areaIndex (3,5,8),true,(242147/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 72,[19, 349, 361, 32, 367, 16, 280],⟨areaIndex (4,8,9),true,(177807/1000000)⟩⟩, .regular ⟨.polynomial 67,[28, 39, 13],⟨areaIndex (0,5,8),false,(128437/250000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 380, 371],⟨areaIndex (1,2,3),true,(444547/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 378, 33],⟨areaIndex (1,3,4),true,(216711/500000)⟩⟩,
   .regular ⟨.polynomial 35,[382, 8, 361],⟨areaIndex (1,3,9),true,(422581/1000000)⟩⟩, .regular ⟨.polynomial 37,[374, 8, 19],⟨areaIndex (2,3,4),true,(171871/500000)⟩⟩,
   .regular ⟨.polynomial 68,[20, 363, 358],⟨areaIndex (3,4,9),true,(145063/500000)⟩⟩, .regular ⟨.polynomial 41,[20, 364, 7],⟨areaIndex (3,5,9),true,(489623/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[5],⟨areaIndex (1,2,5),true,(444547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[354, 20, 32, 400, 413, 6, 0],⟨areaIndex (1,2,8),true,(12391/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[355, 21, 33, 401, 38, 388, 383],⟨areaIndex (1,7,8),true,(41587/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[356, 22, 34, 402, 26, 6, 382],⟨areaIndex (1,8,9),true,(67037/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(67037/250000)⟩, ⟨areaIndex (1,7,8),true,(41587/250000)⟩, ⟨areaIndex (1,2,8),true,(12391/50000)⟩,
   ⟨areaIndex (1,2,5),true,(444547/1000000)⟩, ⟨areaIndex (3,5,9),true,(489623/1000000)⟩, ⟨areaIndex (3,4,9),true,(145063/500000)⟩,
   ⟨areaIndex (2,3,4),true,(171871/500000)⟩, ⟨areaIndex (1,3,9),true,(422581/1000000)⟩, ⟨areaIndex (1,3,4),true,(216711/500000)⟩,
   ⟨areaIndex (1,2,3),true,(444547/1000000)⟩, ⟨areaIndex (0,5,8),false,(128437/250000)⟩, ⟨areaIndex (4,8,9),true,(177807/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[356, 367, 46, 401, 40, 33, 385],⟨areaIndex (1,6,7),true,(264167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[357, 368, 47, 402, 271, 388, 33],⟨areaIndex (1,6,8),true,(129921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[12, 365, 49, 48, 401, 26],⟨areaIndex (5,6,7),true,(151053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[355, 364, 21, 38, 402, 15],⟨areaIndex (5,7,8),true,(68881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[355, 385, 394, 26, 274, 23, 407],⟨areaIndex (0,7,8),true,(114999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[356, 386, 395, 27, 13, 11],⟨areaIndex (3,4,7),true,(6509/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[356, 384, 393, 8, 22, 380, 370],⟨areaIndex (7,8,9),true,(11021/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[351, 18, 7, 394, 419, 408, 27],⟨areaIndex (0,6,8),true,(106833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[289, 5, 7, 394, 421, 407],⟨areaIndex (0,5,6),true,(94827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[290, 5, 10, 41, 290],⟨areaIndex (1,5,8),false,(32791/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[291, 6, 11, 42, 403, 39, 384],⟨areaIndex (2,8,9),true,(139699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[1, 374, 9, 397, 19, 384, 53],⟨areaIndex (3,4,6),true,(171033/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(171033/1000000)⟩, ⟨areaIndex (2,8,9),true,(139699/1000000)⟩, ⟨areaIndex (1,5,8),false,(32791/62500)⟩,
   ⟨areaIndex (0,5,6),true,(94827/1000000)⟩, ⟨areaIndex (0,6,8),true,(106833/1000000)⟩, ⟨areaIndex (7,8,9),true,(11021/100000)⟩,
   ⟨areaIndex (3,4,7),true,(6509/62500)⟩, ⟨areaIndex (0,7,8),true,(114999/1000000)⟩, ⟨areaIndex (5,7,8),true,(68881/500000)⟩,
   ⟨areaIndex (5,6,7),true,(151053/1000000)⟩, ⟨areaIndex (1,6,8),true,(129921/1000000)⟩, ⟨areaIndex (1,6,7),true,(264167/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[354, 373, 12, 44, 20, 385, 17],⟨areaIndex (3,4,8),true,(192873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[355, 374, 13, 45, 46, 293, 377],⟨areaIndex (4,7,8),true,(72867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[306, 39, 52, 395, 430, 429, 427],⟨areaIndex (0,1,7),true,(12881/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[307, 40, 53, 396, 373, 372],⟨areaIndex (0,5,7),false,(766433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[355, 380, 385, 10, 53, 395, 45],⟨areaIndex (2,5,7),true,(51897/125000)⟩⟩, .regular ⟨.polynomial 44,[387, 13],⟨areaIndex (2,3,5),true,(184403/250000)⟩⟩,
   .regular ⟨.polynomial 45,[421, 32, 5],⟨areaIndex (0,3,4),true,(407729/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 11, 382],⟨areaIndex (0,5,8),true,(14733/50000)⟩⟩,
   .regular ⟨.polynomial 49,[33, 407, 7],⟨areaIndex (1,3,4),true,(86699/200000)⟩⟩, .regular ⟨.polynomial 50,[408, 22, 7],⟨areaIndex (1,4,7),true,(202541/500000)⟩⟩,
   .regular ⟨.polynomial 51,[408, 20, 385],⟨areaIndex (1,5,8),true,(315921/1000000)⟩⟩, .regular ⟨.polynomial 69,[404, 38, 17],⟨areaIndex (2,3,4),true,(4297/12500)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(4297/12500)⟩, ⟨areaIndex (1,5,8),true,(315921/1000000)⟩, ⟨areaIndex (1,4,7),true,(202541/500000)⟩,
   ⟨areaIndex (1,3,4),true,(86699/200000)⟩, ⟨areaIndex (0,5,8),true,(14733/50000)⟩, ⟨areaIndex (0,3,4),true,(407729/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(184403/250000)⟩, ⟨areaIndex (2,5,7),true,(51897/125000)⟩, ⟨areaIndex (0,5,7),false,(766433/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(12881/100000)⟩, ⟨areaIndex (4,7,8),true,(72867/500000)⟩, ⟨areaIndex (3,4,8),true,(192873/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 52,[316, 405, 7],⟨areaIndex (3,5,7),false,(49853/125000)⟩⟩, .regular ⟨.polynomial 53,[401, 14, 386],⟨areaIndex (2,5,9),true,(325699/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[396, 395, 19],⟨areaIndex (3,8,9),true,(29621/100000)⟩⟩, .regular ⟨.polynomial 54,[443, 424, 440, 48, 385],⟨areaIndex (0,1,9),true,(19073/200000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 409, 418, 4, 379],⟨areaIndex (3,4,7),true,(26039/250000)⟩⟩, .regular ⟨.polynomial 1,[420, 410, 419, 11, 380],⟨areaIndex (3,5,7),true,(102073/500000)⟩⟩,
   .regular ⟨.polynomial 4,[429, 391, 10, 42, 382],⟨areaIndex (5,7,8),true,(34443/250000)⟩⟩, .regular ⟨.polynomial 57,[422, 392, 8, 35, 373],⟨areaIndex (3,5,8),true,(121081/500000)⟩⟩,
   .regular ⟨.polynomial 58,[422, 15, 417, 413, 7],⟨areaIndex (1,2,7),true,(258643/1000000)⟩⟩, .regular ⟨.polynomial 71,[37, 445, 416, 50, 40, 24, 380],⟨areaIndex (0,6,9),true,(110507/500000)⟩⟩,
   .regular ⟨.polynomial 60,[43, 14, 16, 304, 37, 437, 381],⟨areaIndex (0,2,8),true,(249299/1000000)⟩⟩, .regular ⟨.polynomial 16,[39, 305, 418, 438, 42, 15, 382],⟨areaIndex (0,8,9),true,(24089/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(24089/100000)⟩, ⟨areaIndex (0,2,8),true,(249299/1000000)⟩, ⟨areaIndex (0,6,9),true,(110507/500000)⟩,
   ⟨areaIndex (1,2,7),true,(258643/1000000)⟩, ⟨areaIndex (3,5,8),true,(121081/500000)⟩, ⟨areaIndex (5,7,8),true,(34443/250000)⟩,
   ⟨areaIndex (3,5,7),true,(102073/500000)⟩, ⟨areaIndex (3,4,7),true,(26039/250000)⟩, ⟨areaIndex (0,1,9),true,(19073/200000)⟩,
   ⟨areaIndex (3,8,9),true,(29621/100000)⟩, ⟨areaIndex (2,5,9),true,(325699/1000000)⟩, ⟨areaIndex (3,5,7),false,(49853/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 62,[17, 422, 24, 449, 437, 427, 382],⟨areaIndex (0,3,6),true,(192009/1000000)⟩⟩, .regular ⟨.polynomial 20,[422, 417, 49, 46, 420, 418, 329],⟨areaIndex (1,7,9),true,(236661/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 402, 12, 9, 418, 318, 375],⟨areaIndex (2,4,7),true,(73319/500000)⟩⟩, .regular ⟨.polynomial 25,[453, 8, 426, 438, 309, 319, 320],⟨areaIndex (0,4,8),true,(121859/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[455, 401, 443, 423, 310, 44, 392],⟨areaIndex (1,3,8),true,(73813/500000)⟩⟩, .regular ⟨.polynomial 28,[414, 415, 420, 410, 23, 405, 382],⟨areaIndex (5,7,9),true,(19249/100000)⟩⟩,
   .regular ⟨.polynomial 72,[18, 403, 415, 31, 421, 15, 334],⟨areaIndex (4,8,9),true,(88919/500000)⟩⟩, .regular ⟨.polynomial 67,[27, 38, 12],⟨areaIndex (0,5,8),false,(256831/500000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 434, 425],⟨areaIndex (1,2,3),true,(444643/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 432, 32],⟨areaIndex (1,3,4),true,(433499/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[436, 8, 415],⟨areaIndex (1,3,9),true,(422661/1000000)⟩⟩, .regular ⟨.polynomial 37,[428, 8, 18],⟨areaIndex (2,3,4),true,(171897/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(171897/500000)⟩, ⟨areaIndex (1,3,9),true,(422661/1000000)⟩, ⟨areaIndex (1,3,4),true,(433499/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(444643/1000000)⟩, ⟨areaIndex (0,5,8),false,(256831/500000)⟩, ⟨areaIndex (4,8,9),true,(88919/500000)⟩,
   ⟨areaIndex (5,7,9),true,(19249/100000)⟩, ⟨areaIndex (1,3,8),true,(73813/500000)⟩, ⟨areaIndex (0,4,8),true,(121859/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(73319/500000)⟩, ⟨areaIndex (1,7,9),true,(236661/1000000)⟩, ⟨areaIndex (0,3,6),true,(192009/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 68,[19, 417, 412],⟨areaIndex (3,4,9),true,(72539/250000)⟩⟩, .regular ⟨.polynomial 41,[19, 418, 7],⟨areaIndex (3,5,9),true,(122409/250000)⟩⟩,
   .regular ⟨.polynomial 42,[5],⟨areaIndex (1,2,5),true,(444643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[408, 19, 31, 454, 467, 6, 0],⟨areaIndex (1,2,8),true,(123941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[409, 20, 32, 455, 37, 442, 437],⟨areaIndex (1,7,8),true,(166357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[410, 21, 33, 456, 25, 6, 436],⟨areaIndex (1,8,9),true,(53639/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[410, 421, 45, 455, 39, 32, 439],⟨areaIndex (1,6,7),true,(52841/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[11, 418, 47, 46, 454, 24],⟨areaIndex (5,6,7),true,(37771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[408, 417, 20, 36, 455, 14],⟨areaIndex (5,7,8),true,(5511/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[408, 438, 447, 24, 327, 22, 460],⟨areaIndex (0,7,8),true,(5751/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[409, 439, 448, 25, 12, 10],⟨areaIndex (3,4,7),true,(104161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[409, 437, 446, 7, 21, 433, 423],⟨areaIndex (7,8,9),true,(110219/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(110219/1000000)⟩, ⟨areaIndex (3,4,7),true,(104161/1000000)⟩, ⟨areaIndex (0,7,8),true,(5751/50000)⟩,
   ⟨areaIndex (5,7,8),true,(5511/40000)⟩, ⟨areaIndex (5,6,7),true,(37771/250000)⟩, ⟨areaIndex (1,6,7),true,(52841/200000)⟩,
   ⟨areaIndex (1,8,9),true,(53639/200000)⟩, ⟨areaIndex (1,7,8),true,(166357/1000000)⟩, ⟨areaIndex (1,2,8),true,(123941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(444643/1000000)⟩, ⟨areaIndex (3,5,9),true,(122409/250000)⟩, ⟨areaIndex (3,4,9),true,(72539/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[404, 17, 6, 447, 472, 461, 26],⟨areaIndex (0,6,8),true,(21369/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[342, 5, 6, 447, 474, 460],⟨areaIndex (0,5,6),true,(94831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,1,5, false⟩,[343, 5, 9, 39, 343],⟨areaIndex (1,5,8),false,(262317/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[344, 6, 10, 40, 456, 37, 437],⟨areaIndex (2,8,9),true,(139709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 6,3,4, false⟩,[1, 427, 62, 450, 18, 437, 51],⟨areaIndex (3,4,6),true,(171063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[407, 426, 11, 42, 19, 438, 16],⟨areaIndex (3,4,8),true,(48223/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,5, false⟩,[408, 427, 12, 43, 457, 16],⟨areaIndex (3,5,8),true,(242167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[409, 428, 13, 44, 45, 347, 431],⟨areaIndex (4,7,8),true,(29149/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[360, 38, 51, 449, 484, 483, 481],⟨areaIndex (0,1,7),true,(128819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, false⟩,[361, 39, 52, 450, 427, 426],⟨areaIndex (0,5,7),false,(23951/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[409, 434, 439, 11, 52, 449, 44],⟨areaIndex (2,5,7),true,(415207/1000000)⟩⟩, .regular ⟨.polynomial 44,[441, 14],⟨areaIndex (2,3,5),true,(5901/8000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(5901/8000)⟩, ⟨areaIndex (2,5,7),true,(415207/1000000)⟩, ⟨areaIndex (0,5,7),false,(23951/31250)⟩,
   ⟨areaIndex (0,1,7),true,(128819/1000000)⟩, ⟨areaIndex (4,7,8),true,(29149/200000)⟩, ⟨areaIndex (3,5,8),true,(242167/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(48223/250000)⟩, ⟨areaIndex (3,4,6),true,(171063/1000000)⟩, ⟨areaIndex (2,8,9),true,(139709/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(262317/500000)⟩, ⟨areaIndex (0,5,6),true,(94831/1000000)⟩, ⟨areaIndex (0,6,8),true,(21369/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 45,[475, 32, 6],⟨areaIndex (0,3,4),true,(407751/1000000)⟩⟩, .regular ⟨.polynomial 46,[11, 12, 436],⟨areaIndex (0,5,8),true,(73669/250000)⟩⟩,
   .regular ⟨.polynomial 49,[33, 461, 8],⟨areaIndex (1,3,4),true,(216759/500000)⟩⟩, .regular ⟨.polynomial 50,[462, 22, 7],⟨areaIndex (1,4,7),true,(202551/500000)⟩⟩,
   .regular ⟨.polynomial 69,[457, 37, 17],⟨areaIndex (2,3,4),true,(343799/1000000)⟩⟩, .regular ⟨.polynomial 52,[369, 458, 6],⟨areaIndex (3,5,7),false,(398793/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[454, 14, 439],⟨areaIndex (2,5,9),true,(325709/1000000)⟩⟩, .regular ⟨.polynomial 70,[449, 448, 19],⟨areaIndex (3,8,9),true,(296219/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 461, 470, 3, 431],⟨areaIndex (3,4,7),true,(26041/250000)⟩⟩, .regular ⟨.polynomial 1,[472, 462, 471, 9, 432],⟨areaIndex (3,5,7),true,(51037/250000)⟩⟩,
   .regular ⟨.polynomial 4,[481, 443, 8, 40, 434],⟨areaIndex (5,7,8),true,(68889/500000)⟩⟩, .regular ⟨.polynomial 58,[473, 12, 468, 464, 5],⟨areaIndex (1,2,7),true,(258671/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(258671/1000000)⟩, ⟨areaIndex (5,7,8),true,(68889/500000)⟩, ⟨areaIndex (3,5,7),true,(51037/250000)⟩,
   ⟨areaIndex (3,4,7),true,(26041/250000)⟩, ⟨areaIndex (3,8,9),true,(296219/1000000)⟩, ⟨areaIndex (2,5,9),true,(325709/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(398793/1000000)⟩, ⟨areaIndex (2,3,4),true,(343799/1000000)⟩, ⟨areaIndex (1,4,7),true,(202551/500000)⟩,
   ⟨areaIndex (1,3,4),true,(216759/500000)⟩, ⟨areaIndex (0,5,8),true,(73669/250000)⟩, ⟨areaIndex (0,3,4),true,(407751/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 71,[34, 496, 467, 47, 37, 22, 431],⟨areaIndex (0,6,9),true,(55261/250000)⟩⟩, .regular ⟨.polynomial 16,[35, 355, 468, 488, 38, 11, 432],⟨areaIndex (0,8,9),true,(120461/500000)⟩⟩,
   .regular ⟨.polynomial 62,[13, 472, 21, 499, 487, 477, 432],⟨areaIndex (0,3,6),true,(12001/62500)⟩⟩, .regular ⟨.polynomial 20,[472, 467, 45, 42, 470, 468, 379],⟨areaIndex (1,7,9),true,(47337/200000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 452, 9, 7, 468, 368, 425],⟨areaIndex (2,4,7),true,(36661/250000)⟩⟩, .regular ⟨.polynomial 64,[504, 450, 492, 472, 359, 39, 441],⟨areaIndex (1,3,8),true,(36907/250000)⟩⟩,
   .regular ⟨.polynomial 28,[463, 464, 469, 459, 18, 454, 431],⟨areaIndex (5,7,9),true,(48123/250000)⟩⟩, .regular ⟨.polynomial 72,[14, 452, 464, 27, 470, 11, 383],⟨areaIndex (4,8,9),true,(177847/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[22, 34, 9],⟨areaIndex (0,5,8),false,(256817/500000)⟩⟩, .regular ⟨.polynomial 32,[9, 483, 474],⟨areaIndex (1,2,3),true,(444671/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 481, 28],⟨areaIndex (1,3,4),true,(5419/12500)⟩⟩, .regular ⟨.polynomial 35,[485, 7, 464],⟨areaIndex (1,3,9),true,(84537/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(84537/200000)⟩, ⟨areaIndex (1,3,4),true,(5419/12500)⟩, ⟨areaIndex (1,2,3),true,(444671/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(256817/500000)⟩, ⟨areaIndex (4,8,9),true,(177847/1000000)⟩, ⟨areaIndex (5,7,9),true,(48123/250000)⟩,
   ⟨areaIndex (1,3,8),true,(36907/250000)⟩, ⟨areaIndex (2,4,7),true,(36661/250000)⟩, ⟨areaIndex (1,7,9),true,(47337/200000)⟩,
   ⟨areaIndex (0,3,6),true,(12001/62500)⟩, ⟨areaIndex (0,8,9),true,(120461/500000)⟩, ⟨areaIndex (0,6,9),true,(55261/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 37,[477, 7, 15],⟨areaIndex (2,3,4),true,(5372/15625)⟩⟩, .regular ⟨.polynomial 68,[16, 466, 461],⟨areaIndex (3,4,9),true,(72541/250000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 467, 7],⟨areaIndex (3,5,9),true,(12241/25000)⟩⟩, .regular ⟨.polynomial 42,[5],⟨areaIndex (1,2,5),true,(444671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[457, 33, 26, 503, 516, 6, 0],⟨areaIndex (1,2,8),true,(247901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[458, 34, 27, 504, 32, 491, 486],⟨areaIndex (1,7,8),true,(4159/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[459, 35, 28, 505, 74, 6, 485],⟨areaIndex (1,8,9),true,(268209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[459, 470, 41, 504, 34, 27, 488],⟨areaIndex (1,6,7),true,(264217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,5,7, true⟩,[11, 467, 43, 42, 503, 21],⟨areaIndex (5,6,7),true,(30219/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,5,7, true⟩,[457, 466, 19, 31, 504, 14],⟨areaIndex (5,7,8),true,(137779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[457, 487, 496, 22, 11, 9],⟨areaIndex (3,4,7),true,(52083/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[457, 485, 494, 6, 19, 481, 471],⟨areaIndex (7,8,9),true,(55111/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(55111/500000)⟩, ⟨areaIndex (3,4,7),true,(52083/500000)⟩, ⟨areaIndex (5,7,8),true,(137779/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(30219/200000)⟩, ⟨areaIndex (1,6,7),true,(264217/1000000)⟩, ⟨areaIndex (1,8,9),true,(268209/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(4159/25000)⟩, ⟨areaIndex (1,2,8),true,(247901/1000000)⟩, ⟨areaIndex (1,2,5),true,(444671/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(12241/25000)⟩, ⟨areaIndex (3,4,9),true,(72541/250000)⟩, ⟨areaIndex (2,3,4),true,(5372/15625)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[452, 16, 5, 495, 520, 509, 23],⟨areaIndex (0,6,8),true,(3339/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[390, 4, 5, 495, 522, 508],⟨areaIndex (0,5,6),true,(5927/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[391, 4, 8, 87, 503, 31, 484],⟨areaIndex (2,8,9),true,(2183/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[453, 472, 8, 88, 16, 484, 13],⟨areaIndex (3,4,8),true,(192897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,5, false⟩,[454, 473, 9, 89, 503, 13],⟨areaIndex (3,5,8),true,(30271/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[405, 31, 42, 494, 529, 528, 526],⟨areaIndex (0,1,7),true,(64411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[453, 478, 483, 7, 42, 493, 35],⟨areaIndex (2,5,7),true,(25951/62500)⟩⟩, .regular ⟨.polynomial 44,[485, 9],⟨areaIndex (2,3,5),true,(737629/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 7, 479],⟨areaIndex (0,5,8),true,(7367/25000)⟩⟩, .regular ⟨.polynomial 49,[27, 504, 5],⟨areaIndex (1,3,4),true,(17341/40000)⟩⟩,
   .regular ⟨.polynomial 69,[499, 29, 11],⟨areaIndex (2,3,4),true,(34381/100000)⟩⟩, .regular ⟨.polynomial 52,[411, 500, 4],⟨areaIndex (3,5,7),false,(6231/15625)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(6231/15625)⟩, ⟨areaIndex (2,3,4),true,(34381/100000)⟩, ⟨areaIndex (1,3,4),true,(17341/40000)⟩,
   ⟨areaIndex (0,5,8),true,(7367/25000)⟩, ⟨areaIndex (2,3,5),true,(737629/1000000)⟩, ⟨areaIndex (2,5,7),true,(25951/62500)⟩,
   ⟨areaIndex (0,1,7),true,(64411/500000)⟩, ⟨areaIndex (3,5,8),true,(30271/125000)⟩, ⟨areaIndex (3,4,8),true,(192897/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(2183/15625)⟩, ⟨areaIndex (0,5,6),true,(5927/62500)⟩, ⟨areaIndex (0,6,8),true,(3339/31250)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 53,[496, 9, 481],⟨areaIndex (2,5,9),true,(20357/62500)⟩⟩, .regular ⟨.polynomial 70,[491, 490, 13],⟨areaIndex (3,8,9),true,(148111/500000)⟩⟩,
   .regular ⟨.polynomial 55,[4, 503, 512, 3, 473],⟨areaIndex (3,4,7),true,(104167/1000000)⟩⟩, .regular ⟨.polynomial 4,[522, 484, 6, 32, 475],⟨areaIndex (5,7,8),true,(6889/50000)⟩⟩,
   .regular ⟨.polynomial 73,[10, 9, 523, 40, 405],⟨areaIndex (0,2,7),true,(70287/250000)⟩⟩, .regular ⟨.polynomial 7,[11, 43, 524, 515, 406],⟨areaIndex (0,3,7),true,(109609/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[516, 11, 511, 507, 6],⟨areaIndex (1,2,7),true,(258679/1000000)⟩⟩, .regular ⟨.polynomial 71,[28, 539, 510, 40, 31, 17, 474],⟨areaIndex (0,6,9),true,(55263/250000)⟩⟩,
   .regular ⟨.polynomial 60,[34, 11, 12, 398, 28, 531, 475],⟨areaIndex (0,2,8),true,(124679/500000)⟩⟩, .regular ⟨.polynomial 20,[514, 509, 38, 35, 512, 510, 421],⟨areaIndex (1,7,9),true,(236691/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[503, 504, 509, 499, 14, 494, 471],⟨areaIndex (5,7,9),true,(192493/1000000)⟩⟩, .regular ⟨.polynomial 72,[12, 492, 504, 20, 510, 9, 423],⟨areaIndex (4,8,9),true,(3557/20000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(3557/20000)⟩, ⟨areaIndex (5,7,9),true,(192493/1000000)⟩, ⟨areaIndex (1,7,9),true,(236691/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(124679/500000)⟩, ⟨areaIndex (0,6,9),true,(55263/250000)⟩, ⟨areaIndex (1,2,7),true,(258679/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(109609/1000000)⟩, ⟨areaIndex (0,2,7),true,(70287/250000)⟩, ⟨areaIndex (5,7,8),true,(6889/50000)⟩,
   ⟨areaIndex (3,4,7),true,(104167/1000000)⟩, ⟨areaIndex (3,8,9),true,(148111/500000)⟩, ⟨areaIndex (2,5,9),true,(20357/62500)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 29,[7, 6, 513],⟨areaIndex (0,2,3),true,(483757/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 523, 514],⟨areaIndex (1,2,3),true,(444679/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[524, 4, 503],⟨areaIndex (1,3,9),true,(422691/1000000)⟩⟩, .regular ⟨.polynomial 68,[12, 504, 499],⟨areaIndex (3,4,9),true,(290167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[493, 23, 19, 539, 108, 1, 519],⟨areaIndex (1,8,9),true,(67053/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[488, 518, 527, 10, 407, 8, 540],⟨areaIndex (0,7,8),true,(28757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[482, 6, 1, 525, 550, 539, 10],⟨areaIndex (0,6,8),true,(106849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[478, 503, 508, 16, 23, 518, 18],⟨areaIndex (2,5,7),true,(207609/500000)⟩⟩,
   .regular ⟨.polynomial 46,[30, 1, 503],⟨areaIndex (0,5,8),true,(294681/1000000)⟩⟩, .regular ⟨.polynomial 52,[433, 522, 1],⟨areaIndex (3,5,7),false,(199391/500000)⟩⟩,
   .regular ⟨.polynomial 58,[532, 2, 527, 523, 0],⟨areaIndex (1,2,7),true,(6467/25000)⟩⟩, .regular ⟨.polynomial 63,[542, 523, 12, 10, 540, 524, 435],⟨areaIndex (0,7,9),true,(244987/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(244987/1000000)⟩, ⟨areaIndex (1,2,7),true,(6467/25000)⟩, ⟨areaIndex (3,5,7),false,(199391/500000)⟩,
   ⟨areaIndex (0,5,8),true,(294681/1000000)⟩, ⟨areaIndex (2,5,7),true,(207609/500000)⟩, ⟨areaIndex (0,6,8),true,(106849/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(28757/250000)⟩, ⟨areaIndex (1,8,9),true,(67053/250000)⟩, ⟨areaIndex (3,4,9),true,(290167/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(422691/1000000)⟩, ⟨areaIndex (1,2,3),true,(444679/1000000)⟩, ⟨areaIndex (0,2,3),true,(483757/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 20,[529, 524, 13, 10, 527, 525, 436],⟨areaIndex (1,7,9),true,(118347/500000)⟩⟩, .regular ⟨.polynomial 32,[2, 535, 526],⟨areaIndex (1,2,3),true,(11117/25000)⟩⟩,
   .regular ⟨.polynomial 35,[536, 1, 515],⟨areaIndex (1,3,9),true,(211347/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(211347/500000)⟩, ⟨areaIndex (1,2,3),true,(11117/25000)⟩, ⟨areaIndex (1,7,9),true,(118347/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(5927/62500)⟩, ⟨areaIndex (0,5,8),true,(294681/1000000)⟩, ⟨areaIndex (0,7,8),true,(28757/250000)⟩,
   ⟨areaIndex (0,7,9),true,(244987/1000000)⟩, ⟨areaIndex (1,2,3),true,(11117/25000)⟩, ⟨areaIndex (1,3,9),true,(211347/500000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(315921/1000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(290167/1000000)⟩, ⟨areaIndex (5,7,8),true,(6889/50000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmphlpmStage0
