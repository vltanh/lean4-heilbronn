module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(649287/1000000)), ((21139/200000),(201211/500000)), ((63367/125000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(818933/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(775243/1000000)), ((212863/1000000),(287531/500000)), ((13523/50000),(453149/500000)), ((466719/1000000),(110231/125000)), ((828413/1000000),(1)), ((119863/1000000),(542559/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(280513647503/500000000000)⟩, ⟨areaIndex (2,4,9),false,(710760915719/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(210902728679/250000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,9),false,(210480881019/500000000000)⟩, ⟨areaIndex (1,2,8),false,(42763124371/62500000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,1,3),false,(376498190443/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(22895891833/62500000000)⟩,
   ⟨areaIndex (0,1,9),true,(99296067419/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,7,9) true false
      [((1),[8, 13]), ((-1),[8]), ((-1),[4, 13]), ((-1),[9, 12]), ((1),[4, 9]), ((1),[12])] (280513647503/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (710760915719/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (210902728679/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (210480881019/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (42763124371/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (376498190443/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (22895891833/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (99296067419/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 3 2 4 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 9 1 3 4 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 2 4 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 2 5 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 4 1 3 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 9 0 1 3 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 9 0 1 3 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 8 0 1 4 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,4,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,5,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,2,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,2,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,3,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,3,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,4,9) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 0 7 1 2 4 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 2 4 0 3 5 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 5 1 3 4 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,3,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,2,3) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,2,4,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,2,4,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 49, 17],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[64, 44, 61, 49, 15],⟨areaIndex (1,2,5),true,(10931/100000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 39, 44, 41, 6],⟨areaIndex (1,4,7),true,(64273/500000)⟩⟩, .regular ⟨.polynomial 3,[39, 32, 38, 35, 5],⟨areaIndex (2,3,7),true,(107263/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 25, 57, 39, 16],⟨areaIndex (2,3,8),true,(2801/25000)⟩⟩, .regular ⟨.polynomial 5,[66, 22, 55, 2, 8],⟨areaIndex (0,4,7),true,(16591/125000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 22, 56, 24, 6],⟨areaIndex (0,4,8),true,(34261/250000)⟩⟩, .regular ⟨.polynomial 7,[67, 42, 61, 5, 12],⟨areaIndex (0,2,5),true,(47991/500000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 38, 58, 53, 11],⟨areaIndex (0,2,9),true,(103147/1000000)⟩⟩, .regular ⟨.polynomial 9,[66, 26, 58, 48, 19],⟨areaIndex (1,7,9),true,(13101/125000)⟩⟩,
   .regular ⟨.polynomial 10,[41, 62, 26, 66, 40, 63, 23],⟨areaIndex (2,8,9),true,(51863/500000)⟩⟩, .regular ⟨.polynomial 11,[55, 60, 35, 68, 53, 61, 22],⟨areaIndex (1,4,7),true,(30031/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(30031/200000)⟩, ⟨areaIndex (2,8,9),true,(51863/500000)⟩, ⟨areaIndex (1,7,9),true,(13101/125000)⟩,
   ⟨areaIndex (0,2,9),true,(103147/1000000)⟩, ⟨areaIndex (0,2,5),true,(47991/500000)⟩, ⟨areaIndex (0,4,8),true,(34261/250000)⟩,
   ⟨areaIndex (0,4,7),true,(16591/125000)⟩, ⟨areaIndex (2,3,8),true,(2801/25000)⟩, ⟨areaIndex (2,3,7),true,(107263/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(64273/500000)⟩, ⟨areaIndex (1,2,5),true,(10931/100000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45, 54, 41, 56, 44, 55, 21],⟨areaIndex (4,5,7),true,(15599/100000)⟩⟩, .regular ⟨.polynomial 13,[42, 54, 40, 56, 41, 55, 22],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 44, 4, 50, 54, 46, 22],⟨areaIndex (3,7,9),true,(104571/1000000)⟩⟩, .regular ⟨.polynomial 15,[77, 32, 57, 65, 74, 37, 18],⟨areaIndex (0,3,7),true,(135267/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[78, 32, 69, 55, 74, 38, 26],⟨areaIndex (1,3,8),true,(50627/500000)⟩⟩, .regular ⟨.polynomial 17,[78, 32, 67, 55, 74, 35, 20],⟨areaIndex (0,7,8),true,(93487/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[73, 0, 45],⟨areaIndex (0,2,8),true,(279487/1000000)⟩⟩, .regular ⟨.polynomial 19,[72, 12, 42],⟨areaIndex (0,3,4),true,(80761/250000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 30, 36],⟨areaIndex (0,8,9),false,(650093/1000000)⟩⟩, .regular ⟨.polynomial 21,[68, 63, 17],⟨areaIndex (1,2,3),true,(293263/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[64, 12, 7],⟨areaIndex (1,3,9),true,(302379/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 54, 46],⟨areaIndex (2,3,4),true,(7451/25000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(7451/25000)⟩, ⟨areaIndex (1,3,9),true,(302379/1000000)⟩, ⟨areaIndex (1,2,3),true,(293263/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(650093/1000000)⟩, ⟨areaIndex (0,3,4),true,(80761/250000)⟩, ⟨areaIndex (0,2,8),true,(279487/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(93487/1000000)⟩, ⟨areaIndex (1,3,8),true,(50627/500000)⟩, ⟨areaIndex (0,3,7),true,(135267/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(104571/1000000)⟩, ⟨areaIndex (5,7,8),true,(26213/200000)⟩, ⟨areaIndex (4,5,7),true,(15599/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[56, 53, 11],⟨areaIndex (2,4,5),true,(34199/100000)⟩⟩, .regular ⟨.polynomial 25,[56, 14, 41],⟨areaIndex (2,4,9),true,(144863/500000)⟩⟩,
   .regular ⟨.polynomial 26,[55, 53, 12],⟨areaIndex (2,5,8),true,(63413/200000)⟩⟩, .regular ⟨.polynomial 27,[48, 47, 13],⟨areaIndex (3,5,7),true,(63413/200000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (1,2,5),true,(293263/1000000)⟩⟩, .regular ⟨.polynomial 29,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 29,[65],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (2,4,5),false,(17549/25000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (2,3,4),false,(65801/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[46, 56, 26, 86, 92, 75, 21],⟨areaIndex (1,7,8),true,(99413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[47, 57, 27, 87, 25, 68, 8],⟨areaIndex (2,8,9),true,(58107/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[14, 50, 84, 17, 98, 81, 80],⟨areaIndex (1,2,7),true,(14951/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(14951/125000)⟩, ⟨areaIndex (2,8,9),true,(58107/500000)⟩, ⟨areaIndex (1,7,8),true,(99413/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(65801/100000)⟩, ⟨areaIndex (2,4,5),false,(17549/25000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(293263/1000000)⟩, ⟨areaIndex (3,5,7),true,(63413/200000)⟩,
   ⟨areaIndex (2,5,8),true,(63413/200000)⟩, ⟨areaIndex (2,4,9),true,(144863/500000)⟩, ⟨areaIndex (2,4,5),true,(34199/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[45, 32, 78, 0, 96, 28, 90],⟨areaIndex (0,5,7),true,(25091/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[46, 33, 79, 1, 95, 18, 90],⟨areaIndex (0,7,8),true,(11799/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[45, 65, 4, 2, 15, 72, 57],⟨areaIndex (3,7,9),true,(121459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[43, 0, 29, 81, 100, 19, 89],⟨areaIndex (0,4,7),true,(107889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 12, 69, 36, 103, 102, 100],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[11, 13, 70, 37, 12, 84],⟨areaIndex (1,5,7),true,(8233/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 63, 15, 37, 105, 104, 102],⟨areaIndex (0,1,8),true,(60177/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 30, 72, 75, 19, 78],⟨areaIndex (2,3,7),true,(131431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 31, 73, 76, 11, 13],⟨areaIndex (3,4,7),false,(524197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 32, 74, 77, 15, 70],⟨areaIndex (3,5,7),false,(654349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[47, 62, 11, 77, 54, 52],⟨areaIndex (1,2,8),false,(313961/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 65, 67, 70, 101, 98, 10],⟨areaIndex (0,5,8),true,(131757/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(131757/1000000)⟩, ⟨areaIndex (1,2,8),false,(313961/500000)⟩, ⟨areaIndex (3,5,7),false,(654349/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(524197/1000000)⟩, ⟨areaIndex (2,3,7),true,(131431/1000000)⟩, ⟨areaIndex (0,1,8),true,(60177/500000)⟩,
   ⟨areaIndex (1,5,7),true,(8233/50000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩, ⟨areaIndex (0,4,7),true,(107889/500000)⟩,
   ⟨areaIndex (3,7,9),true,(121459/1000000)⟩, ⟨areaIndex (0,7,8),true,(11799/100000)⟩, ⟨areaIndex (0,5,7),true,(25091/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 66, 68, 71, 82, 22, 74],⟨areaIndex (2,8,9),true,(127901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 35, 69, 70, 84, 5],⟨areaIndex (2,3,8),true,(23463/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[50, 65, 66, 68, 38, 89],⟨areaIndex (1,4,8),true,(139933/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 69],⟨areaIndex (0,4,9),true,(8973/12500)⟩⟩,
   .regular ⟨.polynomial 32,[18, 70],⟨areaIndex (1,4,9),true,(699263/1000000)⟩⟩, .regular ⟨.polynomial 33,[108, 13, 85],⟨areaIndex (0,2,4),true,(200889/500000)⟩⟩,
   .regular ⟨.polynomial 34,[107, 6, 75],⟨areaIndex (0,3,5),true,(317757/1000000)⟩⟩, .regular ⟨.polynomial 35,[19, 43, 87],⟨areaIndex (1,2,4),true,(362763/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 22, 83],⟨areaIndex (1,2,8),true,(312021/1000000)⟩⟩, .regular ⟨.polynomial 37,[40, 6, 80],⟨areaIndex (1,3,4),true,(334187/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 89, 81],⟨areaIndex (2,3,4),true,(60663/200000)⟩⟩, .regular ⟨.polynomial 39,[90, 10, 75],⟨areaIndex (2,4,9),true,(313901/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(313901/1000000)⟩, ⟨areaIndex (2,3,4),true,(60663/200000)⟩, ⟨areaIndex (1,3,4),true,(334187/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(312021/1000000)⟩, ⟨areaIndex (1,2,4),true,(362763/1000000)⟩, ⟨areaIndex (0,3,5),true,(317757/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(200889/500000)⟩, ⟨areaIndex (1,4,9),true,(699263/1000000)⟩, ⟨areaIndex (0,4,9),true,(8973/12500)⟩,
   ⟨areaIndex (1,4,8),true,(139933/1000000)⟩, ⟨areaIndex (2,3,8),true,(23463/200000)⟩, ⟨areaIndex (2,8,9),true,(127901/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 3,[1, 89, 95, 92, 28],⟨areaIndex (2,3,7),true,(13213/100000)⟩⟩, .regular ⟨.polynomial 40,[96, 81, 0, 82, 15],⟨areaIndex (2,3,8),true,(58707/500000)⟩⟩,
   .regular ⟨.polynomial 6,[22, 78, 10, 80, 62],⟨areaIndex (0,4,8),true,(154763/1000000)⟩⟩, .regular ⟨.polynomial 41,[47, 80, 112, 87, 62],⟨areaIndex (3,7,9),true,(125333/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[121, 81, 113, 11, 74],⟨areaIndex (1,7,9),true,(26341/250000)⟩⟩, .regular ⟨.polynomial 42,[9, 114, 5, 24, 110, 25, 68],⟨areaIndex (0,2,7),true,(47811/500000)⟩⟩,
   .regular ⟨.polynomial 12,[41, 108, 95, 8, 98, 109, 75],⟨areaIndex (4,5,7),true,(171827/1000000)⟩⟩, .regular ⟨.polynomial 13,[96, 50, 94, 110, 40, 109, 76],⟨areaIndex (5,7,8),true,(17159/125000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 99, 89, 14, 121, 43, 35],⟨areaIndex (0,5,8),true,(15003/100000)⟩⟩, .regular ⟨.polynomial 44,[11, 98, 93, 40, 111, 44, 39],⟨areaIndex (1,4,7),true,(79771/500000)⟩⟩,
   .regular ⟨.polynomial 16,[132, 86, 123, 17, 27, 92, 80],⟨areaIndex (1,3,8),true,(1047/10000)⟩⟩, .regular ⟨.polynomial 18,[5, 33, 98],⟨areaIndex (0,2,8),true,(76653/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(76653/250000)⟩, ⟨areaIndex (1,3,8),true,(1047/10000)⟩, ⟨areaIndex (1,4,7),true,(79771/500000)⟩,
   ⟨areaIndex (0,5,8),true,(15003/100000)⟩, ⟨areaIndex (5,7,8),true,(17159/125000)⟩, ⟨areaIndex (4,5,7),true,(171827/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(47811/500000)⟩, ⟨areaIndex (1,7,9),true,(26341/250000)⟩, ⟨areaIndex (3,7,9),true,(125333/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(154763/1000000)⟩, ⟨areaIndex (2,3,8),true,(58707/500000)⟩, ⟨areaIndex (2,3,7),true,(13213/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[125, 9, 95],⟨areaIndex (0,3,4),true,(340763/1000000)⟩⟩, .regular ⟨.polynomial 45,[126, 4, 94],⟨areaIndex (0,3,5),true,(33603/100000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 84, 90],⟨areaIndex (0,8,9),false,(316187/500000)⟩⟩, .regular ⟨.polynomial 21,[39, 117, 14],⟨areaIndex (1,2,3),true,(172369/500000)⟩⟩,
   .regular ⟨.polynomial 22,[118, 11, 12],⟨areaIndex (1,3,9),true,(323697/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 108, 100],⟨areaIndex (2,3,4),true,(151707/500000)⟩⟩,
   .regular ⟨.polynomial 24,[110, 107, 11],⟨areaIndex (2,4,5),true,(357827/1000000)⟩⟩, .regular ⟨.polynomial 26,[108, 106, 11],⟨areaIndex (2,5,8),true,(40409/125000)⟩⟩,
   .regular ⟨.polynomial 27,[101, 100, 12],⟨areaIndex (3,5,7),true,(40409/125000)⟩⟩, .regular ⟨.polynomial 28,[5],⟨areaIndex (1,2,5),true,(172369/500000)⟩⟩,
   .regular ⟨.polynomial 30,[4],⟨areaIndex (2,4,5),false,(348293/500000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(642173/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(642173/1000000)⟩, ⟨areaIndex (2,4,5),false,(348293/500000)⟩, ⟨areaIndex (1,2,5),true,(172369/500000)⟩,
   ⟨areaIndex (3,5,7),true,(40409/125000)⟩, ⟨areaIndex (2,5,8),true,(40409/125000)⟩, ⟨areaIndex (2,4,5),true,(357827/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(151707/500000)⟩, ⟨areaIndex (1,3,9),true,(323697/1000000)⟩, ⟨areaIndex (1,2,3),true,(172369/500000)⟩,
   ⟨areaIndex (0,8,9),false,(316187/500000)⟩, ⟨areaIndex (0,3,5),true,(33603/100000)⟩, ⟨areaIndex (0,3,4),true,(340763/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[96, 105, 15, 137, 43, 126, 42],⟨areaIndex (1,7,8),true,(101419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[10, 100, 134, 47, 148, 28, 130],⟨areaIndex (1,2,7),true,(12521/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[95, 25, 128, 0, 43, 14, 139],⟨areaIndex (0,7,8),true,(126833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[40, 114, 2, 1, 10, 121, 106],⟨areaIndex (3,7,9),true,(127167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[92, 0, 23, 130, 149, 15, 36],⟨areaIndex (0,4,7),true,(221751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[59, 8, 118, 28, 7, 132],⟨areaIndex (1,5,7),true,(92507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[60, 111, 10, 28, 153, 152, 150],⟨areaIndex (0,1,8),true,(12089/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 24, 120, 123, 13, 126],⟨areaIndex (2,3,7),true,(133163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 25, 121, 124, 8, 61],⟨areaIndex (3,4,7),false,(127889/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 26, 122, 125, 63, 118],⟨areaIndex (3,5,7),false,(1631/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 112, 114, 117, 128, 34, 120],⟨areaIndex (2,8,9),true,(133159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 27, 115, 116, 130, 3],⟨areaIndex (2,3,8),true,(14739/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(14739/125000)⟩, ⟨areaIndex (2,8,9),true,(133159/1000000)⟩, ⟨areaIndex (3,5,7),false,(1631/2500)⟩,
   ⟨areaIndex (3,4,7),false,(127889/250000)⟩, ⟨areaIndex (2,3,7),true,(133163/1000000)⟩, ⟨areaIndex (0,1,8),true,(12089/100000)⟩,
   ⟨areaIndex (1,5,7),true,(92507/500000)⟩, ⟨areaIndex (0,4,7),true,(221751/1000000)⟩, ⟨areaIndex (3,7,9),true,(127167/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(126833/1000000)⟩, ⟨areaIndex (1,2,7),true,(12521/100000)⟩, ⟨areaIndex (1,7,8),true,(101419/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[96, 111, 112, 114, 26, 43],⟨areaIndex (1,4,8),true,(142361/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 115],⟨areaIndex (0,4,9),true,(726683/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 116],⟨areaIndex (1,4,9),true,(701269/1000000)⟩⟩, .regular ⟨.polynomial 33,[33, 10, 131],⟨areaIndex (0,2,4),true,(410373/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 30, 132],⟨areaIndex (1,2,4),true,(47219/125000)⟩⟩, .regular ⟨.polynomial 36,[15, 16, 128],⟨areaIndex (1,2,8),true,(319629/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[31, 5, 125],⟨areaIndex (1,3,4),true,(340061/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 134, 126],⟨areaIndex (2,3,4),true,(37989/125000)⟩⟩,
   .regular ⟨.polynomial 39,[135, 9, 120],⟨areaIndex (2,4,9),true,(319159/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 134, 140, 137, 22],⟨areaIndex (2,3,7),true,(133229/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[141, 126, 0, 127, 12],⟨areaIndex (2,3,8),true,(117921/1000000)⟩⟩, .regular ⟨.polynomial 6,[18, 123, 9, 125, 107],⟨areaIndex (0,4,8),true,(157219/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(157219/1000000)⟩, ⟨areaIndex (2,3,8),true,(117921/1000000)⟩, ⟨areaIndex (2,3,7),true,(133229/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(319159/1000000)⟩, ⟨areaIndex (2,3,4),true,(37989/125000)⟩, ⟨areaIndex (1,3,4),true,(340061/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(319629/1000000)⟩, ⟨areaIndex (1,2,4),true,(47219/125000)⟩, ⟨areaIndex (0,2,4),true,(410373/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(701269/1000000)⟩, ⟨areaIndex (0,4,9),true,(726683/1000000)⟩, ⟨areaIndex (1,4,8),true,(142361/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 9,[165, 125, 157, 9, 118],⟨areaIndex (1,7,9),true,(13197/125000)⟩⟩, .regular ⟨.polynomial 42,[8, 158, 4, 68, 154, 20, 112],⟨areaIndex (0,2,7),true,(24599/250000)⟩⟩,
   .regular ⟨.polynomial 12,[31, 152, 139, 7, 142, 153, 119],⟨areaIndex (4,5,7),true,(10921/62500)⟩⟩, .regular ⟨.polynomial 13,[140, 40, 138, 154, 31, 153, 120],⟨areaIndex (5,7,8),true,(69283/500000)⟩⟩,
   .regular ⟨.polynomial 43,[38, 143, 133, 12, 165, 33, 28],⟨areaIndex (0,5,8),true,(31983/200000)⟩⟩, .regular ⟨.polynomial 44,[10, 142, 137, 31, 155, 34, 83],⟨areaIndex (1,4,7),true,(88801/500000)⟩⟩,
   .regular ⟨.polynomial 15,[176, 131, 156, 16, 73, 136, 117],⟨areaIndex (0,3,7),true,(279/2000)⟩⟩, .regular ⟨.polynomial 16,[177, 131, 168, 16, 24, 137, 125],⟨areaIndex (1,3,8),true,(104969/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 29, 143],⟨areaIndex (0,2,8),true,(318229/1000000)⟩⟩, .regular ⟨.polynomial 19,[170, 9, 140],⟨areaIndex (0,3,4),true,(343219/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[171, 5, 139],⟨areaIndex (0,3,5),true,(69183/200000)⟩⟩, .regular ⟨.polynomial 20,[11, 129, 135],⟨areaIndex (0,8,9),false,(314959/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(314959/500000)⟩, ⟨areaIndex (0,3,5),true,(69183/200000)⟩, ⟨areaIndex (0,3,4),true,(343219/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(318229/1000000)⟩, ⟨areaIndex (1,3,8),true,(104969/1000000)⟩, ⟨areaIndex (0,3,7),true,(279/2000)⟩,
   ⟨areaIndex (1,4,7),true,(88801/500000)⟩, ⟨areaIndex (0,5,8),true,(31983/200000)⟩, ⟨areaIndex (5,7,8),true,(69283/500000)⟩,
   ⟨areaIndex (4,5,7),true,(10921/62500)⟩, ⟨areaIndex (0,2,7),true,(24599/250000)⟩, ⟨areaIndex (1,7,9),true,(13197/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 21,[34, 162, 14],⟨areaIndex (1,2,3),true,(351439/1000000)⟩⟩, .regular ⟨.polynomial 22,[163, 12, 33],⟨areaIndex (1,3,9),true,(325743/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 153, 145],⟨areaIndex (2,3,4),true,(303921/1000000)⟩⟩, .regular ⟨.polynomial 24,[155, 152, 12],⟨areaIndex (2,4,5),true,(11273/31250)⟩⟩,
   .regular ⟨.polynomial 26,[153, 151, 12],⟨areaIndex (2,5,8),true,(162283/500000)⟩⟩, .regular ⟨.polynomial 27,[146, 145, 13],⟨areaIndex (3,5,7),true,(162283/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (1,2,5),true,(351439/1000000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,4,5),false,(696079/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(19977/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[141, 150, 16, 182, 88, 171, 39],⟨areaIndex (1,7,8),true,(10357/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[10, 145, 179, 43, 193, 28, 175],⟨areaIndex (1,2,7),true,(126459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[140, 25, 173, 0, 40, 14, 184],⟨areaIndex (0,7,8),true,(16067/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(16067/125000)⟩, ⟨areaIndex (1,2,7),true,(126459/1000000)⟩, ⟨areaIndex (1,7,8),true,(10357/100000)⟩,
   ⟨areaIndex (2,3,4),false,(19977/31250)⟩, ⟨areaIndex (2,4,5),false,(696079/1000000)⟩, ⟨areaIndex (1,2,5),true,(351439/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(162283/500000)⟩, ⟨areaIndex (2,5,8),true,(162283/500000)⟩, ⟨areaIndex (2,4,5),true,(11273/31250)⟩,
   ⟨areaIndex (2,3,4),true,(303921/1000000)⟩, ⟨areaIndex (1,3,9),true,(325743/1000000)⟩, ⟨areaIndex (1,2,3),true,(351439/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[85, 159, 2, 1, 10, 166, 151],⟨areaIndex (3,7,9),true,(12747/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[137, 0, 24, 175, 194, 15, 35],⟨areaIndex (0,4,7),true,(223359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[104, 8, 163, 28, 7, 177],⟨areaIndex (1,5,7),true,(187903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[105, 156, 10, 28, 198, 197, 195],⟨areaIndex (0,1,8),true,(60501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 25, 165, 168, 13, 171],⟨areaIndex (2,3,7),true,(133327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 26, 166, 169, 8, 106],⟨areaIndex (3,4,7),false,(509329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 27, 167, 170, 108, 163],⟨areaIndex (3,5,7),false,(130443/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 157, 159, 162, 173, 34, 165],⟨areaIndex (2,8,9),true,(26859/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 28, 160, 161, 175, 3],⟨areaIndex (2,3,8),true,(117969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[141, 156, 157, 159, 27, 42],⟨areaIndex (1,4,8),true,(18211/125000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 160],⟨areaIndex (0,4,9),true,(364193/500000)⟩⟩, .regular ⟨.polynomial 32,[13, 161],⟨areaIndex (1,4,9),true,(35171/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(35171/50000)⟩, ⟨areaIndex (0,4,9),true,(364193/500000)⟩, ⟨areaIndex (1,4,8),true,(18211/125000)⟩,
   ⟨areaIndex (2,3,8),true,(117969/1000000)⟩, ⟨areaIndex (2,8,9),true,(26859/200000)⟩, ⟨areaIndex (3,5,7),false,(130443/200000)⟩,
   ⟨areaIndex (3,4,7),false,(509329/1000000)⟩, ⟨areaIndex (2,3,7),true,(133327/1000000)⟩, ⟨areaIndex (0,1,8),true,(60501/500000)⟩,
   ⟨areaIndex (1,5,7),true,(187903/1000000)⟩, ⟨areaIndex (0,4,7),true,(223359/1000000)⟩, ⟨areaIndex (3,7,9),true,(12747/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 33,[34, 10, 176],⟨areaIndex (0,2,4),true,(82951/200000)⟩⟩, .regular ⟨.polynomial 35,[14, 31, 177],⟨areaIndex (1,2,4),true,(397061/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 16, 173],⟨areaIndex (1,2,8),true,(323029/1000000)⟩⟩, .regular ⟨.polynomial 37,[31, 5, 170],⟨areaIndex (1,3,4),true,(343657/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 179, 171],⟨areaIndex (2,3,4),true,(303969/1000000)⟩⟩, .regular ⟨.polynomial 39,[180, 9, 165],⟨areaIndex (2,4,9),true,(64059/200000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 179, 185, 182, 22],⟨areaIndex (2,3,7),true,(66667/500000)⟩⟩, .regular ⟨.polynomial 40,[186, 171, 0, 172, 12],⟨areaIndex (2,3,8),true,(11797/100000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 168, 9, 170, 152],⟨areaIndex (0,4,8),true,(19721/125000)⟩⟩, .regular ⟨.polynomial 41,[38, 170, 202, 177, 152],⟨areaIndex (3,7,9),true,(127657/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[211, 171, 203, 10, 164],⟨areaIndex (1,7,9),true,(105803/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 204, 5, 114, 200, 21, 158],⟨areaIndex (0,2,7),true,(100699/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(100699/1000000)⟩, ⟨areaIndex (1,7,9),true,(105803/1000000)⟩, ⟨areaIndex (3,7,9),true,(127657/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(19721/125000)⟩, ⟨areaIndex (2,3,8),true,(11797/100000)⟩, ⟨areaIndex (2,3,7),true,(66667/500000)⟩,
   ⟨areaIndex (2,4,9),true,(64059/200000)⟩, ⟨areaIndex (2,3,4),true,(303969/1000000)⟩, ⟨areaIndex (1,3,4),true,(343657/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(323029/1000000)⟩, ⟨areaIndex (1,2,4),true,(397061/1000000)⟩, ⟨areaIndex (0,2,4),true,(82951/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 12,[32, 198, 185, 8, 188, 199, 165],⟨areaIndex (4,5,7),true,(21951/125000)⟩⟩, .regular ⟨.polynomial 13,[186, 41, 184, 200, 32, 199, 166],⟨areaIndex (5,7,8),true,(5551/40000)⟩⟩,
   .regular ⟨.polynomial 43,[39, 189, 179, 13, 211, 34, 29],⟨areaIndex (0,5,8),true,(163141/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 188, 183, 32, 201, 35, 129],⟨areaIndex (1,4,7),true,(18033/100000)⟩⟩,
   .regular ⟨.polynomial 15,[222, 177, 202, 17, 119, 182, 163],⟨areaIndex (0,3,7),true,(139677/1000000)⟩⟩, .regular ⟨.polynomial 16,[223, 177, 214, 17, 25, 183, 171],⟨areaIndex (1,3,8),true,(13151/125000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 30, 189],⟨areaIndex (0,2,8),true,(64447/200000)⟩⟩, .regular ⟨.polynomial 19,[216, 10, 186],⟨areaIndex (0,3,4),true,(42971/125000)⟩⟩,
   .regular ⟨.polynomial 45,[217, 5, 185],⟨areaIndex (0,3,5),true,(349141/1000000)⟩⟩, .regular ⟨.polynomial 20,[12, 175, 181],⟨areaIndex (0,8,9),false,(629369/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[35, 208, 15],⟨areaIndex (1,2,3),true,(352793/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 198, 190],⟨areaIndex (2,3,4),true,(30397/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(30397/100000)⟩, ⟨areaIndex (1,2,3),true,(352793/1000000)⟩, ⟨areaIndex (0,8,9),false,(629369/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(349141/1000000)⟩, ⟨areaIndex (0,3,4),true,(42971/125000)⟩, ⟨areaIndex (0,2,8),true,(64447/200000)⟩,
   ⟨areaIndex (1,3,8),true,(13151/125000)⟩, ⟨areaIndex (0,3,7),true,(139677/1000000)⟩, ⟨areaIndex (1,4,7),true,(18033/100000)⟩,
   ⟨areaIndex (0,5,8),true,(163141/1000000)⟩, ⟨areaIndex (5,7,8),true,(5551/40000)⟩, ⟨areaIndex (4,5,7),true,(21951/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 24,[200, 197, 11],⟨areaIndex (2,4,5),true,(45201/125000)⟩⟩, .regular ⟨.polynomial 26,[198, 196, 11],⟨areaIndex (2,5,8),true,(12991/40000)⟩⟩,
   .regular ⟨.polynomial 27,[191, 190, 12],⟨areaIndex (3,5,7),true,(12991/40000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (1,2,5),true,(352793/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4],⟨areaIndex (2,4,5),false,(69603/100000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(79799/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[186, 195, 15, 227, 133, 216, 39],⟨areaIndex (1,7,8),true,(831/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 190, 224, 43, 238, 28, 220],⟨areaIndex (1,2,7),true,(12699/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[185, 25, 218, 0, 40, 13, 229],⟨areaIndex (0,7,8),true,(64549/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[181, 23, 22, 219, 238, 13, 34],⟨areaIndex (0,4,7),true,(223743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[148, 7, 207, 27, 6, 221],⟨areaIndex (1,5,7),true,(188469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[149, 200, 9, 27, 242, 241, 239],⟨areaIndex (0,1,8),true,(6051/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(6051/50000)⟩, ⟨areaIndex (1,5,7),true,(188469/1000000)⟩, ⟨areaIndex (0,4,7),true,(223743/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(64549/500000)⟩, ⟨areaIndex (1,2,7),true,(12699/100000)⟩, ⟨areaIndex (1,7,8),true,(831/8000)⟩,
   ⟨areaIndex (2,3,4),false,(79799/125000)⟩, ⟨areaIndex (2,4,5),false,(69603/100000)⟩, ⟨areaIndex (1,2,5),true,(352793/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(12991/40000)⟩, ⟨areaIndex (2,5,8),true,(12991/40000)⟩, ⟨areaIndex (2,4,5),true,(45201/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 23, 209, 212, 12, 215],⟨areaIndex (2,3,7),true,(133343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 24, 210, 213, 7, 150],⟨areaIndex (3,4,7),false,(508681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 25, 211, 214, 152, 207],⟨areaIndex (3,5,7),false,(652197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 201, 203, 206, 217, 33, 209],⟨areaIndex (2,8,9),true,(26911/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 26, 204, 205, 219, 3],⟨areaIndex (2,3,8),true,(58987/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[185, 200, 201, 203, 25, 41],⟨areaIndex (1,4,8),true,(2289/15625)⟩⟩,
   .regular ⟨.polynomial 31,[9, 204],⟨areaIndex (0,4,9),true,(182237/250000)⟩⟩, .regular ⟨.polynomial 32,[12, 205],⟨areaIndex (1,4,9),true,(28149/40000)⟩⟩,
   .regular ⟨.polynomial 33,[32, 10, 220],⟨areaIndex (0,2,4),true,(208721/500000)⟩⟩, .regular ⟨.polynomial 35,[13, 29, 221],⟨areaIndex (1,2,4),true,(1251/3125)⟩⟩,
   .regular ⟨.polynomial 36,[14, 15, 217],⟨areaIndex (1,2,8),true,(64773/200000)⟩⟩, .regular ⟨.polynomial 37,[29, 5, 214],⟨areaIndex (1,3,4),true,(5386/15625)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(5386/15625)⟩, ⟨areaIndex (1,2,8),true,(64773/200000)⟩, ⟨areaIndex (1,2,4),true,(1251/3125)⟩,
   ⟨areaIndex (0,2,4),true,(208721/500000)⟩, ⟨areaIndex (1,4,9),true,(28149/40000)⟩, ⟨areaIndex (0,4,9),true,(182237/250000)⟩,
   ⟨areaIndex (1,4,8),true,(2289/15625)⟩, ⟨areaIndex (2,3,8),true,(58987/500000)⟩, ⟨areaIndex (2,8,9),true,(26911/200000)⟩,
   ⟨areaIndex (3,5,7),false,(652197/1000000)⟩, ⟨areaIndex (3,4,7),false,(508681/1000000)⟩, ⟨areaIndex (2,3,7),true,(133343/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 38,[7, 223, 215],⟨areaIndex (2,3,4),true,(151987/500000)⟩⟩, .regular ⟨.polynomial 39,[224, 9, 209],⟨areaIndex (2,4,9),true,(64111/200000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 223, 229, 226, 21],⟨areaIndex (2,3,7),true,(4167/31250)⟩⟩, .regular ⟨.polynomial 40,[230, 215, 0, 216, 12],⟨areaIndex (2,3,8),true,(4719/40000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 212, 9, 214, 196],⟨areaIndex (0,4,8),true,(6317/40000)⟩⟩, .regular ⟨.polynomial 41,[36, 214, 246, 221, 196],⟨areaIndex (3,7,9),true,(63877/500000)⟩⟩,
   .regular ⟨.polynomial 9,[255, 215, 247, 10, 208],⟨areaIndex (1,7,9),true,(21167/200000)⟩⟩, .regular ⟨.polynomial 42,[9, 248, 5, 158, 244, 21, 202],⟨areaIndex (0,2,7),true,(101107/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[31, 242, 229, 8, 232, 243, 209],⟨areaIndex (4,5,7),true,(35173/200000)⟩⟩, .regular ⟨.polynomial 13,[230, 39, 228, 244, 31, 243, 210],⟨areaIndex (5,7,8),true,(27767/200000)⟩⟩,
   .regular ⟨.polynomial 43,[37, 233, 223, 13, 255, 33, 28],⟨areaIndex (0,5,8),true,(164353/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 232, 227, 31, 245, 34, 173],⟨areaIndex (1,4,7),true,(11309/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(11309/62500)⟩, ⟨areaIndex (0,5,8),true,(164353/1000000)⟩, ⟨areaIndex (5,7,8),true,(27767/200000)⟩,
   ⟨areaIndex (4,5,7),true,(35173/200000)⟩, ⟨areaIndex (0,2,7),true,(101107/1000000)⟩, ⟨areaIndex (1,7,9),true,(21167/200000)⟩,
   ⟨areaIndex (3,7,9),true,(63877/500000)⟩, ⟨areaIndex (0,4,8),true,(6317/40000)⟩, ⟨areaIndex (2,3,8),true,(4719/40000)⟩,
   ⟨areaIndex (2,3,7),true,(4167/31250)⟩, ⟨areaIndex (2,4,9),true,(64111/200000)⟩, ⟨areaIndex (2,3,4),true,(151987/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 15,[266, 221, 246, 17, 163, 226, 207],⟨areaIndex (0,3,7),true,(27947/200000)⟩⟩, .regular ⟨.polynomial 16,[267, 221, 258, 17, 25, 227, 215],⟨areaIndex (1,3,8),true,(52621/500000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 29, 233],⟨areaIndex (0,2,8),true,(64641/200000)⟩⟩, .regular ⟨.polynomial 19,[260, 10, 230],⟨areaIndex (0,3,4),true,(13757/40000)⟩⟩,
   .regular ⟨.polynomial 45,[261, 5, 229],⟨areaIndex (0,3,5),true,(350353/1000000)⟩⟩, .regular ⟨.polynomial 20,[12, 219, 225],⟨areaIndex (0,8,9),false,(157303/250000)⟩⟩,
   .regular ⟨.polynomial 21,[34, 252, 15],⟨areaIndex (1,2,3),true,(176667/500000)⟩⟩, .regular ⟨.polynomial 23,[15, 242, 234],⟨areaIndex (2,3,4),true,(12159/40000)⟩⟩,
   .regular ⟨.polynomial 24,[244, 241, 11],⟨areaIndex (2,4,5),true,(72373/200000)⟩⟩, .regular ⟨.polynomial 26,[242, 240, 11],⟨areaIndex (2,5,8),true,(64967/200000)⟩⟩,
   .regular ⟨.polynomial 27,[235, 234, 12],⟨areaIndex (3,5,7),true,(64967/200000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (1,2,5),true,(176667/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(176667/500000)⟩, ⟨areaIndex (3,5,7),true,(64967/200000)⟩, ⟨areaIndex (2,5,8),true,(64967/200000)⟩,
   ⟨areaIndex (2,4,5),true,(72373/200000)⟩, ⟨areaIndex (2,3,4),true,(12159/40000)⟩, ⟨areaIndex (1,2,3),true,(176667/500000)⟩,
   ⟨areaIndex (0,8,9),false,(157303/250000)⟩, ⟨areaIndex (0,3,5),true,(350353/1000000)⟩, ⟨areaIndex (0,3,4),true,(13757/40000)⟩,
   ⟨areaIndex (0,2,8),true,(64641/200000)⟩, ⟨areaIndex (1,3,8),true,(52621/500000)⟩, ⟨areaIndex (0,3,7),true,(27947/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 30,[4],⟨areaIndex (2,4,5),false,(27841/40000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(127627/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[230, 239, 15, 271, 177, 260, 39],⟨areaIndex (1,7,8),true,(20787/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 234, 268, 42, 282, 28, 264],⟨areaIndex (1,2,7),true,(63561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[229, 25, 262, 0, 40, 13, 273],⟨areaIndex (0,7,8),true,(8077/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[225, 23, 22, 263, 282, 13, 34],⟨areaIndex (0,4,7),true,(55963/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[192, 7, 251, 27, 6, 265],⟨areaIndex (1,5,7),true,(94343/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[193, 244, 9, 27, 286, 285, 283],⟨areaIndex (0,1,8),true,(4841/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 23, 253, 256, 12, 259],⟨areaIndex (2,3,7),true,(26669/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 24, 254, 257, 7, 194],⟨areaIndex (3,4,7),false,(127123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[0, 244, 246, 249, 260, 32, 252],⟨areaIndex (2,8,9),true,(67309/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[227, 242, 243, 245, 23, 39],⟨areaIndex (1,4,8),true,(146649/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(146649/1000000)⟩, ⟨areaIndex (2,8,9),true,(67309/500000)⟩, ⟨areaIndex (3,4,7),false,(127123/250000)⟩,
   ⟨areaIndex (2,3,7),true,(26669/200000)⟩, ⟨areaIndex (0,1,8),true,(4841/40000)⟩, ⟨areaIndex (1,5,7),true,(94343/500000)⟩,
   ⟨areaIndex (0,4,7),true,(55963/250000)⟩, ⟨areaIndex (0,7,8),true,(8077/62500)⟩, ⟨areaIndex (1,2,7),true,(63561/500000)⟩,
   ⟨areaIndex (1,7,8),true,(20787/200000)⟩, ⟨areaIndex (2,3,4),false,(127627/200000)⟩, ⟨areaIndex (2,4,5),false,(27841/40000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 31,[7, 246],⟨areaIndex (0,4,9),true,(364541/500000)⟩⟩, .regular ⟨.polynomial 32,[10, 247],⟨areaIndex (1,4,9),true,(140757/200000)⟩⟩,
   .regular ⟨.polynomial 33,[30, 8, 262],⟨areaIndex (0,2,4),true,(417959/1000000)⟩⟩, .regular ⟨.polynomial 46,[11, 273, 6],⟨areaIndex (1,2,3),true,(353467/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 28, 264],⟨areaIndex (1,2,4),true,(200533/500000)⟩⟩, .regular ⟨.polynomial 36,[13, 14, 260],⟨areaIndex (1,2,8),true,(324057/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[28, 6, 257],⟨areaIndex (1,3,4),true,(344891/1000000)⟩⟩, .regular ⟨.polynomial 39,[266, 8, 251],⟨areaIndex (2,4,9),true,(160309/500000)⟩⟩,
   .regular ⟨.polynomial 6,[14, 252, 7, 254, 236],⟨areaIndex (0,4,8),true,(31593/200000)⟩⟩, .regular ⟨.polynomial 41,[32, 254, 286, 261, 236],⟨areaIndex (3,7,9),true,(63893/500000)⟩⟩,
   .regular ⟨.polynomial 9,[295, 255, 287, 8, 248],⟨areaIndex (1,7,9),true,(52921/500000)⟩⟩, .regular ⟨.polynomial 42,[6, 288, 3, 198, 284, 17, 242],⟨areaIndex (0,2,7),true,(101203/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(101203/1000000)⟩, ⟨areaIndex (1,7,9),true,(52921/500000)⟩, ⟨areaIndex (3,7,9),true,(63893/500000)⟩,
   ⟨areaIndex (0,4,8),true,(31593/200000)⟩, ⟨areaIndex (2,4,9),true,(160309/500000)⟩, ⟨areaIndex (1,3,4),true,(344891/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(324057/1000000)⟩, ⟨areaIndex (1,2,4),true,(200533/500000)⟩, ⟨areaIndex (1,2,3),true,(353467/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(417959/1000000)⟩, ⟨areaIndex (1,4,9),true,(140757/200000)⟩, ⟨areaIndex (0,4,9),true,(364541/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 12,[27, 282, 269, 5, 272, 283, 249],⟨areaIndex (4,5,7),true,(7037/40000)⟩⟩, .regular ⟨.polynomial 13,[270, 35, 268, 284, 27, 283, 250],⟨areaIndex (5,7,8),true,(4339/31250)⟩⟩,
   .regular ⟨.polynomial 43,[33, 273, 263, 11, 295, 29, 24],⟨areaIndex (0,5,8),true,(41177/250000)⟩⟩, .regular ⟨.polynomial 44,[8, 272, 267, 27, 285, 30, 213],⟨areaIndex (1,4,7),true,(45289/250000)⟩⟩,
   .regular ⟨.polynomial 15,[306, 261, 286, 15, 203, 266, 247],⟨areaIndex (0,3,7),true,(139749/1000000)⟩⟩, .regular ⟨.polynomial 16,[307, 261, 298, 15, 21, 267, 255],⟨areaIndex (1,3,8),true,(105249/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 25, 273],⟨areaIndex (0,2,8),true,(64687/200000)⟩⟩, .regular ⟨.polynomial 19,[300, 10, 270],⟨areaIndex (0,3,4),true,(68793/200000)⟩⟩,
   .regular ⟨.polynomial 45,[301, 5, 269],⟨areaIndex (0,3,5),true,(87677/250000)⟩⟩, .regular ⟨.polynomial 20,[12, 259, 265],⟨areaIndex (0,8,9),false,(157293/250000)⟩⟩,
   .regular ⟨.polynomial 24,[282, 279, 9],⟨areaIndex (2,4,5),true,(14477/40000)⟩⟩, .regular ⟨.polynomial 26,[280, 278, 9],⟨areaIndex (2,5,8),true,(20303/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(20303/62500)⟩, ⟨areaIndex (2,4,5),true,(14477/40000)⟩, ⟨areaIndex (0,8,9),false,(157293/250000)⟩,
   ⟨areaIndex (0,3,5),true,(87677/250000)⟩, ⟨areaIndex (0,3,4),true,(68793/200000)⟩, ⟨areaIndex (0,2,8),true,(64687/200000)⟩,
   ⟨areaIndex (1,3,8),true,(105249/1000000)⟩, ⟨areaIndex (0,3,7),true,(139749/1000000)⟩, ⟨areaIndex (1,4,7),true,(45289/250000)⟩,
   ⟨areaIndex (0,5,8),true,(41177/250000)⟩, ⟨areaIndex (5,7,8),true,(4339/31250)⟩, ⟨areaIndex (4,5,7),true,(7037/40000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 27,[273, 272, 10],⟨areaIndex (3,5,7),true,(20303/62500)⟩⟩, .regular ⟨.polynomial 28,[21],⟨areaIndex (1,2,5),true,(353467/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (2,3,4),false,(25523/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[267, 276, 12, 308, 214, 297, 32],⟨areaIndex (1,7,8),true,(51979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 271, 305, 35, 319, 22, 301],⟨areaIndex (1,2,7),true,(127153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[266, 32, 299, 0, 33, 10, 310],⟨areaIndex (0,7,8),true,(8079/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[262, 20, 19, 300, 319, 10, 29],⟨areaIndex (0,4,7),true,(111939/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[229, 6, 288, 34, 5, 302],⟨areaIndex (1,5,7),true,(188739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[230, 281, 8, 64, 323, 322, 320],⟨areaIndex (0,1,8),true,(60513/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[44, 20, 290, 293, 6, 230],⟨areaIndex (3,4,7),false,(15889/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[0, 280, 282, 285, 296, 26, 288],⟨areaIndex (2,8,9),true,(134633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[263, 278, 279, 281, 19, 33],⟨areaIndex (1,4,8),true,(73347/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(73347/500000)⟩, ⟨areaIndex (2,8,9),true,(134633/1000000)⟩, ⟨areaIndex (3,4,7),false,(15889/31250)⟩,
   ⟨areaIndex (0,1,8),true,(60513/500000)⟩, ⟨areaIndex (1,5,7),true,(188739/1000000)⟩, ⟨areaIndex (0,4,7),true,(111939/500000)⟩,
   ⟨areaIndex (0,7,8),true,(8079/62500)⟩, ⟨areaIndex (1,2,7),true,(127153/1000000)⟩, ⟨areaIndex (1,7,8),true,(51979/500000)⟩,
   ⟨areaIndex (2,3,4),false,(25523/40000)⟩, ⟨areaIndex (1,2,5),true,(353467/1000000)⟩, ⟨areaIndex (3,5,7),true,(20303/62500)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[6, 282],⟨areaIndex (0,4,9),true,(364557/500000)⟩⟩, .regular ⟨.polynomial 32,[9, 283],⟨areaIndex (1,4,9),true,(10997/15625)⟩⟩,
   .regular ⟨.polynomial 33,[26, 7, 298],⟨areaIndex (0,2,4),true,(418081/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 309, 42],⟨areaIndex (1,2,3),true,(176749/500000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 24, 300],⟨areaIndex (1,2,4),true,(401309/1000000)⟩⟩, .regular ⟨.polynomial 36,[12, 13, 296],⟨areaIndex (1,2,8),true,(324111/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 6, 293],⟨areaIndex (1,3,4),true,(344943/1000000)⟩⟩, .regular ⟨.polynomial 39,[302, 8, 287],⟨areaIndex (2,4,9),true,(320633/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[13, 288, 7, 290, 272],⟨areaIndex (0,4,8),true,(78987/500000)⟩⟩, .regular ⟨.polynomial 41,[28, 290, 322, 297, 272],⟨areaIndex (3,7,9),true,(63897/500000)⟩⟩,
   .regular ⟨.polynomial 9,[331, 291, 323, 8, 284],⟨areaIndex (1,7,9),true,(26461/250000)⟩⟩, .regular ⟨.polynomial 42,[6, 324, 3, 234, 320, 16, 278],⟨areaIndex (0,2,7),true,(101233/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(101233/1000000)⟩, ⟨areaIndex (1,7,9),true,(26461/250000)⟩, ⟨areaIndex (3,7,9),true,(63897/500000)⟩,
   ⟨areaIndex (0,4,8),true,(78987/500000)⟩, ⟨areaIndex (2,4,9),true,(320633/1000000)⟩, ⟨areaIndex (1,3,4),true,(344943/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(324111/1000000)⟩, ⟨areaIndex (1,2,4),true,(401309/1000000)⟩, ⟨areaIndex (1,2,3),true,(176749/500000)⟩,
   ⟨areaIndex (0,2,4),true,(418081/1000000)⟩, ⟨areaIndex (1,4,9),true,(10997/15625)⟩, ⟨areaIndex (0,4,9),true,(364557/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 12,[25, 318, 305, 5, 308, 319, 285],⟨areaIndex (4,5,7),true,(8797/50000)⟩⟩, .regular ⟨.polynomial 13,[306, 31, 304, 320, 25, 319, 286],⟨areaIndex (5,7,8),true,(138851/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[29, 309, 299, 11, 331, 27, 23],⟨areaIndex (0,5,8),true,(82401/500000)⟩⟩, .regular ⟨.polynomial 44,[8, 308, 303, 25, 321, 28, 249],⟨areaIndex (1,4,7),true,(22651/125000)⟩⟩,
   .regular ⟨.polynomial 15,[342, 297, 322, 15, 239, 302, 283],⟨areaIndex (0,3,7),true,(139753/1000000)⟩⟩, .regular ⟨.polynomial 16,[343, 297, 334, 15, 20, 303, 291],⟨areaIndex (1,3,8),true,(105251/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 24, 309],⟨areaIndex (0,2,8),true,(323497/1000000)⟩⟩, .regular ⟨.polynomial 19,[336, 10, 306],⟨areaIndex (0,3,4),true,(171987/500000)⟩⟩,
   .regular ⟨.polynomial 45,[337, 5, 305],⟨areaIndex (0,3,5),true,(175401/500000)⟩⟩, .regular ⟨.polynomial 20,[12, 295, 301],⟨areaIndex (0,8,9),false,(629163/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[318, 315, 9],⟨areaIndex (2,4,5),true,(18097/50000)⟩⟩, .regular ⟨.polynomial 27,[308, 307, 9],⟨areaIndex (3,5,7),true,(324851/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(324851/1000000)⟩, ⟨areaIndex (2,4,5),true,(18097/50000)⟩, ⟨areaIndex (0,8,9),false,(629163/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(175401/500000)⟩, ⟨areaIndex (0,3,4),true,(171987/500000)⟩, ⟨areaIndex (0,2,8),true,(323497/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(105251/1000000)⟩, ⟨areaIndex (0,3,7),true,(139753/1000000)⟩, ⟨areaIndex (1,4,7),true,(22651/125000)⟩,
   ⟨areaIndex (0,5,8),true,(82401/500000)⟩, ⟨areaIndex (5,7,8),true,(138851/1000000)⟩, ⟨areaIndex (4,5,7),true,(8797/50000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[20],⟨areaIndex (1,2,5),true,(176749/500000)⟩⟩, .regular ⟨.polynomial 30,[2],⟨areaIndex (2,3,4),false,(31903/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[302, 311, 11, 343, 249, 332, 30],⟨areaIndex (1,7,8),true,(25991/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[5, 306, 340, 33, 354, 21, 336],⟨areaIndex (1,2,7),true,(127161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[301, 67, 334, 0, 31, 9, 345],⟨areaIndex (0,7,8),true,(16159/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[297, 19, 18, 335, 354, 9, 28],⟨areaIndex (0,4,7),true,(55971/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[264, 6, 323, 69, 5, 337],⟨areaIndex (1,5,7),true,(188751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[78, 18, 324, 327, 5, 264],⟨areaIndex (3,4,7),false,(508437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[0, 314, 316, 319, 330, 24, 322],⟨areaIndex (2,8,9),true,(134637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[297, 312, 313, 315, 17, 31],⟨areaIndex (1,4,8),true,(73353/500000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 316],⟨areaIndex (0,4,9),true,(364561/500000)⟩⟩, .regular ⟨.polynomial 32,[8, 317],⟨areaIndex (1,4,9),true,(351907/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(351907/500000)⟩, ⟨areaIndex (0,4,9),true,(364561/500000)⟩, ⟨areaIndex (1,4,8),true,(73353/500000)⟩,
   ⟨areaIndex (2,8,9),true,(134637/1000000)⟩, ⟨areaIndex (3,4,7),false,(508437/1000000)⟩, ⟨areaIndex (1,5,7),true,(188751/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(55971/250000)⟩, ⟨areaIndex (0,7,8),true,(16159/125000)⟩, ⟨areaIndex (1,2,7),true,(127161/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(25991/250000)⟩, ⟨areaIndex (2,3,4),false,(31903/50000)⟩, ⟨areaIndex (1,2,5),true,(176749/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 33,[24, 6, 332],⟨areaIndex (0,2,4),true,(418117/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 343, 76],⟨areaIndex (1,2,3),true,(176753/500000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 22, 334],⟨areaIndex (1,2,4),true,(401369/1000000)⟩⟩, .regular ⟨.polynomial 36,[11, 12, 330],⟨areaIndex (1,2,8),true,(2593/8000)⟩⟩,
   .regular ⟨.polynomial 37,[22, 6, 327],⟨areaIndex (1,3,4),true,(344957/1000000)⟩⟩, .regular ⟨.polynomial 39,[336, 8, 321],⟨areaIndex (2,4,9),true,(320637/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 322, 7, 324, 306],⟨areaIndex (0,4,8),true,(157977/1000000)⟩⟩, .regular ⟨.polynomial 41,[26, 324, 356, 331, 306],⟨areaIndex (3,7,9),true,(31949/250000)⟩⟩,
   .regular ⟨.polynomial 9,[365, 325, 357, 8, 318],⟨areaIndex (1,7,9),true,(21169/200000)⟩⟩, .regular ⟨.polynomial 42,[6, 358, 3, 268, 354, 15, 312],⟨areaIndex (0,2,7),true,(2531/25000)⟩⟩,
   .regular ⟨.polynomial 12,[23, 352, 339, 5, 342, 353, 319],⟨areaIndex (4,5,7),true,(175943/1000000)⟩⟩, .regular ⟨.polynomial 43,[26, 342, 332, 10, 364, 24, 21],⟨areaIndex (0,5,8),true,(164827/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(164827/1000000)⟩, ⟨areaIndex (4,5,7),true,(175943/1000000)⟩, ⟨areaIndex (0,2,7),true,(2531/25000)⟩,
   ⟨areaIndex (1,7,9),true,(21169/200000)⟩, ⟨areaIndex (3,7,9),true,(31949/250000)⟩, ⟨areaIndex (0,4,8),true,(157977/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(320637/1000000)⟩, ⟨areaIndex (1,3,4),true,(344957/1000000)⟩, ⟨areaIndex (1,2,8),true,(2593/8000)⟩,
   ⟨areaIndex (1,2,4),true,(401369/1000000)⟩, ⟨areaIndex (1,2,3),true,(176753/500000)⟩, ⟨areaIndex (0,2,4),true,(418117/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 44,[7, 341, 336, 23, 354, 25, 282],⟨areaIndex (1,4,7),true,(9061/50000)⟩⟩, .regular ⟨.polynomial 16,[375, 329, 366, 13, 52, 335, 323],⟨areaIndex (1,3,8),true,(26313/250000)⟩⟩,
   .regular ⟨.polynomial 19,[367, 7, 337],⟨areaIndex (0,3,4),true,(343977/1000000)⟩⟩, .regular ⟨.polynomial 45,[368, 3, 336],⟨areaIndex (0,3,5),true,(350827/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 326, 332],⟨areaIndex (0,8,9),false,(15729/25000)⟩⟩, .regular ⟨.polynomial 22,[359, 8, 9],⟨areaIndex (1,3,9),true,(326641/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[350, 347, 7],⟨areaIndex (2,4,5),true,(361943/1000000)⟩⟩, .regular ⟨.polynomial 28,[17],⟨areaIndex (1,2,5),true,(176753/500000)⟩⟩,
   .regular ⟨.polynomial 30,[1],⟨areaIndex (2,3,4),false,(638057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[333, 342, 9, 374, 280, 363, 26],⟨areaIndex (1,7,8),true,(20793/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[5, 337, 371, 29, 385, 18, 367],⟨areaIndex (1,2,7),true,(31791/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[327, 15, 14, 365, 384, 8, 24],⟨areaIndex (0,4,7),true,(111943/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(111943/500000)⟩, ⟨areaIndex (1,2,7),true,(31791/250000)⟩, ⟨areaIndex (1,7,8),true,(20793/200000)⟩,
   ⟨areaIndex (2,3,4),false,(638057/1000000)⟩, ⟨areaIndex (1,2,5),true,(176753/500000)⟩, ⟨areaIndex (2,4,5),true,(361943/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(326641/1000000)⟩, ⟨areaIndex (0,8,9),false,(15729/25000)⟩, ⟨areaIndex (0,3,5),true,(350827/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(343977/1000000)⟩, ⟨areaIndex (1,3,8),true,(26313/250000)⟩, ⟨areaIndex (1,4,7),true,(9061/50000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[107, 13, 353, 356, 3, 293],⟨areaIndex (3,4,7),false,(101687/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[0, 343, 345, 348, 359, 19, 351],⟨areaIndex (2,8,9),true,(67319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[326, 341, 342, 344, 13, 26],⟨areaIndex (1,4,8),true,(146709/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 345],⟨areaIndex (1,4,9),true,(140763/200000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 4, 360],⟨areaIndex (0,2,4),true,(209063/500000)⟩⟩, .regular ⟨.polynomial 46,[6, 371, 104],⟨areaIndex (1,2,3),true,(353509/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 17, 362],⟨areaIndex (1,2,4),true,(50173/125000)⟩⟩, .regular ⟨.polynomial 37,[17, 4, 354],⟨areaIndex (1,3,4),true,(344961/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[363, 6, 348],⟨areaIndex (2,4,9),true,(160319/500000)⟩⟩, .regular ⟨.polynomial 42,[2, 382, 0, 292, 378, 9, 336],⟨areaIndex (0,2,7),true,(50621/500000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 376, 363, 2, 366, 377, 343],⟨areaIndex (4,5,7),true,(21993/125000)⟩⟩, .regular ⟨.polynomial 43,[19, 366, 356, 6, 388, 16, 14],⟨areaIndex (0,5,8),true,(164833/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(164833/1000000)⟩, ⟨areaIndex (4,5,7),true,(21993/125000)⟩, ⟨areaIndex (0,2,7),true,(50621/500000)⟩,
   ⟨areaIndex (2,4,9),true,(160319/500000)⟩, ⟨areaIndex (1,3,4),true,(344961/1000000)⟩, ⟨areaIndex (1,2,4),true,(50173/125000)⟩,
   ⟨areaIndex (1,2,3),true,(353509/1000000)⟩, ⟨areaIndex (0,2,4),true,(209063/500000)⟩, ⟨areaIndex (1,4,9),true,(140763/200000)⟩,
   ⟨areaIndex (1,4,8),true,(146709/1000000)⟩, ⟨areaIndex (2,8,9),true,(67319/500000)⟩, ⟨areaIndex (3,4,7),false,(101687/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 44,[4, 365, 360, 16, 378, 17, 306],⟨areaIndex (1,4,7),true,(22653/125000)⟩⟩, .regular ⟨.polynomial 47,[3, 13, 369],⟨areaIndex (0,2,4),true,(26133/62500)⟩⟩,
   .regular ⟨.polynomial 45,[391, 2, 359],⟨areaIndex (0,3,5),true,(350833/1000000)⟩⟩, .regular ⟨.polynomial 24,[371, 368, 4],⟨areaIndex (2,4,5),true,(45243/125000)⟩⟩,
   .regular ⟨.polynomial 28,[10],⟨areaIndex (1,2,5),true,(353509/1000000)⟩⟩, .regular ⟨.polynomial 30,[1],⟨areaIndex (2,3,4),false,(79757/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[342, 357, 358, 360, 5, 14],⟨areaIndex (1,4,8),true,(14671/100000)⟩⟩, .regular ⟨.polynomial 37,[29, 0, 366],⟨areaIndex (1,3,4),true,(172481/500000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 375, 365, 6, 397, 4, 2],⟨areaIndex (0,5,8),true,(32967/200000)⟩⟩, .regular ⟨.polynomial 44,[1, 374, 369, 4, 387, 5, 315],⟨areaIndex (1,4,7),true,(7249/40000)⟩⟩,
   .regular ⟨.polynomial 45,[399, 1, 367],⟨areaIndex (0,3,5),true,(70167/200000)⟩⟩, .regular ⟨.polynomial 48,[24, 1, 379],⟨areaIndex (1,2,4),true,(401389/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(401389/1000000)⟩, ⟨areaIndex (0,3,5),true,(70167/200000)⟩, ⟨areaIndex (1,4,7),true,(7249/40000)⟩,
   ⟨areaIndex (0,5,8),true,(32967/200000)⟩, ⟨areaIndex (1,3,4),true,(172481/500000)⟩, ⟨areaIndex (1,4,8),true,(14671/100000)⟩,
   ⟨areaIndex (2,3,4),false,(79757/125000)⟩, ⟨areaIndex (1,2,5),true,(353509/1000000)⟩, ⟨areaIndex (2,4,5),true,(45243/125000)⟩,
   ⟨areaIndex (0,3,5),true,(350833/1000000)⟩, ⟨areaIndex (0,2,4),true,(26133/62500)⟩, ⟨areaIndex (1,4,7),true,(22653/125000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(70167/200000)⟩, ⟨areaIndex (1,2,4),true,(401389/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(326641/1000000)⟩, ⟨areaIndex (2,3,4),true,(12159/40000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmpStage1
