module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((153363/500000),(907/1000)), ((21133/200000),(69567/100000)), ((4883/20000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(46222782209/78500000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(881585595239/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (30599867711/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (46222782209/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (881585595239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,3,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 8 0 2 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,5,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,5,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def terms16 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (2,3,5) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 5 0 3 7 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,5,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,3,5) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,5,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (1,5,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (0,3,4,5)

def clause44 : Clause := [(relation44.index facts false).getD []]

def terms45 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .plucker ⟨1,0,3,4,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (2,3,4) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 8 1 2 3 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,2,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (3,5,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hbox hs,
   clause19_holds S hbox hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   clause45_holds S hbox hs,
   clause46_holds S hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[16, 28],⟨areaIndex (0,7,8),false,(248991/1000000)⟩⟩, .regular ⟨.polynomial 0,[17, 50],⟨areaIndex (3,7,8),false,(248991/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[18, 58, 35],⟨areaIndex (0,4,7),false,(662841/1000000)⟩⟩, .regular ⟨.polynomial 2,[19, 58, 55],⟨areaIndex (3,4,8),false,(662841/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[19, 59, 54],⟨areaIndex (3,5,8),false,(694137/1000000)⟩⟩, .regular ⟨.polynomial 4,[63, 54, 61, 57, 2],⟨areaIndex (0,3,8),true,(5521/50000)⟩⟩,
   .regular ⟨.polynomial 5,[70, 35, 0, 50, 21],⟨areaIndex (1,3,8),true,(16873/125000)⟩⟩, .regular ⟨.polynomial 6,[67, 36, 1, 48, 22],⟨areaIndex (2,3,8),true,(7999/50000)⟩⟩,
   .regular ⟨.polynomial 7,[66, 36, 2, 41, 4],⟨areaIndex (0,3,7),true,(3527/31250)⟩⟩, .regular ⟨.polynomial 8,[53, 37, 2, 39, 4],⟨areaIndex (1,3,7),true,(55533/500000)⟩⟩,
   .regular ⟨.polynomial 9,[51, 38, 2, 40, 5],⟨areaIndex (2,3,7),true,(22883/200000)⟩⟩, .regular ⟨.polynomial 10,[73, 52, 68, 57, 17],⟨areaIndex (0,2,5),true,(26073/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(26073/200000)⟩, ⟨areaIndex (2,3,7),true,(22883/200000)⟩, ⟨areaIndex (1,3,7),true,(55533/500000)⟩,
   ⟨areaIndex (0,3,7),true,(3527/31250)⟩, ⟨areaIndex (2,3,8),true,(7999/50000)⟩, ⟨areaIndex (1,3,8),true,(16873/125000)⟩,
   ⟨areaIndex (0,3,8),true,(5521/50000)⟩, ⟨areaIndex (3,5,8),false,(694137/1000000)⟩, ⟨areaIndex (3,4,8),false,(662841/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(662841/1000000)⟩, ⟨areaIndex (3,7,8),false,(248991/1000000)⟩, ⟨areaIndex (0,7,8),false,(248991/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[0, 41, 69, 47, 14],⟨areaIndex (0,5,8),true,(10453/100000)⟩⟩, .regular ⟨.polynomial 12,[77, 35, 57, 62, 75, 41, 28],⟨areaIndex (1,7,8),true,(9913/100000)⟩⟩,
   .regular ⟨.polynomial 13,[74, 36, 55, 63, 2, 42, 29],⟨areaIndex (2,7,8),true,(111411/1000000)⟩⟩, .regular ⟨.polynomial 14,[30, 6, 45],⟨areaIndex (0,5,7),false,(674273/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[3, 65, 38],⟨areaIndex (0,5,7),true,(29053/100000)⟩⟩, .regular ⟨.polynomial 16,[75],⟨areaIndex (0,1,3),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 17,[43],⟨areaIndex (2,5,9),false,(907/1000)⟩⟩, .regular ⟨.polynomial 18,[50],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[54],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 20,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 20,[63],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 21,[62],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (2,5,9),false,(907/1000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,5,7),true,(29053/100000)⟩, ⟨areaIndex (0,5,7),false,(674273/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(111411/1000000)⟩, ⟨areaIndex (1,7,8),true,(9913/100000)⟩, ⟨areaIndex (0,5,8),true,(10453/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[39, 54, 7, 15, 40, 78],⟨areaIndex (0,4,7),false,(638371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[0, 49, 74, 77, 83, 16],⟨areaIndex (0,3,8),true,(58773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[10, 48, 75, 13, 90, 70, 16],⟨areaIndex (1,3,8),true,(196997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[11, 49, 76, 14, 87, 68, 16],⟨areaIndex (2,3,8),true,(210299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[6, 57, 63, 0, 93, 92, 90],⟨areaIndex (0,1,8),true,(98963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[7, 58, 64, 1, 88, 43, 41],⟨areaIndex (0,8,9),false,(571257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[8, 59, 65, 2, 41, 39],⟨areaIndex (1,2,8),false,(26441/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,9, true⟩,[9, 60, 66, 3, 76, 36, 34],⟨areaIndex (1,8,9),false,(309199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 61, 67, 4, 10],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[11, 62, 68, 5, 34, 14],⟨areaIndex (2,8,9),false,(292843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[12, 63, 69, 6, 10, 11],⟨areaIndex (3,4,8),false,(550849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[13, 64, 70, 7, 13],⟨areaIndex (3,5,8),false,(603701/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(603701/1000000)⟩, ⟨areaIndex (3,4,8),false,(550849/1000000)⟩, ⟨areaIndex (2,8,9),false,(292843/500000)⟩,
   ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,8,9),false,(309199/500000)⟩, ⟨areaIndex (1,2,8),false,(26441/50000)⟩,
   ⟨areaIndex (0,8,9),false,(571257/1000000)⟩, ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (2,3,8),true,(210299/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(196997/1000000)⟩, ⟨areaIndex (0,3,8),true,(58773/500000)⟩, ⟨areaIndex (0,4,7),false,(638371/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[14, 65, 71, 8, 37, 15],⟨areaIndex (3,8,9),false,(154089/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[2, 61, 65, 70, 95, 11],⟨areaIndex (0,3,7),true,(137013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[2, 60, 66, 68, 79, 10],⟨areaIndex (2,3,7),true,(139307/1000000)⟩⟩, .regular ⟨.polynomial 22,[25, 67],⟨areaIndex (1,3,5),true,(34949/50000)⟩⟩,
   .regular ⟨.polynomial 23,[25, 68],⟨areaIndex (2,3,5),true,(711261/1000000)⟩⟩, .regular ⟨.polynomial 23,[19, 69],⟨areaIndex (2,7,8),false,(6143/20000)⟩⟩,
   .regular ⟨.polynomial 1,[58, 4, 75],⟨areaIndex (0,4,7),false,(154707/250000)⟩⟩, .regular ⟨.polynomial 24,[21, 4, 73],⟨areaIndex (2,5,7),false,(674693/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[109, 101, 106, 104, 26],⟨areaIndex (0,2,5),true,(280827/1000000)⟩⟩, .regular ⟨.polynomial 25,[27, 63, 107, 105, 102],⟨areaIndex (0,1,2),false,(311293/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[104, 95, 8, 98, 3],⟨areaIndex (0,3,8),true,(15611/125000)⟩⟩, .regular ⟨.polynomial 26,[112, 7, 109, 94, 29],⟨areaIndex (1,2,5),true,(240699/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(240699/1000000)⟩, ⟨areaIndex (0,3,8),true,(15611/125000)⟩, ⟨areaIndex (0,1,2),false,(311293/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(280827/1000000)⟩, ⟨areaIndex (2,5,7),false,(674693/1000000)⟩, ⟨areaIndex (0,4,7),false,(154707/250000)⟩,
   ⟨areaIndex (2,7,8),false,(6143/20000)⟩, ⟨areaIndex (2,3,5),true,(711261/1000000)⟩, ⟨areaIndex (1,3,5),true,(34949/50000)⟩,
   ⟨areaIndex (2,3,7),true,(139307/1000000)⟩, ⟨areaIndex (0,3,7),true,(137013/1000000)⟩, ⟨areaIndex (3,8,9),false,(154089/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[0, 88, 93, 7, 29],⟨areaIndex (1,2,3),true,(9761/100000)⟩⟩, .regular ⟨.polynomial 7,[107, 77, 2, 82, 14],⟨areaIndex (0,3,7),true,(138253/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 78, 23, 80, 14],⟨areaIndex (1,3,7),true,(5521/40000)⟩⟩, .regular ⟨.polynomial 9,[10, 79, 23, 81, 15],⟨areaIndex (2,3,7),true,(70983/500000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 81, 109, 87, 30],⟨areaIndex (0,5,8),true,(19693/125000)⟩⟩, .regular ⟨.polynomial 28,[90, 82, 88, 85, 20],⟨areaIndex (4,5,8),true,(48499/500000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 89, 82, 9, 103, 13, 10],⟨areaIndex (0,3,8),true,(77903/500000)⟩⟩, .regular ⟨.polynomial 12,[119, 77, 15, 104, 117, 83, 70],⟨areaIndex (1,7,8),true,(99657/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[116, 78, 15, 105, 11, 84, 71],⟨areaIndex (2,7,8),true,(129133/1000000)⟩⟩, .regular ⟨.polynomial 14,[72, 7, 87],⟨areaIndex (0,5,7),false,(162221/250000)⟩⟩,
   .regular ⟨.polynomial 30,[73, 5, 87],⟨areaIndex (0,3,8),false,(443593/1000000)⟩⟩, .regular ⟨.polynomial 30,[74, 4, 6],⟨areaIndex (3,5,8),false,(566787/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(566787/1000000)⟩, ⟨areaIndex (0,3,8),false,(443593/1000000)⟩, ⟨areaIndex (0,5,7),false,(162221/250000)⟩,
   ⟨areaIndex (2,7,8),true,(129133/1000000)⟩, ⟨areaIndex (1,7,8),true,(99657/1000000)⟩, ⟨areaIndex (0,3,8),true,(77903/500000)⟩,
   ⟨areaIndex (4,5,8),true,(48499/500000)⟩, ⟨areaIndex (0,5,8),true,(19693/125000)⟩, ⟨areaIndex (2,3,7),true,(70983/500000)⟩,
   ⟨areaIndex (1,3,7),true,(5521/40000)⟩, ⟨areaIndex (0,3,7),true,(138253/1000000)⟩, ⟨areaIndex (1,2,3),true,(9761/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[7, 109, 82],⟨areaIndex (0,5,7),true,(42943/125000)⟩⟩, .regular ⟨.polynomial 31,[98, 96, 7],⟨areaIndex (2,4,5),true,(141499/500000)⟩⟩,
   .regular ⟨.polynomial 32,[0],⟨areaIndex (2,4,9),false,(358501/500000)⟩⟩, .regular ⟨.polynomial 20,[22],⟨areaIndex (3,4,5),false,(288739/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,4),false,(358501/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,3, true⟩,[80, 95, 4, 15, 80],⟨areaIndex (0,3,7),false,(443593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, true⟩,[81, 96, 5, 16, 48, 72],⟨areaIndex (1,3,7),false,(66423/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[82, 97, 6, 17, 22, 45],⟨areaIndex (2,5,7),false,(79877/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,3,9, false⟩,[83, 98, 7, 18, 82, 47],⟨areaIndex (3,7,9),false,(239947/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[11, 91, 118, 16, 133, 29, 18],⟨areaIndex (1,3,8),true,(44061/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[12, 92, 119, 17, 130, 29, 18],⟨areaIndex (2,3,8),true,(118089/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,9, true⟩,[6, 104, 109, 19, 130, 85, 84],⟨areaIndex (0,7,9),false,(185463/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(185463/250000)⟩, ⟨areaIndex (2,3,8),true,(118089/500000)⟩, ⟨areaIndex (1,3,8),true,(44061/200000)⟩,
   ⟨areaIndex (3,7,9),false,(239947/500000)⟩, ⟨areaIndex (2,5,7),false,(79877/125000)⟩, ⟨areaIndex (1,3,7),false,(66423/125000)⟩,
   ⟨areaIndex (0,3,7),false,(443593/1000000)⟩, ⟨areaIndex (2,3,4),false,(358501/500000)⟩, ⟨areaIndex (3,4,5),false,(288739/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(358501/500000)⟩, ⟨areaIndex (2,4,5),true,(141499/500000)⟩, ⟨areaIndex (0,5,7),true,(42943/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[7, 105, 110, 20, 83, 82],⟨areaIndex (1,2,7),false,(5317/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,9, true⟩,[8, 106, 111, 21, 118, 78, 77],⟨areaIndex (1,7,9),false,(370777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, true⟩,[9, 107, 112, 22, 75, 11],⟨areaIndex (2,7,9),false,(595119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[53, 104, 110, 4, 10, 11],⟨areaIndex (3,4,8),false,(531967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 100, 104, 109, 134, 21],⟨areaIndex (0,3,7),true,(29713/200000)⟩⟩, .regular ⟨.polynomial 22,[21, 105],⟨areaIndex (1,3,5),true,(699507/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[21, 106],⟨areaIndex (2,3,5),true,(728983/1000000)⟩⟩, .regular ⟨.polynomial 33,[94, 2, 109],⟨areaIndex (0,5,7),false,(159643/250000)⟩⟩,
   .regular ⟨.polynomial 26,[145, 2, 142, 31, 62],⟨areaIndex (1,2,5),true,(242261/1000000)⟩⟩, .regular ⟨.polynomial 27,[0, 121, 126, 2, 62],⟨areaIndex (1,2,3),true,(99587/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[142, 113, 140, 122, 17],⟨areaIndex (0,3,9),true,(2397/20000)⟩⟩, .regular ⟨.polynomial 8,[5, 111, 13, 113, 23],⟨areaIndex (1,3,7),true,(6037/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(6037/40000)⟩, ⟨areaIndex (0,3,9),true,(2397/20000)⟩, ⟨areaIndex (1,2,3),true,(99587/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(242261/1000000)⟩, ⟨areaIndex (0,5,7),false,(159643/250000)⟩, ⟨areaIndex (2,3,5),true,(728983/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(699507/1000000)⟩, ⟨areaIndex (0,3,7),true,(29713/200000)⟩, ⟨areaIndex (3,4,8),false,(531967/1000000)⟩,
   ⟨areaIndex (2,7,9),false,(595119/1000000)⟩, ⟨areaIndex (1,7,9),false,(370777/500000)⟩, ⟨areaIndex (1,2,7),false,(5317/8000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 9,[5, 112, 13, 114, 24],⟨areaIndex (2,3,7),true,(79183/500000)⟩⟩, .regular ⟨.polynomial 29,[8, 120, 113, 40, 134, 6, 17],⟨areaIndex (0,3,8),true,(33717/200000)⟩⟩,
   .regular ⟨.polynomial 12,[150, 108, 8, 135, 148, 114, 101],⟨areaIndex (1,7,8),true,(1558/15625)⟩⟩, .regular ⟨.polynomial 13,[147, 109, 8, 136, 42, 115, 102],⟨areaIndex (2,7,8),true,(65503/500000)⟩⟩,
   .regular ⟨.polynomial 30,[103, 2, 35],⟨areaIndex (3,5,8),false,(69251/125000)⟩⟩, .regular ⟨.polynomial 20,[10],⟨areaIndex (3,4,5),false,(271017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[105, 120, 29, 13, 45, 68],⟨areaIndex (2,5,7),false,(628389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[11, 113, 140, 38, 155, 13, 7],⟨areaIndex (1,3,8),true,(230853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[12, 114, 141, 39, 152, 13, 7],⟨areaIndex (2,3,8),true,(251903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[71, 122, 128, 0, 28, 3],⟨areaIndex (3,4,8),false,(25981/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 118, 122, 127, 152, 8],⟨areaIndex (0,3,7),true,(77191/500000)⟩⟩, .regular ⟨.polynomial 22,[8, 123],⟨areaIndex (1,3,5),true,(349781/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(349781/500000)⟩, ⟨areaIndex (0,3,7),true,(77191/500000)⟩, ⟨areaIndex (3,4,8),false,(25981/50000)⟩,
   ⟨areaIndex (2,3,8),true,(251903/1000000)⟩, ⟨areaIndex (1,3,8),true,(230853/1000000)⟩, ⟨areaIndex (2,5,7),false,(628389/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(271017/1000000)⟩, ⟨areaIndex (3,5,8),false,(69251/125000)⟩, ⟨areaIndex (2,7,8),true,(65503/500000)⟩,
   ⟨areaIndex (1,7,8),true,(1558/15625)⟩, ⟨areaIndex (0,3,8),true,(33717/200000)⟩, ⟨areaIndex (2,3,7),true,(79183/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[8, 124],⟨areaIndex (2,3,5),true,(91357/125000)⟩⟩, .regular ⟨.polynomial 33,[112, 2, 127],⟨areaIndex (0,5,7),false,(126551/200000)⟩⟩,
   .regular ⟨.polynomial 35,[80, 111, 161, 15, 156],⟨areaIndex (0,1,9),false,(369819/1000000)⟩⟩, .regular ⟨.polynomial 36,[161, 16, 160, 156, 81],⟨areaIndex (0,5,9),true,(123673/500000)⟩⟩,
   .regular ⟨.polynomial 26,[165, 4, 162, 18, 82],⟨areaIndex (1,2,5),true,(121439/500000)⟩⟩, .regular ⟨.polynomial 27,[0, 141, 146, 4, 82],⟨areaIndex (1,2,3),true,(49921/500000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 130, 10, 132, 13],⟨areaIndex (1,3,7),true,(78093/500000)⟩⟩, .regular ⟨.polynomial 9,[6, 131, 10, 133, 14],⟨areaIndex (2,3,7),true,(164973/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 139, 132, 59, 153, 7, 13],⟨areaIndex (0,3,8),true,(86287/500000)⟩⟩, .regular ⟨.polynomial 12,[169, 127, 9, 154, 167, 133, 120],⟨areaIndex (1,7,8),true,(49859/500000)⟩⟩,
   .regular ⟨.polynomial 13,[166, 128, 9, 155, 61, 134, 121],⟨areaIndex (2,7,8),true,(32801/250000)⟩⟩, .regular ⟨.polynomial 30,[122, 2, 54],⟨areaIndex (3,5,8),false,(550019/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(550019/1000000)⟩, ⟨areaIndex (2,7,8),true,(32801/250000)⟩, ⟨areaIndex (1,7,8),true,(49859/500000)⟩,
   ⟨areaIndex (0,3,8),true,(86287/500000)⟩, ⟨areaIndex (2,3,7),true,(164973/1000000)⟩, ⟨areaIndex (1,3,7),true,(78093/500000)⟩,
   ⟨areaIndex (1,2,3),true,(49921/500000)⟩, ⟨areaIndex (1,2,5),true,(121439/500000)⟩, ⟨areaIndex (0,5,9),true,(123673/500000)⟩,
   ⟨areaIndex (0,1,9),false,(369819/1000000)⟩, ⟨areaIndex (0,5,7),false,(126551/200000)⟩, ⟨areaIndex (2,3,5),true,(91357/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[11],⟨areaIndex (3,4,5),false,(33643/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[124, 139, 48, 14, 64, 87],⟨areaIndex (2,5,7),false,(311197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[12, 132, 159, 57, 174, 14, 7],⟨areaIndex (1,3,8),true,(233013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[13, 133, 160, 58, 171, 14, 7],⟨areaIndex (2,3,8),true,(257703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[90, 141, 147, 0, 47, 3],⟨areaIndex (3,4,8),false,(129059/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 137, 141, 146, 171, 8],⟨areaIndex (0,3,7),true,(156113/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 142],⟨areaIndex (1,3,5),true,(43723/62500)⟩⟩, .regular ⟨.polynomial 23,[8, 143],⟨areaIndex (2,3,5),true,(365527/500000)⟩⟩,
   .regular ⟨.polynomial 33,[131, 2, 146],⟨areaIndex (0,5,7),false,(39439/62500)⟩⟩, .regular ⟨.polynomial 26,[182, 2, 179, 15, 99],⟨areaIndex (1,2,5),true,(242957/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[180, 161, 179, 3, 100],⟨areaIndex (1,5,9),true,(120439/500000)⟩⟩, .regular ⟨.polynomial 27,[1, 159, 164, 3, 100],⟨areaIndex (1,2,3),true,(99871/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(99871/1000000)⟩, ⟨areaIndex (1,5,9),true,(120439/500000)⟩, ⟨areaIndex (1,2,5),true,(242957/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(39439/62500)⟩, ⟨areaIndex (2,3,5),true,(365527/500000)⟩, ⟨areaIndex (1,3,5),true,(43723/62500)⟩,
   ⟨areaIndex (0,3,7),true,(156113/1000000)⟩, ⟨areaIndex (3,4,8),false,(129059/250000)⟩, ⟨areaIndex (2,3,8),true,(257703/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(233013/1000000)⟩, ⟨areaIndex (2,5,7),false,(311197/500000)⟩, ⟨areaIndex (3,4,5),false,(33643/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 8,[5, 148, 9, 150, 12],⟨areaIndex (1,3,7),true,(31537/200000)⟩⟩, .regular ⟨.polynomial 9,[5, 149, 9, 151, 13],⟨areaIndex (2,3,7),true,(10449/62500)⟩⟩,
   .regular ⟨.polynomial 29,[8, 157, 150, 77, 171, 6, 12],⟨areaIndex (0,3,8),true,(6981/40000)⟩⟩, .regular ⟨.polynomial 12,[187, 145, 8, 172, 185, 151, 138],⟨areaIndex (1,7,8),true,(99719/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[184, 146, 8, 173, 79, 152, 139],⟨areaIndex (2,7,8),true,(5249/40000)⟩⟩, .regular ⟨.polynomial 30,[140, 2, 72],⟨areaIndex (3,5,8),false,(137017/250000)⟩⟩,
   .regular ⟨.polynomial 38,[161, 1, 148],⟨areaIndex (2,5,7),true,(12689/40000)⟩⟩, .regular ⟨.polynomial 20,[11],⟨areaIndex (3,4,5),false,(134473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[143, 158, 67, 14, 83, 106],⟨areaIndex (2,5,7),false,(620611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[12, 151, 178, 76, 193, 14, 8],⟨areaIndex (1,3,8),true,(58403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[13, 152, 179, 77, 190, 14, 8],⟨areaIndex (2,3,8),true,(129773/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[66, 164, 169, 9, 151, 150],⟨areaIndex (0,2,7),false,(191809/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(191809/250000)⟩, ⟨areaIndex (2,3,8),true,(129773/500000)⟩, ⟨areaIndex (1,3,8),true,(58403/250000)⟩,
   ⟨areaIndex (2,5,7),false,(620611/1000000)⟩, ⟨areaIndex (3,4,5),false,(134473/500000)⟩, ⟨areaIndex (2,5,7),true,(12689/40000)⟩,
   ⟨areaIndex (3,5,8),false,(137017/250000)⟩, ⟨areaIndex (2,7,8),true,(5249/40000)⟩, ⟨areaIndex (1,7,8),true,(99719/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(6981/40000)⟩, ⟨areaIndex (2,3,7),true,(10449/62500)⟩, ⟨areaIndex (1,3,7),true,(31537/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[110, 162, 5, 10, 197, 196, 194],⟨areaIndex (0,1,7),true,(113341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[111, 162, 168, 2, 68, 5],⟨areaIndex (3,4,8),false,(515269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 158, 162, 167, 192, 11],⟨areaIndex (0,3,7),true,(78379/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,1,3, false⟩,[9, 157, 163, 165, 20, 5],⟨areaIndex (1,3,7),true,(39587/250000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 164],⟨areaIndex (1,3,5),true,(699569/1000000)⟩⟩, .regular ⟨.polynomial 23,[12, 165],⟨areaIndex (2,3,5),true,(29243/40000)⟩⟩,
   .regular ⟨.polynomial 33,[153, 3, 168],⟨areaIndex (0,5,7),false,(630379/1000000)⟩⟩, .regular ⟨.polynomial 26,[204, 2, 201, 19, 121],⟨areaIndex (1,2,5),true,(242967/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 180, 185, 2, 121],⟨areaIndex (1,2,3),true,(49937/500000)⟩⟩, .regular ⟨.polynomial 27,[1, 181, 186, 3, 152],⟨areaIndex (2,5,9),true,(130527/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 173, 182, 176, 77],⟨areaIndex (3,5,9),true,(13361/125000)⟩⟩, .regular ⟨.polynomial 9,[5, 171, 12, 173, 17],⟨areaIndex (2,3,7),true,(33619/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(33619/200000)⟩, ⟨areaIndex (3,5,9),true,(13361/125000)⟩, ⟨areaIndex (2,5,9),true,(130527/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(49937/500000)⟩, ⟨areaIndex (1,2,5),true,(242967/1000000)⟩, ⟨areaIndex (0,5,7),false,(630379/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(29243/40000)⟩, ⟨areaIndex (1,3,5),true,(699569/1000000)⟩, ⟨areaIndex (1,3,7),true,(39587/250000)⟩,
   ⟨areaIndex (0,3,7),true,(78379/500000)⟩, ⟨areaIndex (3,4,8),false,(515269/1000000)⟩, ⟨areaIndex (0,1,7),true,(113341/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 40,[4, 173, 7, 179, 122],⟨areaIndex (1,5,8),true,(146469/1000000)⟩⟩, .regular ⟨.polynomial 29,[10, 180, 173, 100, 194, 7, 16],⟨areaIndex (0,3,8),true,(87563/500000)⟩⟩,
   .regular ⟨.polynomial 13,[206, 168, 8, 195, 101, 174, 161],⟨areaIndex (2,7,8),true,(131227/1000000)⟩⟩, .regular ⟨.polynomial 30,[162, 1, 94],⟨areaIndex (3,5,8),false,(547467/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 24, 170],⟨areaIndex (1,5,7),true,(84797/250000)⟩⟩, .regular ⟨.polynomial 38,[184, 2, 171],⟨areaIndex (2,5,7),true,(317227/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12],⟨areaIndex (3,4,5),false,(10757/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[166, 181, 90, 16, 106, 129],⟨areaIndex (2,5,7),false,(309973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[13, 174, 201, 99, 216, 15, 16],⟨areaIndex (1,3,8),true,(233863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[14, 175, 202, 100, 213, 15, 9],⟨areaIndex (2,3,8),true,(130143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[132, 184, 4, 10, 132],⟨areaIndex (2,3,7),false,(496773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[133, 184, 190, 1, 14, 161],⟨areaIndex (1,3,8),false,(553337/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(553337/1000000)⟩, ⟨areaIndex (2,3,7),false,(496773/1000000)⟩, ⟨areaIndex (2,3,8),true,(130143/500000)⟩,
   ⟨areaIndex (1,3,8),true,(233863/1000000)⟩, ⟨areaIndex (2,5,7),false,(309973/500000)⟩, ⟨areaIndex (3,4,5),false,(10757/40000)⟩,
   ⟨areaIndex (2,5,7),true,(317227/1000000)⟩, ⟨areaIndex (1,5,7),true,(84797/250000)⟩, ⟨areaIndex (3,5,8),false,(547467/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(131227/1000000)⟩, ⟨areaIndex (0,3,8),true,(87563/500000)⟩, ⟨areaIndex (1,5,8),true,(146469/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[134, 185, 191, 2, 91, 5],⟨areaIndex (3,4,8),false,(514897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 181, 185, 190, 215, 11],⟨areaIndex (0,3,7),true,(7849/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,1,3, false⟩,[10, 180, 186, 188, 21, 5],⟨areaIndex (1,3,7),true,(31713/200000)⟩⟩, .regular ⟨.polynomial 23,[12, 187],⟨areaIndex (2,3,5),true,(731077/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[175, 2, 190],⟨areaIndex (0,5,7),false,(630157/1000000)⟩⟩, .regular ⟨.polynomial 42,[219, 24, 143, 10, 176],⟨areaIndex (1,3,4),true,(458121/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 190, 8, 192, 14],⟨areaIndex (2,3,7),true,(84203/500000)⟩⟩, .regular ⟨.polynomial 29,[5, 198, 191, 118, 212, 3, 11],⟨areaIndex (0,3,8),true,(175347/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[179, 0, 111],⟨areaIndex (3,5,8),false,(273623/500000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (3,4,5),false,(268923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[181, 196, 105, 8, 121, 144],⟨areaIndex (2,5,7),false,(619717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[6, 189, 216, 114, 231, 30, 8],⟨areaIndex (1,3,8),true,(116973/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(116973/500000)⟩, ⟨areaIndex (2,5,7),false,(619717/1000000)⟩, ⟨areaIndex (3,4,5),false,(268923/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(273623/500000)⟩, ⟨areaIndex (0,3,8),true,(175347/1000000)⟩, ⟨areaIndex (2,3,7),true,(84203/500000)⟩,
   ⟨areaIndex (1,3,4),true,(458121/1000000)⟩, ⟨areaIndex (0,5,7),false,(630157/1000000)⟩, ⟨areaIndex (2,3,5),true,(731077/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(31713/200000)⟩, ⟨areaIndex (0,3,7),true,(7849/50000)⟩, ⟨areaIndex (3,4,8),false,(514897/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[7, 190, 217, 115, 228, 8, 5],⟨areaIndex (2,3,8),true,(130269/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[147, 198, 204, 0, 104, 3],⟨areaIndex (3,4,8),false,(128693/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 194, 198, 203, 228, 6],⟨areaIndex (0,3,7),true,(78529/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,1,3, false⟩,[6, 193, 199, 201, 34, 3],⟨areaIndex (1,3,7),true,(158643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[7, 194, 200, 202, 12, 3],⟨areaIndex (2,3,7),true,(42129/250000)⟩⟩, .regular ⟨.polynomial 33,[188, 2, 203],⟨areaIndex (0,5,7),false,(630079/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[239, 12, 237, 33, 156],⟨areaIndex (1,2,4),true,(17373/100000)⟩⟩, .regular ⟨.polynomial 42,[233, 38, 157, 9, 190],⟨areaIndex (1,3,4),true,(229061/500000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 211, 204, 131, 225, 16, 9],⟨areaIndex (0,3,8),true,(2741/15625)⟩⟩, .regular ⟨.polynomial 44,[235, 192, 11],⟨areaIndex (0,4,5),false,(22753/50000)⟩⟩,
   .regular ⟨.polynomial 30,[193, 1, 125],⟨areaIndex (3,5,8),false,(547169/1000000)⟩⟩, .regular ⟨.polynomial 45,[3],⟨areaIndex (0,1,4),false,(270939/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(270939/500000)⟩, ⟨areaIndex (3,5,8),false,(547169/1000000)⟩, ⟨areaIndex (0,4,5),false,(22753/50000)⟩,
   ⟨areaIndex (0,3,8),true,(2741/15625)⟩, ⟨areaIndex (1,3,4),true,(229061/500000)⟩, ⟨areaIndex (1,2,4),true,(17373/100000)⟩,
   ⟨areaIndex (0,5,7),false,(630079/1000000)⟩, ⟨areaIndex (2,3,7),true,(42129/250000)⟩, ⟨areaIndex (1,3,7),true,(158643/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(78529/500000)⟩, ⟨areaIndex (3,4,8),false,(128693/250000)⟩, ⟨areaIndex (2,3,8),true,(130269/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.support 46 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [233, 0] ⟨areaIndex (1,4,7),true,(26243/200000)⟩, .regular ⟨.polynomial 47,[3],⟨areaIndex (0,1,5),false,(22753/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,1, true⟩,[197, 212, 121, 11, 164, 0],⟨areaIndex (0,1,7),false,(174397/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[198, 213, 122, 12, 138, 161],⟨areaIndex (2,5,7),false,(619637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[199, 213, 131, 7, 166, 2],⟨areaIndex (0,1,8),false,(284127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[11, 207, 234, 132, 249, 48, 13],⟨areaIndex (1,3,8),true,(29247/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[12, 208, 235, 133, 246, 26, 13],⟨areaIndex (2,3,8),true,(260627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[165, 216, 222, 0, 122, 21],⟨areaIndex (3,4,8),false,(64341/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 212, 216, 221, 246, 11],⟨areaIndex (0,3,7),true,(31417/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,1,3, false⟩,[10, 211, 217, 219, 52, 3],⟨areaIndex (1,3,7),true,(15867/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[11, 212, 218, 220, 30, 3],⟨areaIndex (2,3,7),true,(33711/200000)⟩⟩, .regular ⟨.polynomial 33,[206, 2, 221],⟨areaIndex (0,5,7),false,(157513/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(157513/250000)⟩, ⟨areaIndex (2,3,7),true,(33711/200000)⟩, ⟨areaIndex (1,3,7),true,(15867/100000)⟩,
   ⟨areaIndex (0,3,7),true,(31417/200000)⟩, ⟨areaIndex (3,4,8),false,(64341/125000)⟩, ⟨areaIndex (2,3,8),true,(260627/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(29247/125000)⟩, ⟨areaIndex (0,1,8),false,(284127/1000000)⟩, ⟨areaIndex (2,5,7),false,(619637/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(174397/500000)⟩, ⟨areaIndex (0,1,5),false,(22753/50000)⟩, ⟨areaIndex (1,4,7),true,(26243/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 48,[255, 235, 253, 16, 174],⟨areaIndex (1,4,9),true,(42839/250000)⟩⟩, .regular ⟨.polynomial 49,[13, 27, 15, 200, 251],⟨areaIndex (1,4,5),false,(398189/500000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 229, 222, 149, 243, 34, 10],⟨areaIndex (0,3,8),true,(175451/1000000)⟩⟩, .regular ⟨.polynomial 30,[210, 0, 142],⟨areaIndex (3,5,8),false,(273571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[211, 226, 135, 7, 151, 174],⟨areaIndex (2,5,7),false,(619609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[212, 226, 144, 2, 262, 56, 57],⟨areaIndex (1,2,8),true,(993/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[213, 227, 145, 3, 20, 32],⟨areaIndex (4,5,8),false,(82757/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[7, 221, 248, 146, 263, 62, 9],⟨areaIndex (1,3,8),true,(116993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[8, 222, 249, 147, 260, 40, 9],⟨areaIndex (2,3,8),true,(130329/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[9, 223, 250, 148, 118, 58, 228],⟨areaIndex (3,8,9),true,(99013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[180, 231, 237, 1, 137, 36],⟨areaIndex (3,4,8),false,(514713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 227, 231, 236, 261, 8],⟨areaIndex (0,3,7),true,(31419/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(31419/200000)⟩, ⟨areaIndex (3,4,8),false,(514713/1000000)⟩, ⟨areaIndex (3,8,9),true,(99013/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(130329/500000)⟩, ⟨areaIndex (1,3,8),true,(116993/500000)⟩, ⟨areaIndex (4,5,8),false,(82757/250000)⟩,
   ⟨areaIndex (1,2,8),true,(993/8000)⟩, ⟨areaIndex (2,5,7),false,(619609/1000000)⟩, ⟨areaIndex (3,5,8),false,(273571/500000)⟩,
   ⟨areaIndex (0,3,8),true,(175451/1000000)⟩, ⟨areaIndex (1,4,5),false,(398189/500000)⟩, ⟨areaIndex (1,4,9),true,(42839/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,9, false⟩,[1, 228, 232, 237, 121, 255, 252],⟨areaIndex (0,7,9),true,(65729/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[2, 229, 233, 238, 39, 6],⟨areaIndex (4,5,7),false,(64999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,1,2, false⟩,[10, 228, 234, 236, 65, 66, 8],⟨areaIndex (1,2,7),true,(64159/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,1,3, false⟩,[11, 229, 235, 237, 70, 7],⟨areaIndex (1,3,7),true,(3967/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[12, 230, 236, 238, 48, 7],⟨areaIndex (2,3,7),true,(168569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,4, false⟩,[13, 231, 237, 239, 144, 147, 246],⟨areaIndex (2,4,7),false,(409349/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[225, 6, 240],⟨areaIndex (0,5,7),false,(315021/500000)⟩⟩, .regular ⟨.polynomial 50,[2, 249, 244],⟨areaIndex (2,3,4),true,(354569/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[71, 159, 52, 183, 72, 17, 218],⟨areaIndex (0,2,8),true,(13201/100000)⟩⟩, .regular ⟨.polynomial 29,[9, 248, 241, 168, 262, 53, 16],⟨areaIndex (0,3,8),true,(8773/50000)⟩⟩,
   .regular ⟨.polynomial 52,[1, 266, 251],⟨areaIndex (0,2,4),true,(31801/100000)⟩⟩, .regular ⟨.polynomial 30,[230, 1, 244],⟨areaIndex (0,5,8),false,(425677/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(425677/1000000)⟩, ⟨areaIndex (0,2,4),true,(31801/100000)⟩, ⟨areaIndex (0,3,8),true,(8773/50000)⟩,
   ⟨areaIndex (0,2,8),true,(13201/100000)⟩, ⟨areaIndex (2,3,4),true,(354569/1000000)⟩, ⟨areaIndex (0,5,7),false,(315021/500000)⟩,
   ⟨areaIndex (2,4,7),false,(409349/1000000)⟩, ⟨areaIndex (2,3,7),true,(168569/1000000)⟩, ⟨areaIndex (1,3,7),true,(3967/25000)⟩,
   ⟨areaIndex (1,2,7),true,(64159/500000)⟩, ⟨areaIndex (4,5,7),false,(64999/250000)⟩, ⟨areaIndex (0,7,9),true,(65729/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 30,[231, 2, 163],⟨areaIndex (3,5,8),false,(547133/1000000)⟩⟩, .regular ⟨.polynomial 53,[247, 0, 245],⟨areaIndex (5,7,8),false,(361133/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (2,4,5),false,(645431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[235, 251, 271, 5, 232, 250],⟨areaIndex (4,8,9),false,(59159/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[235, 250, 159, 16, 236, 274],⟨areaIndex (0,4,7),false,(1847/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,4, false⟩,[236, 251, 160, 17, 284, 228, 263],⟨areaIndex (1,4,7),false,(610151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[237, 252, 161, 18, 284, 228],⟨areaIndex (1,5,7),false,(349491/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[238, 253, 162, 19, 178, 201],⟨areaIndex (2,5,7),false,(619599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[239, 253, 171, 10, 240, 278],⟨areaIndex (0,4,8),false,(392001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[240, 254, 172, 11, 290, 84, 85],⟨areaIndex (1,2,8),true,(124127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[241, 255, 173, 12, 288, 232],⟨areaIndex (1,5,8),false,(224707/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[242, 256, 174, 13, 288, 270, 108],⟨areaIndex (1,8,9),true,(1531/12500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(1531/12500)⟩, ⟨areaIndex (1,5,8),false,(224707/500000)⟩, ⟨areaIndex (1,2,8),true,(124127/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(392001/1000000)⟩, ⟨areaIndex (2,5,7),false,(619599/1000000)⟩, ⟨areaIndex (1,5,7),false,(349491/500000)⟩,
   ⟨areaIndex (1,4,7),false,(610151/1000000)⟩, ⟨areaIndex (0,4,7),false,(1847/3125)⟩, ⟨areaIndex (4,8,9),false,(59159/100000)⟩,
   ⟨areaIndex (2,4,5),false,(645431/1000000)⟩, ⟨areaIndex (5,7,8),false,(361133/1000000)⟩, ⟨areaIndex (3,5,8),false,(547133/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[243, 257, 175, 14, 183, 206],⟨areaIndex (2,5,8),false,(349649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[244, 258, 176, 15, 51, 63],⟨areaIndex (4,5,8),false,(331023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[19, 252, 279, 177, 294, 93, 22],⟨areaIndex (1,3,8),true,(23399/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[20, 253, 280, 178, 291, 71, 22],⟨areaIndex (2,3,8),true,(26067/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[238, 261, 87, 1, 277, 272, 90],⟨areaIndex (2,8,9),true,(25467/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, true⟩,[211, 262, 268, 1, 253, 251],⟨areaIndex (0,2,8),false,(9063/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[212, 263, 269, 2, 22, 15],⟨areaIndex (2,4,8),false,(86089/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[213, 264, 270, 3, 170, 69],⟨areaIndex (3,4,8),false,(514707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[214, 265, 271, 4, 26, 269, 30],⟨areaIndex (4,7,8),false,(314917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,2, false⟩,[1, 261, 265, 270, 297, 22, 24],⟨areaIndex (0,2,7),true,(7333/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[2, 262, 266, 271, 296, 24],⟨areaIndex (0,3,7),true,(78549/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[3, 263, 267, 272, 3],⟨areaIndex (3,4,7),false,(328707/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(328707/1000000)⟩, ⟨areaIndex (0,3,7),true,(78549/500000)⟩, ⟨areaIndex (0,2,7),true,(7333/40000)⟩,
   ⟨areaIndex (4,7,8),false,(314917/1000000)⟩, ⟨areaIndex (3,4,8),false,(514707/1000000)⟩, ⟨areaIndex (2,4,8),false,(86089/250000)⟩,
   ⟨areaIndex (0,2,8),false,(9063/15625)⟩, ⟨areaIndex (2,8,9),true,(25467/250000)⟩, ⟨areaIndex (2,3,8),true,(26067/100000)⟩,
   ⟨areaIndex (1,3,8),true,(23399/100000)⟩, ⟨areaIndex (4,5,8),false,(331023/1000000)⟩, ⟨areaIndex (2,5,8),false,(349649/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,3,5, true⟩,[4, 264, 268, 273, 274, 23],⟨areaIndex (3,5,7),false,(83153/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[5, 265, 269, 274, 75, 11],⟨areaIndex (4,5,7),false,(32499/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,8,9, true⟩,[6, 266, 270, 275, 205, 22],⟨areaIndex (7,8,9),false,(100103/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,1,3, false⟩,[26, 265, 271, 273, 106, 12],⟨areaIndex (1,3,7),true,(158683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,1,8, false⟩,[27, 266, 272, 274, 88, 99],⟨areaIndex (1,7,8),false,(85083/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,1,9, false⟩,[28, 267, 273, 275, 288, 126, 17],⟨areaIndex (1,7,9),true,(61573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[29, 268, 274, 276, 86, 14],⟨areaIndex (2,3,7),true,(84287/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,4, false⟩,[30, 269, 275, 277, 182, 185, 284],⟨areaIndex (2,4,7),false,(6396/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[31, 270, 276, 278, 288, 106, 15],⟨areaIndex (2,7,9),true,(50443/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(50443/500000)⟩, ⟨areaIndex (2,4,7),false,(6396/15625)⟩, ⟨areaIndex (2,3,7),true,(84287/500000)⟩,
   ⟨areaIndex (1,7,9),true,(61573/500000)⟩, ⟨areaIndex (1,7,8),false,(85083/250000)⟩, ⟨areaIndex (1,3,7),true,(158683/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(100103/200000)⟩, ⟨areaIndex (4,5,7),false,(32499/125000)⟩, ⟨areaIndex (3,5,7),false,(83153/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(311293/1000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,4),false,(270939/500000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(22753/50000)⟩, ⟨areaIndex (0,1,7),true,(113341/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(174397/500000)⟩, ⟨areaIndex (0,1,8),true,(98963/1000000)⟩, ⟨areaIndex (0,1,8),false,(284127/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(369819/1000000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩,
   ⟨areaIndex (0,2,3),false,(881585595239/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(31801/100000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(280827/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(7333/40000)⟩,
   ⟨areaIndex (0,2,7),false,(191809/250000)⟩, ⟨areaIndex (0,2,8),true,(13201/100000)⟩, ⟨areaIndex (0,2,8),false,(9063/15625)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(78549/500000)⟩, ⟨areaIndex (0,3,7),false,(443593/1000000)⟩, ⟨areaIndex (0,3,8),true,(8773/50000)⟩,
   ⟨areaIndex (0,3,8),false,(443593/1000000)⟩, ⟨areaIndex (0,3,9),true,(2397/20000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(22753/50000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,7),false,(1847/3125)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(392001/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(42943/125000)⟩,
   ⟨areaIndex (0,5,7),false,(315021/500000)⟩, ⟨areaIndex (0,5,8),true,(19693/125000)⟩, ⟨areaIndex (0,5,8),false,(425677/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(123673/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(248991/1000000)⟩, ⟨areaIndex (0,7,9),true,(65729/500000)⟩, ⟨areaIndex (0,7,9),false,(185463/250000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),false,(571257/1000000)⟩, ⟨areaIndex (1,2,3),true,(49937/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(17373/100000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(242967/1000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(64159/500000)⟩,
   ⟨areaIndex (1,2,7),false,(5317/8000)⟩, ⟨areaIndex (1,2,8),true,(124127/1000000)⟩, ⟨areaIndex (1,2,8),false,(26441/50000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(46222782209/78500000000)⟩, ⟨areaIndex (1,3,4),true,(229061/500000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(699569/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(158683/1000000)⟩, ⟨areaIndex (1,3,7),false,(66423/125000)⟩, ⟨areaIndex (1,3,8),true,(23399/100000)⟩,
   ⟨areaIndex (1,3,8),false,(553337/1000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,4,5),false,(398189/500000)⟩, ⟨areaIndex (1,4,7),true,(26243/200000)⟩,
   ⟨areaIndex (1,4,7),false,(610151/1000000)⟩, ⟨areaIndex (1,4,9),true,(42839/250000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,5,7),true,(84797/250000)⟩, ⟨areaIndex (1,5,7),false,(349491/500000)⟩, ⟨areaIndex (1,5,8),true,(146469/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(224707/500000)⟩, ⟨areaIndex (1,5,9),true,(120439/500000)⟩, ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩,
   ⟨areaIndex (1,7,8),true,(99719/1000000)⟩, ⟨areaIndex (1,7,8),false,(85083/250000)⟩, ⟨areaIndex (1,7,9),true,(61573/500000)⟩,
   ⟨areaIndex (1,7,9),false,(370777/500000)⟩, ⟨areaIndex (1,8,9),true,(1531/12500)⟩, ⟨areaIndex (1,8,9),false,(309199/500000)⟩,
   ⟨areaIndex (2,3,4),true,(354569/1000000)⟩, ⟨areaIndex (2,3,4),false,(358501/500000)⟩, ⟨areaIndex (2,3,5),true,(731077/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(84287/500000)⟩, ⟨areaIndex (2,3,7),false,(496773/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(26067/100000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,4,5),true,(141499/500000)⟩, ⟨areaIndex (2,4,5),false,(645431/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),false,(6396/15625)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),false,(86089/250000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),false,(358501/500000)⟩,
   ⟨areaIndex (2,5,7),true,(317227/1000000)⟩, ⟨areaIndex (2,5,7),false,(619599/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),false,(349649/1000000)⟩, ⟨areaIndex (2,5,9),true,(130527/1000000)⟩, ⟨areaIndex (2,5,9),false,(907/1000)⟩,
   ⟨areaIndex (2,7,8),true,(131227/1000000)⟩, ⟨areaIndex (2,7,8),false,(6143/20000)⟩, ⟨areaIndex (2,7,9),true,(50443/500000)⟩,
   ⟨areaIndex (2,7,9),false,(595119/1000000)⟩, ⟨areaIndex (2,8,9),true,(25467/250000)⟩, ⟨areaIndex (2,8,9),false,(292843/500000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(268923/1000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),false,(328707/1000000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(514707/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),false,(83153/250000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,5,8),false,(547133/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(13361/125000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),false,(248991/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(239947/500000)⟩,
   ⟨areaIndex (3,8,9),true,(99013/1000000)⟩, ⟨areaIndex (3,8,9),false,(154089/250000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),false,(32499/125000)⟩, ⟨areaIndex (4,5,8),true,(48499/500000)⟩, ⟨areaIndex (4,5,8),false,(331023/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),false,(314917/1000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),false,(59159/100000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(361133/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),false,(100103/200000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppStage0
