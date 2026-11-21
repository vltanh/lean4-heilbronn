module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmStage0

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
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(116534508677/200000000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩,
   ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,9),false,(46222782209/78500000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(881585595239/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83465491323/200000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(84136739043/200000000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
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
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116534508677/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83465491323/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (84136739043/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation3 : Relation := .fan (3,4,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,4,5)

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,3,4,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,3,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,3,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,4,5,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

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

def terms20 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[(0,3,4),(0,1,4)]), ((-20164/15625),[(0,3,4)]), ((20164/15625),[(1,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation24 : Relation := .fan (0,3,5) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,4,7) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (0,5,7) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 1 9 2 3 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (2,5,7) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 5 0 3 4 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 8 0 3 4 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((1),[(0,3,5),(3,5,9)]), ((-1023/1000),[(0,3,5)]), ((-1023/1000),[(0,5,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation40 : Relation := .affine (0,2,4,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hbox hs,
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
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[17, 30],⟨areaIndex (0,7,8),false,(248991/1000000)⟩⟩, .regular ⟨.polynomial 0,[18, 62],⟨areaIndex (3,7,8),false,(248991/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[19, 68, 38],⟨areaIndex (0,3,7),false,(476841/1000000)⟩⟩, .regular ⟨.polynomial 1,[20, 71, 39],⟨areaIndex (0,4,7),false,(662841/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[21, 69, 39],⟨areaIndex (0,3,8),false,(476841/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 41, 38],⟨areaIndex (4,5,7),false,(396673/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[76, 67, 74, 71, 2],⟨areaIndex (0,3,8),true,(5521/50000)⟩⟩, .regular ⟨.polynomial 5,[77, 40, 76, 43, 8],⟨areaIndex (0,3,7),true,(155299/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 41, 64, 44, 9],⟨areaIndex (1,3,7),true,(27919/250000)⟩⟩, .regular ⟨.polynomial 7,[58, 42, 57, 45, 10],⟨areaIndex (2,3,7),true,(5557/50000)⟩⟩,
   .regular ⟨.polynomial 8,[76, 43, 73, 46, 7],⟨areaIndex (4,5,7),true,(27207/250000)⟩⟩, .regular ⟨.polynomial 9,[81, 27, 12],⟨areaIndex (0,4,5),false,(76881/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(76881/100000)⟩, ⟨areaIndex (4,5,7),true,(27207/250000)⟩, ⟨areaIndex (2,3,7),true,(5557/50000)⟩,
   ⟨areaIndex (1,3,7),true,(27919/250000)⟩, ⟨areaIndex (0,3,7),true,(155299/1000000)⟩, ⟨areaIndex (0,3,8),true,(5521/50000)⟩,
   ⟨areaIndex (4,5,7),false,(396673/1000000)⟩, ⟨areaIndex (0,3,8),false,(476841/1000000)⟩, ⟨areaIndex (0,4,7),false,(662841/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(476841/1000000)⟩, ⟨areaIndex (3,7,8),false,(248991/1000000)⟩, ⟨areaIndex (0,7,8),false,(248991/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[29, 4, 48],⟨areaIndex (0,4,7),false,(300271/500000)⟩⟩, .regular ⟨.polynomial 11,[6, 75, 45],⟨areaIndex (0,3,5),true,(14821/50000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 67, 50],⟨areaIndex (1,3,4),true,(74419/250000)⟩⟩, .regular ⟨.polynomial 13,[5, 60, 51],⟨areaIndex (2,3,4),true,(14857/50000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 49, 5],⟨areaIndex (3,4,5),true,(73707/250000)⟩⟩, .regular ⟨.polynomial 14,[18, 50, 6],⟨areaIndex (3,4,7),false,(76169/200000)⟩⟩,
   .regular ⟨.polynomial 15,[88],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (0,1,4),false,(175581/250000)⟩⟩,
   .regular ⟨.polynomial 17,[66],⟨areaIndex (2,4,9),false,(721/1000)⟩⟩, .regular ⟨.polynomial 18,[55],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[5],⟨areaIndex (3,5,9),false,(585309/1000000)⟩⟩, .support 20 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [79, 0] ⟨areaIndex (1,5,9),true,(179989/1000000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(179989/1000000)⟩, ⟨areaIndex (3,5,9),false,(585309/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(721/1000)⟩, ⟨areaIndex (0,1,4),false,(175581/250000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩,
   ⟨areaIndex (3,4,7),false,(76169/200000)⟩, ⟨areaIndex (3,4,5),true,(73707/250000)⟩, ⟨areaIndex (2,3,4),true,(14857/50000)⟩,
   ⟨areaIndex (1,3,4),true,(74419/250000)⟩, ⟨areaIndex (0,3,5),true,(14821/50000)⟩, ⟨areaIndex (0,4,7),false,(300271/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 21,[7],⟨areaIndex (2,3,5),false,(176293/250000)⟩⟩, .regular ⟨.polynomial 22,[71],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,5, false⟩,[43, 62, 92, 18, 42, 14],⟨areaIndex (0,5,7),false,(763341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, true⟩,[44, 63, 93, 19, 8, 35],⟨areaIndex (1,3,7),false,(535907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[45, 63, 93, 21, 49, 48],⟨areaIndex (0,2,8),false,(295911/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, true⟩,[46, 64, 94, 22, 44, 43],⟨areaIndex (0,8,9),false,(290331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[47, 65, 95, 23, 11, 38],⟨areaIndex (1,3,8),false,(301479/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[18, 58, 92, 96, 101, 23],⟨areaIndex (0,3,8),true,(65761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[5, 57, 93, 94, 104, 80, 22],⟨areaIndex (2,3,8),true,(81463/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[7, 69, 78, 23, 54, 53],⟨areaIndex (0,2,7),false,(767871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,9, true⟩,[8, 70, 79, 24, 105, 49, 48],⟨areaIndex (0,7,9),false,(742619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[9, 71, 80, 25, 47, 46],⟨areaIndex (1,2,7),false,(332621/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(332621/500000)⟩, ⟨areaIndex (0,7,9),false,(742619/1000000)⟩, ⟨areaIndex (0,2,7),false,(767871/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(81463/500000)⟩, ⟨areaIndex (0,3,8),true,(65761/500000)⟩, ⟨areaIndex (1,3,8),false,(301479/500000)⟩,
   ⟨areaIndex (0,8,9),false,(290331/500000)⟩, ⟨areaIndex (0,2,8),false,(295911/500000)⟩, ⟨areaIndex (1,3,7),false,(535907/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(763341/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(176293/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,9, true⟩,[10, 72, 81, 26, 94, 42, 40],⟨areaIndex (1,7,9),false,(742401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[11, 73, 82, 27, 11],⟨areaIndex (2,3,7),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, true⟩,[12, 74, 83, 28, 40, 17],⟨areaIndex (2,7,9),false,(299381/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 71, 80, 6, 116, 115, 113],⟨areaIndex (0,1,8),true,(10067/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[15, 72, 81, 7, 15],⟨areaIndex (2,3,8),false,(129793/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[16, 73, 82, 8, 43, 18],⟨areaIndex (3,8,9),false,(248059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[43, 31, 75, 78, 112, 28],⟨areaIndex (0,3,7),true,(494/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[44, 32, 76, 79, 60, 110],⟨areaIndex (0,4,7),false,(70379/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[45, 33, 77, 80, 60, 32],⟨areaIndex (0,5,7),false,(721891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[46, 34, 78, 81, 53, 99],⟨areaIndex (1,4,7),false,(591957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[47, 35, 79, 82, 53, 51],⟨areaIndex (1,5,7),false,(407399/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[48, 36, 80, 83, 31, 95],⟨areaIndex (2,3,7),true,(22807/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(22807/200000)⟩, ⟨areaIndex (1,5,7),false,(407399/500000)⟩, ⟨areaIndex (1,4,7),false,(591957/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(721891/1000000)⟩, ⟨areaIndex (0,4,7),false,(70379/125000)⟩, ⟨areaIndex (0,3,7),true,(494/3125)⟩,
   ⟨areaIndex (3,8,9),false,(248059/500000)⟩, ⟨areaIndex (2,3,8),false,(129793/250000)⟩, ⟨areaIndex (0,1,8),true,(10067/100000)⟩,
   ⟨areaIndex (2,7,9),false,(299381/500000)⟩, ⟨areaIndex (2,3,7),false,(107/200)⟩, ⟨areaIndex (1,7,9),false,(742401/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[49, 37, 81, 84, 22, 94],⟨areaIndex (2,4,7),false,(446313/1000000)⟩⟩, .support 23 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [119, 29] ⟨areaIndex (1,3,4),true,(63261/200000)⟩,
   .regular ⟨.polynomial 24,[18, 112, 82],⟨areaIndex (0,3,5),true,(158761/500000)⟩⟩, .regular ⟨.polynomial 25,[7, 112, 78],⟨areaIndex (0,4,8),false,(47129/125000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 113, 77],⟨areaIndex (0,5,8),false,(535891/1000000)⟩⟩, .regular ⟨.polynomial 27,[5, 98, 89],⟨areaIndex (2,3,4),true,(60007/200000)⟩⟩,
   .regular ⟨.polynomial 28,[35, 74, 129, 126, 124],⟨areaIndex (0,1,2),false,(353677/1000000)⟩⟩, .regular ⟨.polynomial 4,[125, 116, 12, 120, 11],⟨areaIndex (0,3,8),true,(17593/125000)⟩⟩,
   .regular ⟨.polynomial 29,[133, 112, 130, 115, 37],⟨areaIndex (1,2,5),true,(156119/1000000)⟩⟩, .regular ⟨.polynomial 30,[129, 91, 127, 104, 31],⟨areaIndex (0,3,9),true,(59593/500000)⟩⟩,
   .regular ⟨.polynomial 5,[128, 91, 7, 94, 59],⟨areaIndex (0,3,7),true,(20181/125000)⟩⟩, .regular ⟨.polynomial 7,[5, 92, 107, 95, 60],⟨areaIndex (2,3,7),true,(114497/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(114497/1000000)⟩, ⟨areaIndex (0,3,7),true,(20181/125000)⟩, ⟨areaIndex (0,3,9),true,(59593/500000)⟩,
   ⟨areaIndex (1,2,5),true,(156119/1000000)⟩, ⟨areaIndex (0,3,8),true,(17593/125000)⟩, ⟨areaIndex (0,1,2),false,(353677/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(60007/200000)⟩, ⟨areaIndex (0,5,8),false,(535891/1000000)⟩, ⟨areaIndex (0,4,8),false,(47129/125000)⟩,
   ⟨areaIndex (0,3,5),true,(158761/500000)⟩, ⟨areaIndex (1,3,4),true,(63261/200000)⟩, ⟨areaIndex (2,4,7),false,(446313/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 31,[127, 94, 124, 43, 77],⟨areaIndex (4,5,9),true,(53547/500000)⟩⟩, .regular ⟨.polynomial 11,[5, 123, 93],⟨areaIndex (0,3,5),true,(40843/125000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 107, 98],⟨areaIndex (2,3,4),true,(300497/1000000)⟩⟩, .regular ⟨.polynomial 16,[13],⟨areaIndex (0,1,4),false,(136739/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, true⟩,[81, 99, 129, 8, 9, 76, 75],⟨areaIndex (1,2,8),false,(31407/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[21, 92, 126, 130, 135, 6],⟨areaIndex (0,3,8),true,(1413/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[22, 93, 127, 131, 8, 100, 95],⟨areaIndex (3,8,9),true,(3893/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[22, 92, 128, 129, 141, 20],⟨areaIndex (1,5,8),false,(592879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[23, 93, 129, 130, 140, 116, 8],⟨areaIndex (2,3,8),true,(168391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[44, 101, 110, 0, 43, 70],⟨areaIndex (3,4,8),false,(592881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[71, 59, 103, 106, 140, 8],⟨areaIndex (0,3,7),true,(4073/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[72, 60, 104, 107, 8, 119],⟨areaIndex (2,3,7),true,(114571/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(114571/1000000)⟩, ⟨areaIndex (0,3,7),true,(4073/25000)⟩, ⟨areaIndex (3,4,8),false,(592881/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(168391/1000000)⟩, ⟨areaIndex (1,5,8),false,(592879/1000000)⟩, ⟨areaIndex (3,8,9),true,(3893/40000)⟩,
   ⟨areaIndex (0,3,8),true,(1413/10000)⟩, ⟨areaIndex (1,2,8),false,(31407/50000)⟩, ⟨areaIndex (0,1,4),false,(136739/200000)⟩,
   ⟨areaIndex (2,3,4),true,(300497/1000000)⟩, ⟨areaIndex (0,3,5),true,(40843/125000)⟩, ⟨areaIndex (4,5,9),true,(53547/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[2, 99, 102, 108, 148, 147, 32],⟨areaIndex (0,1,7),true,(54689/500000)⟩⟩, .support 23 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [143, 9] ⟨areaIndex (1,3,4),true,(81581/250000)⟩,
   .regular ⟨.polynomial 24,[8, 136, 106],⟨areaIndex (0,3,5),true,(3273/10000)⟩⟩, .regular ⟨.polynomial 27,[3, 120, 111],⟨areaIndex (2,3,4),true,(300571/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[57, 90, 151, 18, 146],⟨areaIndex (0,1,9),false,(369921/1000000)⟩⟩, .regular ⟨.polynomial 4,[147, 138, 6, 142, 33],⟨areaIndex (0,3,8),true,(141543/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[148, 111, 3, 114, 79],⟨areaIndex (0,3,7),true,(163009/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 112, 127, 115, 80],⟨areaIndex (2,3,7),true,(114583/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 56, 63, 138, 126, 135, 55],⟨areaIndex (1,4,9),true,(38099/250000)⟩⟩, .regular ⟨.polynomial 11,[3, 143, 113],⟨areaIndex (0,3,5),true,(327543/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[2, 127, 118],⟨areaIndex (2,3,4),true,(300583/1000000)⟩⟩, .regular ⟨.polynomial 16,[9],⟨areaIndex (0,1,4),false,(168419/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(168419/250000)⟩, ⟨areaIndex (2,3,4),true,(300583/1000000)⟩, ⟨areaIndex (0,3,5),true,(327543/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(38099/250000)⟩, ⟨areaIndex (2,3,7),true,(114583/1000000)⟩, ⟨areaIndex (0,3,7),true,(163009/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(141543/1000000)⟩, ⟨areaIndex (0,1,9),false,(369921/1000000)⟩, ⟨areaIndex (2,3,4),true,(300571/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(3273/10000)⟩, ⟨areaIndex (1,3,4),true,(81581/250000)⟩, ⟨areaIndex (0,1,7),true,(54689/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[1],⟨areaIndex (2,4,5),false,(699417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, true⟩,[102, 120, 150, 7, 8, 91, 89],⟨areaIndex (1,8,9),false,(175273/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[42, 113, 147, 151, 156, 7],⟨areaIndex (0,3,8),true,(70779/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[42, 112, 148, 149, 159, 135, 7],⟨areaIndex (2,3,8),true,(33691/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[63, 120, 129, 0, 39, 124, 82],⟨areaIndex (4,7,8),false,(363329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[90, 78, 122, 125, 159, 7],⟨areaIndex (0,3,7),true,(163047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[91, 79, 123, 126, 145, 9, 66],⟨areaIndex (1,7,9),true,(29091/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[92, 80, 124, 127, 8, 139],⟨areaIndex (2,3,7),true,(22917/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[93, 81, 125, 128, 67, 7],⟨areaIndex (2,5,7),false,(295851/500000)⟩⟩, .support 23 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [163, 9] ⟨areaIndex (1,3,4),true,(5183/15625)⟩,
   .regular ⟨.polynomial 24,[7, 156, 126],⟨areaIndex (0,3,5),true,(163779/500000)⟩⟩, .regular ⟨.polynomial 27,[3, 140, 131],⟨areaIndex (2,3,4),true,(60117/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(60117/200000)⟩, ⟨areaIndex (0,3,5),true,(163779/500000)⟩, ⟨areaIndex (1,3,4),true,(5183/15625)⟩,
   ⟨areaIndex (2,5,7),false,(295851/500000)⟩, ⟨areaIndex (2,3,7),true,(22917/200000)⟩, ⟨areaIndex (1,7,9),true,(29091/250000)⟩,
   ⟨areaIndex (0,3,7),true,(163047/1000000)⟩, ⟨areaIndex (4,7,8),false,(363329/1000000)⟩, ⟨areaIndex (2,3,8),true,(33691/200000)⟩,
   ⟨areaIndex (0,3,8),true,(70779/500000)⟩, ⟨areaIndex (1,8,9),false,(175273/250000)⟩, ⟨areaIndex (2,4,5),false,(699417/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[3, 135, 121],⟨areaIndex (2,5,8),false,(202851/500000)⟩⟩, .regular ⟨.polynomial 34,[4, 138, 122],⟨areaIndex (2,7,8),false,(202851/500000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 139, 137],⟨areaIndex (5,7,8),false,(202851/500000)⟩⟩, .regular ⟨.polynomial 35,[176, 4, 173, 171, 80],⟨areaIndex (0,2,5),true,(169457/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[177, 13, 60, 172, 81],⟨areaIndex (0,2,8),true,(118693/1000000)⟩⟩, .regular ⟨.polynomial 4,[171, 162, 11, 166, 57],⟨areaIndex (0,3,8),true,(35391/250000)⟩⟩,
   .regular ⟨.polynomial 5,[172, 135, 7, 138, 103],⟨areaIndex (0,3,7),true,(3261/20000)⟩⟩, .regular ⟨.polynomial 33,[7, 79, 86, 161, 149, 158, 78],⟨areaIndex (1,4,9),true,(152399/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[118, 79, 138, 4, 46, 150, 174],⟨areaIndex (2,5,9),false,(823683/1000000)⟩⟩, .regular ⟨.polynomial 38,[119, 64, 139, 4, 47, 149, 175],⟨areaIndex (2,8,9),false,(313271/500000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 168, 138],⟨areaIndex (0,3,5),true,(81891/250000)⟩⟩, .regular ⟨.polynomial 16,[13],⟨areaIndex (0,1,4),false,(10442/15625)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(10442/15625)⟩, ⟨areaIndex (0,3,5),true,(81891/250000)⟩, ⟨areaIndex (2,8,9),false,(313271/500000)⟩,
   ⟨areaIndex (2,5,9),false,(823683/1000000)⟩, ⟨areaIndex (1,4,9),true,(152399/1000000)⟩, ⟨areaIndex (0,3,7),true,(3261/20000)⟩,
   ⟨areaIndex (0,3,8),true,(35391/250000)⟩, ⟨areaIndex (0,2,8),true,(118693/1000000)⟩, ⟨areaIndex (0,2,5),true,(169457/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(202851/500000)⟩, ⟨areaIndex (2,7,8),false,(202851/500000)⟩, ⟨areaIndex (2,5,8),false,(202851/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 39 ⟨areaIndex (0,3,5), areaIndex (3,5,9), areaIndex (0,5,9), (1023/1000)⟩ [1, 85] ⟨areaIndex (0,5,9),true,(35037/250000)⟩, .regular ⟨.polynomial 22,[13],⟨areaIndex (2,4,5),false,(139883/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, false⟩,[127, 146, 176, 7, 3, 111],⟨areaIndex (3,5,7),false,(291431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,9, false⟩,[128, 147, 177, 8, 126, 111],⟨areaIndex (3,7,9),false,(7977/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,5,9, true⟩,[129, 148, 178, 9, 3, 89, 90],⟨areaIndex (5,7,9),false,(123841/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[130, 148, 178, 11, 127, 147],⟨areaIndex (4,8,9),false,(39171/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[70, 141, 175, 179, 184, 11],⟨areaIndex (0,3,8),true,(28313/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[70, 140, 176, 177, 188, 91, 24],⟨areaIndex (1,8,9),true,(6701/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[71, 141, 177, 178, 188, 164, 24],⟨areaIndex (2,3,8),true,(168457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[92, 149, 158, 0, 91, 118],⟨areaIndex (3,4,8),false,(148217/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[93, 150, 159, 1, 93],⟨areaIndex (3,5,8),false,(88743/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[9, 147, 160, 163, 9],⟨areaIndex (4,5,8),false,(102683/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(102683/200000)⟩, ⟨areaIndex (3,5,8),false,(88743/200000)⟩, ⟨areaIndex (3,4,8),false,(148217/250000)⟩,
   ⟨areaIndex (2,3,8),true,(168457/1000000)⟩, ⟨areaIndex (1,8,9),true,(6701/62500)⟩, ⟨areaIndex (0,3,8),true,(28313/200000)⟩,
   ⟨areaIndex (4,8,9),false,(39171/62500)⟩, ⟨areaIndex (5,7,9),false,(123841/200000)⟩, ⟨areaIndex (3,7,9),false,(7977/15625)⟩,
   ⟨areaIndex (3,5,7),false,(291431/1000000)⟩, ⟨areaIndex (2,4,5),false,(139883/200000)⟩, ⟨areaIndex (0,5,9),true,(35037/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[27, 145, 159, 161, 10, 165],⟨areaIndex (2,4,8),false,(464939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[122, 110, 154, 157, 191, 14],⟨areaIndex (0,3,7),true,(163051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[123, 111, 155, 158, 64, 186, 13],⟨areaIndex (0,7,9),true,(148039/1000000)⟩⟩, .support 23 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [193, 15] ⟨areaIndex (1,3,4),true,(334609/1000000)⟩,
   .regular ⟨.polynomial 24,[9, 186, 156],⟨areaIndex (0,3,5),true,(65513/200000)⟩⟩, .regular ⟨.polynomial 35,[202, 0, 199, 197, 106],⟨areaIndex (0,2,5),true,(169459/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[203, 11, 86, 198, 107],⟨areaIndex (0,2,8),true,(23739/200000)⟩⟩, .regular ⟨.polynomial 40,[0, 192, 171],⟨areaIndex (0,2,4),true,(60939/200000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (0,1,4),false,(665391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,8,9, true⟩,[146, 165, 195, 7, 189, 87, 15],⟨areaIndex (7,8,9),false,(504949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[147, 165, 195, 15, 144, 164],⟨areaIndex (4,8,9),false,(125347/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[132, 120, 164, 167, 203, 3, 5],⟨areaIndex (0,2,7),true,(202353/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(202353/1000000)⟩, ⟨areaIndex (4,8,9),false,(125347/200000)⟩, ⟨areaIndex (7,8,9),false,(504949/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(665391/1000000)⟩, ⟨areaIndex (0,2,4),true,(60939/200000)⟩, ⟨areaIndex (0,2,8),true,(23739/200000)⟩,
   ⟨areaIndex (0,2,5),true,(169459/1000000)⟩, ⟨areaIndex (0,3,5),true,(65513/200000)⟩, ⟨areaIndex (1,3,4),true,(334609/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(148039/1000000)⟩, ⟨areaIndex (0,3,7),true,(163051/1000000)⟩, ⟨areaIndex (2,4,8),false,(464939/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.support 23 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [202, 3] ⟨areaIndex (1,3,4),true,(336167/1000000)⟩, .regular ⟨.polynomial 16,[0],⟨areaIndex (0,1,4),false,(663833/1000000)⟩⟩,
   .support 23 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [204, 0] ⟨areaIndex (1,3,4),true,(67401/200000)⟩, .regular ⟨.polynomial 16,[0],⟨areaIndex (0,1,4),false,(132599/200000)⟩⟩,
   .support 23 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [206, 0] ⟨areaIndex (1,3,4),true,(21091/62500)⟩, .regular ⟨.polynomial 16,[0],⟨areaIndex (0,1,4),false,(41409/62500)⟩⟩,
   .support 23 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [208, 0] ⟨areaIndex (1,3,4),true,(168849/500000)⟩, .regular ⟨.polynomial 41,[216, 0, 214, 198, 120],⟨areaIndex (1,2,4),true,(33689/250000)⟩⟩,
   .regular ⟨.polynomial 16,[1],⟨areaIndex (0,1,4),false,(331151/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[142, 130, 174, 177, 200, 1, 84],⟨areaIndex (1,2,7),true,(109739/1000000)⟩⟩,
   .support 23 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [212, 1] ⟨areaIndex (1,3,4),true,(84457/250000)⟩, .regular ⟨.polynomial 41,[220, 0, 218, 202, 124],⟨areaIndex (1,2,4),true,(33699/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(33699/250000)⟩, ⟨areaIndex (1,3,4),true,(84457/250000)⟩, ⟨areaIndex (1,2,7),true,(109739/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(331151/500000)⟩, ⟨areaIndex (1,2,4),true,(33689/250000)⟩, ⟨areaIndex (1,3,4),true,(168849/500000)⟩,
   ⟨areaIndex (0,1,4),false,(41409/62500)⟩, ⟨areaIndex (1,3,4),true,(21091/62500)⟩, ⟨areaIndex (0,1,4),false,(132599/200000)⟩,
   ⟨areaIndex (1,3,4),true,(67401/200000)⟩, ⟨areaIndex (0,1,4),false,(663833/1000000)⟩, ⟨areaIndex (1,3,4),true,(336167/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 6,[1, 177, 200, 180, 145],⟨areaIndex (1,3,7),true,(24213/200000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (0,1,4),false,(165543/250000)⟩⟩,
   .support 42 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [212, 0] ⟨areaIndex (1,4,7),true,(98407/1000000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[164, 183, 213, 25, 128, 1],⟨areaIndex (0,1,7),false,(118139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[165, 183, 213, 33, 129, 2],⟨areaIndex (0,1,8),false,(81101/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,7, true⟩,[105, 176, 210, 214, 1, 103],⟨areaIndex (1,7,8),false,(474457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[105, 175, 211, 212, 227, 93, 8],⟨areaIndex (1,2,8),true,(103287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,3, false⟩,[106, 176, 212, 213, 227, 207, 6],⟨areaIndex (1,3,8),true,(163541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[153, 141, 185, 188, 211, 8, 95],⟨areaIndex (1,2,7),true,(21949/200000)⟩⟩, .support 23 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [223, 7] ⟨areaIndex (1,3,4),true,(168949/500000)⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(168949/500000)⟩, ⟨areaIndex (1,2,7),true,(21949/200000)⟩, ⟨areaIndex (1,3,8),true,(163541/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(103287/1000000)⟩, ⟨areaIndex (1,7,8),false,(474457/1000000)⟩, ⟨areaIndex (0,1,8),false,(81101/200000)⟩,
   ⟨areaIndex (0,1,7),false,(118139/250000)⟩, ⟨areaIndex (1,4,7),true,(98407/1000000)⟩, ⟨areaIndex (0,1,4),false,(165543/250000)⟩,
   ⟨areaIndex (1,3,7),true,(24213/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(353677/1000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,4),false,(165543/250000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(54689/500000)⟩,
   ⟨areaIndex (0,1,7),false,(118139/250000)⟩, ⟨areaIndex (0,1,8),true,(10067/100000)⟩, ⟨areaIndex (0,1,8),false,(81101/200000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(369921/1000000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩,
   ⟨areaIndex (0,2,3),false,(881585595239/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(60939/200000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(169459/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(202353/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(767871/1000000)⟩, ⟨areaIndex (0,2,8),true,(23739/200000)⟩, ⟨areaIndex (0,2,8),false,(295911/500000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,3,5),true,(65513/200000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(163051/1000000)⟩, ⟨areaIndex (0,3,7),false,(476841/1000000)⟩, ⟨areaIndex (0,3,8),true,(28313/200000)⟩,
   ⟨areaIndex (0,3,8),false,(476841/1000000)⟩, ⟨areaIndex (0,3,9),true,(59593/500000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(76881/100000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,7),false,(70379/125000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(47129/125000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,5,7),false,(721891/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),false,(535891/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(35037/250000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(248991/1000000)⟩, ⟨areaIndex (0,7,9),true,(148039/1000000)⟩, ⟨areaIndex (0,7,9),false,(742619/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),false,(290331/500000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(33699/250000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(156119/1000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(21949/200000)⟩,
   ⟨areaIndex (1,2,7),false,(332621/500000)⟩, ⟨areaIndex (1,2,8),true,(103287/1000000)⟩, ⟨areaIndex (1,2,8),false,(31407/50000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(46222782209/78500000000)⟩, ⟨areaIndex (1,3,4),true,(168949/500000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(84136739043/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(24213/200000)⟩, ⟨areaIndex (1,3,7),false,(535907/1000000)⟩, ⟨areaIndex (1,3,8),true,(163541/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(301479/500000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(98407/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(591957/1000000)⟩, ⟨areaIndex (1,4,9),true,(152399/1000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,5,7),false,(407399/500000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),false,(592879/1000000)⟩, ⟨areaIndex (1,5,9),true,(179989/1000000)⟩, ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,7,8),false,(474457/1000000)⟩, ⟨areaIndex (1,7,9),true,(29091/250000)⟩,
   ⟨areaIndex (1,7,9),false,(742401/1000000)⟩, ⟨areaIndex (1,8,9),true,(6701/62500)⟩, ⟨areaIndex (1,8,9),false,(175273/250000)⟩,
   ⟨areaIndex (2,3,4),true,(60117/200000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),true,(83465491323/200000000000)⟩,
   ⟨areaIndex (2,3,5),false,(176293/250000)⟩, ⟨areaIndex (2,3,7),true,(22917/200000)⟩, ⟨areaIndex (2,3,7),false,(107/200)⟩,
   ⟨areaIndex (2,3,8),true,(168457/1000000)⟩, ⟨areaIndex (2,3,8),false,(129793/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(139883/200000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),false,(446313/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),false,(464939/1000000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),false,(721/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,5,7),false,(295851/500000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),false,(202851/500000)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),false,(823683/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,8),false,(202851/500000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),false,(299381/500000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),false,(313271/500000)⟩,
   ⟨areaIndex (3,4,5),true,(73707/250000)⟩, ⟨areaIndex (3,4,5),false,(116534508677/200000000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),false,(76169/200000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(148217/250000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),false,(291431/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(88743/200000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),false,(585309/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),false,(248991/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(7977/15625)⟩,
   ⟨areaIndex (3,8,9),true,(3893/40000)⟩, ⟨areaIndex (3,8,9),false,(248059/500000)⟩, ⟨areaIndex (4,5,7),true,(27207/250000)⟩,
   ⟨areaIndex (4,5,7),false,(396673/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(102683/200000)⟩,
   ⟨areaIndex (4,5,9),true,(53547/500000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),false,(363329/1000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),false,(125347/200000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(202851/500000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),false,(123841/200000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),false,(504949/1000000)⟩]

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
  have hsub : exported.all (state12.contains) = true := by decide +kernel
  intro e he
  exact hb13 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmStage0
