module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(73251/250000)), ((21139/200000),(35261/62500)), ((52887/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(5029/8000)), ((111857/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((182037/500000),(907/1000)), ((511891/1000000),(907/1000)), ((127187/1000000),(69567/100000)), ((7477/25000),(421929/500000)), ((71/100),(1)), ((119863/1000000),(149159/200000))]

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
  [⟨areaIndex (4,5,9),false,(1213580077/1600000000)⟩, ⟨areaIndex (3,7,9),false,(250280441931/500000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,5),false,(4578803427/8000000000)⟩, ⟨areaIndex (2,7,9),false,(56727024049/100000000000)⟩, ⟨areaIndex (2,3,9),false,(56762810481/125000000000)⟩,
   ⟨areaIndex (1,5,9),false,(38925272101/40000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(5029/8000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,9),false,(57864891619/100000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(4426208973/8000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(692174131407/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(106407176803/125000000000)⟩, ⟨areaIndex (0,2,3),false,(208572187923/250000000000)⟩, ⟨areaIndex (0,1,5),false,(31034510757/62500000000)⟩,
   ⟨areaIndex (0,1,4),false,(145764953699/250000000000)⟩, ⟨areaIndex (0,1,2),false,(28417066191/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(419690942849/1000000000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(26854833157/62500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(82524059349/250000000000)⟩,
   ⟨areaIndex (0,2,3),true,(15321410737/62500000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (1213580077/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (250280441931/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (4578803427/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (56727024049/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (56762810481/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (38925272101/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (5029/8000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[1, 13])] (57864891619/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (4426208973/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (692174131407/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (106407176803/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (208572187923/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (31034510757/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (145764953699/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (28417066191/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (419690942849/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (26854833157/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (82524059349/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (15321410737/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation4 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 8 3 4 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,3,4,7)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,3,4,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (3,4,5,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def terms12 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[(0,3,4),(0,1,4)]), ((-20164/15625),[(0,3,4)]), ((20164/15625),[(1,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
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
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation20 : Relation := .fan (0,3,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,4,7) 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (0,5,7) 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (2,3,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 1 9 2 3 4 5

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,5,7) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 5 0 3 4 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 8 0 3 4 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 7 8 0 2 3 4

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,5,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def terms39 : SignedPoly := [((1),[(0,3,5),(3,5,9)]), ((-1023/1000),[(0,3,5)]), ((-1023/1000),[(0,5,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   clause12_holds S hbox hs,
   clause13_holds S hbox hs,
   clause14_holds S hbox hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   clause39_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[21, 36],⟨areaIndex (0,7,8),false,(248991/1000000)⟩⟩, .regular ⟨.polynomial 0,[22, 65],⟨areaIndex (3,7,8),false,(248991/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[23, 71, 44],⟨areaIndex (0,3,7),false,(476841/1000000)⟩⟩, .regular ⟨.polynomial 2,[24, 71, 44],⟨areaIndex (0,3,8),false,(476841/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 46, 43],⟨areaIndex (4,5,7),false,(386351/1000000)⟩⟩, .regular ⟨.polynomial 4,[77, 44, 76, 47, 8],⟨areaIndex (0,3,7),true,(1581/10000)⟩⟩,
   .regular ⟨.polynomial 5,[60, 45, 59, 48, 9],⟨areaIndex (2,3,7),true,(14191/125000)⟩⟩, .regular ⟨.polynomial 6,[76, 46, 73, 49, 4],⟨areaIndex (4,5,7),true,(27207/250000)⟩⟩,
   .regular ⟨.polynomial 7,[51, 72, 47, 76, 50, 73, 3],⟨areaIndex (0,3,8),true,(111931/1000000)⟩⟩, .regular ⟨.polynomial 8,[30, 3, 51],⟨areaIndex (0,4,7),false,(597741/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 75, 48],⟨areaIndex (0,3,5),true,(297931/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 61, 53],⟨areaIndex (2,3,4),true,(37441/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(37441/125000)⟩, ⟨areaIndex (0,3,5),true,(297931/1000000)⟩, ⟨areaIndex (0,4,7),false,(597741/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(111931/1000000)⟩, ⟨areaIndex (4,5,7),true,(27207/250000)⟩, ⟨areaIndex (2,3,7),true,(14191/125000)⟩,
   ⟨areaIndex (0,3,7),true,(1581/10000)⟩, ⟨areaIndex (4,5,7),false,(386351/1000000)⟩, ⟨areaIndex (0,3,8),false,(476841/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(476841/1000000)⟩, ⟨areaIndex (3,7,8),false,(248991/1000000)⟩, ⟨areaIndex (0,7,8),false,(248991/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[54, 51, 4],⟨areaIndex (3,4,5),true,(73707/250000)⟩⟩, .regular ⟨.polynomial 11,[16, 52, 5],⟨areaIndex (3,4,7),false,(370523/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[86],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 13,[66],⟨areaIndex (2,4,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (3,5,9),false,(585309/1000000)⟩⟩, .support 15 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [86, 44] ⟨areaIndex (1,4,7),true,(119983/1000000)⟩,
   .support 16 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [78, 1] ⟨areaIndex (1,5,9),true,(183837/1000000)⟩, .regular ⟨.polynomial 17,[6],⟨areaIndex (2,3,5),false,(176293/250000)⟩⟩,
   .regular ⟨.polynomial 18,[71],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[42, 63, 90, 15, 6, 48],⟨areaIndex (0,1,7),false,(85623/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,5, false⟩,[43, 64, 91, 16, 42, 40],⟨areaIndex (0,5,7),false,(722829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, true⟩,[44, 65, 92, 17, 8, 34],⟨areaIndex (1,3,7),false,(535907/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(535907/1000000)⟩, ⟨areaIndex (0,5,7),false,(722829/1000000)⟩, ⟨areaIndex (0,1,7),false,(85623/200000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(176293/250000)⟩, ⟨areaIndex (1,5,9),true,(183837/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(119983/1000000)⟩, ⟨areaIndex (3,5,9),false,(585309/1000000)⟩, ⟨areaIndex (2,4,9),false,(721/1000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (3,4,7),false,(370523/1000000)⟩, ⟨areaIndex (3,4,5),true,(73707/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[45, 65, 92, 15, 9, 51],⟨areaIndex (0,1,8),false,(361063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[46, 66, 93, 16, 50, 49],⟨areaIndex (0,2,8),false,(142401/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, true⟩,[47, 67, 94, 17, 45, 43],⟨areaIndex (0,8,9),false,(290331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, true⟩,[48, 68, 95, 18, 55, 42, 41],⟨areaIndex (1,2,8),false,(586613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[49, 69, 96, 19, 13, 39],⟨areaIndex (1,3,8),false,(301479/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[19, 62, 93, 97, 101, 23],⟨areaIndex (0,3,8),true,(66287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[7, 61, 94, 95, 105, 83, 23],⟨areaIndex (2,3,8),true,(42463/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[10, 73, 81, 24, 56, 55],⟨areaIndex (0,2,7),false,(184817/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,9, true⟩,[11, 74, 82, 25, 105, 51, 49],⟨areaIndex (0,7,9),false,(742619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[12, 75, 83, 26, 48, 47],⟨areaIndex (1,2,7),false,(332621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,9, true⟩,[13, 76, 84, 27, 95, 43, 41],⟨areaIndex (1,7,9),false,(742401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[14, 77, 85, 28, 14],⟨areaIndex (2,3,7),false,(107/200)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(107/200)⟩, ⟨areaIndex (1,7,9),false,(742401/1000000)⟩, ⟨areaIndex (1,2,7),false,(332621/500000)⟩,
   ⟨areaIndex (0,7,9),false,(742619/1000000)⟩, ⟨areaIndex (0,2,7),false,(184817/250000)⟩, ⟨areaIndex (2,3,8),true,(42463/250000)⟩,
   ⟨areaIndex (0,3,8),true,(66287/500000)⟩, ⟨areaIndex (1,3,8),false,(301479/500000)⟩, ⟨areaIndex (1,2,8),false,(586613/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(290331/500000)⟩, ⟨areaIndex (0,2,8),false,(142401/250000)⟩, ⟨areaIndex (0,1,8),false,(361063/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[16, 74, 83, 5, 116, 115, 113],⟨areaIndex (0,1,8),true,(10067/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[17, 75, 84, 6, 17],⟨areaIndex (2,3,8),false,(129793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[18, 76, 85, 7, 43, 21],⟨areaIndex (3,8,9),false,(490813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[42, 31, 78, 81, 111, 28],⟨areaIndex (0,3,7),true,(20147/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[43, 32, 79, 82, 61, 110],⟨areaIndex (0,4,7),false,(557877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[44, 33, 80, 83, 61, 59],⟨areaIndex (0,5,7),false,(136803/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[45, 34, 81, 84, 53, 100],⟨areaIndex (1,4,7),false,(73313/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[46, 35, 82, 85, 53, 51],⟨areaIndex (1,5,7),false,(770533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[47, 36, 83, 86, 32, 97],⟨areaIndex (2,3,7),true,(1826/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[48, 37, 84, 87, 24, 96],⟨areaIndex (2,4,7),false,(441359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,5,9, true⟩,[49, 38, 85, 88, 29, 46],⟨areaIndex (5,7,9),false,(301157/500000)⟩⟩, .support 19 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [119, 74] ⟨areaIndex (1,3,4),true,(380443/1000000)⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(380443/1000000)⟩, ⟨areaIndex (5,7,9),false,(301157/500000)⟩, ⟨areaIndex (2,4,7),false,(441359/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(1826/15625)⟩, ⟨areaIndex (1,5,7),false,(770533/1000000)⟩, ⟨areaIndex (1,4,7),false,(73313/125000)⟩,
   ⟨areaIndex (0,5,7),false,(136803/200000)⟩, ⟨areaIndex (0,4,7),false,(557877/1000000)⟩, ⟨areaIndex (0,3,7),true,(20147/125000)⟩,
   ⟨areaIndex (3,8,9),false,(490813/1000000)⟩, ⟨areaIndex (2,3,8),false,(129793/250000)⟩, ⟨areaIndex (0,1,8),true,(10067/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 20,[18, 113, 86],⟨areaIndex (0,3,5),true,(159287/500000)⟩⟩, .regular ⟨.polynomial 21,[8, 113, 82],⟨areaIndex (0,4,8),false,(371877/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 114, 81],⟨areaIndex (0,5,8),false,(99603/200000)⟩⟩, .regular ⟨.polynomial 23,[6, 101, 93],⟨areaIndex (2,3,4),true,(18929/62500)⟩⟩,
   .regular ⟨.polynomial 24,[124, 116, 12, 120, 11],⟨areaIndex (0,3,8),true,(891/6250)⟩⟩, .regular ⟨.polynomial 25,[133, 5, 131, 115, 38],⟨areaIndex (1,2,4),true,(147747/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[134, 114, 131, 116, 39],⟨areaIndex (1,2,5),true,(39713/250000)⟩⟩, .regular ⟨.polynomial 27,[130, 95, 127, 107, 34],⟨areaIndex (0,3,9),true,(121137/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[128, 95, 7, 98, 59],⟨areaIndex (0,3,7),true,(16453/100000)⟩⟩, .regular ⟨.polynomial 28,[9, 96, 117, 99, 60],⟨areaIndex (1,3,7),true,(65817/500000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 97, 111, 100, 61],⟨areaIndex (2,3,7),true,(58703/500000)⟩⟩, .regular ⟨.polynomial 29,[129, 99, 126, 46, 80],⟨areaIndex (4,5,9),true,(53547/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(53547/500000)⟩, ⟨areaIndex (2,3,7),true,(58703/500000)⟩, ⟨areaIndex (1,3,7),true,(65817/500000)⟩,
   ⟨areaIndex (0,3,7),true,(16453/100000)⟩, ⟨areaIndex (0,3,9),true,(121137/1000000)⟩, ⟨areaIndex (1,2,5),true,(39713/250000)⟩,
   ⟨areaIndex (1,2,4),true,(147747/1000000)⟩, ⟨areaIndex (0,3,8),true,(891/6250)⟩, ⟨areaIndex (2,3,4),true,(18929/62500)⟩,
   ⟨areaIndex (0,5,8),false,(99603/200000)⟩, ⟨areaIndex (0,4,8),false,(371877/1000000)⟩, ⟨areaIndex (0,3,5),true,(159287/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 9,[7, 125, 98],⟨areaIndex (0,3,5),true,(4107/12500)⟩⟩, .regular ⟨.polynomial 10,[2, 111, 103],⟨areaIndex (2,3,4),true,(151703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, true⟩,[83, 103, 130, 9, 40, 4, 19],⟨areaIndex (1,7,8),false,(91153/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[22, 96, 127, 131, 135, 6],⟨areaIndex (0,3,8),true,(143119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[23, 97, 128, 132, 143, 16, 6],⟨areaIndex (1,3,8),true,(88183/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[24, 98, 129, 133, 9, 105, 100],⟨areaIndex (3,8,9),true,(9769/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,5, true⟩,[25, 99, 130, 134, 84, 61],⟨areaIndex (4,5,8),false,(433217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[25, 98, 131, 132, 144, 23],⟨areaIndex (1,5,8),false,(548363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[71, 60, 107, 110, 140, 7],⟨areaIndex (0,3,7),true,(166153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[72, 61, 108, 111, 131, 15, 14],⟨areaIndex (1,2,7),true,(22519/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[73, 62, 109, 112, 8, 123],⟨areaIndex (2,3,7),true,(58747/500000)⟩⟩, .regular ⟨.polynomial 20,[7, 136, 109],⟨areaIndex (0,3,5),true,(329119/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(329119/1000000)⟩, ⟨areaIndex (2,3,7),true,(58747/500000)⟩, ⟨areaIndex (1,2,7),true,(22519/200000)⟩,
   ⟨areaIndex (0,3,7),true,(166153/1000000)⟩, ⟨areaIndex (1,5,8),false,(548363/1000000)⟩, ⟨areaIndex (4,5,8),false,(433217/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(9769/100000)⟩, ⟨areaIndex (1,3,8),true,(88183/500000)⟩, ⟨areaIndex (0,3,8),true,(143119/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(91153/200000)⟩, ⟨areaIndex (2,3,4),true,(151703/500000)⟩, ⟨areaIndex (0,3,5),true,(4107/12500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 23,[1, 122, 114],⟨areaIndex (2,3,4),true,(151747/500000)⟩⟩, .regular ⟨.polynomial 30,[58, 90, 151, 17, 145],⟨areaIndex (0,1,9),false,(369623/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[146, 138, 5, 142, 33],⟨areaIndex (0,3,8),true,(14339/100000)⟩⟩, .regular ⟨.polynomial 4,[147, 114, 3, 117, 78],⟨areaIndex (0,3,7),true,(41561/250000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 115, 129, 118, 79],⟨areaIndex (2,3,7),true,(29377/250000)⟩⟩, .regular ⟨.polynomial 31,[4, 58, 64, 138, 128, 136, 57],⟨areaIndex (1,4,9),true,(77399/500000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 143, 116],⟨areaIndex (0,3,5),true,(32939/100000)⟩⟩, .regular ⟨.polynomial 10,[2, 129, 121],⟨areaIndex (2,3,4),true,(75877/250000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (2,4,5),false,(174123/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, true⟩,[102, 122, 149, 6, 7, 90, 88],⟨areaIndex (1,8,9),false,(140199/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[41, 115, 146, 150, 154, 6],⟨areaIndex (0,3,8),true,(28681/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[42, 116, 147, 151, 163, 29, 13],⟨areaIndex (1,2,8),true,(105393/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(105393/1000000)⟩, ⟨areaIndex (0,3,8),true,(28681/200000)⟩, ⟨areaIndex (1,8,9),false,(140199/200000)⟩,
   ⟨areaIndex (2,4,5),false,(174123/250000)⟩, ⟨areaIndex (2,3,4),true,(75877/250000)⟩, ⟨areaIndex (0,3,5),true,(32939/100000)⟩,
   ⟨areaIndex (1,4,9),true,(77399/500000)⟩, ⟨areaIndex (2,3,7),true,(29377/250000)⟩, ⟨areaIndex (0,3,7),true,(41561/250000)⟩,
   ⟨areaIndex (0,3,8),true,(14339/100000)⟩, ⟨areaIndex (0,1,9),false,(369623/1000000)⟩, ⟨areaIndex (2,3,4),true,(151747/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[42, 115, 148, 149, 159, 137, 7],⟨areaIndex (2,3,8),true,(87973/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[65, 123, 132, 0, 64, 88],⟨areaIndex (3,4,8),false,(73603/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[66, 124, 133, 1, 40, 128, 81],⟨areaIndex (4,7,8),false,(178581/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[90, 79, 126, 129, 159, 8],⟨areaIndex (0,3,7),true,(10393/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[91, 80, 127, 130, 147, 10, 69],⟨areaIndex (1,7,9),true,(117801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[92, 81, 128, 131, 9, 142],⟨areaIndex (2,3,7),true,(117511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[93, 82, 129, 132, 70, 9],⟨areaIndex (2,5,7),false,(29459/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[5, 124, 127, 133, 170, 169, 54],⟨areaIndex (0,1,7),true,(54719/500000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 157, 130],⟨areaIndex (0,3,5),true,(65881/200000)⟩⟩, .regular ⟨.polynomial 23,[3, 143, 135],⟨areaIndex (2,3,4),true,(303511/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 141, 125],⟨areaIndex (2,7,8),false,(20159/50000)⟩⟩, .regular ⟨.polynomial 33,[175, 2, 172, 170, 80],⟨areaIndex (0,2,5),true,(174617/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(174617/1000000)⟩, ⟨areaIndex (2,7,8),false,(20159/50000)⟩, ⟨areaIndex (2,3,4),true,(303511/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(65881/200000)⟩, ⟨areaIndex (0,1,7),true,(54719/500000)⟩, ⟨areaIndex (2,5,7),false,(29459/50000)⟩,
   ⟨areaIndex (2,3,7),true,(117511/1000000)⟩, ⟨areaIndex (1,7,9),true,(117801/1000000)⟩, ⟨areaIndex (0,3,7),true,(10393/62500)⟩,
   ⟨areaIndex (4,7,8),false,(178581/500000)⟩, ⟨areaIndex (3,4,8),false,(73603/125000)⟩, ⟨areaIndex (2,3,8),true,(87973/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[176, 13, 59, 171, 81],⟨areaIndex (0,2,8),true,(15529/125000)⟩⟩, .regular ⟨.polynomial 24,[169, 161, 9, 165, 56],⟨areaIndex (0,3,8),true,(35853/250000)⟩⟩,
   .regular ⟨.polynomial 4,[170, 137, 5, 140, 101],⟨areaIndex (0,3,7),true,(16629/100000)⟩⟩, .regular ⟨.polynomial 31,[5, 80, 86, 160, 150, 158, 79],⟨areaIndex (1,4,9),true,(77401/500000)⟩⟩,
   .regular ⟨.polynomial 35,[117, 80, 140, 4, 44, 151, 172],⟨areaIndex (2,5,9),false,(822207/1000000)⟩⟩, .regular ⟨.polynomial 36,[118, 63, 141, 4, 45, 150, 173],⟨areaIndex (2,8,9),false,(312769/500000)⟩⟩,
   .regular ⟨.polynomial 37,[177, 135, 8, 166, 176, 138, 123],⟨areaIndex (2,7,8),true,(24069/250000)⟩⟩, .regular ⟨.polynomial 9,[5, 168, 141],⟨areaIndex (0,3,5),true,(82353/250000)⟩⟩,
   .regular ⟨.polynomial 38,[151, 1, 135],⟨areaIndex (2,5,7),true,(70569/250000)⟩⟩, .regular ⟨.polynomial 38,[14, 2, 136],⟨areaIndex (2,5,8),false,(12497/31250)⟩⟩,
   .support 39 ⟨areaIndex (0,3,5), areaIndex (3,5,9), areaIndex (0,5,9), (1023/1000)⟩ [2, 89] ⟨areaIndex (0,5,9),true,(140939/1000000)⟩, .regular ⟨.polynomial 18,[13],⟨areaIndex (2,4,5),false,(696489/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(696489/1000000)⟩, ⟨areaIndex (0,5,9),true,(140939/1000000)⟩, ⟨areaIndex (2,5,8),false,(12497/31250)⟩,
   ⟨areaIndex (2,5,7),true,(70569/250000)⟩, ⟨areaIndex (0,3,5),true,(82353/250000)⟩, ⟨areaIndex (2,7,8),true,(24069/250000)⟩,
   ⟨areaIndex (2,8,9),false,(312769/500000)⟩, ⟨areaIndex (2,5,9),false,(822207/1000000)⟩, ⟨areaIndex (1,4,9),true,(77401/500000)⟩,
   ⟨areaIndex (0,3,7),true,(16629/100000)⟩, ⟨areaIndex (0,3,8),true,(35853/250000)⟩, ⟨areaIndex (0,2,8),true,(15529/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[67, 141, 172, 176, 180, 9],⟨areaIndex (0,3,8),true,(143413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[67, 140, 173, 174, 185, 90, 20],⟨areaIndex (1,8,9),true,(54361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[68, 141, 174, 175, 185, 163, 20],⟨areaIndex (2,3,8),true,(175949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[91, 149, 158, 0, 90, 114],⟨areaIndex (3,4,8),false,(588823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[92, 150, 159, 1, 92],⟨areaIndex (3,5,8),false,(436223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[22, 144, 10, 160, 5, 163],⟨areaIndex (2,4,8),false,(461933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,7,9, false⟩,[23, 145, 11, 161, 118, 67],⟨areaIndex (7,8,9),false,(50171/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[118, 107, 154, 157, 187, 11],⟨areaIndex (0,3,7),true,(41573/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[119, 108, 155, 158, 60, 183, 9],⟨areaIndex (0,7,9),true,(30001/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,5,8, true⟩,[120, 109, 156, 159, 4, 50],⟨areaIndex (5,7,8),false,(182427/500000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 183, 156],⟨areaIndex (0,3,5),true,(329413/1000000)⟩⟩, .regular ⟨.polynomial 33,[199, 0, 196, 194, 104],⟨areaIndex (0,2,5),true,(174619/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(174619/1000000)⟩, ⟨areaIndex (0,3,5),true,(329413/1000000)⟩, ⟨areaIndex (5,7,8),false,(182427/500000)⟩,
   ⟨areaIndex (0,7,9),true,(30001/200000)⟩, ⟨areaIndex (0,3,7),true,(41573/250000)⟩, ⟨areaIndex (7,8,9),false,(50171/100000)⟩,
   ⟨areaIndex (2,4,8),false,(461933/1000000)⟩, ⟨areaIndex (3,5,8),false,(436223/1000000)⟩, ⟨areaIndex (3,4,8),false,(588823/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(175949/1000000)⟩, ⟨areaIndex (1,8,9),true,(54361/500000)⟩, ⟨areaIndex (0,3,8),true,(143413/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 34,[200, 11, 83, 195, 105],⟨areaIndex (0,2,8),true,(24847/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, false⟩,[142, 163, 190, 5, 2, 124],⟨areaIndex (3,5,7),false,(28543/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[143, 163, 190, 13, 139, 162],⟨areaIndex (4,8,9),false,(624819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[126, 115, 162, 165, 198, 197, 3],⟨areaIndex (0,2,7),true,(213291/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(213291/1000000)⟩, ⟨areaIndex (4,8,9),false,(624819/1000000)⟩, ⟨areaIndex (3,5,7),false,(28543/100000)⟩,
   ⟨areaIndex (0,2,8),true,(24847/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(28417066191/125000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,4),false,(145764953699/250000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(31034510757/62500000000)⟩, ⟨areaIndex (0,1,7),true,(54719/500000)⟩,
   ⟨areaIndex (0,1,7),false,(85623/200000)⟩, ⟨areaIndex (0,1,8),true,(10067/100000)⟩, ⟨areaIndex (0,1,8),false,(361063/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(369623/1000000)⟩, ⟨areaIndex (0,2,3),true,(15321410737/62500000000)⟩,
   ⟨areaIndex (0,2,3),false,(208572187923/250000000000)⟩, ⟨areaIndex (0,2,4),true,(82524059349/250000000000)⟩, ⟨areaIndex (0,2,4),false,(106407176803/125000000000)⟩,
   ⟨areaIndex (0,2,5),true,(174619/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(213291/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(184817/250000)⟩, ⟨areaIndex (0,2,8),true,(24847/200000)⟩, ⟨areaIndex (0,2,8),false,(142401/250000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(692174131407/1000000000000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,3,5),true,(329413/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(41573/250000)⟩, ⟨areaIndex (0,3,7),false,(476841/1000000)⟩, ⟨areaIndex (0,3,8),true,(143413/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(476841/1000000)⟩, ⟨areaIndex (0,3,9),true,(121137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(4426208973/8000000000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,7),false,(557877/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(371877/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,5,7),false,(136803/200000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),false,(99603/200000)⟩,
   ⟨areaIndex (0,5,9),true,(140939/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(248991/1000000)⟩, ⟨areaIndex (0,7,9),true,(30001/200000)⟩, ⟨areaIndex (0,7,9),false,(742619/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),false,(290331/500000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(147747/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(39713/250000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(22519/200000)⟩,
   ⟨areaIndex (1,2,7),false,(332621/500000)⟩, ⟨areaIndex (1,2,8),true,(105393/1000000)⟩, ⟨areaIndex (1,2,8),false,(586613/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(57864891619/100000000000)⟩, ⟨areaIndex (1,3,4),true,(380443/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(26854833157/62500000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(65817/500000)⟩, ⟨areaIndex (1,3,7),false,(535907/1000000)⟩, ⟨areaIndex (1,3,8),true,(88183/500000)⟩,
   ⟨areaIndex (1,3,8),false,(301479/500000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,4,5),false,(5029/8000)⟩, ⟨areaIndex (1,4,7),true,(119983/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(73313/125000)⟩, ⟨areaIndex (1,4,9),true,(77401/500000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,5,7),false,(770533/1000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),false,(548363/1000000)⟩, ⟨areaIndex (1,5,9),true,(183837/1000000)⟩, ⟨areaIndex (1,5,9),false,(38925272101/40000000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,7,8),false,(91153/200000)⟩, ⟨areaIndex (1,7,9),true,(117801/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(742401/1000000)⟩, ⟨areaIndex (1,8,9),true,(54361/500000)⟩, ⟨areaIndex (1,8,9),false,(140199/200000)⟩,
   ⟨areaIndex (2,3,4),true,(303511/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),true,(419690942849/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(176293/250000)⟩, ⟨areaIndex (2,3,7),true,(117511/1000000)⟩, ⟨areaIndex (2,3,7),false,(107/200)⟩,
   ⟨areaIndex (2,3,8),true,(175949/1000000)⟩, ⟨areaIndex (2,3,8),false,(129793/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),false,(56762810481/125000000000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(696489/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),false,(441359/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),false,(461933/1000000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),false,(721/1000)⟩,
   ⟨areaIndex (2,5,7),true,(70569/250000)⟩, ⟨areaIndex (2,5,7),false,(29459/50000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),false,(12497/31250)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),false,(822207/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(24069/250000)⟩, ⟨areaIndex (2,7,8),false,(20159/50000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),false,(56727024049/100000000000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),false,(312769/500000)⟩,
   ⟨areaIndex (3,4,5),true,(73707/250000)⟩, ⟨areaIndex (3,4,5),false,(4578803427/8000000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),false,(370523/1000000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(588823/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),false,(28543/100000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(436223/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),false,(585309/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),false,(248991/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(250280441931/500000000000)⟩,
   ⟨areaIndex (3,8,9),true,(9769/100000)⟩, ⟨areaIndex (3,8,9),false,(490813/1000000)⟩, ⟨areaIndex (4,5,7),true,(27207/250000)⟩,
   ⟨areaIndex (4,5,7),false,(386351/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(433217/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(53547/500000)⟩, ⟨areaIndex (4,5,9),false,(1213580077/1600000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),false,(178581/500000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),false,(624819/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),false,(182427/500000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),false,(301157/500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),false,(50171/100000)⟩]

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
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmStage1
