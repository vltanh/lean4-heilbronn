module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmppmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(141343/500000)), ((21139/200000),(335197/1000000)), ((110717/250000),(881577/1000000)), ((52847/125000),(907/1000)), ((6657/40000),(133923/250000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((468763/1000000),(907/1000)), ((427543/1000000),(431703/500000)), ((691/3125),(659357/1000000)), ((73861/200000),(167119/250000)), ((71/100),(1)), ((119863/1000000),(589767/1000000))]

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
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(34869203/62500000)⟩, ⟨areaIndex (3,7,9),false,(418156298469/1000000000000)⟩, ⟨areaIndex (3,4,9),false,(27324308991/40000000000)⟩,
   ⟨areaIndex (3,4,8),false,(4165159597/8000000000)⟩, ⟨areaIndex (2,7,9),false,(477927259207/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(204580232939/250000000000)⟩,
   ⟨areaIndex (2,4,5),false,(120014799249/200000000000)⟩, ⟨areaIndex (2,3,9),false,(109634802771/250000000000)⟩, ⟨areaIndex (2,3,5),false,(239703319/250000000)⟩,
   ⟨areaIndex (2,3,4),false,(807865801/1000000000)⟩, ⟨areaIndex (1,5,9),false,(191328084613/200000000000)⟩, ⟨areaIndex (1,4,9),false,(88702572001/100000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(10857872669/12500000000)⟩,
   ⟨areaIndex (1,2,9),false,(228794799747/500000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(33188988159/40000000000)⟩,
   ⟨areaIndex (0,2,9),false,(553401546737/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(168023637249/200000000000)⟩,
   ⟨areaIndex (0,2,3),false,(416533431589/500000000000)⟩, ⟨areaIndex (0,1,5),false,(295019281989/1000000000000)⟩, ⟨areaIndex (0,1,2),false,(54832744763/250000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(15512089999/100000000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(58810323909/250000000000)⟩,
   ⟨areaIndex (0,2,4),true,(182360717051/500000000000)⟩, ⟨areaIndex (0,2,3),true,(63503368621/250000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(11297427999/100000000000)⟩, ⟨areaIndex (0,1,3),true,(30375877907/200000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (34869203/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (418156298469/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (27324308991/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,8) true false
      [((1),[4, 11]), ((-1),[3, 4]), ((-1),[11]), ((-1),[10]), ((1),[]), ((1),[3, 10])] (4165159597/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (477927259207/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (204580232939/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (120014799249/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (109634802771/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (239703319/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (807865801/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (191328084613/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (88702572001/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (10857872669/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (228794799747/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (33188988159/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (553401546737/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (168023637249/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (416533431589/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (295019281989/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (54832744763/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (15512089999/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (58810323909/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (182360717051/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (63503368621/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (11297427999/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (30375877907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 7 8 0 1 3 4

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 8 0 2 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 9 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,3,5,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,5,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (3,5,7,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def relation24 : Relation := .fan (1,2,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,4,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,5,9) 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (3,4,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (3,5,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 1 8 2 3 5 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 5 0 3 7 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 5 0 3 8 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 9 1 2 3 4

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,3,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,5,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,3,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,4,5,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,3,5) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 4 7 2 3 5 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,3,4,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,3,5) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 8 0 1 3 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 7 9 0 2 3 4

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,3,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 5 0 7 8 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,4,7) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,2,3,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,3,4,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (1,4,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .fan (0,5,7) 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,3,4,5)

def clause58 : Clause := [(relation58.index facts false).getD []]

def terms59 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation60 : Relation := .fan (2,3,4) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 0 8 2 3 5 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 4 8 2 3 5 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,3,4,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,4,8,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,5,8,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (1,3,4,5)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (1,4,8,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (1,5,7,8)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (3,5,7,8)

def clause71 : Clause := [(relation71.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   clause59_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 36],⟨areaIndex (1,7,8),false,(13439/50000)⟩⟩, .regular ⟨.polynomial 1,[24, 62, 42],⟨areaIndex (0,4,7),false,(25749/40000)⟩⟩,
   .regular ⟨.polynomial 2,[65, 60, 63, 61, 0],⟨areaIndex (0,3,8),true,(113699/1000000)⟩⟩, .regular ⟨.polynomial 3,[59, 55, 58, 57, 14],⟨areaIndex (1,2,3),true,(102013/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[75, 44, 1, 58, 27],⟨areaIndex (1,3,8),true,(14617/100000)⟩⟩, .regular ⟨.polynomial 5,[72, 44, 68, 53, 14],⟨areaIndex (0,3,9),true,(2619/15625)⟩⟩,
   .regular ⟨.polynomial 6,[69, 42, 3, 47, 9],⟨areaIndex (0,3,7),true,(72137/500000)⟩⟩, .regular ⟨.polynomial 7,[61, 43, 2, 48, 10],⟨areaIndex (1,3,7),true,(6003/40000)⟩⟩,
   .regular ⟨.polynomial 8,[78, 48, 71, 58, 22],⟨areaIndex (0,4,8),true,(11059/100000)⟩⟩, .regular ⟨.polynomial 9,[74, 46, 71, 54, 17],⟨areaIndex (0,5,8),true,(67883/500000)⟩⟩,
   .regular ⟨.polynomial 10,[81, 43, 64, 68, 80, 46, 33],⟨areaIndex (1,7,8),true,(107473/1000000)⟩⟩, .regular ⟨.polynomial 11,[78, 42, 60, 69, 76, 47, 33],⟨areaIndex (2,7,8),true,(125029/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(125029/1000000)⟩, ⟨areaIndex (1,7,8),true,(107473/1000000)⟩, ⟨areaIndex (0,5,8),true,(67883/500000)⟩,
   ⟨areaIndex (0,4,8),true,(11059/100000)⟩, ⟨areaIndex (1,3,7),true,(6003/40000)⟩, ⟨areaIndex (0,3,7),true,(72137/500000)⟩,
   ⟨areaIndex (0,3,9),true,(2619/15625)⟩, ⟨areaIndex (1,3,8),true,(14617/100000)⟩, ⟨areaIndex (1,2,3),true,(102013/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(113699/1000000)⟩, ⟨areaIndex (0,4,7),false,(25749/40000)⟩, ⟨areaIndex (1,7,8),false,(13439/50000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 55, 59, 47, 61, 44, 21],⟨areaIndex (5,7,9),true,(24543/200000)⟩⟩, .regular ⟨.polynomial 13,[35, 6, 51],⟨areaIndex (0,5,7),false,(642863/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 72, 47],⟨areaIndex (0,4,7),true,(29659/100000)⟩⟩, .regular ⟨.polynomial 15,[5, 73, 46],⟨areaIndex (0,5,7),true,(160883/500000)⟩⟩,
   .regular ⟨.polynomial 16,[54, 51, 3],⟨areaIndex (3,5,9),true,(61743/200000)⟩⟩, .regular ⟨.polynomial 17,[80],⟨areaIndex (0,1,3),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 18,[60],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .support 19 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [13, 1] ⟨areaIndex (1,3,9),true,(58739/500000)⟩,
   .regular ⟨.polynomial 20,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 21,[68],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[45, 63, 7, 15, 94, 18, 78],⟨areaIndex (1,2,7),true,(128563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[45, 61, 7, 16, 46, 83],⟨areaIndex (0,4,7),false,(590797/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(590797/1000000)⟩, ⟨areaIndex (1,2,7),true,(128563/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,3,9),true,(58739/500000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (3,5,9),true,(61743/200000)⟩, ⟨areaIndex (0,5,7),true,(160883/500000)⟩,
   ⟨areaIndex (0,4,7),true,(29659/100000)⟩, ⟨areaIndex (0,5,7),false,(642863/1000000)⟩, ⟨areaIndex (5,7,9),true,(24543/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[46, 62, 8, 17, 91, 73],⟨areaIndex (2,3,7),true,(70301/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[47, 63, 9, 18, 90, 4],⟨areaIndex (2,5,7),false,(159407/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[2, 59, 84, 17, 89, 19],⟨areaIndex (0,3,8),true,(136251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[3, 60, 85, 18, 99, 83, 4],⟨areaIndex (1,2,8),true,(16117/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[4, 61, 86, 19, 99, 82, 20],⟨areaIndex (1,3,8),true,(11799/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[15, 60, 87, 19, 96, 78, 4],⟨areaIndex (2,3,8),true,(118533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[49, 60, 87, 20, 15, 64, 62],⟨areaIndex (4,7,8),true,(7157/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[45, 71, 81, 2, 84, 82],⟨areaIndex (1,5,8),true,(29111/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[45, 69, 0, 3, 87, 80, 76],⟨areaIndex (2,8,9),true,(8583/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 70, 78, 3, 105, 104, 102],⟨areaIndex (0,1,8),true,(99037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[13, 71, 79, 4, 13],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[14, 72, 80, 5, 14],⟨areaIndex (3,5,8),false,(288467/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(288467/500000)⟩, ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (0,1,8),true,(99037/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(8583/62500)⟩, ⟨areaIndex (1,5,8),true,(29111/250000)⟩, ⟨areaIndex (4,7,8),true,(7157/62500)⟩,
   ⟨areaIndex (2,3,8),true,(118533/500000)⟩, ⟨areaIndex (1,3,8),true,(11799/50000)⟩, ⟨areaIndex (1,2,8),true,(16117/125000)⟩,
   ⟨areaIndex (0,3,8),true,(136251/1000000)⟩, ⟨areaIndex (2,5,7),false,(159407/250000)⟩, ⟨areaIndex (2,3,7),true,(70301/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[15, 73, 81, 6, 83, 78],⟨areaIndex (4,5,8),true,(47679/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[43, 0, 82, 83, 85, 76, 20],⟨areaIndex (3,8,9),true,(77629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[41, 7, 74, 79, 101, 11],⟨areaIndex (0,3,7),true,(148303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[41, 71, 74, 80, 76, 2, 69],⟨areaIndex (5,7,8),true,(118643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[4, 0, 76, 78, 88, 84, 7],⟨areaIndex (2,7,9),true,(8133/62500)⟩⟩, .regular ⟨.polynomial 0,[30, 77],⟨areaIndex (1,3,4),true,(707323/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[31, 78],⟨areaIndex (1,3,5),true,(707323/1000000)⟩⟩, .regular ⟨.polynomial 23,[31, 79],⟨areaIndex (2,3,5),true,(724879/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[23, 80],⟨areaIndex (2,7,8),false,(6143/20000)⟩⟩, .regular ⟨.polynomial 1,[68, 6, 86],⟨areaIndex (0,4,7),false,(294211/500000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 96, 92],⟨areaIndex (1,2,4),true,(39367/125000)⟩⟩, .regular ⟨.polynomial 25,[93, 92, 10],⟨areaIndex (2,4,5),true,(140679/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(140679/500000)⟩, ⟨areaIndex (1,2,4),true,(39367/125000)⟩, ⟨areaIndex (0,4,7),false,(294211/500000)⟩,
   ⟨areaIndex (2,7,8),false,(6143/20000)⟩, ⟨areaIndex (2,3,5),true,(724879/1000000)⟩, ⟨areaIndex (1,3,5),true,(707323/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(707323/1000000)⟩, ⟨areaIndex (2,7,9),true,(8133/62500)⟩, ⟨areaIndex (5,7,8),true,(118643/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(148303/1000000)⟩, ⟨areaIndex (3,8,9),true,(77629/500000)⟩, ⟨areaIndex (4,5,8),true,(47679/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[93, 15, 78],⟨areaIndex (2,5,9),true,(5052/15625)⟩⟩, .regular ⟨.polynomial 27,[90, 85, 18],⟨areaIndex (3,4,8),true,(9391/31250)⟩⟩,
   .regular ⟨.polynomial 28,[88, 86, 10],⟨areaIndex (3,5,8),true,(304643/1000000)⟩⟩, .regular ⟨.polynomial 29,[123, 113, 120, 118, 33],⟨areaIndex (0,2,5),true,(288121/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[115, 110, 13, 43, 6],⟨areaIndex (0,3,8),true,(137559/1000000)⟩⟩, .regular ⟨.polynomial 30,[125, 10, 122, 49, 35],⟨areaIndex (1,2,5),true,(122987/500000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 34, 109, 12, 65],⟨areaIndex (1,2,3),true,(115869/1000000)⟩⟩, .regular ⟨.polynomial 5,[122, 94, 118, 103, 33],⟨areaIndex (0,3,9),true,(187811/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[119, 92, 3, 97, 59],⟨areaIndex (0,3,7),true,(18567/125000)⟩⟩, .regular ⟨.polynomial 31,[2, 96, 15, 105, 35],⟨areaIndex (1,3,9),true,(17009/125000)⟩⟩,
   .regular ⟨.polynomial 7,[16, 94, 29, 99, 61],⟨areaIndex (1,3,7),true,(168497/1000000)⟩⟩, .regular ⟨.polynomial 32,[15, 95, 29, 97, 23],⟨areaIndex (2,3,7),true,(77531/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(77531/500000)⟩, ⟨areaIndex (1,3,7),true,(168497/1000000)⟩, ⟨areaIndex (1,3,9),true,(17009/125000)⟩,
   ⟨areaIndex (0,3,7),true,(18567/125000)⟩, ⟨areaIndex (0,3,9),true,(187811/1000000)⟩, ⟨areaIndex (1,2,3),true,(115869/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(122987/500000)⟩, ⟨areaIndex (0,3,8),true,(137559/1000000)⟩, ⟨areaIndex (0,2,5),true,(288121/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(304643/1000000)⟩, ⟨areaIndex (3,4,8),true,(9391/31250)⟩, ⟨areaIndex (2,5,9),true,(5052/15625)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[130, 10, 123, 110, 74],⟨areaIndex (0,4,8),true,(113387/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 10, 123, 106, 40],⟨areaIndex (0,5,8),true,(167933/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 11, 19, 107, 41],⟨areaIndex (1,5,8),true,(155143/1000000)⟩⟩, .regular ⟨.polynomial 34,[109, 12, 108, 13, 28],⟨areaIndex (4,5,8),true,(21039/200000)⟩⟩,
   .regular ⟨.polynomial 35,[47, 36, 15, 35, 112, 1, 43],⟨areaIndex (1,8,9),true,(28783/200000)⟩⟩, .regular ⟨.polynomial 36,[8, 110, 101, 13, 123, 21, 39],⟨areaIndex (0,3,8),true,(169413/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 17, 28, 14, 10, 111, 45],⟨areaIndex (0,8,9),true,(128969/1000000)⟩⟩, .regular ⟨.polynomial 10,[138, 36, 25, 125, 137, 103, 90],⟨areaIndex (1,7,8),true,(14113/125000)⟩⟩,
   .regular ⟨.polynomial 11,[135, 28, 24, 126, 16, 104, 90],⟨areaIndex (2,7,8),true,(883/6250)⟩⟩, .regular ⟨.polynomial 38,[14, 101, 27, 28, 22, 104, 47],⟨areaIndex (1,7,9),true,(45807/250000)⟩⟩,
   .regular ⟨.polynomial 12,[112, 29, 22, 105, 26, 102, 48],⟨areaIndex (5,7,9),true,(9161/62500)⟩⟩, .regular ⟨.polynomial 13,[93, 14, 109],⟨areaIndex (0,5,7),false,(638601/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(638601/1000000)⟩, ⟨areaIndex (5,7,9),true,(9161/62500)⟩, ⟨areaIndex (1,7,9),true,(45807/250000)⟩,
   ⟨areaIndex (2,7,8),true,(883/6250)⟩, ⟨areaIndex (1,7,8),true,(14113/125000)⟩, ⟨areaIndex (0,8,9),true,(128969/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(169413/1000000)⟩, ⟨areaIndex (1,8,9),true,(28783/200000)⟩, ⟨areaIndex (4,5,8),true,(21039/200000)⟩,
   ⟨areaIndex (1,5,8),true,(155143/1000000)⟩, ⟨areaIndex (0,5,8),true,(167933/1000000)⟩, ⟨areaIndex (0,4,8),true,(113387/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 39,[94, 6, 10],⟨areaIndex (3,5,8),false,(542791/1000000)⟩⟩, .regular ⟨.polynomial 14,[12, 131, 42],⟨areaIndex (0,4,7),true,(320899/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 132, 34],⟨areaIndex (0,5,7),true,(47447/125000)⟩⟩, .regular ⟨.polynomial 40,[12, 10, 105],⟨areaIndex (1,5,9),true,(196029/500000)⟩⟩,
   .regular ⟨.polynomial 41,[55, 121, 25],⟨areaIndex (2,3,8),false,(509357/1000000)⟩⟩, .regular ⟨.polynomial 42,[123, 122, 13],⟨areaIndex (2,4,5),true,(58239/200000)⟩⟩,
   .regular ⟨.polynomial 16,[116, 113, 7],⟨areaIndex (3,5,9),true,(10393/31250)⟩⟩, .regular ⟨.polynomial 20,[35],⟨areaIndex (3,4,5),false,(275121/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,4),false,(141761/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[104, 31, 20, 15, 153, 26, 34],⟨areaIndex (1,2,8),true,(442/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[104, 120, 7, 25, 105, 142],⟨areaIndex (0,4,7),false,(586329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[105, 121, 8, 26, 31, 62],⟨areaIndex (2,5,7),false,(9807/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(9807/15625)⟩, ⟨areaIndex (0,4,7),false,(586329/1000000)⟩, ⟨areaIndex (1,2,8),true,(442/3125)⟩,
   ⟨areaIndex (2,3,4),false,(141761/200000)⟩, ⟨areaIndex (3,4,5),false,(275121/1000000)⟩, ⟨areaIndex (3,5,9),true,(10393/31250)⟩,
   ⟨areaIndex (2,4,5),true,(58239/200000)⟩, ⟨areaIndex (2,3,8),false,(509357/1000000)⟩, ⟨areaIndex (1,5,9),true,(196029/500000)⟩,
   ⟨areaIndex (0,5,7),true,(47447/125000)⟩, ⟨areaIndex (0,4,7),true,(320899/1000000)⟩, ⟨areaIndex (3,5,8),false,(542791/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 53, 142, 23, 155, 42, 25],⟨areaIndex (1,3,8),true,(121597/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[13, 45, 143, 23, 153, 9, 15],⟨areaIndex (1,8,9),true,(160279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[14, 46, 144, 24, 153, 42, 26],⟨areaIndex (2,3,8),true,(64107/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[106, 117, 20, 25, 13, 121, 119],⟨areaIndex (4,7,8),true,(117081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[101, 37, 25, 3, 143, 136, 39],⟨areaIndex (2,8,9),true,(14957/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[68, 38, 134, 2, 8, 9],⟨areaIndex (3,4,8),false,(128379/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[69, 39, 135, 3, 12, 132],⟨areaIndex (4,5,8),true,(53671/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[97, 0, 136, 137, 139, 130, 12],⟨areaIndex (3,8,9),true,(39739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[2, 4, 128, 133, 155, 26],⟨areaIndex (0,3,7),true,(156367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[95, 125, 128, 134, 42, 2, 123],⟨areaIndex (5,7,8),true,(61883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[21, 0, 130, 132, 142, 45, 5],⟨areaIndex (2,7,9),true,(35539/250000)⟩⟩, .regular ⟨.polynomial 0,[27, 131],⟨areaIndex (1,3,4),true,(356377/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(356377/500000)⟩, ⟨areaIndex (2,7,9),true,(35539/250000)⟩, ⟨areaIndex (5,7,8),true,(61883/500000)⟩,
   ⟨areaIndex (0,3,7),true,(156367/1000000)⟩, ⟨areaIndex (3,8,9),true,(39739/250000)⟩, ⟨areaIndex (4,5,8),true,(53671/500000)⟩,
   ⟨areaIndex (3,4,8),false,(128379/250000)⟩, ⟨areaIndex (2,8,9),true,(14957/100000)⟩, ⟨areaIndex (4,7,8),true,(117081/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(64107/250000)⟩, ⟨areaIndex (1,8,9),true,(160279/1000000)⟩, ⟨areaIndex (1,3,8),true,(121597/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[28, 132],⟨areaIndex (1,3,5),true,(356377/500000)⟩⟩, .regular ⟨.polynomial 23,[28, 133],⟨areaIndex (2,3,5),true,(74113/100000)⟩⟩,
   .regular ⟨.polynomial 43,[120, 5, 136],⟨areaIndex (0,5,7),false,(63077/100000)⟩⟩, .regular ⟨.polynomial 24,[17, 149, 145],⟨areaIndex (1,2,4),true,(4093/12500)⟩⟩,
   .regular ⟨.polynomial 25,[146, 145, 9],⟨areaIndex (2,4,5),true,(146671/500000)⟩⟩, .regular ⟨.polynomial 26,[146, 12, 131],⟨areaIndex (2,5,9),true,(33557/100000)⟩⟩,
   .regular ⟨.polynomial 27,[143, 138, 14],⟨areaIndex (3,4,8),true,(303081/1000000)⟩⟩, .regular ⟨.polynomial 28,[141, 139, 9],⟨areaIndex (3,5,8),true,(154883/500000)⟩⟩,
   .regular ⟨.polynomial 30,[176, 7, 173, 49, 86],⟨areaIndex (1,2,5),true,(62959/250000)⟩⟩, .regular ⟨.polynomial 3,[5, 47, 160, 9, 116],⟨areaIndex (1,2,3),true,(62479/500000)⟩⟩,
   .regular ⟨.polynomial 5,[173, 145, 169, 154, 25],⟨areaIndex (0,3,9),true,(95521/500000)⟩⟩, .regular ⟨.polynomial 31,[1, 146, 11, 155, 26],⟨areaIndex (1,3,9),true,(8919/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(8919/62500)⟩, ⟨areaIndex (0,3,9),true,(95521/500000)⟩, ⟨areaIndex (1,2,3),true,(62479/500000)⟩,
   ⟨areaIndex (1,2,5),true,(62959/250000)⟩, ⟨areaIndex (3,5,8),true,(154883/500000)⟩, ⟨areaIndex (3,4,8),true,(303081/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(33557/100000)⟩, ⟨areaIndex (2,4,5),true,(146671/500000)⟩, ⟨areaIndex (1,2,4),true,(4093/12500)⟩,
   ⟨areaIndex (0,5,7),false,(63077/100000)⟩, ⟨areaIndex (2,3,5),true,(74113/100000)⟩, ⟨areaIndex (1,3,5),true,(356377/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 7,[12, 144, 23, 149, 18],⟨areaIndex (1,3,7),true,(86563/500000)⟩⟩, .regular ⟨.polynomial 32,[11, 145, 22, 147, 36],⟨areaIndex (2,3,7),true,(85459/500000)⟩⟩,
   .regular ⟨.polynomial 8,[180, 7, 173, 160, 124],⟨areaIndex (0,4,8),true,(56861/500000)⟩⟩, .regular ⟨.polynomial 9,[59, 7, 173, 156, 90],⟨areaIndex (0,5,8),true,(169561/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 8, 15, 157, 91],⟨areaIndex (1,5,8),true,(159091/1000000)⟩⟩, .regular ⟨.polynomial 34,[159, 9, 158, 10, 36],⟨areaIndex (4,5,8),true,(22379/200000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 159, 150, 62, 172, 16, 30],⟨areaIndex (0,3,8),true,(7027/40000)⟩⟩, .regular ⟨.polynomial 37,[0, 13, 23, 63, 8, 160, 94],⟨areaIndex (0,8,9),true,(135079/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 148, 14, 157, 164, 150, 97],⟨areaIndex (2,4,7),true,(138199/1000000)⟩⟩, .regular ⟨.polynomial 10,[188, 29, 21, 175, 187, 153, 140],⟨areaIndex (1,7,8),true,(113983/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[185, 24, 20, 176, 66, 154, 140],⟨areaIndex (2,7,8),true,(5779/40000)⟩⟩, .regular ⟨.polynomial 38,[13, 151, 23, 24, 19, 154, 38],⟨areaIndex (1,7,9),true,(40461/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(40461/200000)⟩, ⟨areaIndex (2,7,8),true,(5779/40000)⟩, ⟨areaIndex (1,7,8),true,(113983/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(138199/1000000)⟩, ⟨areaIndex (0,8,9),true,(135079/1000000)⟩, ⟨areaIndex (0,3,8),true,(7027/40000)⟩,
   ⟨areaIndex (4,5,8),true,(22379/200000)⟩, ⟨areaIndex (1,5,8),true,(159091/1000000)⟩, ⟨areaIndex (0,5,8),true,(169561/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(56861/500000)⟩, ⟨areaIndex (2,3,7),true,(85459/500000)⟩, ⟨areaIndex (1,3,7),true,(86563/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 12,[162, 25, 19, 155, 22, 152, 39],⟨areaIndex (5,7,9),true,(154381/1000000)⟩⟩, .regular ⟨.polynomial 39,[143, 6, 9],⟨areaIndex (3,5,8),false,(534901/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 180, 34],⟨areaIndex (0,4,7),true,(323803/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 181, 29],⟨areaIndex (0,5,7),true,(386327/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 38, 154],⟨areaIndex (1,5,9),true,(41237/100000)⟩⟩, .regular ⟨.polynomial 45,[15, 8, 166],⟨areaIndex (2,3,4),true,(402117/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[105, 171, 22],⟨areaIndex (2,3,8),false,(252117/500000)⟩⟩, .regular ⟨.polynomial 42,[173, 172, 13],⟨areaIndex (2,4,5),true,(59579/200000)⟩⟩,
   .regular ⟨.polynomial 16,[166, 163, 7],⟨areaIndex (3,5,9),true,(340381/1000000)⟩⟩, .regular ⟨.polynomial 20,[31],⟨areaIndex (3,4,5),false,(25887/100000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(597883/1000000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (2,3,4),false,(140421/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(140421/200000)⟩, ⟨areaIndex (2,4,5),false,(597883/1000000)⟩, ⟨areaIndex (3,4,5),false,(25887/100000)⟩,
   ⟨areaIndex (3,5,9),true,(340381/1000000)⟩, ⟨areaIndex (2,4,5),true,(59579/200000)⟩, ⟨areaIndex (2,3,8),false,(252117/500000)⟩,
   ⟨areaIndex (2,3,4),true,(402117/1000000)⟩, ⟨areaIndex (1,5,9),true,(41237/100000)⟩, ⟨areaIndex (0,5,7),true,(386327/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(323803/1000000)⟩, ⟨areaIndex (3,5,8),false,(534901/1000000)⟩, ⟨areaIndex (5,7,9),true,(154381/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[155, 29, 21, 17, 204, 26, 32],⟨areaIndex (1,2,8),true,(147017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[155, 171, 9, 40, 156, 193],⟨areaIndex (0,4,7),false,(578119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[156, 172, 10, 41, 82, 113],⟨areaIndex (2,5,7),false,(309789/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 47, 193, 24, 206, 39, 26],⟨areaIndex (1,3,8),true,(61571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[37, 42, 194, 24, 204, 11, 16],⟨areaIndex (1,8,9),true,(16947/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[38, 43, 195, 25, 204, 39, 27],⟨areaIndex (2,3,8),true,(271293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[157, 168, 22, 26, 15, 172, 170],⟨areaIndex (4,7,8),true,(117387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[152, 35, 26, 3, 194, 187, 37],⟨areaIndex (2,8,9),true,(76667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[119, 36, 185, 2, 8, 10],⟨areaIndex (3,4,8),false,(248769/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 27, 186, 187, 189, 180, 12],⟨areaIndex (3,8,9),true,(160411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[1, 3, 178, 183, 205, 27],⟨areaIndex (0,3,7),true,(162559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[145, 175, 178, 184, 39, 29, 173],⟨areaIndex (5,7,8),true,(125083/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(125083/1000000)⟩, ⟨areaIndex (0,3,7),true,(162559/1000000)⟩, ⟨areaIndex (3,8,9),true,(160411/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(248769/500000)⟩, ⟨areaIndex (2,8,9),true,(76667/500000)⟩, ⟨areaIndex (4,7,8),true,(117387/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(271293/1000000)⟩, ⟨areaIndex (1,8,9),true,(16947/100000)⟩, ⟨areaIndex (1,3,8),true,(61571/250000)⟩,
   ⟨areaIndex (2,5,7),false,(309789/500000)⟩, ⟨areaIndex (0,4,7),false,(578119/1000000)⟩, ⟨areaIndex (1,2,8),true,(147017/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[22, 0, 180, 182, 192, 42, 4],⟨areaIndex (2,7,9),true,(2276/15625)⟩⟩, .regular ⟨.polynomial 0,[27, 181],⟨areaIndex (1,3,4),true,(713833/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[27, 182],⟨areaIndex (2,3,5),true,(29773/40000)⟩⟩, .regular ⟨.polynomial 43,[169, 4, 185],⟨areaIndex (0,5,7),false,(312289/500000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 198, 194],⟨areaIndex (1,2,4),true,(333017/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 36, 45],⟨areaIndex (1,3,5),true,(715141/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[195, 10, 180],⟨areaIndex (2,5,9),true,(169667/500000)⟩⟩, .regular ⟨.polynomial 27,[192, 187, 12],⟨areaIndex (3,4,8),true,(303387/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[190, 188, 8],⟨areaIndex (3,5,8),true,(311083/1000000)⟩⟩, .regular ⟨.polynomial 30,[225, 3, 222, 47, 135],⟨areaIndex (1,2,5),true,(63831/250000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 46, 209, 8, 165],⟨areaIndex (1,2,3),true,(128417/1000000)⟩⟩, .regular ⟨.polynomial 5,[222, 194, 218, 203, 23],⟨areaIndex (0,3,9),true,(38573/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(38573/200000)⟩, ⟨areaIndex (1,2,3),true,(128417/1000000)⟩, ⟨areaIndex (1,2,5),true,(63831/250000)⟩,
   ⟨areaIndex (3,5,8),true,(311083/1000000)⟩, ⟨areaIndex (3,4,8),true,(303387/1000000)⟩, ⟨areaIndex (2,5,9),true,(169667/500000)⟩,
   ⟨areaIndex (1,3,5),true,(715141/1000000)⟩, ⟨areaIndex (1,2,4),true,(333017/1000000)⟩, ⟨areaIndex (0,5,7),false,(312289/500000)⟩,
   ⟨areaIndex (2,3,5),true,(29773/40000)⟩, ⟨areaIndex (1,3,4),true,(713833/1000000)⟩, ⟨areaIndex (2,7,9),true,(2276/15625)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 31,[1, 195, 10, 204, 24],⟨areaIndex (1,3,9),true,(145583/1000000)⟩⟩, .regular ⟨.polynomial 7,[11, 193, 21, 198, 16],⟨areaIndex (1,3,7),true,(35893/200000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 194, 20, 196, 36],⟨areaIndex (2,3,7),true,(176579/1000000)⟩⟩, .regular ⟨.polynomial 8,[229, 7, 222, 209, 173],⟨areaIndex (0,4,8),true,(113761/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[108, 7, 222, 205, 139],⟨areaIndex (0,5,8),true,(169979/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 8, 11, 206, 140],⟨areaIndex (1,5,8),true,(80449/500000)⟩⟩,
   .regular ⟨.polynomial 34,[208, 9, 207, 10, 35],⟨areaIndex (4,5,8),true,(113331/1000000)⟩⟩, .regular ⟨.polynomial 36,[20, 208, 199, 111, 221, 16, 28],⟨areaIndex (0,3,8),true,(44843/250000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 13, 22, 112, 8, 209, 143],⟨areaIndex (0,8,9),true,(1723/12500)⟩⟩, .regular ⟨.polynomial 47,[236, 210, 227, 32, 234, 27, 178],⟨areaIndex (0,2,8),true,(35697/250000)⟩⟩,
   .regular ⟨.polynomial 10,[237, 27, 20, 224, 236, 202, 189],⟨areaIndex (1,7,8),true,(1427/12500)⟩⟩, .regular ⟨.polynomial 11,[234, 23, 20, 225, 115, 203, 189],⟨areaIndex (2,7,8),true,(145193/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(145193/1000000)⟩, ⟨areaIndex (1,7,8),true,(1427/12500)⟩, ⟨areaIndex (0,2,8),true,(35697/250000)⟩,
   ⟨areaIndex (0,8,9),true,(1723/12500)⟩, ⟨areaIndex (0,3,8),true,(44843/250000)⟩, ⟨areaIndex (4,5,8),true,(113331/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(80449/500000)⟩, ⟨areaIndex (0,5,8),true,(169979/1000000)⟩, ⟨areaIndex (0,4,8),true,(113761/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(176579/1000000)⟩, ⟨areaIndex (1,3,7),true,(35893/200000)⟩, ⟨areaIndex (1,3,9),true,(145583/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 48,[235, 200, 231, 23, 234, 203, 36],⟨areaIndex (0,7,9),true,(225939/1000000)⟩⟩, .regular ⟨.polynomial 38,[14, 201, 23, 24, 20, 204, 37],⟨areaIndex (1,7,9),true,(104609/500000)⟩⟩,
   .regular ⟨.polynomial 39,[192, 6, 9],⟨areaIndex (3,5,8),false,(265393/500000)⟩⟩, .regular ⟨.polynomial 14,[11, 229, 32],⟨areaIndex (0,4,7),true,(81037/250000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 230, 28],⟨areaIndex (0,5,7),true,(194031/500000)⟩⟩, .regular ⟨.polynomial 49,[37, 11, 20],⟨areaIndex (1,3,5),true,(143653/200000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 37, 204],⟨areaIndex (1,5,9),true,(52921/125000)⟩⟩, .regular ⟨.polynomial 41,[154, 220, 22],⟨areaIndex (2,3,8),false,(502917/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[222, 221, 13],⟨areaIndex (2,4,5),true,(299331/1000000)⟩⟩, .regular ⟨.polynomial 20,[30],⟨areaIndex (3,4,5),false,(10227/40000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,4),false,(700669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[205, 225, 19, 13, 10, 34, 211],⟨areaIndex (7,8,9),true,(114847/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(114847/1000000)⟩, ⟨areaIndex (2,3,4),false,(700669/1000000)⟩, ⟨areaIndex (3,4,5),false,(10227/40000)⟩,
   ⟨areaIndex (2,4,5),true,(299331/1000000)⟩, ⟨areaIndex (2,3,8),false,(502917/1000000)⟩, ⟨areaIndex (1,5,9),true,(52921/125000)⟩,
   ⟨areaIndex (1,3,5),true,(143653/200000)⟩, ⟨areaIndex (0,5,7),true,(194031/500000)⟩, ⟨areaIndex (0,4,7),true,(81037/250000)⟩,
   ⟨areaIndex (3,5,8),false,(265393/500000)⟩, ⟨areaIndex (1,7,9),true,(104609/500000)⟩, ⟨areaIndex (0,7,9),true,(225939/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[203, 28, 20, 16, 252, 25, 31],⟨areaIndex (1,2,8),true,(149743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[203, 219, 8, 38, 204, 241],⟨areaIndex (0,4,7),false,(571627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[204, 220, 9, 39, 130, 161],⟨areaIndex (2,5,7),false,(613197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 44, 241, 23, 254, 37, 25],⟨areaIndex (1,3,8),true,(49759/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[36, 40, 242, 23, 252, 9, 14],⟨areaIndex (1,8,9),true,(8691/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[37, 41, 243, 24, 252, 38, 26],⟨areaIndex (2,3,8),true,(17289/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[205, 216, 21, 25, 14, 220, 218],⟨areaIndex (4,7,8),true,(7339/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[200, 34, 25, 3, 242, 235, 36],⟨areaIndex (2,8,9),true,(30979/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[167, 35, 233, 2, 34, 14],⟨areaIndex (1,5,8),true,(80609/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[168, 36, 234, 3, 10, 11],⟨areaIndex (3,4,8),false,(123277/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 3, 226, 231, 253, 26],⟨areaIndex (0,3,7),true,(164717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[193, 223, 226, 232, 38, 28, 221],⟨areaIndex (5,7,8),true,(62729/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(62729/500000)⟩, ⟨areaIndex (0,3,7),true,(164717/1000000)⟩, ⟨areaIndex (3,4,8),false,(123277/250000)⟩,
   ⟨areaIndex (1,5,8),true,(80609/500000)⟩, ⟨areaIndex (2,8,9),true,(30979/200000)⟩, ⟨areaIndex (4,7,8),true,(7339/62500)⟩,
   ⟨areaIndex (2,3,8),true,(17289/62500)⟩, ⟨areaIndex (1,8,9),true,(8691/50000)⟩, ⟨areaIndex (1,3,8),true,(49759/200000)⟩,
   ⟨areaIndex (2,5,7),false,(613197/1000000)⟩, ⟨areaIndex (0,4,7),false,(571627/1000000)⟩, ⟨areaIndex (1,2,8),true,(149743/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[21, 0, 228, 230, 240, 41, 4],⟨areaIndex (2,7,9),true,(29401/200000)⟩⟩, .regular ⟨.polynomial 0,[26, 229],⟨areaIndex (1,3,4),true,(71401/100000)⟩⟩,
   .regular ⟨.polynomial 23,[26, 230],⟨areaIndex (2,3,5),true,(745043/1000000)⟩⟩, .regular ⟨.polynomial 43,[217, 4, 233],⟨areaIndex (0,5,7),false,(31121/50000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 246, 242],⟨areaIndex (1,2,4),true,(335743/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 8, 44],⟨areaIndex (1,3,5),true,(90137/125000)⟩⟩,
   .regular ⟨.polynomial 26,[243, 10, 228],⟨areaIndex (2,5,9),true,(68179/200000)⟩⟩, .regular ⟨.polynomial 27,[240, 235, 12],⟨areaIndex (3,4,8),true,(4741/15625)⟩⟩,
   .regular ⟨.polynomial 28,[238, 236, 8],⟨areaIndex (3,5,8),true,(155729/500000)⟩⟩, .regular ⟨.polynomial 30,[273, 3, 270, 46, 183],⟨areaIndex (1,2,5),true,(51637/200000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 45, 257, 8, 213],⟨areaIndex (1,2,3),true,(129963/1000000)⟩⟩, .regular ⟨.polynomial 31,[0, 242, 9, 251, 24],⟨areaIndex (1,3,9),true,(3663/25000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(3663/25000)⟩, ⟨areaIndex (1,2,3),true,(129963/1000000)⟩, ⟨areaIndex (1,2,5),true,(51637/200000)⟩,
   ⟨areaIndex (3,5,8),true,(155729/500000)⟩, ⟨areaIndex (3,4,8),true,(4741/15625)⟩, ⟨areaIndex (2,5,9),true,(68179/200000)⟩,
   ⟨areaIndex (1,3,5),true,(90137/125000)⟩, ⟨areaIndex (1,2,4),true,(335743/1000000)⟩, ⟨areaIndex (0,5,7),false,(31121/50000)⟩,
   ⟨areaIndex (2,3,5),true,(745043/1000000)⟩, ⟨areaIndex (1,3,4),true,(71401/100000)⟩, ⟨areaIndex (2,7,9),true,(29401/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 7,[10, 240, 20, 245, 14],⟨areaIndex (1,3,7),true,(11349/62500)⟩⟩, .regular ⟨.polynomial 32,[10, 241, 19, 243, 34],⟨areaIndex (2,3,7),true,(2797/15625)⟩⟩,
   .regular ⟨.polynomial 8,[276, 6, 269, 256, 220],⟨areaIndex (0,4,8),true,(56883/500000)⟩⟩, .regular ⟨.polynomial 9,[155, 6, 269, 252, 186],⟨areaIndex (0,5,8),true,(85049/500000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 7, 10, 253, 187],⟨areaIndex (1,5,8),true,(162597/1000000)⟩⟩, .regular ⟨.polynomial 34,[255, 8, 254, 9, 33],⟨areaIndex (4,5,8),true,(14213/125000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 255, 246, 158, 268, 15, 27],⟨areaIndex (0,3,8),true,(7267/40000)⟩⟩, .regular ⟨.polynomial 50,[269, 12, 31, 159, 42, 256, 28],⟨areaIndex (0,8,9),true,(139931/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[283, 257, 274, 31, 281, 26, 225],⟨areaIndex (0,2,8),true,(145199/1000000)⟩⟩, .regular ⟨.polynomial 10,[284, 26, 19, 271, 283, 249, 236],⟨areaIndex (1,7,8),true,(114187/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[281, 22, 19, 272, 162, 250, 236],⟨areaIndex (2,7,8),true,(145377/1000000)⟩⟩, .regular ⟨.polynomial 48,[282, 247, 278, 22, 281, 250, 36],⟨areaIndex (0,7,9),true,(22773/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(22773/100000)⟩, ⟨areaIndex (2,7,8),true,(145377/1000000)⟩, ⟨areaIndex (1,7,8),true,(114187/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(145199/1000000)⟩, ⟨areaIndex (0,8,9),true,(139931/1000000)⟩, ⟨areaIndex (0,3,8),true,(7267/40000)⟩,
   ⟨areaIndex (4,5,8),true,(14213/125000)⟩, ⟨areaIndex (1,5,8),true,(162597/1000000)⟩, ⟨areaIndex (0,5,8),true,(85049/500000)⟩,
   ⟨areaIndex (0,4,8),true,(56883/500000)⟩, ⟨areaIndex (2,3,7),true,(2797/15625)⟩, ⟨areaIndex (1,3,7),true,(11349/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 38,[13, 248, 22, 23, 19, 251, 37],⟨areaIndex (1,7,9),true,(211617/1000000)⟩⟩, .regular ⟨.polynomial 39,[239, 6, 9],⟨areaIndex (3,5,8),false,(132091/250000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 276, 31],⟨areaIndex (0,4,7),true,(32419/100000)⟩⟩, .regular ⟨.polynomial 15,[11, 277, 27],⟨areaIndex (0,5,7),true,(97139/250000)⟩⟩,
   .regular ⟨.polynomial 49,[36, 11, 19],⟨areaIndex (1,3,5),true,(14457/20000)⟩⟩, .regular ⟨.polynomial 40,[12, 36, 251],⟨areaIndex (1,5,9),true,(429417/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[201, 267, 21],⟨areaIndex (2,3,8),false,(251271/500000)⟩⟩, .regular ⟨.polynomial 42,[269, 268, 13],⟨areaIndex (2,4,5),true,(37463/125000)⟩⟩,
   .regular ⟨.polynomial 20,[29],⟨areaIndex (3,4,5),false,(254957/1000000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,4),false,(87537/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[252, 272, 19, 13, 10, 33, 258],⟨areaIndex (7,8,9),true,(115227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[250, 27, 20, 16, 299, 24, 30],⟨areaIndex (1,2,8),true,(75609/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(75609/500000)⟩, ⟨areaIndex (7,8,9),true,(115227/1000000)⟩, ⟨areaIndex (2,3,4),false,(87537/125000)⟩,
   ⟨areaIndex (3,4,5),false,(254957/1000000)⟩, ⟨areaIndex (2,4,5),true,(37463/125000)⟩, ⟨areaIndex (2,3,8),false,(251271/500000)⟩,
   ⟨areaIndex (1,5,9),true,(429417/1000000)⟩, ⟨areaIndex (1,3,5),true,(14457/20000)⟩, ⟨areaIndex (0,5,7),true,(97139/250000)⟩,
   ⟨areaIndex (0,4,7),true,(32419/100000)⟩, ⟨areaIndex (3,5,8),false,(132091/250000)⟩, ⟨areaIndex (1,7,9),true,(211617/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[250, 266, 8, 37, 251, 288],⟨areaIndex (0,4,7),false,(113873/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[251, 267, 9, 38, 177, 208],⟨areaIndex (2,5,7),false,(610973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 43, 288, 23, 301, 36, 25],⟨areaIndex (1,3,8),true,(249633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[35, 39, 289, 23, 299, 9, 14],⟨areaIndex (1,8,9),true,(87841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[36, 40, 290, 24, 299, 37, 26],⟨areaIndex (2,3,8),true,(278701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[252, 263, 21, 25, 14, 267, 265],⟨areaIndex (4,7,8),true,(29357/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[247, 33, 25, 3, 289, 282, 35],⟨areaIndex (2,8,9),true,(155497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[214, 34, 280, 2, 33, 14],⟨areaIndex (1,5,8),true,(162777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[215, 35, 281, 3, 10, 11],⟨areaIndex (3,4,8),false,(7682/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 3, 273, 278, 300, 26],⟨areaIndex (0,3,7),true,(82821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[240, 270, 273, 279, 37, 28, 268],⟨areaIndex (5,7,8),true,(3139/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[21, 0, 275, 277, 287, 40, 4],⟨areaIndex (2,7,9),true,(147633/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(147633/1000000)⟩, ⟨areaIndex (5,7,8),true,(3139/25000)⟩, ⟨areaIndex (0,3,7),true,(82821/500000)⟩,
   ⟨areaIndex (3,4,8),false,(7682/15625)⟩, ⟨areaIndex (1,5,8),true,(162777/1000000)⟩, ⟨areaIndex (2,8,9),true,(155497/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(29357/250000)⟩, ⟨areaIndex (2,3,8),true,(278701/1000000)⟩, ⟨areaIndex (1,8,9),true,(87841/500000)⟩,
   ⟨areaIndex (1,3,8),true,(249633/1000000)⟩, ⟨areaIndex (2,5,7),false,(610973/1000000)⟩, ⟨areaIndex (0,4,7),false,(113873/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 0,[26, 276],⟨areaIndex (1,3,4),true,(714037/1000000)⟩⟩, .regular ⟨.polynomial 23,[26, 277],⟨areaIndex (2,3,5),true,(745227/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[264, 4, 280],⟨areaIndex (0,5,7),false,(124299/200000)⟩⟩, .regular ⟨.polynomial 24,[15, 293, 289],⟨areaIndex (1,2,4),true,(168609/500000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 8, 43],⟨areaIndex (1,3,5),true,(180967/250000)⟩⟩, .regular ⟨.polynomial 26,[290, 10, 275],⟨areaIndex (2,5,9),true,(341497/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[287, 282, 12],⟨areaIndex (3,4,8),true,(75857/250000)⟩⟩, .regular ⟨.polynomial 28,[285, 283, 8],⟨areaIndex (3,5,8),true,(7789/25000)⟩⟩,
   .regular ⟨.polynomial 30,[320, 3, 317, 45, 230],⟨areaIndex (1,2,5),true,(259497/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 45, 304, 8, 260],⟨areaIndex (1,2,3),true,(26113/200000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 289, 9, 298, 24],⟨areaIndex (1,3,9),true,(73421/500000)⟩⟩, .regular ⟨.polynomial 7,[10, 287, 20, 292, 14],⟨areaIndex (1,3,7),true,(182287/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(182287/1000000)⟩, ⟨areaIndex (1,3,9),true,(73421/500000)⟩, ⟨areaIndex (1,2,3),true,(26113/200000)⟩,
   ⟨areaIndex (1,2,5),true,(259497/1000000)⟩, ⟨areaIndex (3,5,8),true,(7789/25000)⟩, ⟨areaIndex (3,4,8),true,(75857/250000)⟩,
   ⟨areaIndex (2,5,9),true,(341497/1000000)⟩, ⟨areaIndex (1,3,5),true,(180967/250000)⟩, ⟨areaIndex (1,2,4),true,(168609/500000)⟩,
   ⟨areaIndex (0,5,7),false,(124299/200000)⟩, ⟨areaIndex (2,3,5),true,(745227/1000000)⟩, ⟨areaIndex (1,3,4),true,(714037/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 32,[10, 288, 19, 290, 34],⟨areaIndex (2,3,7),true,(90113/500000)⟩⟩, .regular ⟨.polynomial 8,[323, 6, 316, 303, 267],⟨areaIndex (0,4,8),true,(113767/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[202, 6, 316, 299, 233],⟨areaIndex (0,5,8),true,(170131/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 7, 10, 300, 234],⟨areaIndex (1,5,8),true,(163361/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[302, 8, 301, 9, 33],⟨areaIndex (4,5,8),true,(113809/1000000)⟩⟩, .regular ⟨.polynomial 36,[19, 302, 293, 205, 315, 15, 27],⟨areaIndex (0,3,8),true,(36501/200000)⟩⟩,
   .regular ⟨.polynomial 50,[316, 12, 31, 206, 42, 303, 28],⟨areaIndex (0,8,9),true,(17623/125000)⟩⟩, .regular ⟨.polynomial 10,[330, 25, 18, 317, 329, 295, 282],⟨areaIndex (1,7,8),true,(11419/100000)⟩⟩,
   .regular ⟨.polynomial 11,[327, 21, 18, 318, 208, 296, 282],⟨areaIndex (2,7,8),true,(72713/500000)⟩⟩, .regular ⟨.polynomial 38,[11, 293, 20, 21, 17, 296, 35],⟨areaIndex (1,7,9),true,(212651/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[284, 4, 7],⟨areaIndex (3,5,8),false,(527501/1000000)⟩⟩, .regular ⟨.polynomial 14,[9, 321, 29],⟨areaIndex (0,4,7),true,(64839/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(64839/200000)⟩, ⟨areaIndex (3,5,8),false,(527501/1000000)⟩, ⟨areaIndex (1,7,9),true,(212651/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(72713/500000)⟩, ⟨areaIndex (1,7,8),true,(11419/100000)⟩, ⟨areaIndex (0,8,9),true,(17623/125000)⟩,
   ⟨areaIndex (0,3,8),true,(36501/200000)⟩, ⟨areaIndex (4,5,8),true,(113809/1000000)⟩, ⟨areaIndex (1,5,8),true,(163361/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(170131/1000000)⟩, ⟨areaIndex (0,4,8),true,(113767/1000000)⟩, ⟨areaIndex (2,3,7),true,(90113/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 15,[9, 322, 25],⟨areaIndex (0,5,7),true,(388691/1000000)⟩⟩, .regular ⟨.polynomial 49,[34, 9, 17],⟨areaIndex (1,3,5),true,(362277/500000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 34, 296],⟨areaIndex (1,5,9),true,(432043/1000000)⟩⟩, .regular ⟨.polynomial 41,[246, 312, 19],⟨areaIndex (2,3,8),false,(12561/25000)⟩⟩,
   .regular ⟨.polynomial 42,[314, 313, 11],⟨areaIndex (2,4,5),true,(299809/1000000)⟩⟩, .regular ⟨.polynomial 20,[27],⟨areaIndex (3,4,5),false,(254773/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,4),false,(700191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[294, 24, 17, 13, 343, 21, 27],⟨areaIndex (1,2,8),true,(37967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[294, 310, 7, 34, 295, 332],⟨areaIndex (0,4,7),false,(113679/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[295, 311, 8, 35, 221, 252],⟨areaIndex (2,5,7),false,(30501/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 40, 332, 20, 345, 33, 22],⟨areaIndex (1,3,8),true,(49989/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[32, 36, 333, 20, 343, 8, 13],⟨areaIndex (1,8,9),true,(176487/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(176487/1000000)⟩, ⟨areaIndex (1,3,8),true,(49989/200000)⟩, ⟨areaIndex (2,5,7),false,(30501/50000)⟩,
   ⟨areaIndex (0,4,7),false,(113679/200000)⟩, ⟨areaIndex (1,2,8),true,(37967/250000)⟩, ⟨areaIndex (2,3,4),false,(700191/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(254773/1000000)⟩, ⟨areaIndex (2,4,5),true,(299809/1000000)⟩, ⟨areaIndex (2,3,8),false,(12561/25000)⟩,
   ⟨areaIndex (1,5,9),true,(432043/1000000)⟩, ⟨areaIndex (1,3,5),true,(362277/500000)⟩, ⟨areaIndex (0,5,7),true,(388691/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[33, 37, 334, 21, 343, 34, 23],⟨areaIndex (2,3,8),true,(279679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[296, 307, 18, 22, 13, 311, 309],⟨areaIndex (4,7,8),true,(117429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[292, 31, 328, 3, 350, 305, 304],⟨areaIndex (0,2,8),false,(513409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[292, 31, 23, 4, 334, 327, 33],⟨areaIndex (2,8,9),true,(155727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[259, 32, 325, 3, 31, 14],⟨areaIndex (1,5,8),true,(163431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[260, 33, 326, 4, 10, 11],⟨areaIndex (3,4,8),false,(491049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 4, 318, 323, 345, 24],⟨areaIndex (0,3,7),true,(166001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[1, 5, 319, 324, 42, 8],⟨areaIndex (1,3,7),true,(182569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[286, 316, 319, 325, 36, 27, 314],⟨areaIndex (5,7,8),true,(31397/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[22, 0, 321, 323, 333, 39, 5],⟨areaIndex (2,7,9),true,(147869/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[26, 322],⟨areaIndex (1,3,4),true,(17851/25000)⟩⟩, .regular ⟨.polynomial 23,[26, 323],⟨areaIndex (2,3,5),true,(186319/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(186319/250000)⟩, ⟨areaIndex (1,3,4),true,(17851/25000)⟩, ⟨areaIndex (2,7,9),true,(147869/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(31397/250000)⟩, ⟨areaIndex (1,3,7),true,(182569/1000000)⟩, ⟨areaIndex (0,3,7),true,(166001/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(491049/1000000)⟩, ⟨areaIndex (1,5,8),true,(163431/1000000)⟩, ⟨areaIndex (2,8,9),true,(155727/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(513409/1000000)⟩, ⟨areaIndex (4,7,8),true,(117429/1000000)⟩, ⟨areaIndex (2,3,8),true,(279679/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 43,[310, 5, 326],⟨areaIndex (0,5,7),false,(38821/62500)⟩⟩, .regular ⟨.polynomial 51,[35, 347, 11],⟨areaIndex (0,4,7),true,(81049/250000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 340, 336],⟨areaIndex (1,2,4),true,(84467/250000)⟩⟩, .regular ⟨.polynomial 46,[16, 10, 43],⟨areaIndex (1,3,5),true,(90617/125000)⟩⟩,
   .regular ⟨.polynomial 26,[337, 12, 322],⟨areaIndex (2,5,9),true,(341727/1000000)⟩⟩, .regular ⟨.polynomial 27,[334, 329, 15],⟨areaIndex (3,4,8),true,(303429/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[332, 330, 9],⟨areaIndex (3,5,8),true,(77897/250000)⟩⟩, .regular ⟨.polynomial 30,[367, 3, 364, 45, 277],⟨areaIndex (1,2,5),true,(52001/200000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 45, 351, 9, 307],⟨areaIndex (1,2,3),true,(26159/200000)⟩⟩, .regular ⟨.polynomial 31,[0, 336, 10, 345, 26],⟨areaIndex (1,3,9),true,(36739/250000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 334, 21, 336, 35],⟨areaIndex (2,3,7),true,(90351/500000)⟩⟩, .regular ⟨.polynomial 9,[247, 4, 361, 344, 278],⟨areaIndex (0,5,8),true,(8507/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(8507/50000)⟩, ⟨areaIndex (2,3,7),true,(90351/500000)⟩, ⟨areaIndex (1,3,9),true,(36739/250000)⟩,
   ⟨areaIndex (1,2,3),true,(26159/200000)⟩, ⟨areaIndex (1,2,5),true,(52001/200000)⟩, ⟨areaIndex (3,5,8),true,(77897/250000)⟩,
   ⟨areaIndex (3,4,8),true,(303429/1000000)⟩, ⟨areaIndex (2,5,9),true,(341727/1000000)⟩, ⟨areaIndex (1,3,5),true,(90617/125000)⟩,
   ⟨areaIndex (1,2,4),true,(84467/250000)⟩, ⟨areaIndex (0,4,7),true,(81049/250000)⟩, ⟨areaIndex (0,5,7),false,(38821/62500)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 33,[4, 5, 8, 345, 279],⟨areaIndex (1,5,8),true,(163653/1000000)⟩⟩, .regular ⟨.polynomial 34,[347, 6, 346, 7, 33],⟨areaIndex (4,5,8),true,(113837/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 347, 338, 250, 360, 14, 28],⟨areaIndex (0,3,8),true,(182853/1000000)⟩⟩, .regular ⟨.polynomial 10,[374, 25, 16, 361, 373, 339, 326],⟨areaIndex (1,7,8),true,(114191/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[371, 19, 16, 362, 252, 340, 326],⟨areaIndex (2,7,8),true,(145439/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 337, 18, 19, 14, 340, 34],⟨areaIndex (1,7,9),true,(213041/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[27, 3, 38],⟨areaIndex (0,2,3),false,(208249/250000)⟩⟩, .regular ⟨.polynomial 39,[329, 4, 7],⟨areaIndex (3,5,8),false,(65893/125000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 366, 23],⟨areaIndex (0,5,7),true,(48591/125000)⟩⟩, .regular ⟨.polynomial 53,[323, 359, 15],⟨areaIndex (1,3,8),false,(472201/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[35, 9, 15],⟨areaIndex (1,3,5),true,(362593/500000)⟩⟩, .regular ⟨.polynomial 54,[361, 7, 33],⟨areaIndex (1,4,7),true,(16231/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(16231/50000)⟩, ⟨areaIndex (1,3,5),true,(362593/500000)⟩, ⟨areaIndex (1,3,8),false,(472201/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(48591/125000)⟩, ⟨areaIndex (3,5,8),false,(65893/125000)⟩, ⟨areaIndex (0,2,3),false,(208249/250000)⟩,
   ⟨areaIndex (1,7,9),true,(213041/1000000)⟩, ⟨areaIndex (2,7,8),true,(145439/1000000)⟩, ⟨areaIndex (1,7,8),true,(114191/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(182853/1000000)⟩, ⟨areaIndex (4,5,8),true,(113837/1000000)⟩, ⟨areaIndex (1,5,8),true,(163653/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 40,[11, 36, 342],⟨areaIndex (1,5,9),true,(21657/50000)⟩⟩, .regular ⟨.polynomial 41,[292, 358, 18],⟨areaIndex (2,3,8),false,(125603/250000)⟩⟩,
   .regular ⟨.polynomial 42,[360, 359, 12],⟨areaIndex (2,4,5),true,(299837/1000000)⟩⟩, .regular ⟨.polynomial 20,[27],⟨areaIndex (3,4,5),false,(63681/250000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,4),false,(700163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[340, 23, 63, 14, 389, 20, 26],⟨areaIndex (1,2,8),true,(30429/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[340, 356, 9, 35, 341, 378],⟨areaIndex (0,4,7),false,(568019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[341, 357, 10, 36, 267, 298],⟨areaIndex (2,5,7),false,(12193/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 42, 378, 66, 391, 33, 36],⟨areaIndex (1,3,8),true,(125033/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[32, 36, 379, 21, 389, 8, 15],⟨areaIndex (1,8,9),true,(176809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[33, 37, 380, 22, 389, 34, 23],⟨areaIndex (2,3,8),true,(35007/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[337, 364, 11, 39, 337],⟨areaIndex (1,3,7),false,(45101/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(45101/100000)⟩, ⟨areaIndex (2,3,8),true,(35007/125000)⟩, ⟨areaIndex (1,8,9),true,(176809/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(125033/500000)⟩, ⟨areaIndex (2,5,7),false,(12193/20000)⟩, ⟨areaIndex (0,4,7),false,(568019/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(30429/200000)⟩, ⟨areaIndex (2,3,4),false,(700163/1000000)⟩, ⟨areaIndex (3,4,5),false,(63681/250000)⟩,
   ⟨areaIndex (2,4,5),true,(299837/1000000)⟩, ⟨areaIndex (2,3,8),false,(125603/250000)⟩, ⟨areaIndex (1,5,9),true,(21657/50000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[338, 30, 374, 3, 396, 17, 350],⟨areaIndex (0,2,8),false,(2567/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[339, 31, 375, 4, 396, 348],⟨areaIndex (0,3,8),false,(198999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,9, true⟩,[340, 32, 376, 5, 394, 347, 346],⟨areaIndex (0,8,9),false,(106049/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[341, 33, 377, 6, 345, 344],⟨areaIndex (1,2,8),false,(99217/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,9, true⟩,[342, 34, 378, 7, 340, 339],⟨areaIndex (1,8,9),false,(557569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[342, 34, 28, 8, 384, 377, 36],⟨areaIndex (2,8,9),true,(31163/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[309, 35, 375, 7, 34, 19],⟨areaIndex (1,5,8),true,(81839/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[310, 36, 376, 8, 14, 15],⟨areaIndex (3,4,8),false,(490833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 54, 368, 373, 395, 29],⟨areaIndex (0,3,7),true,(8307/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[335, 365, 368, 374, 38, 31, 363],⟨areaIndex (5,7,8),true,(25119/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[26, 0, 370, 372, 382, 41, 4],⟨areaIndex (2,7,9),true,(73981/500000)⟩⟩, .regular ⟨.polynomial 0,[31, 371],⟨areaIndex (1,3,4),true,(714041/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(714041/1000000)⟩, ⟨areaIndex (2,7,9),true,(73981/500000)⟩, ⟨areaIndex (5,7,8),true,(25119/200000)⟩,
   ⟨areaIndex (0,3,7),true,(8307/50000)⟩, ⟨areaIndex (3,4,8),false,(490833/1000000)⟩, ⟨areaIndex (1,5,8),true,(81839/500000)⟩,
   ⟨areaIndex (2,8,9),true,(31163/200000)⟩, ⟨areaIndex (1,8,9),false,(557569/1000000)⟩, ⟨areaIndex (1,2,8),false,(99217/200000)⟩,
   ⟨areaIndex (0,8,9),false,(106049/200000)⟩, ⟨areaIndex (0,3,8),false,(198999/500000)⟩, ⟨areaIndex (0,2,8),false,(2567/5000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 23,[31, 372],⟨areaIndex (2,3,5),true,(745289/1000000)⟩⟩, .regular ⟨.polynomial 43,[359, 4, 375],⟨areaIndex (0,5,7),false,(620997/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[20, 388, 384],⟨areaIndex (1,2,4),true,(67629/200000)⟩⟩, .regular ⟨.polynomial 46,[18, 8, 44],⟨areaIndex (1,3,5),true,(181333/250000)⟩⟩,
   .regular ⟨.polynomial 26,[385, 10, 370],⟨areaIndex (2,5,9),true,(68363/200000)⟩⟩, .regular ⟨.polynomial 28,[379, 377, 7],⟨areaIndex (3,5,8),true,(62319/200000)⟩⟩,
   .regular ⟨.polynomial 30,[414, 2, 411, 45, 324],⟨areaIndex (1,2,5),true,(52039/200000)⟩⟩, .regular ⟨.polynomial 3,[4, 45, 398, 7, 354],⟨areaIndex (1,2,3),true,(32721/250000)⟩⟩,
   .regular ⟨.polynomial 5,[411, 383, 407, 392, 27],⟨areaIndex (0,3,9),true,(967/5000)⟩⟩, .regular ⟨.polynomial 31,[1, 384, 9, 393, 28],⟨areaIndex (1,3,9),true,(146997/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 382, 25, 387, 14],⟨areaIndex (1,3,7),true,(182673/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 383, 24, 385, 39],⟨areaIndex (2,3,7),true,(180893/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(180893/1000000)⟩, ⟨areaIndex (1,3,7),true,(182673/1000000)⟩, ⟨areaIndex (1,3,9),true,(146997/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(967/5000)⟩, ⟨areaIndex (1,2,3),true,(32721/250000)⟩, ⟨areaIndex (1,2,5),true,(52039/200000)⟩,
   ⟨areaIndex (3,5,8),true,(62319/200000)⟩, ⟨areaIndex (2,5,9),true,(68363/200000)⟩, ⟨areaIndex (1,3,5),true,(181333/250000)⟩,
   ⟨areaIndex (1,2,4),true,(67629/200000)⟩, ⟨areaIndex (0,5,7),false,(620997/1000000)⟩, ⟨areaIndex (2,3,5),true,(745289/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 9,[296, 6, 410, 393, 327],⟨areaIndex (0,5,8),true,(85071/500000)⟩⟩, .regular ⟨.polynomial 33,[6, 7, 9, 394, 328],⟨areaIndex (1,5,8),true,(163761/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[396, 8, 395, 56, 36],⟨areaIndex (4,5,8),true,(22769/200000)⟩⟩, .regular ⟨.polynomial 36,[18, 396, 387, 299, 409, 14, 31],⟨areaIndex (0,3,8),true,(182987/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[419, 18, 15, 410, 300, 388, 374],⟨areaIndex (2,7,8),true,(145443/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 385, 17, 18, 14, 388, 36],⟨areaIndex (1,7,9),true,(106597/500000)⟩⟩,
   .regular ⟨.polynomial 52,[29, 2, 40],⟨areaIndex (0,2,3),false,(33313/40000)⟩⟩, .regular ⟨.polynomial 39,[377, 3, 6],⟨areaIndex (3,5,8),false,(16469/31250)⟩⟩,
   .regular ⟨.polynomial 15,[7, 414, 22],⟨areaIndex (0,5,7),true,(388737/1000000)⟩⟩, .regular ⟨.polynomial 49,[36, 7, 15],⟨areaIndex (1,3,5),true,(362711/500000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 36, 388],⟨areaIndex (1,5,9),true,(43357/100000)⟩⟩, .regular ⟨.polynomial 41,[338, 404, 17],⟨areaIndex (2,3,8),false,(100481/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(100481/200000)⟩, ⟨areaIndex (1,5,9),true,(43357/100000)⟩, ⟨areaIndex (1,3,5),true,(362711/500000)⟩,
   ⟨areaIndex (0,5,7),true,(388737/1000000)⟩, ⟨areaIndex (3,5,8),false,(16469/31250)⟩, ⟨areaIndex (0,2,3),false,(33313/40000)⟩,
   ⟨areaIndex (1,7,9),true,(106597/500000)⟩, ⟨areaIndex (2,7,8),true,(145443/1000000)⟩, ⟨areaIndex (0,3,8),true,(182987/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(22769/200000)⟩, ⟨areaIndex (1,5,8),true,(163761/1000000)⟩, ⟨areaIndex (0,5,8),true,(85071/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 42,[406, 405, 9],⟨areaIndex (2,4,5),true,(59969/200000)⟩⟩, .regular ⟨.polynomial 55,[25],⟨areaIndex (0,1,4),false,(285959/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[25],⟨areaIndex (3,4,5),false,(254711/1000000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,4),false,(140031/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[387, 70, 110, 12, 436, 20, 25],⟨areaIndex (1,2,8),true,(76129/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[387, 403, 8, 32, 388, 425],⟨areaIndex (0,4,7),false,(567873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[388, 404, 9, 33, 314, 345],⟨areaIndex (2,5,7),false,(609507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 89, 425, 113, 438, 31, 20],⟨areaIndex (1,3,8),true,(250113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[30, 34, 426, 19, 436, 9, 14],⟨areaIndex (1,8,9),true,(88467/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[31, 35, 427, 20, 436, 32, 21],⟨areaIndex (2,3,8),true,(70051/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[384, 76, 420, 2, 442, 15, 396],⟨areaIndex (0,2,8),false,(256691/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[384, 29, 21, 3, 426, 419, 30],⟨areaIndex (2,8,9),true,(155849/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(155849/1000000)⟩, ⟨areaIndex (0,2,8),false,(256691/500000)⟩, ⟨areaIndex (2,3,8),true,(70051/250000)⟩,
   ⟨areaIndex (1,8,9),true,(88467/500000)⟩, ⟨areaIndex (1,3,8),true,(250113/1000000)⟩, ⟨areaIndex (2,5,7),false,(609507/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(567873/1000000)⟩, ⟨areaIndex (1,2,8),true,(76129/500000)⟩, ⟨areaIndex (2,3,4),false,(140031/200000)⟩,
   ⟨areaIndex (3,4,5),false,(254711/1000000)⟩, ⟨areaIndex (0,1,4),false,(285959/1000000)⟩, ⟨areaIndex (2,4,5),true,(59969/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[351, 30, 417, 2, 29, 14],⟨areaIndex (1,5,8),true,(16377/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[352, 31, 418, 3, 9, 10],⟨areaIndex (3,4,8),false,(490751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 96, 410, 415, 437, 22],⟨areaIndex (0,3,7),true,(166193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[1, 97, 411, 416, 39, 7],⟨areaIndex (1,3,7),true,(22839/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[378, 408, 411, 417, 34, 25, 406],⟨areaIndex (5,7,8),true,(125597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[21, 0, 413, 415, 425, 36, 5],⟨areaIndex (2,7,9),true,(73999/500000)⟩⟩,
   .regular ⟨.polynomial 23,[25, 414],⟨areaIndex (2,3,5),true,(745293/1000000)⟩⟩, .regular ⟨.polynomial 43,[401, 4, 417],⟨areaIndex (0,5,7),false,(38809/62500)⟩⟩,
   .regular ⟨.polynomial 56,[31, 438, 3],⟨areaIndex (0,5,7),true,(388739/1000000)⟩⟩, .regular ⟨.polynomial 24,[16, 431, 427],⟨areaIndex (1,2,4),true,(169129/500000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 9, 40],⟨areaIndex (1,3,5),true,(362739/500000)⟩⟩, .regular ⟨.polynomial 26,[428, 11, 413],⟨areaIndex (2,5,9),true,(341849/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(341849/1000000)⟩, ⟨areaIndex (1,3,5),true,(362739/500000)⟩, ⟨areaIndex (1,2,4),true,(169129/500000)⟩,
   ⟨areaIndex (0,5,7),true,(388739/1000000)⟩, ⟨areaIndex (0,5,7),false,(38809/62500)⟩, ⟨areaIndex (2,3,5),true,(745293/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(73999/500000)⟩, ⟨areaIndex (5,7,8),true,(125597/1000000)⟩, ⟨areaIndex (1,3,7),true,(22839/125000)⟩,
   ⟨areaIndex (0,3,7),true,(166193/1000000)⟩, ⟨areaIndex (3,4,8),false,(490751/1000000)⟩, ⟨areaIndex (1,5,8),true,(16377/100000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 28,[422, 420, 7],⟨areaIndex (3,5,8),true,(311597/1000000)⟩⟩, .regular ⟨.polynomial 57,[367, 405, 455, 40, 448],⟨areaIndex (0,1,9),false,(356589/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[458, 3, 455, 42, 368],⟨areaIndex (1,2,5),true,(130133/500000)⟩⟩, .regular ⟨.polynomial 3,[5, 41, 442, 51, 398],⟨areaIndex (1,2,3),true,(130919/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 427, 52, 436, 24],⟨areaIndex (1,3,9),true,(147013/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 425, 19, 427, 33],⟨areaIndex (2,3,7),true,(180967/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 5, 7, 435, 369],⟨areaIndex (1,5,8),true,(163801/1000000)⟩⟩, .regular ⟨.polynomial 34,[437, 6, 436, 97, 31],⟨areaIndex (4,5,8),true,(113847/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 437, 428, 340, 450, 13, 25],⟨areaIndex (0,3,8),true,(91519/500000)⟩⟩, .regular ⟨.polynomial 47,[464, 438, 455, 28, 462, 23, 406],⟨areaIndex (0,2,8),true,(73649/500000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 426, 10, 435, 442, 428, 375],⟨areaIndex (2,4,7),true,(139433/1000000)⟩⟩, .regular ⟨.polynomial 11,[462, 18, 16, 453, 343, 431, 417],⟨areaIndex (2,7,8),true,(36361/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(36361/250000)⟩, ⟨areaIndex (2,4,7),true,(139433/1000000)⟩, ⟨areaIndex (0,2,8),true,(73649/500000)⟩,
   ⟨areaIndex (0,3,8),true,(91519/500000)⟩, ⟨areaIndex (4,5,8),true,(113847/1000000)⟩, ⟨areaIndex (1,5,8),true,(163801/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(180967/1000000)⟩, ⟨areaIndex (1,3,9),true,(147013/1000000)⟩, ⟨areaIndex (1,2,3),true,(130919/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(130133/500000)⟩, ⟨areaIndex (0,1,9),false,(356589/1000000)⟩, ⟨areaIndex (3,5,8),true,(311597/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 38,[8, 428, 60, 18, 14, 431, 32],⟨areaIndex (1,7,9),true,(53313/250000)⟩⟩, .regular ⟨.polynomial 12,[439, 19, 36, 432, 18, 429, 33],⟨areaIndex (5,7,9),true,(158481/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[27, 5, 38],⟨areaIndex (0,2,3),false,(832749/1000000)⟩⟩, .regular ⟨.polynomial 58,[462, 421, 36],⟨areaIndex (0,4,5),false,(27553/62500)⟩⟩,
   .regular ⟨.polynomial 39,[422, 7, 51],⟨areaIndex (3,5,8),false,(526957/1000000)⟩⟩, .regular ⟨.polynomial 49,[33, 10, 16],⟨areaIndex (1,3,5),true,(725511/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 33, 432],⟨areaIndex (1,5,9),true,(86747/200000)⟩⟩, .regular ⟨.polynomial 41,[382, 448, 18],⟨areaIndex (2,3,8),false,(502403/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[450, 449, 12],⟨areaIndex (2,4,5),true,(299847/1000000)⟩⟩, .regular ⟨.polynomial 16,[443, 440, 7],⟨areaIndex (3,5,9),true,(344481/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[1],⟨areaIndex (2,4,9),false,(700153/1000000)⟩⟩, .regular ⟨.polynomial 20,[28],⟨areaIndex (3,4,5),false,(254707/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(254707/1000000)⟩, ⟨areaIndex (2,4,9),false,(700153/1000000)⟩, ⟨areaIndex (3,5,9),true,(344481/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(299847/1000000)⟩, ⟨areaIndex (2,3,8),false,(502403/1000000)⟩, ⟨areaIndex (1,5,9),true,(86747/200000)⟩,
   ⟨areaIndex (1,3,5),true,(725511/1000000)⟩, ⟨areaIndex (3,5,8),false,(526957/1000000)⟩, ⟨areaIndex (0,4,5),false,(27553/62500)⟩,
   ⟨areaIndex (0,2,3),false,(832749/1000000)⟩, ⟨areaIndex (5,7,9),true,(158481/1000000)⟩, ⟨areaIndex (1,7,9),true,(53313/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 21,[3],⟨areaIndex (2,3,4),false,(700153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[432, 450, 119, 34, 391, 47],⟨areaIndex (0,1,7),false,(33461/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[433, 116, 156, 17, 482, 22, 28],⟨areaIndex (1,2,8),true,(152303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[433, 449, 30, 36, 434, 471],⟨areaIndex (0,4,7),false,(567817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[434, 450, 31, 37, 360, 391],⟨areaIndex (2,5,7),false,(152363/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[435, 28, 64, 20, 13, 5],⟨areaIndex (4,5,8),false,(9787/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[2, 136, 472, 160, 485, 78, 38],⟨areaIndex (1,3,8),true,(25013/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[35, 38, 473, 66, 483, 12, 18],⟨areaIndex (1,8,9),true,(88491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[36, 39, 474, 67, 483, 37, 26],⟨areaIndex (2,3,8),true,(140131/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, true⟩,[431, 458, 105, 41, 435, 8],⟨areaIndex (2,3,7),false,(437837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[432, 124, 468, 3, 490, 19, 444],⟨areaIndex (0,2,8),false,(256687/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[432, 34, 28, 4, 474, 467, 35],⟨areaIndex (2,8,9),true,(77931/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(77931/500000)⟩, ⟨areaIndex (0,2,8),false,(256687/500000)⟩, ⟨areaIndex (2,3,7),false,(437837/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(140131/500000)⟩, ⟨areaIndex (1,8,9),true,(88491/500000)⟩, ⟨areaIndex (1,3,8),true,(25013/100000)⟩,
   ⟨areaIndex (4,5,8),false,(9787/31250)⟩, ⟨areaIndex (2,5,7),false,(152363/250000)⟩, ⟨areaIndex (0,4,7),false,(567817/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(152303/1000000)⟩, ⟨areaIndex (0,1,7),false,(33461/125000)⟩, ⟨areaIndex (2,3,4),false,(700153/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,9, true⟩,[11, 461, 25, 30, 484, 441, 440],⟨areaIndex (0,7,9),false,(732357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[12, 462, 26, 31, 439, 438],⟨areaIndex (1,2,7),false,(656517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,9, true⟩,[13, 463, 27, 32, 477, 434, 433],⟨areaIndex (1,7,9),false,(72039/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[402, 38, 468, 6, 36, 21],⟨areaIndex (1,5,8),true,(40951/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[403, 39, 469, 7, 15, 16],⟨areaIndex (3,4,8),false,(3067/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[404, 40, 470, 8, 432, 406],⟨areaIndex (3,8,9),false,(146667/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[1, 148, 462, 467, 489, 33],⟨areaIndex (0,3,7),true,(166213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[2, 149, 463, 468, 91, 12],⟨areaIndex (1,3,7),true,(182727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[3, 150, 464, 469, 20, 14],⟨areaIndex (4,5,7),false,(239837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[431, 461, 464, 470, 50, 24, 45],⟨areaIndex (2,5,7),true,(366209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[432, 462, 465, 471, 45, 38, 460],⟨areaIndex (5,7,8),true,(62799/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[30, 0, 467, 469, 52, 14],⟨areaIndex (2,3,7),true,(36199/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(36199/200000)⟩, ⟨areaIndex (5,7,8),true,(62799/500000)⟩, ⟨areaIndex (2,5,7),true,(366209/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(239837/1000000)⟩, ⟨areaIndex (1,3,7),true,(182727/1000000)⟩, ⟨areaIndex (0,3,7),true,(166213/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(146667/250000)⟩, ⟨areaIndex (3,4,8),false,(3067/6250)⟩, ⟨areaIndex (1,5,8),true,(40951/250000)⟩,
   ⟨areaIndex (1,7,9),false,(72039/100000)⟩, ⟨areaIndex (1,2,7),false,(656517/1000000)⟩, ⟨areaIndex (0,7,9),false,(732357/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,8), 7,2,4, false⟩,[31, 1, 468, 470, 23, 27, 478],⟨areaIndex (2,4,7),false,(383689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[32, 2, 469, 471, 481, 49, 13],⟨areaIndex (2,7,9),true,(37003/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,5,9, true⟩,[33, 3, 470, 472, 415, 464],⟨areaIndex (5,7,9),false,(492889/1000000)⟩⟩, .regular ⟨.polynomial 23,[39, 471],⟨areaIndex (2,3,5),true,(372647/500000)⟩⟩,
   .regular ⟨.polynomial 43,[458, 9, 474],⟨areaIndex (0,5,7),false,(155231/250000)⟩⟩, .regular ⟨.polynomial 24,[26, 487, 483],⟨areaIndex (1,2,4),true,(338303/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[23, 14, 53],⟨areaIndex (1,3,5),true,(725531/1000000)⟩⟩, .regular ⟨.polynomial 60,[7, 44, 480],⟨areaIndex (2,3,4),true,(103357/250000)⟩⟩,
   .regular ⟨.polynomial 26,[485, 20, 470],⟨areaIndex (2,5,9),true,(170931/500000)⟩⟩, .regular ⟨.polynomial 28,[479, 477, 10],⟨areaIndex (3,5,8),true,(155799/500000)⟩⟩,
   .regular ⟨.polynomial 30,[514, 3, 511, 54, 424],⟨areaIndex (1,2,5),true,(260293/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 54, 498, 107, 454],⟨areaIndex (1,2,3),true,(32733/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(32733/250000)⟩, ⟨areaIndex (1,2,5),true,(260293/1000000)⟩, ⟨areaIndex (3,5,8),true,(155799/500000)⟩,
   ⟨areaIndex (2,5,9),true,(170931/500000)⟩, ⟨areaIndex (2,3,4),true,(103357/250000)⟩, ⟨areaIndex (1,3,5),true,(725531/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(338303/1000000)⟩, ⟨areaIndex (0,5,7),false,(155231/250000)⟩, ⟨areaIndex (2,3,5),true,(372647/500000)⟩,
   ⟨areaIndex (5,7,9),false,(492889/1000000)⟩, ⟨areaIndex (2,7,9),true,(37003/250000)⟩, ⟨areaIndex (2,4,7),false,(383689/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 61,[4, 3, 492, 39, 423],⟨areaIndex (2,4,9),true,(46643/250000)⟩⟩, .regular ⟨.polynomial 5,[512, 484, 508, 493, 36],⟨areaIndex (0,3,9),true,(193403/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 485, 110, 494, 37],⟨areaIndex (1,3,9),true,(147019/1000000)⟩⟩, .regular ⟨.polynomial 9,[395, 5, 509, 492, 426],⟨areaIndex (0,5,8),true,(170143/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 6, 9, 493, 427],⟨areaIndex (1,5,8),true,(20477/125000)⟩⟩, .regular ⟨.polynomial 62,[44, 43, 8, 491, 428],⟨areaIndex (4,5,9),true,(29787/200000)⟩⟩,
   .regular ⟨.polynomial 63,[44, 56, 9, 57, 498, 2, 429],⟨areaIndex (0,8,9),true,(142379/1000000)⟩⟩, .regular ⟨.polynomial 36,[24, 496, 487, 399, 509, 15, 38],⟨areaIndex (0,3,8),true,(91529/500000)⟩⟩,
   .regular ⟨.polynomial 47,[523, 497, 514, 41, 521, 35, 465],⟨areaIndex (0,2,8),true,(29467/200000)⟩⟩, .regular ⟨.polynomial 44,[434, 20, 12, 494, 501, 487, 17],⟨areaIndex (4,7,9),false,(43871/125000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 486, 13, 495, 502, 488, 435],⟨areaIndex (2,4,7),true,(27887/200000)⟩⟩, .regular ⟨.polynomial 64,[49, 501, 14, 161, 503, 63, 434],⟨areaIndex (4,8,9),true,(80681/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(80681/500000)⟩, ⟨areaIndex (2,4,7),true,(27887/200000)⟩, ⟨areaIndex (4,7,9),false,(43871/125000)⟩,
   ⟨areaIndex (0,2,8),true,(29467/200000)⟩, ⟨areaIndex (0,3,8),true,(91529/500000)⟩, ⟨areaIndex (0,8,9),true,(142379/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(29787/200000)⟩, ⟨areaIndex (1,5,8),true,(20477/125000)⟩, ⟨areaIndex (0,5,8),true,(170143/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(147019/1000000)⟩, ⟨areaIndex (0,3,9),true,(193403/1000000)⟩, ⟨areaIndex (2,4,9),true,(46643/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 48,[523, 488, 519, 22, 522, 491, 47],⟨areaIndex (0,7,9),true,(7153/31250)⟩⟩, .regular ⟨.polynomial 38,[13, 489, 121, 23, 19, 492, 48],⟨areaIndex (1,7,9),true,(8531/40000)⟩⟩,
   .regular ⟨.polynomial 12,[500, 24, 53, 493, 22, 490, 49],⟨areaIndex (5,7,9),true,(39621/250000)⟩⟩, .regular ⟨.polynomial 52,[40, 7, 55],⟨areaIndex (0,2,3),false,(832719/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[523, 482, 52],⟨areaIndex (0,4,5),false,(110211/250000)⟩⟩, .regular ⟨.polynomial 65,[484, 9, 167],⟨areaIndex (0,4,8),false,(171619/500000)⟩⟩,
   .regular ⟨.polynomial 39,[484, 10, 20],⟨areaIndex (0,5,8),false,(385481/1000000)⟩⟩, .regular ⟨.polynomial 39,[485, 11, 15],⟨areaIndex (3,5,8),false,(65867/125000)⟩⟩,
   .regular ⟨.polynomial 66,[210, 13, 8],⟨areaIndex (0,4,9),true,(104377/250000)⟩⟩, .regular ⟨.polynomial 15,[17, 523, 34],⟨areaIndex (0,5,7),true,(388741/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[18, 15, 496],⟨areaIndex (0,5,9),true,(202761/500000)⟩⟩, .regular ⟨.polynomial 68,[131, 480, 59],⟨areaIndex (1,4,5),false,(530837/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(530837/1000000)⟩, ⟨areaIndex (0,5,9),true,(202761/500000)⟩, ⟨areaIndex (0,5,7),true,(388741/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(104377/250000)⟩, ⟨areaIndex (3,5,8),false,(65867/125000)⟩, ⟨areaIndex (0,5,8),false,(385481/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(171619/500000)⟩, ⟨areaIndex (0,4,5),false,(110211/250000)⟩, ⟨areaIndex (0,2,3),false,(832719/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(39621/250000)⟩, ⟨areaIndex (1,7,9),true,(8531/40000)⟩, ⟨areaIndex (0,7,9),true,(7153/31250)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 49,[53, 19, 26],⟨areaIndex (1,3,5),true,(90693/125000)⟩⟩, .regular ⟨.polynomial 69,[519, 53, 13],⟨areaIndex (1,4,9),true,(26959/62500)⟩⟩,
   .regular ⟨.polynomial 70,[21, 166, 39],⟨areaIndex (1,5,7),true,(80721/200000)⟩⟩, .regular ⟨.polynomial 40,[22, 55, 501],⟨areaIndex (1,5,9),true,(216899/500000)⟩⟩,
   .regular ⟨.polynomial 45,[40, 17, 513],⟨areaIndex (2,3,4),true,(41343/100000)⟩⟩, .regular ⟨.polynomial 41,[452, 518, 31],⟨areaIndex (2,3,8),false,(251201/500000)⟩⟩,
   .regular ⟨.polynomial 71,[512, 10, 510],⟨areaIndex (5,7,8),false,(42617/125000)⟩⟩, .regular ⟨.polynomial 16,[513, 510, 16],⟨areaIndex (3,5,9),true,(86121/250000)⟩⟩,
   .regular ⟨.polynomial 20,[40],⟨areaIndex (3,4,5),false,(127353/500000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(58657/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[504, 524, 224, 25, 21, 44, 510],⟨areaIndex (7,8,9),true,(115493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[502, 185, 225, 27, 461, 117],⟨areaIndex (0,1,8),false,(7587/40000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,8),false,(7587/40000)⟩, ⟨areaIndex (7,8,9),true,(115493/1000000)⟩, ⟨areaIndex (2,4,5),false,(58657/100000)⟩,
   ⟨areaIndex (3,4,5),false,(127353/500000)⟩, ⟨areaIndex (3,5,9),true,(86121/250000)⟩, ⟨areaIndex (5,7,8),false,(42617/125000)⟩,
   ⟨areaIndex (2,3,8),false,(251201/500000)⟩, ⟨areaIndex (2,3,4),true,(41343/100000)⟩, ⟨areaIndex (1,5,9),true,(216899/500000)⟩,
   ⟨areaIndex (1,5,7),true,(80721/200000)⟩, ⟨areaIndex (1,4,9),true,(26959/62500)⟩, ⟨areaIndex (1,3,5),true,(90693/125000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[503, 186, 226, 28, 552, 36, 42],⟨areaIndex (1,2,8),true,(476/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,3, true⟩,[503, 519, 15, 54, 503],⟨areaIndex (0,3,7),false,(99599/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,4, false⟩,[504, 520, 16, 55, 505, 542],⟨areaIndex (0,4,7),false,(141949/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,4, false⟩,[505, 521, 17, 56, 553, 497, 534],⟨areaIndex (1,4,7),false,(285787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,1,5, false⟩,[506, 522, 18, 57, 553, 497],⟨areaIndex (1,5,7),false,(27549/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[507, 523, 19, 58, 433, 464],⟨areaIndex (2,5,7),false,(76179/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[508, 44, 38, 34, 556, 500, 537],⟨areaIndex (1,4,8),false,(154091/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[509, 45, 39, 35, 556, 500],⟨areaIndex (1,5,8),false,(400749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[510, 46, 40, 36, 436, 467],⟨areaIndex (2,5,8),false,(147621/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,5, true⟩,[511, 47, 41, 37, 28, 12],⟨areaIndex (4,5,8),false,(313171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[7, 212, 548, 236, 561, 154, 62],⟨areaIndex (1,3,8),true,(250137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,9, false⟩,[54, 60, 549, 43, 559, 19, 33],⟨areaIndex (1,8,9),true,(177/1000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(177/1000)⟩, ⟨areaIndex (1,3,8),true,(250137/1000000)⟩, ⟨areaIndex (4,5,8),false,(313171/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(147621/500000)⟩, ⟨areaIndex (1,5,8),false,(400749/1000000)⟩, ⟨areaIndex (1,4,8),false,(154091/500000)⟩,
   ⟨areaIndex (2,5,7),false,(76179/125000)⟩, ⟨areaIndex (1,5,7),false,(27549/40000)⟩, ⟨areaIndex (1,4,7),false,(285787/500000)⟩,
   ⟨areaIndex (0,4,7),false,(141949/250000)⟩, ⟨areaIndex (0,3,7),false,(99599/250000)⟩, ⟨areaIndex (1,2,8),true,(476/3125)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[55, 61, 550, 44, 559, 56, 60],⟨areaIndex (2,3,8),true,(280283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,7, true⟩,[56, 62, 551, 45, 11, 531],⟨areaIndex (3,7,8),false,(21563/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[508, 200, 544, 3, 566, 34, 520],⟨areaIndex (0,2,8),false,(51337/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[509, 201, 545, 4, 506, 534],⟨areaIndex (4,8,9),false,(506751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[509, 54, 47, 5, 551, 544, 55],⟨areaIndex (2,8,9),true,(155867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[88, 538, 42, 65, 37, 523],⟨areaIndex (0,2,7),false,(363527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[477, 536, 68, 66, 570, 569, 567],⟨areaIndex (0,1,7),true,(116773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[478, 57, 544, 6, 56, 30],⟨areaIndex (1,5,8),true,(163817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[479, 58, 545, 7, 27, 22],⟨areaIndex (2,4,8),false,(7063/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[480, 59, 546, 8, 508, 506],⟨areaIndex (2,8,9),false,(62281/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, true⟩,[481, 60, 547, 9, 93, 25],⟨areaIndex (3,4,8),false,(49071/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[482, 61, 548, 10, 70, 544, 74],⟨areaIndex (4,7,8),false,(145179/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(145179/500000)⟩, ⟨areaIndex (3,4,8),false,(49071/100000)⟩, ⟨areaIndex (2,8,9),false,(62281/125000)⟩,
   ⟨areaIndex (2,4,8),false,(7063/25000)⟩, ⟨areaIndex (1,5,8),true,(163817/1000000)⟩, ⟨areaIndex (0,1,7),true,(116773/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(363527/500000)⟩, ⟨areaIndex (2,8,9),true,(155867/1000000)⟩, ⟨areaIndex (4,8,9),false,(506751/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(51337/100000)⟩, ⟨areaIndex (3,7,8),false,(21563/100000)⟩, ⟨areaIndex (2,3,8),true,(280283/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[483, 62, 549, 11, 509, 28],⟨areaIndex (5,8,9),false,(446213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[27, 113, 550, 551, 553, 544, 29],⟨areaIndex (3,8,9),true,(81181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,7,9, false⟩,[20, 75, 110, 551, 510, 71],⟨areaIndex (7,8,9),false,(414591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,2, false⟩,[4, 229, 543, 548, 574, 573, 54],⟨areaIndex (0,2,7),true,(107031/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[5, 230, 544, 549, 571, 56],⟨areaIndex (0,3,7),true,(166221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,8, false⟩,[6, 231, 545, 550, 183, 255],⟨areaIndex (0,7,8),false,(225579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,1,2, false⟩,[7, 232, 546, 551, 66, 72, 29],⟨areaIndex (1,2,7),true,(87143/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,3, false⟩,[8, 233, 547, 552, 175, 20],⟨areaIndex (1,3,7),true,(45683/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[9, 234, 548, 553, 9],⟨areaIndex (3,4,7),false,(280281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,3,5, true⟩,[10, 235, 549, 554, 555, 49],⟨areaIndex (3,5,7),false,(283347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,4,5, true⟩,[11, 236, 550, 555, 37, 24],⟨areaIndex (4,5,7),false,(59957/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[517, 547, 550, 556, 79, 110, 74],⟨areaIndex (2,5,7),true,(366211/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(366211/1000000)⟩, ⟨areaIndex (4,5,7),false,(59957/250000)⟩, ⟨areaIndex (3,5,7),false,(283347/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(280281/1000000)⟩, ⟨areaIndex (1,3,7),true,(45683/250000)⟩, ⟨areaIndex (1,2,7),true,(87143/500000)⟩,
   ⟨areaIndex (0,7,8),false,(225579/1000000)⟩, ⟨areaIndex (0,3,7),true,(166221/1000000)⟩, ⟨areaIndex (0,2,7),true,(107031/500000)⟩,
   ⟨areaIndex (7,8,9),false,(414591/1000000)⟩, ⟨areaIndex (3,8,9),true,(81181/500000)⟩, ⟨areaIndex (5,8,9),false,(446213/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,8), 7,2,3, false⟩,[52, 85, 552, 554, 80, 23],⟨areaIndex (2,3,7),true,(90503/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,2,4, false⟩,[53, 86, 553, 555, 108, 112, 563],⟨areaIndex (2,4,7),false,(95919/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,2,9, false⟩,[54, 87, 554, 556, 566, 77, 21],⟨areaIndex (2,7,9),true,(148017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,5,9, true⟩,[55, 88, 555, 557, 500, 549],⟨areaIndex (5,7,9),false,(492877/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(492877/1000000)⟩, ⟨areaIndex (2,7,9),true,(148017/1000000)⟩, ⟨areaIndex (2,4,7),false,(95919/250000)⟩,
   ⟨areaIndex (2,3,7),true,(90503/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(54832744763/250000000000)⟩, ⟨areaIndex (0,1,3),true,(30375877907/200000000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(11297427999/100000000000)⟩, ⟨areaIndex (0,1,4),false,(285959/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(295019281989/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(116773/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(33461/125000)⟩, ⟨areaIndex (0,1,8),true,(99037/1000000)⟩, ⟨areaIndex (0,1,8),false,(7587/40000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(356589/1000000)⟩, ⟨areaIndex (0,2,3),true,(63503368621/250000000000)⟩,
   ⟨areaIndex (0,2,3),false,(832719/1000000)⟩, ⟨areaIndex (0,2,4),true,(182360717051/500000000000)⟩, ⟨areaIndex (0,2,4),false,(168023637249/200000000000)⟩,
   ⟨areaIndex (0,2,5),true,(288121/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(107031/500000)⟩,
   ⟨areaIndex (0,2,7),false,(363527/500000)⟩, ⟨areaIndex (0,2,8),true,(29467/200000)⟩, ⟨areaIndex (0,2,8),false,(51337/100000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(553401546737/1000000000000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(33188988159/40000000000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(166221/1000000)⟩, ⟨areaIndex (0,3,7),false,(99599/250000)⟩, ⟨areaIndex (0,3,8),true,(91529/500000)⟩,
   ⟨areaIndex (0,3,8),false,(198999/500000)⟩, ⟨areaIndex (0,3,9),true,(193403/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(110211/250000)⟩, ⟨areaIndex (0,4,7),true,(81049/250000)⟩,
   ⟨areaIndex (0,4,7),false,(141949/250000)⟩, ⟨areaIndex (0,4,8),true,(113767/1000000)⟩, ⟨areaIndex (0,4,8),false,(171619/500000)⟩,
   ⟨areaIndex (0,4,9),true,(104377/250000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(388741/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(155231/250000)⟩, ⟨areaIndex (0,5,8),true,(170143/1000000)⟩, ⟨areaIndex (0,5,8),false,(385481/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(202761/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(225579/1000000)⟩, ⟨areaIndex (0,7,9),true,(7153/31250)⟩, ⟨areaIndex (0,7,9),false,(732357/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(142379/1000000)⟩, ⟨areaIndex (0,8,9),false,(106049/200000)⟩, ⟨areaIndex (1,2,3),true,(32733/250000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(338303/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(260293/1000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(87143/500000)⟩,
   ⟨areaIndex (1,2,7),false,(656517/1000000)⟩, ⟨areaIndex (1,2,8),true,(476/3125)⟩, ⟨areaIndex (1,2,8),false,(99217/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(228794799747/500000000000)⟩, ⟨areaIndex (1,3,4),true,(714041/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(10857872669/12500000000)⟩, ⟨areaIndex (1,3,5),true,(90693/125000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(45683/250000)⟩, ⟨areaIndex (1,3,7),false,(45101/100000)⟩, ⟨areaIndex (1,3,8),true,(250137/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(472201/1000000)⟩, ⟨areaIndex (1,3,9),true,(147019/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(15512089999/100000000000)⟩, ⟨areaIndex (1,4,5),false,(530837/1000000)⟩, ⟨areaIndex (1,4,7),true,(16231/50000)⟩,
   ⟨areaIndex (1,4,7),false,(285787/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(154091/500000)⟩,
   ⟨areaIndex (1,4,9),true,(26959/62500)⟩, ⟨areaIndex (1,4,9),false,(88702572001/100000000000)⟩, ⟨areaIndex (1,5,7),true,(80721/200000)⟩,
   ⟨areaIndex (1,5,7),false,(27549/40000)⟩, ⟨areaIndex (1,5,8),true,(163817/1000000)⟩, ⟨areaIndex (1,5,8),false,(400749/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(216899/500000)⟩, ⟨areaIndex (1,5,9),false,(191328084613/200000000000)⟩, ⟨areaIndex (1,7,8),true,(114191/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(13439/50000)⟩, ⟨areaIndex (1,7,9),true,(8531/40000)⟩, ⟨areaIndex (1,7,9),false,(72039/100000)⟩,
   ⟨areaIndex (1,8,9),true,(177/1000)⟩, ⟨areaIndex (1,8,9),false,(557569/1000000)⟩, ⟨areaIndex (2,3,4),true,(41343/100000)⟩,
   ⟨areaIndex (2,3,4),false,(700153/1000000)⟩, ⟨areaIndex (2,3,5),true,(372647/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(90503/500000)⟩, ⟨areaIndex (2,3,7),false,(437837/1000000)⟩, ⟨areaIndex (2,3,8),true,(280283/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(251201/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(109634802771/250000000000)⟩,
   ⟨areaIndex (2,4,5),true,(299847/1000000)⟩, ⟨areaIndex (2,4,5),false,(58657/100000)⟩, ⟨areaIndex (2,4,7),true,(27887/200000)⟩,
   ⟨areaIndex (2,4,7),false,(95919/250000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(7063/25000)⟩,
   ⟨areaIndex (2,4,9),true,(46643/250000)⟩, ⟨areaIndex (2,4,9),false,(700153/1000000)⟩, ⟨areaIndex (2,5,7),true,(366211/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(76179/125000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(147621/500000)⟩,
   ⟨areaIndex (2,5,9),true,(170931/500000)⟩, ⟨areaIndex (2,5,9),false,(204580232939/250000000000)⟩, ⟨areaIndex (2,7,8),true,(36361/250000)⟩,
   ⟨areaIndex (2,7,8),false,(6143/20000)⟩, ⟨areaIndex (2,7,9),true,(148017/1000000)⟩, ⟨areaIndex (2,7,9),false,(477927259207/1000000000000)⟩,
   ⟨areaIndex (2,8,9),true,(155867/1000000)⟩, ⟨areaIndex (2,8,9),false,(62281/125000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(127353/500000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(280281/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(303429/1000000)⟩, ⟨areaIndex (3,4,8),false,(49071/100000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),false,(27324308991/40000000000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(283347/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(155799/500000)⟩, ⟨areaIndex (3,5,8),false,(65867/125000)⟩, ⟨areaIndex (3,5,9),true,(86121/250000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(21563/100000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(418156298469/1000000000000)⟩, ⟨areaIndex (3,8,9),true,(81181/500000)⟩,
   ⟨areaIndex (3,8,9),false,(146667/250000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (4,5,7),false,(59957/250000)⟩,
   ⟨areaIndex (4,5,8),true,(113847/1000000)⟩, ⟨areaIndex (4,5,8),false,(313171/1000000)⟩, ⟨areaIndex (4,5,9),true,(29787/200000)⟩,
   ⟨areaIndex (4,5,9),false,(34869203/62500000)⟩, ⟨areaIndex (4,7,8),true,(117429/1000000)⟩, ⟨areaIndex (4,7,8),false,(145179/500000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),false,(43871/125000)⟩, ⟨areaIndex (4,8,9),true,(80681/500000)⟩,
   ⟨areaIndex (4,8,9),false,(506751/1000000)⟩, ⟨areaIndex (5,7,8),true,(62799/500000)⟩, ⟨areaIndex (5,7,8),false,(42617/125000)⟩,
   ⟨areaIndex (5,7,9),true,(39621/250000)⟩, ⟨areaIndex (5,7,9),false,(492877/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),false,(446213/1000000)⟩, ⟨areaIndex (7,8,9),true,(115493/1000000)⟩, ⟨areaIndex (7,8,9),false,(414591/1000000)⟩]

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
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hsub : exported.all (state43.contains) = true := by decide +kernel
  intro e he
  exact hb44 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmppmmpStage1
