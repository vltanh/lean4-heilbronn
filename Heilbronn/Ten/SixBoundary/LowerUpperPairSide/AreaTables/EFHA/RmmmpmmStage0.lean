module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(73251/250000)), ((21139/200000),(35261/62500)), ((52887/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(5029/8000)), ((112319/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((182047/500000),(907/1000)), ((256031/500000),(907/1000)), ((12741/100000),(69567/100000)), ((150501/500000),(52733/62500)), ((71/100),(1)), ((119863/1000000),(149159/200000))]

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
   Bracket.fact (1,4,8) false, Bracket.fact (1,5,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(6062409977/8000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(4573313019/8000000000)⟩,
   ⟨areaIndex (2,7,9),false,(56725532459/100000000000)⟩, ⟨areaIndex (2,3,9),false,(56762810481/125000000000)⟩, ⟨areaIndex (1,5,9),false,(38925272101/40000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(5029/8000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(57864891619/100000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(4426208973/8000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(692174131407/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(106407176803/125000000000)⟩,
   ⟨areaIndex (0,2,3),false,(208572187923/250000000000)⟩, ⟨areaIndex (0,1,2),false,(28417066191/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(419909788553/1000000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(26905170829/62500000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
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
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (6062409977/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (4573313019/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (56725532459/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (28417066191/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (419909788553/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (26905170829/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms1 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (3,4,5) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 0 1 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,4,8,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,4,5,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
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

def terms22 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-20164/15625),[(1,3,4)]), ((-20164/15625),[(1,4,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 1)
        (c := 2) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation23 : Relation := .fan (0,3,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,4,7) 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (0,5,7) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (1,2,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,3,4) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 1 4 0 3 7 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 1 8 0 3 4 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,3,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,3,5,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[(0,3,5),(3,5,9)]), ((-1023/1000),[(0,3,5)]), ((-1023/1000),[(0,5,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation38 : Relation := .fan (1,3,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,4,9) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 1 4 0 7 8 9

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 7 8 0 2 3 4

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,5,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,4,7,8)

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

def relation46 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,5,7) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 2 5 0 3 4 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 8 0 3 4 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,5,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hbox hs,
   clause19_holds S hbox hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hbox hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   clause45_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[20, 32],⟨areaIndex (0,7,8),false,(248991/1000000)⟩⟩, .regular ⟨.polynomial 0,[21, 58],⟨areaIndex (3,7,8),false,(248991/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[12, 34],⟨areaIndex (1,7,8),false,(58891/200000)⟩⟩, .regular ⟨.polynomial 2,[23, 63, 40],⟨areaIndex (0,3,7),false,(476841/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[14, 54, 40],⟨areaIndex (1,3,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 4,[7, 42, 39],⟨areaIndex (4,5,7),false,(77133/200000)⟩⟩,
   .regular ⟨.polynomial 5,[61, 57, 60, 59, 12],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 6,[70, 41, 69, 44, 9],⟨areaIndex (0,3,7),true,(15829/100000)⟩⟩,
   .regular ⟨.polynomial 7,[61, 42, 60, 45, 10],⟨areaIndex (1,3,7),true,(91467/500000)⟩⟩, .regular ⟨.polynomial 8,[58, 43, 57, 46, 11],⟨areaIndex (2,3,7),true,(1137/10000)⟩⟩,
   .regular ⟨.polynomial 9,[79, 48, 71, 63, 30],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩, .regular ⟨.polynomial 10,[80, 47, 74, 61, 21],⟨areaIndex (0,4,8),true,(13143/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(13143/125000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (2,3,7),true,(1137/10000)⟩,
   ⟨areaIndex (1,3,7),true,(91467/500000)⟩, ⟨areaIndex (0,3,7),true,(15829/100000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(77133/200000)⟩, ⟨areaIndex (1,3,8),false,(104461/200000)⟩, ⟨areaIndex (0,3,7),false,(476841/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(58891/200000)⟩, ⟨areaIndex (3,7,8),false,(248991/1000000)⟩, ⟨areaIndex (0,7,8),false,(248991/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[72, 46, 71, 49, 8],⟨areaIndex (4,5,7),true,(27207/250000)⟩⟩, .regular ⟨.polynomial 12,[83, 42, 66, 70, 82, 45, 33],⟨areaIndex (1,7,8),true,(6511/62500)⟩⟩,
   .regular ⟨.polynomial 13,[34, 6, 51],⟨areaIndex (0,4,7),false,(597551/1000000)⟩⟩, .regular ⟨.polynomial 14,[3, 72, 44],⟨areaIndex (0,4,7),true,(36393/125000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 72, 44],⟨areaIndex (0,4,9),true,(36393/125000)⟩⟩, .regular ⟨.polynomial 16,[7, 62, 54],⟨areaIndex (2,3,4),true,(2997/10000)⟩⟩,
   .regular ⟨.polynomial 17,[55, 52, 5],⟨areaIndex (3,4,5),true,(73707/250000)⟩⟩, .regular ⟨.polynomial 18,[82],⟨areaIndex (0,1,3),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 19,[66],⟨areaIndex (2,4,9),false,(721/1000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,5),false,(176293/250000)⟩⟩,
   .regular ⟨.polynomial 21,[68],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[43, 60, 7, 15, 43],⟨areaIndex (0,3,7),false,(464697/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(464697/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(176293/250000)⟩,
   ⟨areaIndex (2,4,9),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (3,4,5),true,(73707/250000)⟩,
   ⟨areaIndex (2,3,4),true,(2997/10000)⟩, ⟨areaIndex (0,4,9),true,(36393/125000)⟩, ⟨areaIndex (0,4,7),true,(36393/125000)⟩,
   ⟨areaIndex (0,4,7),false,(597551/1000000)⟩, ⟨areaIndex (1,7,8),true,(6511/62500)⟩, ⟨areaIndex (4,5,7),true,(27207/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,0,5, false⟩,[44, 61, 8, 16, 43, 41],⟨areaIndex (0,5,7),false,(180689/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[45, 62, 9, 17, 96, 18, 80],⟨areaIndex (1,2,7),true,(130491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,4, false⟩,[46, 63, 10, 18, 95, 36],⟨areaIndex (1,4,7),false,(77247/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,4,5, false⟩,[47, 64, 11, 19, 88, 8],⟨areaIndex (4,5,7),true,(6957/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[13, 57, 85, 16, 91, 20],⟨areaIndex (0,3,8),true,(135863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[14, 58, 86, 17, 100, 84, 3],⟨areaIndex (1,2,8),true,(25709/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[15, 59, 87, 18, 100, 83, 21],⟨areaIndex (1,3,8),true,(48247/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[6, 58, 88, 89, 97, 79, 21],⟨areaIndex (2,3,8),true,(85007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[42, 68, 82, 1, 103, 56, 55],⟨areaIndex (0,2,8),false,(554909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[43, 69, 83, 2, 103, 53],⟨areaIndex (0,3,8),false,(89719/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,9, true⟩,[44, 70, 84, 3, 101, 52, 50],⟨areaIndex (0,8,9),false,(566873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,2, true⟩,[45, 71, 85, 4, 49, 48],⟨areaIndex (1,2,8),false,(8208/15625)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(8208/15625)⟩, ⟨areaIndex (0,8,9),false,(566873/1000000)⟩, ⟨areaIndex (0,3,8),false,(89719/200000)⟩,
   ⟨areaIndex (0,2,8),false,(554909/1000000)⟩, ⟨areaIndex (2,3,8),true,(85007/500000)⟩, ⟨areaIndex (1,3,8),true,(48247/200000)⟩,
   ⟨areaIndex (1,2,8),true,(25709/200000)⟩, ⟨areaIndex (0,3,8),true,(135863/1000000)⟩, ⟨areaIndex (4,5,7),true,(6957/62500)⟩,
   ⟨areaIndex (1,4,7),false,(77247/125000)⟩, ⟨areaIndex (1,2,7),true,(130491/1000000)⟩, ⟨areaIndex (0,5,7),false,(180689/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,1,9, true⟩,[46, 72, 86, 5, 44, 42],⟨areaIndex (1,8,9),false,(595509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[10, 66, 23, 87, 105, 98, 96],⟨areaIndex (0,5,8),true,(120991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, true⟩,[15, 75, 83, 28, 62, 61],⟨areaIndex (0,2,7),false,(184817/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,9, true⟩,[16, 76, 84, 29, 103, 57, 55],⟨areaIndex (0,7,9),false,(742619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[17, 77, 85, 30, 54, 53],⟨areaIndex (1,2,7),false,(332621/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[19, 74, 83, 9, 112, 111, 109],⟨areaIndex (0,1,8),true,(10067/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[44, 14, 76, 79, 62, 103],⟨areaIndex (0,4,7),false,(69691/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[45, 15, 77, 80, 62, 60],⟨areaIndex (0,5,7),false,(34189/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[46, 16, 78, 81, 54, 33],⟨areaIndex (1,4,7),false,(146327/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[47, 17, 79, 82, 54, 52],⟨areaIndex (1,5,7),false,(77027/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[48, 18, 80, 83, 28, 94],⟨areaIndex (2,3,7),true,(29267/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[49, 19, 81, 84, 24, 93],⟨areaIndex (2,4,7),false,(441023/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(441023/1000000)⟩, ⟨areaIndex (2,3,7),true,(29267/250000)⟩, ⟨areaIndex (1,5,7),false,(77027/100000)⟩,
   ⟨areaIndex (1,4,7),false,(146327/250000)⟩, ⟨areaIndex (0,5,7),false,(34189/50000)⟩, ⟨areaIndex (0,4,7),false,(69691/125000)⟩,
   ⟨areaIndex (0,1,8),true,(10067/100000)⟩, ⟨areaIndex (1,2,7),false,(332621/500000)⟩, ⟨areaIndex (0,7,9),false,(742619/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(184817/250000)⟩, ⟨areaIndex (0,5,8),true,(120991/1000000)⟩, ⟨areaIndex (1,8,9),false,(595509/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 22 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [101, 49] ⟨areaIndex (1,4,9),true,(160391/500000)⟩, .regular ⟨.polynomial 1,[35, 81],⟨areaIndex (1,3,4),true,(352013/500000)⟩⟩,
   .regular ⟨.polynomial 23,[21, 12, 83],⟨areaIndex (0,3,5),true,(174927/500000)⟩⟩, .regular ⟨.polynomial 24,[8, 108, 80],⟨areaIndex (0,4,8),false,(46441/125000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 109, 79],⟨areaIndex (0,5,7),true,(306991/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 110, 80],⟨areaIndex (0,5,8),false,(24889/50000)⟩⟩,
   .regular ⟨.polynomial 26,[24, 104, 98],⟨areaIndex (1,2,4),true,(62909/200000)⟩⟩, .regular ⟨.polynomial 27,[8, 100, 92],⟨areaIndex (2,3,4),true,(75767/250000)⟩⟩,
   .regular ⟨.polynomial 4,[93, 90, 28],⟨areaIndex (3,4,5),true,(9291/31250)⟩⟩, .regular ⟨.polynomial 28,[128, 109, 125, 50, 37],⟨areaIndex (1,2,5),true,(10099/62500)⟩⟩,
   .regular ⟨.polynomial 5,[3, 109, 112, 8, 64],⟨areaIndex (1,2,3),true,(52961/500000)⟩⟩, .regular ⟨.polynomial 29,[125, 94, 122, 106, 36],⟨areaIndex (0,3,9),true,(121137/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(121137/1000000)⟩, ⟨areaIndex (1,2,3),true,(52961/500000)⟩, ⟨areaIndex (1,2,5),true,(10099/62500)⟩,
   ⟨areaIndex (3,4,5),true,(9291/31250)⟩, ⟨areaIndex (2,3,4),true,(75767/250000)⟩, ⟨areaIndex (1,2,4),true,(62909/200000)⟩,
   ⟨areaIndex (0,5,8),false,(24889/50000)⟩, ⟨areaIndex (0,5,7),true,(306991/1000000)⟩, ⟨areaIndex (0,4,8),false,(46441/125000)⟩,
   ⟨areaIndex (0,3,5),true,(174927/500000)⟩, ⟨areaIndex (1,3,4),true,(352013/500000)⟩, ⟨areaIndex (1,4,9),true,(160391/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 6,[123, 94, 9, 97, 62],⟨areaIndex (0,3,7),true,(169817/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 96, 11, 108, 38],⟨areaIndex (1,3,9),true,(104473/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 96, 114, 99, 64],⟨areaIndex (1,3,7),true,(36913/200000)⟩⟩, .regular ⟨.polynomial 8,[7, 97, 111, 100, 65],⟨areaIndex (2,3,7),true,(7351/62500)⟩⟩,
   .regular ⟨.polynomial 9,[133, 7, 125, 14, 84],⟨areaIndex (1,4,5),true,(57077/500000)⟩⟩, .regular ⟨.polynomial 11,[49, 99, 12, 102, 41],⟨areaIndex (4,5,7),true,(23941/200000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 116, 98, 135, 123, 16, 21],⟨areaIndex (0,3,8),true,(155639/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 25, 128, 36, 16, 117, 87],⟨areaIndex (1,5,8),true,(5001/50000)⟩⟩,
   .regular ⟨.polynomial 12,[138, 97, 18, 125, 137, 100, 88],⟨areaIndex (1,7,8),true,(4211/40000)⟩⟩, .regular ⟨.polynomial 33,[2, 31, 102],⟨areaIndex (0,3,5),true,(36963/100000)⟩⟩,
   .regular ⟨.polynomial 34,[39, 2, 103],⟨areaIndex (1,3,5),true,(86851/200000)⟩⟩, .regular ⟨.polynomial 16,[7, 116, 108],⟨areaIndex (2,3,4),true,(4744/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(4744/15625)⟩, ⟨areaIndex (1,3,5),true,(86851/200000)⟩, ⟨areaIndex (0,3,5),true,(36963/100000)⟩,
   ⟨areaIndex (1,7,8),true,(4211/40000)⟩, ⟨areaIndex (1,5,8),true,(5001/50000)⟩, ⟨areaIndex (0,3,8),true,(155639/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(23941/200000)⟩, ⟨areaIndex (1,4,5),true,(57077/500000)⟩, ⟨areaIndex (2,3,7),true,(7351/62500)⟩,
   ⟨areaIndex (1,3,7),true,(36913/200000)⟩, ⟨areaIndex (1,3,9),true,(104473/1000000)⟩, ⟨areaIndex (0,3,7),true,(169817/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[109, 106, 6],⟨areaIndex (3,4,5),true,(61141/200000)⟩⟩, .regular ⟨.polynomial 35,[0],⟨areaIndex (3,5,9),false,(17951/31250)⟩⟩,
   .support 36 ⟨areaIndex (0,3,5), areaIndex (3,5,9), areaIndex (0,5,9), (1023/1000)⟩ [4, 0] ⟨areaIndex (0,5,9),true,(40519/250000)⟩, .support 37 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [4, 1] ⟨areaIndex (1,5,9),true,(190413/1000000)⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,5),false,(138859/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[97, 114, 61, 16, 148, 18, 22],⟨areaIndex (1,2,7),true,(141753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[98, 115, 62, 17, 145, 16, 29],⟨areaIndex (1,7,9),true,(17813/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[36, 108, 136, 67, 150, 24, 1],⟨areaIndex (1,2,8),true,(139149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[37, 109, 137, 68, 150, 30, 17],⟨areaIndex (1,3,8),true,(249681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[38, 110, 138, 69, 148, 32, 2],⟨areaIndex (1,8,9),true,(140331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,4,5, true⟩,[39, 111, 139, 70, 99, 76],⟨areaIndex (4,5,8),false,(6709/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,5, false⟩,[39, 110, 140, 45, 151, 37],⟨areaIndex (1,5,8),false,(109619/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(109619/200000)⟩, ⟨areaIndex (4,5,8),false,(6709/15625)⟩, ⟨areaIndex (1,8,9),true,(140331/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(249681/1000000)⟩, ⟨areaIndex (1,2,8),true,(139149/1000000)⟩, ⟨areaIndex (1,7,9),true,(17813/125000)⟩,
   ⟨areaIndex (1,2,7),true,(141753/1000000)⟩, ⟨areaIndex (2,3,5),false,(138859/200000)⟩, ⟨areaIndex (1,5,9),true,(190413/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(40519/250000)⟩, ⟨areaIndex (3,5,9),false,(17951/31250)⟩, ⟨areaIndex (3,4,5),true,(61141/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[40, 111, 141, 46, 150, 132, 20],⟨areaIndex (2,3,8),true,(7043/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[40, 114, 16, 135, 153, 146, 32],⟨areaIndex (0,5,8),true,(127001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 119, 128, 1, 157, 156, 154],⟨areaIndex (0,1,8),true,(10079/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[89, 21, 121, 124, 27, 70, 12],⟨areaIndex (0,7,9),true,(77727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[90, 22, 122, 125, 29, 33, 30],⟨areaIndex (1,2,7),true,(37229/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[91, 23, 123, 126, 99, 24],⟨areaIndex (1,4,7),false,(292379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[92, 24, 124, 127, 28, 41, 14],⟨areaIndex (1,7,9),true,(153643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[93, 25, 125, 128, 19, 139],⟨areaIndex (2,3,7),true,(23541/200000)⟩⟩,
   .regular ⟨.polynomial 1,[23, 124],⟨areaIndex (1,3,4),true,(5641/8000)⟩⟩, .regular ⟨.polynomial 23,[26, 7, 126],⟨areaIndex (0,3,5),true,(9391/25000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 151, 121],⟨areaIndex (0,5,7),true,(313001/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 145, 139],⟨areaIndex (1,2,4),true,(325149/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(325149/1000000)⟩, ⟨areaIndex (0,5,7),true,(313001/1000000)⟩, ⟨areaIndex (0,3,5),true,(9391/25000)⟩,
   ⟨areaIndex (1,3,4),true,(5641/8000)⟩, ⟨areaIndex (2,3,7),true,(23541/200000)⟩, ⟨areaIndex (1,7,9),true,(153643/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(292379/500000)⟩, ⟨areaIndex (1,2,7),true,(37229/250000)⟩, ⟨areaIndex (0,7,9),true,(77727/500000)⟩,
   ⟨areaIndex (0,1,8),true,(10079/100000)⟩, ⟨areaIndex (0,5,8),true,(127001/1000000)⟩, ⟨areaIndex (2,3,8),true,(7043/40000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 38,[15, 28, 129],⟨areaIndex (1,3,5),true,(442701/1000000)⟩⟩, .regular ⟨.polynomial 39,[147, 15, 125],⟨areaIndex (1,4,9),true,(326331/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 143, 135],⟨areaIndex (2,3,4),true,(60741/200000)⟩⟩, .regular ⟨.polynomial 40,[79, 115, 168, 39, 162],⟨areaIndex (0,1,9),false,(369623/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[171, 3, 168, 41, 80],⟨areaIndex (1,2,5),true,(83369/500000)⟩⟩, .regular ⟨.polynomial 5,[5, 39, 155, 8, 107],⟨areaIndex (1,2,3),true,(11131/100000)⟩⟩,
   .regular ⟨.polynomial 6,[165, 136, 8, 139, 104],⟨areaIndex (0,3,7),true,(43503/250000)⟩⟩, .regular ⟨.polynomial 30,[1, 138, 10, 150, 80],⟨areaIndex (1,3,9),true,(105309/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 138, 7, 141, 106],⟨areaIndex (1,3,7),true,(186731/1000000)⟩⟩, .regular ⟨.polynomial 8,[6, 139, 153, 142, 107],⟨areaIndex (2,3,7),true,(117719/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[175, 33, 167, 13, 126],⟨areaIndex (1,4,5),true,(115319/1000000)⟩⟩, .regular ⟨.polynomial 11,[91, 141, 12, 144, 83],⟨areaIndex (4,5,7),true,(120907/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(120907/1000000)⟩, ⟨areaIndex (1,4,5),true,(115319/1000000)⟩, ⟨areaIndex (2,3,7),true,(117719/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(186731/1000000)⟩, ⟨areaIndex (1,3,9),true,(105309/1000000)⟩, ⟨areaIndex (0,3,7),true,(43503/250000)⟩,
   ⟨areaIndex (1,2,3),true,(11131/100000)⟩, ⟨areaIndex (1,2,5),true,(83369/500000)⟩, ⟨areaIndex (0,1,9),false,(369623/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(60741/200000)⟩, ⟨areaIndex (1,4,9),true,(326331/1000000)⟩, ⟨areaIndex (1,3,5),true,(442701/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[5, 158, 140, 177, 165, 15, 18],⟨areaIndex (0,3,8),true,(156627/1000000)⟩⟩, .regular ⟨.polynomial 41,[166, 11, 135, 178, 21, 159, 19],⟨areaIndex (0,8,9),true,(11679/125000)⟩⟩,
   .regular ⟨.polynomial 32,[37, 23, 171, 29, 16, 160, 130],⟨areaIndex (1,5,8),true,(104809/1000000)⟩⟩, .regular ⟨.polynomial 12,[181, 140, 18, 168, 180, 143, 131],⟨areaIndex (1,7,8),true,(21079/200000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 26, 145],⟨areaIndex (0,3,5),true,(94157/250000)⟩⟩, .regular ⟨.polynomial 15,[101, 3, 141],⟨areaIndex (0,4,9),true,(36447/125000)⟩⟩,
   .regular ⟨.polynomial 34,[33, 3, 147],⟨areaIndex (1,3,5),true,(44749/100000)⟩⟩, .regular ⟨.polynomial 16,[9, 160, 152],⟨areaIndex (2,3,4),true,(303719/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[153, 150, 8],⟨areaIndex (3,4,5),true,(306907/1000000)⟩⟩, .regular ⟨.polynomial 35,[0],⟨areaIndex (3,5,9),false,(57323/100000)⟩⟩,
   .support 36 ⟨areaIndex (0,3,5), areaIndex (3,5,9), areaIndex (0,5,9), (1023/1000)⟩ [5, 0] ⟨areaIndex (0,5,9),true,(165587/1000000)⟩, .support 37 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [4, 1] ⟨areaIndex (1,5,9),true,(98371/500000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(98371/500000)⟩, ⟨areaIndex (0,5,9),true,(165587/1000000)⟩, ⟨areaIndex (3,5,9),false,(57323/100000)⟩,
   ⟨areaIndex (3,4,5),true,(306907/1000000)⟩, ⟨areaIndex (2,3,4),true,(303719/1000000)⟩, ⟨areaIndex (1,3,5),true,(44749/100000)⟩,
   ⟨areaIndex (0,4,9),true,(36447/125000)⟩, ⟨areaIndex (0,3,5),true,(94157/250000)⟩, ⟨areaIndex (1,7,8),true,(21079/200000)⟩,
   ⟨areaIndex (1,5,8),true,(104809/1000000)⟩, ⟨areaIndex (0,8,9),true,(11679/125000)⟩, ⟨areaIndex (0,3,8),true,(156627/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,5),false,(693093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[78, 150, 178, 109, 192, 25, 32],⟨areaIndex (1,2,8),true,(142269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[79, 151, 179, 110, 192, 29, 17],⟨areaIndex (1,3,8),true,(250273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[80, 152, 180, 111, 190, 25, 32],⟨areaIndex (1,8,9),true,(71679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[80, 151, 181, 38, 190, 172, 18],⟨areaIndex (2,3,8),true,(3523/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[35, 154, 13, 175, 193, 186, 30],⟨areaIndex (0,5,8),true,(31997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[5, 159, 168, 1, 197, 196, 194],⟨areaIndex (0,1,8),true,(100803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[129, 19, 161, 164, 67, 13, 8],⟨areaIndex (0,7,9),true,(31219/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[130, 20, 162, 165, 26, 32, 27],⟨areaIndex (1,2,7),true,(31023/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[131, 21, 163, 166, 139, 22],⟨areaIndex (1,4,7),false,(584569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[132, 22, 164, 167, 26, 32, 10],⟨areaIndex (1,7,9),true,(7807/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[133, 23, 165, 168, 15, 179],⟨areaIndex (2,3,7),true,(58861/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(58861/500000)⟩, ⟨areaIndex (1,7,9),true,(7807/50000)⟩, ⟨areaIndex (1,4,7),false,(584569/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(31023/200000)⟩, ⟨areaIndex (0,7,9),true,(31219/200000)⟩, ⟨areaIndex (0,1,8),true,(100803/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(31997/250000)⟩, ⟨areaIndex (2,3,8),true,(3523/20000)⟩, ⟨areaIndex (1,8,9),true,(71679/500000)⟩,
   ⟨areaIndex (1,3,8),true,(250273/1000000)⟩, ⟨areaIndex (1,2,8),true,(142269/1000000)⟩, ⟨areaIndex (2,3,5),false,(693093/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 1,[20, 164],⟨areaIndex (1,3,4),true,(141049/200000)⟩⟩, .regular ⟨.polynomial 23,[24, 7, 166],⟨areaIndex (0,3,5),true,(75523/200000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 191, 161],⟨areaIndex (0,5,7),true,(78497/250000)⟩⟩, .regular ⟨.polynomial 26,[13, 185, 179],⟨areaIndex (1,2,4),true,(328269/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 25, 169],⟨areaIndex (1,3,5),true,(224041/500000)⟩⟩, .regular ⟨.polynomial 39,[187, 13, 165],⟨areaIndex (1,4,9),true,(164679/500000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 183, 175],⟨areaIndex (2,3,4),true,(151861/500000)⟩⟩, .regular ⟨.polynomial 28,[210, 2, 207, 37, 119],⟨areaIndex (1,2,5),true,(170011/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[4, 36, 194, 7, 146],⟨areaIndex (1,2,3),true,(55997/500000)⟩⟩, .regular ⟨.polynomial 6,[204, 175, 7, 178, 143],⟨areaIndex (0,3,7),true,(174333/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 177, 9, 189, 119],⟨areaIndex (1,3,9),true,(105413/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 177, 6, 180, 145],⟨areaIndex (1,3,7),true,(93813/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(93813/500000)⟩, ⟨areaIndex (1,3,9),true,(105413/1000000)⟩, ⟨areaIndex (0,3,7),true,(174333/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(55997/500000)⟩, ⟨areaIndex (1,2,5),true,(170011/1000000)⟩, ⟨areaIndex (2,3,4),true,(151861/500000)⟩,
   ⟨areaIndex (1,4,9),true,(164679/500000)⟩, ⟨areaIndex (1,3,5),true,(224041/500000)⟩, ⟨areaIndex (1,2,4),true,(328269/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(78497/250000)⟩, ⟨areaIndex (0,3,5),true,(75523/200000)⟩, ⟨areaIndex (1,3,4),true,(141049/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 9,[213, 27, 205, 11, 164],⟨areaIndex (1,4,5),true,(57741/500000)⟩⟩, .regular ⟨.polynomial 11,[129, 179, 10, 182, 121],⟨areaIndex (4,5,7),true,(24221/200000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 196, 178, 215, 203, 13, 16],⟨areaIndex (0,3,8),true,(39187/250000)⟩⟩, .regular ⟨.polynomial 41,[204, 9, 173, 216, 19, 197, 17],⟨areaIndex (0,8,9),true,(47023/500000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 21, 209, 25, 14, 198, 168],⟨areaIndex (1,5,8),true,(52619/500000)⟩⟩, .regular ⟨.polynomial 12,[219, 178, 16, 206, 218, 181, 169],⟨areaIndex (1,7,8),true,(1647/15625)⟩⟩,
   .regular ⟨.polynomial 42,[216, 179, 11, 207, 215, 182, 170],⟨areaIndex (2,7,8),true,(963/10000)⟩⟩, .regular ⟨.polynomial 33,[4, 25, 184],⟨areaIndex (0,3,5),true,(47217/125000)⟩⟩,
   .regular ⟨.polynomial 15,[140, 4, 180],⟨areaIndex (0,4,9),true,(29219/100000)⟩⟩, .regular ⟨.polynomial 34,[30, 4, 186],⟨areaIndex (1,3,5),true,(448511/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[196, 3, 181],⟨areaIndex (2,5,7),true,(2823/10000)⟩⟩, .regular ⟨.polynomial 17,[192, 189, 9],⟨areaIndex (3,4,5),true,(61421/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(61421/200000)⟩, ⟨areaIndex (2,5,7),true,(2823/10000)⟩, ⟨areaIndex (1,3,5),true,(448511/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(29219/100000)⟩, ⟨areaIndex (0,3,5),true,(47217/125000)⟩, ⟨areaIndex (2,7,8),true,(963/10000)⟩,
   ⟨areaIndex (1,7,8),true,(1647/15625)⟩, ⟨areaIndex (1,5,8),true,(52619/500000)⟩, ⟨areaIndex (0,8,9),true,(47023/500000)⟩,
   ⟨areaIndex (0,3,8),true,(39187/250000)⟩, ⟨areaIndex (4,5,7),true,(24221/200000)⟩, ⟨areaIndex (1,4,5),true,(57741/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 35,[0],⟨areaIndex (3,5,9),false,(71629/125000)⟩⟩, .support 36 ⟨areaIndex (0,3,5), areaIndex (3,5,9), areaIndex (0,5,9), (1023/1000)⟩ [5, 0] ⟨areaIndex (0,5,9),true,(166147/1000000)⟩,
   .support 37 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [4, 1] ⟨areaIndex (1,5,9),true,(98639/500000)⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,5),false,(138579/200000)⟩⟩,
   .regular ⟨.polynomial 21,[21],⟨areaIndex (2,4,5),false,(348139/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[118, 190, 218, 149, 232, 25, 32],⟨areaIndex (1,2,8),true,(71979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[119, 191, 219, 150, 232, 29, 18],⟨areaIndex (1,3,8),true,(125231/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[120, 192, 220, 151, 230, 25, 32],⟨areaIndex (1,8,9),true,(144333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[120, 191, 221, 38, 230, 212, 32],⟨areaIndex (2,3,8),true,(22019/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[35, 194, 15, 215, 233, 226, 30],⟨areaIndex (0,5,8),true,(128157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[6, 199, 208, 1, 237, 236, 234],⟨areaIndex (0,1,8),true,(50403/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[169, 21, 201, 204, 107, 14, 9],⟨areaIndex (0,7,9),true,(78143/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(78143/500000)⟩, ⟨areaIndex (0,1,8),true,(50403/500000)⟩, ⟨areaIndex (0,5,8),true,(128157/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(22019/125000)⟩, ⟨areaIndex (1,8,9),true,(144333/1000000)⟩, ⟨areaIndex (1,3,8),true,(125231/500000)⟩,
   ⟨areaIndex (1,2,8),true,(71979/500000)⟩, ⟨areaIndex (2,4,5),false,(348139/500000)⟩, ⟨areaIndex (2,3,5),false,(138579/200000)⟩,
   ⟨areaIndex (1,5,9),true,(98639/500000)⟩, ⟨areaIndex (0,5,9),true,(166147/1000000)⟩, ⟨areaIndex (3,5,9),false,(71629/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[170, 22, 202, 205, 27, 32, 28],⟨areaIndex (1,2,7),true,(19577/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[171, 23, 203, 206, 179, 24],⟨areaIndex (1,4,7),false,(292271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[172, 24, 204, 207, 27, 32, 11],⟨areaIndex (1,7,9),true,(156789/1000000)⟩⟩, .regular ⟨.polynomial 1,[21, 203],⟨areaIndex (1,3,4),true,(352629/500000)⟩⟩,
   .regular ⟨.polynomial 23,[25, 6, 205],⟨areaIndex (0,3,5),true,(75581/200000)⟩⟩, .regular ⟨.polynomial 25,[7, 230, 200],⟨areaIndex (0,5,7),true,(314157/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 224, 218],⟨areaIndex (1,2,4),true,(164979/500000)⟩⟩, .regular ⟨.polynomial 38,[12, 26, 208],⟨areaIndex (1,3,5),true,(4487/10000)⟩⟩,
   .regular ⟨.polynomial 39,[226, 12, 204],⟨areaIndex (1,4,9),true,(330333/1000000)⟩⟩, .regular ⟨.polynomial 28,[248, 1, 245, 36, 157],⟨areaIndex (1,2,5),true,(170407/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 35, 232, 6, 184],⟨areaIndex (1,2,3),true,(112233/1000000)⟩⟩, .regular ⟨.polynomial 6,[242, 213, 6, 216, 181],⟨areaIndex (0,3,7),true,(8719/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(8719/50000)⟩, ⟨areaIndex (1,2,3),true,(112233/1000000)⟩, ⟨areaIndex (1,2,5),true,(170407/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(330333/1000000)⟩, ⟨areaIndex (1,3,5),true,(4487/10000)⟩, ⟨areaIndex (1,2,4),true,(164979/500000)⟩,
   ⟨areaIndex (0,5,7),true,(314157/1000000)⟩, ⟨areaIndex (0,3,5),true,(75581/200000)⟩, ⟨areaIndex (1,3,4),true,(352629/500000)⟩,
   ⟨areaIndex (1,7,9),true,(156789/1000000)⟩, ⟨areaIndex (1,4,7),false,(292271/500000)⟩, ⟨areaIndex (1,2,7),true,(19577/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 30,[1, 215, 8, 227, 157],⟨areaIndex (1,3,9),true,(52723/500000)⟩⟩, .regular ⟨.polynomial 7,[9, 215, 5, 218, 183],⟨areaIndex (1,3,7),true,(187729/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[251, 26, 243, 10, 202],⟨areaIndex (1,4,5),true,(28877/250000)⟩⟩, .regular ⟨.polynomial 11,[167, 217, 9, 220, 159],⟨areaIndex (4,5,7),true,(121139/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4, 234, 216, 253, 241, 12, 14],⟨areaIndex (0,3,8),true,(31353/200000)⟩⟩, .regular ⟨.polynomial 41,[242, 8, 211, 254, 17, 235, 15],⟨areaIndex (0,8,9),true,(23559/250000)⟩⟩,
   .regular ⟨.polynomial 32,[30, 19, 247, 23, 13, 236, 206],⟨areaIndex (1,5,8),true,(21063/200000)⟩⟩, .regular ⟨.polynomial 12,[257, 216, 15, 244, 256, 219, 207],⟨areaIndex (1,7,8),true,(10541/100000)⟩⟩,
   .regular ⟨.polynomial 33,[3, 22, 221],⟨areaIndex (0,3,5),true,(188961/500000)⟩⟩, .regular ⟨.polynomial 15,[177, 3, 217],⟨areaIndex (0,4,9),true,(14619/50000)⟩⟩,
   .regular ⟨.polynomial 34,[27, 3, 223],⟨areaIndex (1,3,5),true,(448777/1000000)⟩⟩, .regular ⟨.polynomial 44,[241, 3, 220],⟨areaIndex (1,4,7),true,(29141/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(29141/100000)⟩, ⟨areaIndex (1,3,5),true,(448777/1000000)⟩, ⟨areaIndex (0,4,9),true,(14619/50000)⟩,
   ⟨areaIndex (0,3,5),true,(188961/500000)⟩, ⟨areaIndex (1,7,8),true,(10541/100000)⟩, ⟨areaIndex (1,5,8),true,(21063/200000)⟩,
   ⟨areaIndex (0,8,9),true,(23559/250000)⟩, ⟨areaIndex (0,3,8),true,(31353/200000)⟩, ⟨areaIndex (4,5,7),true,(121139/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(28877/250000)⟩, ⟨areaIndex (1,3,7),true,(187729/1000000)⟩, ⟨areaIndex (1,3,9),true,(52723/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 17,[229, 226, 8],⟨areaIndex (3,4,5),true,(307139/1000000)⟩⟩, .regular ⟨.polynomial 45,[21],⟨areaIndex (0,1,4),false,(147371/500000)⟩⟩,
   .regular ⟨.polynomial 35,[1],⟨areaIndex (3,5,9),false,(286499/500000)⟩⟩, .support 36 ⟨areaIndex (0,3,5), areaIndex (3,5,9), areaIndex (0,5,9), (1023/1000)⟩ [6, 0] ⟨areaIndex (0,5,9),true,(83121/500000)⟩,
   .support 37 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [5, 1] ⟨areaIndex (1,5,9),true,(19741/100000)⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[217, 233, 185, 12, 177, 3],⟨areaIndex (0,1,8),false,(12709/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[155, 227, 255, 186, 269, 23, 29],⟨areaIndex (1,2,8),true,(144523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[156, 228, 256, 187, 269, 27, 17],⟨areaIndex (1,3,8),true,(62621/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[157, 229, 257, 188, 267, 23, 29],⟨areaIndex (1,8,9),true,(72309/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,3, true⟩,[211, 238, 9, 19, 211],⟨areaIndex (1,3,7),false,(101979/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, true⟩,[212, 239, 10, 20, 210, 208],⟨areaIndex (1,7,9),false,(29571/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, true⟩,[213, 240, 11, 21, 217, 180],⟨areaIndex (2,3,7),false,(241627/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(241627/500000)⟩, ⟨areaIndex (1,7,9),false,(29571/40000)⟩, ⟨areaIndex (1,3,7),false,(101979/200000)⟩,
   ⟨areaIndex (1,8,9),true,(72309/500000)⟩, ⟨areaIndex (1,3,8),true,(62621/250000)⟩, ⟨areaIndex (1,2,8),true,(144523/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(12709/62500)⟩, ⟨areaIndex (1,5,9),true,(19741/100000)⟩, ⟨areaIndex (0,5,9),true,(83121/500000)⟩,
   ⟨areaIndex (3,5,9),false,(286499/500000)⟩, ⟨areaIndex (0,1,4),false,(147371/500000)⟩, ⟨areaIndex (3,4,5),true,(307139/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,3,9, false⟩,[214, 241, 12, 22, 212, 205],⟨areaIndex (3,7,9),false,(18899/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[215, 241, 255, 5, 215],⟨areaIndex (3,4,8),false,(550821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[36, 235, 18, 256, 274, 267, 32],⟨areaIndex (0,5,8),true,(25637/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[209, 23, 241, 244, 147, 17, 11],⟨areaIndex (0,7,9),true,(156333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[210, 24, 242, 245, 29, 33, 30],⟨areaIndex (1,2,7),true,(157117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[211, 25, 243, 246, 219, 26],⟨areaIndex (1,4,7),false,(292269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[212, 26, 244, 247, 29, 33, 13],⟨areaIndex (1,7,9),true,(2453/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[5, 240, 243, 248, 281, 280, 44],⟨areaIndex (0,1,7),true,(110133/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[24, 244],⟨areaIndex (1,3,4),true,(35263/50000)⟩⟩, .regular ⟨.polynomial 23,[28, 6, 246],⟨areaIndex (0,3,5),true,(7559/20000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 271, 241],⟨areaIndex (0,5,7),true,(62837/200000)⟩⟩, .regular ⟨.polynomial 26,[16, 265, 259],⟨areaIndex (1,2,4),true,(330523/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(330523/1000000)⟩, ⟨areaIndex (0,5,7),true,(62837/200000)⟩, ⟨areaIndex (0,3,5),true,(7559/20000)⟩,
   ⟨areaIndex (1,3,4),true,(35263/50000)⟩, ⟨areaIndex (0,1,7),true,(110133/1000000)⟩, ⟨areaIndex (1,7,9),true,(2453/15625)⟩,
   ⟨areaIndex (1,4,7),false,(292269/500000)⟩, ⟨areaIndex (1,2,7),true,(157117/1000000)⟩, ⟨areaIndex (0,7,9),true,(156333/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(25637/200000)⟩, ⟨areaIndex (3,4,8),false,(550821/1000000)⟩, ⟨areaIndex (3,7,9),false,(18899/40000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 38,[16, 29, 249],⟨areaIndex (1,3,5),true,(448799/1000000)⟩⟩, .regular ⟨.polynomial 39,[267, 16, 245],⟨areaIndex (1,4,9),true,(165309/500000)⟩⟩,
   .regular ⟨.polynomial 28,[289, 1, 286, 39, 198],⟨areaIndex (1,2,5),true,(170509/1000000)⟩⟩, .regular ⟨.polynomial 5,[3, 38, 273, 6, 225],⟨areaIndex (1,2,3),true,(14039/125000)⟩⟩,
   .regular ⟨.polynomial 6,[283, 254, 6, 257, 222],⟨areaIndex (0,3,7),true,(174387/1000000)⟩⟩, .regular ⟨.polynomial 30,[1, 256, 8, 268, 198],⟨areaIndex (1,3,9),true,(6591/62500)⟩⟩,
   .regular ⟨.polynomial 7,[9, 256, 5, 259, 224],⟨areaIndex (1,3,7),true,(37549/200000)⟩⟩, .regular ⟨.polynomial 46,[6, 254, 1, 257, 21],⟨areaIndex (3,5,9),true,(10109/100000)⟩⟩,
   .regular ⟨.polynomial 9,[293, 31, 285, 11, 244],⟨areaIndex (1,4,5),true,(115513/1000000)⟩⟩, .regular ⟨.polynomial 11,[209, 259, 10, 262, 201],⟨areaIndex (4,5,7),true,(15143/125000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 276, 258, 295, 283, 13, 16],⟨areaIndex (0,3,8),true,(156767/1000000)⟩⟩, .regular ⟨.polynomial 41,[284, 9, 253, 296, 19, 277, 17],⟨areaIndex (0,8,9),true,(94289/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(94289/1000000)⟩, ⟨areaIndex (0,3,8),true,(156767/1000000)⟩, ⟨areaIndex (4,5,7),true,(15143/125000)⟩,
   ⟨areaIndex (1,4,5),true,(115513/1000000)⟩, ⟨areaIndex (3,5,9),true,(10109/100000)⟩, ⟨areaIndex (1,3,7),true,(37549/200000)⟩,
   ⟨areaIndex (1,3,9),true,(6591/62500)⟩, ⟨areaIndex (0,3,7),true,(174387/1000000)⟩, ⟨areaIndex (1,2,3),true,(14039/125000)⟩,
   ⟨areaIndex (1,2,5),true,(170509/1000000)⟩, ⟨areaIndex (1,4,9),true,(165309/500000)⟩, ⟨areaIndex (1,3,5),true,(448799/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 32,[35, 61, 289, 28, 14, 278, 248],⟨areaIndex (1,5,8),true,(52663/500000)⟩⟩, .regular ⟨.polynomial 33,[2, 22, 262],⟨areaIndex (0,3,5),true,(11811/31250)⟩⟩,
   .regular ⟨.polynomial 15,[218, 2, 258],⟨areaIndex (0,4,9),true,(292433/1000000)⟩⟩, .regular ⟨.polynomial 34,[31, 2, 264],⟨areaIndex (1,3,5),true,(44881/100000)⟩⟩,
   .regular ⟨.polynomial 17,[269, 266, 6],⟨areaIndex (3,4,5),true,(38393/125000)⟩⟩, .regular ⟨.polynomial 45,[20],⟨areaIndex (0,1,4),false,(14737/50000)⟩⟩,
   .regular ⟨.polynomial 35,[1],⟨areaIndex (3,5,9),false,(572993/1000000)⟩⟩, .support 36 ⟨areaIndex (0,3,5), areaIndex (3,5,9), areaIndex (0,5,9), (1023/1000)⟩ [5, 0] ⟨areaIndex (0,5,9),true,(166257/1000000)⟩,
   .support 37 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [4, 1] ⟨areaIndex (1,5,9),true,(98713/500000)⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,5),false,(86607/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[258, 275, 222, 17, 218, 4],⟨areaIndex (0,1,7),false,(270161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, false⟩,[259, 276, 223, 18, 9, 241],⟨areaIndex (3,5,7),false,(67887/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(67887/250000)⟩, ⟨areaIndex (0,1,7),false,(270161/1000000)⟩, ⟨areaIndex (2,3,5),false,(86607/125000)⟩,
   ⟨areaIndex (1,5,9),true,(98713/500000)⟩, ⟨areaIndex (0,5,9),true,(166257/1000000)⟩, ⟨areaIndex (3,5,9),false,(572993/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(14737/50000)⟩, ⟨areaIndex (3,4,5),true,(38393/125000)⟩, ⟨areaIndex (1,3,5),true,(44881/100000)⟩,
   ⟨areaIndex (0,4,9),true,(292433/1000000)⟩, ⟨areaIndex (0,3,5),true,(11811/31250)⟩, ⟨areaIndex (1,5,8),true,(52663/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,5,9, true⟩,[260, 277, 224, 19, 4, 5, 240],⟨areaIndex (5,7,9),false,(593173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[198, 270, 298, 229, 312, 25, 32],⟨areaIndex (1,2,8),true,(18089/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[199, 271, 299, 230, 312, 29, 19],⟨areaIndex (1,3,8),true,(250487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[200, 272, 300, 231, 310, 25, 32],⟨areaIndex (1,8,9),true,(2261/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[200, 271, 301, 37, 184, 20, 275],⟨areaIndex (3,8,9),true,(97927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[255, 281, 295, 2, 255],⟨areaIndex (1,4,8),false,(182409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, true⟩,[256, 282, 296, 3, 259, 107],⟨areaIndex (2,4,8),false,(89259/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[257, 283, 297, 4, 257],⟨areaIndex (3,4,8),false,(275409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,7, false⟩,[258, 284, 298, 5, 38, 285],⟨areaIndex (4,7,8),false,(87589/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,9, false⟩,[259, 285, 299, 6, 255, 284],⟨areaIndex (4,8,9),false,(541147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[40, 279, 62, 300, 318, 311, 35],⟨areaIndex (0,5,8),true,(12819/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[13, 284, 293, 86, 13],⟨areaIndex (3,5,8),false,(52963/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(52963/125000)⟩, ⟨areaIndex (0,5,8),true,(12819/100000)⟩, ⟨areaIndex (4,8,9),false,(541147/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(87589/250000)⟩, ⟨areaIndex (3,4,8),false,(275409/500000)⟩, ⟨areaIndex (2,4,8),false,(89259/200000)⟩,
   ⟨areaIndex (1,4,8),false,(182409/500000)⟩, ⟨areaIndex (3,8,9),true,(97927/1000000)⟩, ⟨areaIndex (1,8,9),true,(2261/15625)⟩,
   ⟨areaIndex (1,3,8),true,(250487/1000000)⟩, ⟨areaIndex (1,2,8),true,(18089/125000)⟩, ⟨areaIndex (5,7,9),false,(593173/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[14, 285, 294, 87, 256, 17],⟨areaIndex (3,8,9),false,(120031/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[255, 27, 287, 290, 193, 22, 17],⟨areaIndex (0,7,9),true,(19543/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[256, 28, 288, 291, 34, 38, 35],⟨areaIndex (1,2,7),true,(78639/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[257, 29, 289, 292, 265, 30],⟨areaIndex (1,4,7),false,(584537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[258, 30, 290, 293, 34, 38, 19],⟨areaIndex (1,7,9),true,(157047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,5, false⟩,[259, 31, 291, 294, 19, 96],⟨areaIndex (2,5,7),false,(582281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,5,8, true⟩,[10, 287, 290, 295, 6, 175],⟨areaIndex (5,7,8),false,(355923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,8,9, true⟩,[11, 288, 291, 296, 6, 9],⟨areaIndex (7,8,9),false,(439477/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[33, 9, 293],⟨areaIndex (0,3,5),true,(377957/1000000)⟩⟩, .regular ⟨.polynomial 25,[10, 318, 288],⟨areaIndex (0,5,7),true,(31419/100000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 312, 306],⟨areaIndex (1,2,4),true,(41339/125000)⟩⟩, .regular ⟨.polynomial 38,[20, 34, 296],⟨areaIndex (1,3,5),true,(448813/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(448813/1000000)⟩, ⟨areaIndex (1,2,4),true,(41339/125000)⟩, ⟨areaIndex (0,5,7),true,(31419/100000)⟩,
   ⟨areaIndex (0,3,5),true,(377957/1000000)⟩, ⟨areaIndex (7,8,9),false,(439477/1000000)⟩, ⟨areaIndex (5,7,8),false,(355923/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(582281/1000000)⟩, ⟨areaIndex (1,7,9),true,(157047/1000000)⟩, ⟨areaIndex (1,4,7),false,(584537/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(78639/500000)⟩, ⟨areaIndex (0,7,9),true,(19543/125000)⟩, ⟨areaIndex (3,8,9),false,(120031/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 39,[314, 20, 292],⟨areaIndex (1,4,9),true,(20669/62500)⟩⟩, .regular ⟨.polynomial 47,[7, 114, 292],⟨areaIndex (2,5,8),false,(392981/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 308, 293],⟨areaIndex (2,7,8),false,(396281/1000000)⟩⟩, .regular ⟨.polynomial 48,[338, 40, 100, 333, 247],⟨areaIndex (0,2,8),true,(64201/500000)⟩⟩,
   .regular ⟨.polynomial 49,[34, 287, 338, 329, 331],⟨areaIndex (0,1,5),false,(5524/15625)⟩⟩, .regular ⟨.polynomial 28,[340, 5, 337, 49, 249],⟨areaIndex (1,2,5),true,(170537/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 48, 324, 57, 276],⟨areaIndex (1,2,3),true,(56169/500000)⟩⟩, .regular ⟨.polynomial 6,[334, 305, 10, 308, 273],⟨areaIndex (0,3,7),true,(174389/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 307, 59, 319, 249],⟨areaIndex (1,3,9),true,(105459/1000000)⟩⟩, .regular ⟨.polynomial 11,[257, 307, 11, 310, 249],⟨areaIndex (4,5,7),true,(24229/200000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 324, 306, 343, 331, 61, 18],⟨areaIndex (0,3,8),true,(4899/31250)⟩⟩, .regular ⟨.polynomial 41,[332, 10, 301, 344, 21, 325, 19],⟨areaIndex (0,8,9),true,(18861/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(18861/200000)⟩, ⟨areaIndex (0,3,8),true,(4899/31250)⟩, ⟨areaIndex (4,5,7),true,(24229/200000)⟩,
   ⟨areaIndex (1,3,9),true,(105459/1000000)⟩, ⟨areaIndex (0,3,7),true,(174389/1000000)⟩, ⟨areaIndex (1,2,3),true,(56169/500000)⟩,
   ⟨areaIndex (1,2,5),true,(170537/1000000)⟩, ⟨areaIndex (0,1,5),false,(5524/15625)⟩, ⟨areaIndex (0,2,8),true,(64201/500000)⟩,
   ⟨areaIndex (2,7,8),false,(396281/1000000)⟩, ⟨areaIndex (2,5,8),false,(392981/1000000)⟩, ⟨areaIndex (1,4,9),true,(20669/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 32,[43, 109, 337, 33, 15, 326, 296],⟨areaIndex (1,5,8),true,(6583/62500)⟩⟩, .regular ⟨.polynomial 33,[2, 26, 310],⟨areaIndex (0,3,5),true,(188979/500000)⟩⟩,
   .regular ⟨.polynomial 15,[266, 2, 306],⟨areaIndex (0,4,9),true,(292449/1000000)⟩⟩, .regular ⟨.polynomial 34,[36, 2, 312],⟨areaIndex (1,3,5),true,(89763/200000)⟩⟩,
   .regular ⟨.polynomial 17,[317, 314, 6],⟨areaIndex (3,4,5),true,(61429/200000)⟩⟩, .regular ⟨.polynomial 17,[283, 315, 7],⟨areaIndex (3,4,7),false,(4469/12500)⟩⟩,
   .regular ⟨.polynomial 35,[1],⟨areaIndex (3,5,9),false,(8953/15625)⟩⟩, .support 36 ⟨areaIndex (0,3,5), areaIndex (3,5,9), areaIndex (0,5,9), (1023/1000)⟩ [5, 0] ⟨areaIndex (0,5,9),true,(8313/50000)⟩,
   .support 37 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [4, 1] ⟨areaIndex (1,5,9),true,(197429/1000000)⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,5),false,(138571/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[243, 315, 343, 274, 357, 23, 31],⟨areaIndex (1,2,8),true,(72387/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[244, 316, 344, 275, 354, 22, 30],⟨areaIndex (1,8,9),true,(144729/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(144729/1000000)⟩, ⟨areaIndex (1,2,8),true,(72387/500000)⟩, ⟨areaIndex (2,3,5),false,(138571/200000)⟩,
   ⟨areaIndex (1,5,9),true,(197429/1000000)⟩, ⟨areaIndex (0,5,9),true,(8313/50000)⟩, ⟨areaIndex (3,5,9),false,(8953/15625)⟩,
   ⟨areaIndex (3,4,7),false,(4469/12500)⟩, ⟨areaIndex (3,4,5),true,(61429/200000)⟩, ⟨areaIndex (1,3,5),true,(89763/200000)⟩,
   ⟨areaIndex (0,4,9),true,(292449/1000000)⟩, ⟨areaIndex (0,3,5),true,(188979/500000)⟩, ⟨areaIndex (1,5,8),true,(6583/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[32, 317, 100, 338, 356, 349, 26],⟨areaIndex (0,5,8),true,(128191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[3, 322, 331, 124, 3],⟨areaIndex (2,3,8),false,(101371/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[4, 323, 332, 125, 4],⟨areaIndex (3,5,8),false,(423703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[5, 324, 333, 126, 295, 8],⟨areaIndex (3,8,9),false,(480123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[294, 18, 326, 329, 232, 13, 8],⟨areaIndex (0,7,9),true,(156347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[295, 19, 327, 330, 22, 30, 23],⟨areaIndex (1,2,7),true,(157331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,3, false⟩,[296, 20, 328, 331, 81, 14],⟨areaIndex (1,3,7),true,(46937/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[297, 21, 329, 332, 22, 30, 10],⟨areaIndex (1,7,9),true,(19633/125000)⟩⟩,
   .regular ⟨.polynomial 23,[21, 7, 329],⟨areaIndex (0,3,5),true,(377959/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 354, 324],⟨areaIndex (0,5,7),true,(314191/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 348, 342],⟨areaIndex (1,2,4),true,(165387/500000)⟩⟩, .regular ⟨.polynomial 39,[349, 11, 327],⟨areaIndex (1,4,9),true,(330729/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(330729/1000000)⟩, ⟨areaIndex (1,2,4),true,(165387/500000)⟩, ⟨areaIndex (0,5,7),true,(314191/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(377959/1000000)⟩, ⟨areaIndex (1,7,9),true,(19633/125000)⟩, ⟨areaIndex (1,3,7),true,(46937/250000)⟩,
   ⟨areaIndex (1,2,7),true,(157331/1000000)⟩, ⟨areaIndex (0,7,9),true,(156347/1000000)⟩, ⟨areaIndex (3,8,9),false,(480123/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(423703/1000000)⟩, ⟨areaIndex (2,3,8),false,(101371/200000)⟩, ⟨areaIndex (0,5,8),true,(128191/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 50,[371, 3, 368, 366, 280],⟨areaIndex (0,2,5),true,(94687/500000)⟩⟩, .regular ⟨.polynomial 28,[372, 21, 369, 30, 281],⟨areaIndex (1,2,5),true,(85273/500000)⟩⟩,
   .regular ⟨.polynomial 5,[3, 29, 356, 89, 308],⟨areaIndex (1,2,3),true,(56173/500000)⟩⟩, .regular ⟨.polynomial 30,[0, 338, 90, 350, 280],⟨areaIndex (1,3,9),true,(5273/50000)⟩⟩,
   .regular ⟨.polynomial 46,[24, 335, 0, 338, 102],⟨areaIndex (3,5,9),true,(50547/500000)⟩⟩, .regular ⟨.polynomial 41,[362, 5, 331, 374, 12, 355, 49],⟨areaIndex (0,8,9),true,(9431/100000)⟩⟩,
   .regular ⟨.polynomial 32,[25, 139, 367, 63, 9, 356, 326],⟨areaIndex (1,5,8),true,(105329/1000000)⟩⟩, .regular ⟨.polynomial 51,[323, 21, 342, 6, 247, 353, 370],⟨areaIndex (2,5,9),false,(804609/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[324, 18, 343, 40, 248, 352, 371],⟨areaIndex (2,8,9),false,(609359/1000000)⟩⟩, .regular ⟨.polynomial 15,[297, 3, 337],⟨areaIndex (0,4,9),true,(146227/500000)⟩⟩,
   .regular ⟨.polynomial 34,[67, 3, 343],⟨areaIndex (1,3,5),true,(28051/62500)⟩⟩, .regular ⟨.polynomial 53,[4, 123, 338],⟨areaIndex (1,5,7),true,(303739/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(303739/1000000)⟩, ⟨areaIndex (1,3,5),true,(28051/62500)⟩, ⟨areaIndex (0,4,9),true,(146227/500000)⟩,
   ⟨areaIndex (2,8,9),false,(609359/1000000)⟩, ⟨areaIndex (2,5,9),false,(804609/1000000)⟩, ⟨areaIndex (1,5,8),true,(105329/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(9431/100000)⟩, ⟨areaIndex (3,5,9),true,(50547/500000)⟩, ⟨areaIndex (1,3,9),true,(5273/50000)⟩,
   ⟨areaIndex (1,2,3),true,(56173/500000)⟩, ⟨areaIndex (1,2,5),true,(85273/500000)⟩, ⟨areaIndex (0,2,5),true,(94687/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[269, 341, 369, 300, 383, 13, 18],⟨areaIndex (1,2,8),true,(72397/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[270, 342, 370, 301, 380, 13, 17],⟨areaIndex (1,8,9),true,(4523/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[316, 40, 348, 351, 380, 379, 13],⟨areaIndex (0,2,7),true,(44817/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[317, 41, 349, 352, 255, 5, 31],⟨areaIndex (0,7,9),true,(39087/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[318, 42, 350, 353, 13, 17, 14],⟨areaIndex (1,2,7),true,(39337/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[319, 43, 351, 354, 13, 17, 32],⟨areaIndex (1,7,9),true,(157069/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 368, 362],⟨areaIndex (1,2,4),true,(165397/500000)⟩⟩, .regular ⟨.polynomial 39,[369, 5, 347],⟨areaIndex (1,4,9),true,(20671/62500)⟩⟩,
   .regular ⟨.polynomial 28,[391, 9, 388, 17, 300],⟨areaIndex (1,2,5),true,(170549/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 17, 375, 108, 327],⟨areaIndex (1,2,3),true,(112349/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[0, 357, 109, 369, 299],⟨areaIndex (1,3,9),true,(105461/1000000)⟩⟩, .regular ⟨.polynomial 54,[98, 358, 3, 42, 333],⟨areaIndex (4,5,9),true,(62801/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(62801/500000)⟩, ⟨areaIndex (1,3,9),true,(105461/1000000)⟩, ⟨areaIndex (1,2,3),true,(112349/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(170549/1000000)⟩, ⟨areaIndex (1,4,9),true,(20671/62500)⟩, ⟨areaIndex (1,2,4),true,(165397/500000)⟩,
   ⟨areaIndex (1,7,9),true,(157069/1000000)⟩, ⟨areaIndex (1,2,7),true,(39337/250000)⟩, ⟨areaIndex (0,7,9),true,(39087/250000)⟩,
   ⟨areaIndex (0,2,7),true,(44817/200000)⟩, ⟨areaIndex (1,8,9),true,(4523/31250)⟩, ⟨areaIndex (1,2,8),true,(72397/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 55,[26, 355, 8, 358, 300],⟨areaIndex (5,7,9),true,(94169/1000000)⟩⟩, .regular ⟨.polynomial 41,[382, 5, 351, 394, 9, 375, 69],⟨areaIndex (0,8,9),true,(94311/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[314, 0, 354],⟨areaIndex (0,4,9),true,(58491/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[284, 356, 384, 315, 398, 8, 10],⟨areaIndex (1,2,8),true,(144801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[285, 357, 385, 316, 395, 8, 10],⟨areaIndex (1,8,9),true,(72369/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[331, 55, 363, 366, 7, 10, 8],⟨areaIndex (1,2,7),true,(78677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[332, 56, 364, 367, 7, 10, 45],⟨areaIndex (1,7,9),true,(157071/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 381, 375],⟨areaIndex (1,2,4),true,(330801/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[382, 3, 360],⟨areaIndex (1,4,9),true,(165369/500000)⟩⟩, .regular ⟨.polynomial 28,[404, 22, 401, 11, 313],⟨areaIndex (1,2,5),true,(3411/20000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 11, 388, 121, 340],⟨areaIndex (1,2,3),true,(2247/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[292, 364, 392, 323, 406, 3, 5],⟨areaIndex (1,2,8),true,(144803/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(144803/1000000)⟩, ⟨areaIndex (1,2,3),true,(2247/20000)⟩, ⟨areaIndex (1,2,5),true,(3411/20000)⟩,
   ⟨areaIndex (1,4,9),true,(165369/500000)⟩, ⟨areaIndex (1,2,4),true,(330801/1000000)⟩, ⟨areaIndex (1,7,9),true,(157071/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(78677/500000)⟩, ⟨areaIndex (1,8,9),true,(72369/500000)⟩, ⟨areaIndex (1,2,8),true,(144801/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(58491/200000)⟩, ⟨areaIndex (0,8,9),true,(94311/1000000)⟩, ⟨areaIndex (5,7,9),true,(94169/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[293, 365, 393, 324, 403, 3, 5],⟨areaIndex (1,8,9),true,(144739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[339, 63, 371, 374, 2, 5, 3],⟨areaIndex (1,2,7),true,(39339/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(39339/250000)⟩, ⟨areaIndex (1,8,9),true,(144739/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(28417066191/125000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,4),false,(14737/50000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(5524/15625)⟩, ⟨areaIndex (0,1,7),true,(110133/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(270161/1000000)⟩, ⟨areaIndex (0,1,8),true,(50403/500000)⟩, ⟨areaIndex (0,1,8),false,(12709/62500)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(369623/1000000)⟩, ⟨areaIndex (0,2,3),true,(15321410737/62500000000)⟩,
   ⟨areaIndex (0,2,3),false,(208572187923/250000000000)⟩, ⟨areaIndex (0,2,4),true,(82524059349/250000000000)⟩, ⟨areaIndex (0,2,4),false,(106407176803/125000000000)⟩,
   ⟨areaIndex (0,2,5),true,(94687/500000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(44817/200000)⟩,
   ⟨areaIndex (0,2,7),false,(184817/250000)⟩, ⟨areaIndex (0,2,8),true,(64201/500000)⟩, ⟨areaIndex (0,2,8),false,(554909/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(692174131407/1000000000000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,3,5),true,(377959/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(174389/1000000)⟩, ⟨areaIndex (0,3,7),false,(464697/1000000)⟩, ⟨areaIndex (0,3,8),true,(4899/31250)⟩,
   ⟨areaIndex (0,3,8),false,(89719/200000)⟩, ⟨areaIndex (0,3,9),true,(121137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(4426208973/8000000000)⟩, ⟨areaIndex (0,4,7),true,(36393/125000)⟩,
   ⟨areaIndex (0,4,7),false,(69691/125000)⟩, ⟨areaIndex (0,4,8),true,(13143/125000)⟩, ⟨areaIndex (0,4,8),false,(46441/125000)⟩,
   ⟨areaIndex (0,4,9),true,(58491/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(314191/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(34189/50000)⟩, ⟨areaIndex (0,5,8),true,(128191/1000000)⟩, ⟨areaIndex (0,5,8),false,(24889/50000)⟩,
   ⟨areaIndex (0,5,9),true,(8313/50000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(248991/1000000)⟩, ⟨areaIndex (0,7,9),true,(39087/250000)⟩, ⟨areaIndex (0,7,9),false,(742619/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(94311/1000000)⟩, ⟨areaIndex (0,8,9),false,(566873/1000000)⟩, ⟨areaIndex (1,2,3),true,(2247/20000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,4),true,(330801/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,5),true,(3411/20000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(39339/250000)⟩,
   ⟨areaIndex (1,2,7),false,(332621/500000)⟩, ⟨areaIndex (1,2,8),true,(144803/1000000)⟩, ⟨areaIndex (1,2,8),false,(8208/15625)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(57864891619/100000000000)⟩, ⟨areaIndex (1,3,4),true,(35263/50000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(28051/62500)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(46937/250000)⟩, ⟨areaIndex (1,3,7),false,(101979/200000)⟩, ⟨areaIndex (1,3,8),true,(250487/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(104461/200000)⟩, ⟨areaIndex (1,3,9),true,(105461/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(115513/1000000)⟩, ⟨areaIndex (1,4,5),false,(5029/8000)⟩, ⟨areaIndex (1,4,7),true,(29141/100000)⟩,
   ⟨areaIndex (1,4,7),false,(584537/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(182409/500000)⟩,
   ⟨areaIndex (1,4,9),true,(165369/500000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,7),true,(303739/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(77027/100000)⟩, ⟨areaIndex (1,5,8),true,(105329/1000000)⟩, ⟨areaIndex (1,5,8),false,(109619/200000)⟩,
   ⟨areaIndex (1,5,9),true,(197429/1000000)⟩, ⟨areaIndex (1,5,9),false,(38925272101/40000000000)⟩, ⟨areaIndex (1,7,8),true,(10541/100000)⟩,
   ⟨areaIndex (1,7,8),false,(58891/200000)⟩, ⟨areaIndex (1,7,9),true,(157071/1000000)⟩, ⟨areaIndex (1,7,9),false,(29571/40000)⟩,
   ⟨areaIndex (1,8,9),true,(144739/1000000)⟩, ⟨areaIndex (1,8,9),false,(595509/1000000)⟩, ⟨areaIndex (2,3,4),true,(151861/500000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),true,(419909788553/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(138571/200000)⟩,
   ⟨areaIndex (2,3,7),true,(58861/500000)⟩, ⟨areaIndex (2,3,7),false,(241627/500000)⟩, ⟨areaIndex (2,3,8),true,(22019/125000)⟩,
   ⟨areaIndex (2,3,8),false,(101371/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(56762810481/125000000000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),false,(348139/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(441023/1000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(89259/200000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),false,(721/1000)⟩, ⟨areaIndex (2,5,7),true,(2823/10000)⟩,
   ⟨areaIndex (2,5,7),false,(582281/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(392981/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),false,(804609/1000000)⟩, ⟨areaIndex (2,7,8),true,(963/10000)⟩,
   ⟨areaIndex (2,7,8),false,(396281/1000000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),false,(56725532459/100000000000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),false,(609359/1000000)⟩, ⟨areaIndex (3,4,5),true,(61429/200000)⟩,
   ⟨areaIndex (3,4,5),false,(4573313019/8000000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(4469/12500)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(275409/500000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(67887/250000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(423703/1000000)⟩, ⟨areaIndex (3,5,9),true,(50547/500000)⟩,
   ⟨areaIndex (3,5,9),false,(8953/15625)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(248991/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(18899/40000)⟩, ⟨areaIndex (3,8,9),true,(97927/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(480123/1000000)⟩, ⟨areaIndex (4,5,7),true,(24229/200000)⟩, ⟨areaIndex (4,5,7),false,(77133/200000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(6709/15625)⟩, ⟨areaIndex (4,5,9),true,(62801/500000)⟩,
   ⟨areaIndex (4,5,9),false,(6062409977/8000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(87589/250000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),false,(541147/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),false,(355923/1000000)⟩, ⟨areaIndex (5,7,9),true,(94169/1000000)⟩, ⟨areaIndex (5,7,9),false,(593173/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),false,(439477/1000000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmmStage0
