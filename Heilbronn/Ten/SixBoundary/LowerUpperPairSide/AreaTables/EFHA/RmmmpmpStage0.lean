module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmpStage0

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
   Bracket.fact (1,4,8) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(6062409977/8000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(4573313019/8000000000)⟩,
   ⟨areaIndex (2,3,9),false,(56762810481/125000000000)⟩, ⟨areaIndex (1,5,9),false,(38925272101/40000000000)⟩, ⟨areaIndex (1,4,5),false,(5029/8000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,9),false,(57864891619/100000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(4426208973/8000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(692174131407/1000000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(106407176803/125000000000)⟩, ⟨areaIndex (0,1,5),false,(31034510757/62500000000)⟩,
   ⟨areaIndex (0,1,4),false,(145764953699/250000000000)⟩, ⟨areaIndex (0,1,3),false,(9990715739/15625000000)⟩, ⟨areaIndex (0,1,2),false,(28417066191/125000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(419909788553/1000000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(26905170829/62500000000)⟩, ⟨areaIndex (1,3,4),true,(377368757/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(82524059349/250000000000)⟩, ⟨areaIndex (0,2,3),true,(15321410737/62500000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (5029/8000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (9990715739/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (419909788553/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (26905170829/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (377368757/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,4,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 8 3 4 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 7 8 0 2 3 4

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,3,4,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,5,7,8)

def clause11 : Clause := [(relation11.index facts false).getD []]

def terms12 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[(0,3,4),(0,1,4)]), ((-20164/15625),[(0,3,4)]), ((20164/15625),[(1,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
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
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation16 : Relation := .fan (0,1,4) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,3,5) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (2,3,4) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,5,7) 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 8 0 1 2 3

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation29 : Relation := .six 4 8 0 1 3 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,5,7) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨0,1,3,4,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 9 0 2 3 4

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,4,5,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[(1,3,5),(3,5,9)]), ((-1023/1000),[(1,3,5)]), ((-1023/1000),[(1,5,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨0,1,3,8,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 3 7 1 4 5 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation46 : Relation := .fan (0,4,7) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨4,0,1,3,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 1 8 0 2 3 4

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 1 8 0 3 4 9

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 5 0 3 4 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 8 0 3 4 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   clause12_holds S hbox hs,
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hbox hs,
   clause37_holds S hbox hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   clause45_holds S hs,
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 50, 31],⟨areaIndex (0,3,7),false,(476841/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 32, 29],⟨areaIndex (4,5,7),false,(77133/200000)⟩⟩,
   .regular ⟨.polynomial 2,[63, 55, 62, 58, 18],⟨areaIndex (0,1,3),true,(31233/200000)⟩⟩, .regular ⟨.polynomial 3,[64, 46, 63, 48, 22],⟨areaIndex (1,2,4),true,(95467/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 32, 56, 35, 6],⟨areaIndex (0,3,7),true,(15829/100000)⟩⟩, .regular ⟨.polynomial 5,[43, 33, 42, 36, 7],⟨areaIndex (2,3,7),true,(1137/10000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 34, 54, 37, 5],⟨areaIndex (4,5,7),true,(27207/250000)⟩⟩, .regular ⟨.polynomial 7,[39, 53, 35, 56, 38, 54, 5],⟨areaIndex (0,3,8),true,(11213/100000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 31, 46, 54, 63, 34, 21],⟨areaIndex (2,7,8),true,(93591/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 56, 36],⟨areaIndex (0,3,5),true,(29813/100000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 45, 41],⟨areaIndex (2,3,4),true,(2997/10000)⟩⟩, .regular ⟨.polynomial 11,[44, 2, 33],⟨areaIndex (2,5,7),true,(279591/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(279591/1000000)⟩, ⟨areaIndex (2,3,4),true,(2997/10000)⟩, ⟨areaIndex (0,3,5),true,(29813/100000)⟩,
   ⟨areaIndex (2,7,8),true,(93591/1000000)⟩, ⟨areaIndex (0,3,8),true,(11213/100000)⟩, ⟨areaIndex (4,5,7),true,(27207/250000)⟩,
   ⟨areaIndex (2,3,7),true,(1137/10000)⟩, ⟨areaIndex (0,3,7),true,(15829/100000)⟩, ⟨areaIndex (1,2,4),true,(95467/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(31233/200000)⟩, ⟨areaIndex (4,5,7),false,(77133/200000)⟩, ⟨areaIndex (0,3,7),false,(476841/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.polynomial 12,[10],⟨areaIndex (0,3,4),false,(168767/200000)⟩⟩,
   .support 13 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [64, 32] ⟨areaIndex (1,4,7),true,(119983/1000000)⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (2,4,5),false,(7003/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,5, false⟩,[34, 56, 65, 74, 33, 27],⟨areaIndex (0,5,8),false,(22799/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[35, 57, 66, 75, 76, 22],⟨areaIndex (1,5,8),false,(51657/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[4, 49, 68, 13, 4],⟨areaIndex (0,3,7),false,(94367/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,4, false⟩,[5, 50, 69, 14, 5],⟨areaIndex (0,4,7),false,(118509/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[6, 51, 70, 15, 81, 65, 16],⟨areaIndex (1,2,7),true,(46731/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[1, 44, 67, 70, 74, 16],⟨areaIndex (0,3,8),true,(133767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[27, 46, 61, 62, 1, 57, 10],⟨areaIndex (2,7,8),true,(3771/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[7, 47, 56, 57, 84, 83, 82],⟨areaIndex (0,1,8),true,(1177/10000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(1177/10000)⟩, ⟨areaIndex (2,7,8),true,(3771/31250)⟩, ⟨areaIndex (0,3,8),true,(133767/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(46731/500000)⟩, ⟨areaIndex (0,4,7),false,(118509/200000)⟩, ⟨areaIndex (0,3,7),false,(94367/200000)⟩,
   ⟨areaIndex (1,5,8),false,(51657/125000)⟩, ⟨areaIndex (0,5,8),false,(22799/50000)⟩, ⟨areaIndex (2,4,5),false,(7003/10000)⟩,
   ⟨areaIndex (1,4,7),true,(119983/1000000)⟩, ⟨areaIndex (0,3,4),false,(168767/200000)⟩, ⟨areaIndex (0,1,3),false,(153/500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[26, 17, 52, 55, 77, 14],⟨areaIndex (0,3,7),true,(80701/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[27, 18, 53, 56, 11, 76],⟨areaIndex (0,4,7),false,(554151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[28, 19, 54, 57, 38, 37],⟨areaIndex (0,5,7),false,(34189/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,5, false⟩,[29, 20, 55, 58, 33, 32],⟨areaIndex (1,5,7),false,(77027/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[30, 21, 56, 59, 17, 65],⟨areaIndex (2,3,7),true,(29267/250000)⟩⟩, .support 15 ⟨areaIndex (0,3,4), areaIndex (0,1,4), areaIndex (1,3,4), (20164/15625)⟩ [82, 47] ⟨areaIndex (1,3,4),true,(380443/1000000)⟩,
   .regular ⟨.polynomial 16,[6, 79, 70],⟨areaIndex (0,1,4),true,(3037/10000)⟩⟩, .regular ⟨.polynomial 17,[9, 78, 58],⟨areaIndex (0,3,5),true,(319767/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 67, 63],⟨areaIndex (2,3,4),true,(75767/250000)⟩⟩, .regular ⟨.polynomial 19,[66, 10, 55],⟨areaIndex (2,5,7),true,(19167/62500)⟩⟩,
   .regular ⟨.polynomial 2,[95, 87, 3, 90, 50],⟨areaIndex (0,1,3),true,(81639/500000)⟩⟩, .regular ⟨.polynomial 20,[88, 81, 10, 84, 9],⟨areaIndex (0,3,8),true,(143557/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(143557/1000000)⟩, ⟨areaIndex (0,1,3),true,(81639/500000)⟩, ⟨areaIndex (2,5,7),true,(19167/62500)⟩,
   ⟨areaIndex (2,3,4),true,(75767/250000)⟩, ⟨areaIndex (0,3,5),true,(319767/1000000)⟩, ⟨areaIndex (0,1,4),true,(3037/10000)⟩,
   ⟨areaIndex (1,3,4),true,(380443/1000000)⟩, ⟨areaIndex (2,3,7),true,(29267/250000)⟩, ⟨areaIndex (1,5,7),false,(77027/100000)⟩,
   ⟨areaIndex (0,5,7),false,(34189/50000)⟩, ⟨areaIndex (0,4,7),false,(554151/1000000)⟩, ⟨areaIndex (0,3,7),true,(80701/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 3,[97, 6, 5, 81, 23],⟨areaIndex (1,2,4),true,(8317/40000)⟩⟩, .regular ⟨.polynomial 21,[98, 79, 96, 82, 24],⟨areaIndex (1,2,5),true,(159097/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[91, 66, 6, 69, 40],⟨areaIndex (0,3,7),true,(82461/500000)⟩⟩, .regular ⟨.polynomial 22,[9, 67, 81, 70, 41],⟨areaIndex (1,3,7),true,(131923/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 68, 77, 71, 42],⟨areaIndex (2,3,7),true,(7351/62500)⟩⟩, .regular ⟨.polynomial 6,[91, 69, 89, 72, 22],⟨areaIndex (4,5,7),true,(109983/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[103, 72, 87, 91, 98, 82, 29],⟨areaIndex (2,4,8),true,(93781/500000)⟩⟩, .regular ⟨.polynomial 9,[7, 90, 70],⟨areaIndex (0,3,5),true,(329557/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 79, 75],⟨areaIndex (2,3,4),true,(4744/15625)⟩⟩, .regular ⟨.polynomial 24,[2, 78, 69],⟨areaIndex (2,4,5),true,(186781/500000)⟩⟩,
   .regular ⟨.polynomial 12,[11],⟨areaIndex (0,3,4),false,(418361/500000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (2,4,9),false,(313219/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(313219/500000)⟩, ⟨areaIndex (0,3,4),false,(418361/500000)⟩, ⟨areaIndex (2,4,5),true,(186781/500000)⟩,
   ⟨areaIndex (2,3,4),true,(4744/15625)⟩, ⟨areaIndex (0,3,5),true,(329557/1000000)⟩, ⟨areaIndex (2,4,8),true,(93781/500000)⟩,
   ⟨areaIndex (4,5,7),true,(109983/1000000)⟩, ⟨areaIndex (2,3,7),true,(7351/62500)⟩, ⟨areaIndex (1,3,7),true,(131923/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(82461/500000)⟩, ⟨areaIndex (1,2,5),true,(159097/1000000)⟩, ⟨areaIndex (1,2,4),true,(8317/40000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 14,[3],⟨areaIndex (2,4,5),false,(10881/15625)⟩⟩, .regular ⟨.polynomial 14,[3],⟨areaIndex (2,3,4),false,(313219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[3, 81, 100, 11, 3],⟨areaIndex (0,3,7),false,(232361/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[4, 82, 101, 12, 112, 96, 14],⟨areaIndex (1,2,7),true,(28913/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[26, 75, 98, 101, 105, 13],⟨areaIndex (0,3,8),true,(144147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[58, 77, 92, 93, 1, 88, 19],⟨areaIndex (2,7,8),true,(63981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, true⟩,[4, 85, 89, 13, 57, 6],⟨areaIndex (2,7,9),false,(253927/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[6, 79, 88, 12, 116, 24, 114],⟨areaIndex (0,1,8),true,(60569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[58, 14, 84, 87, 109, 12],⟨areaIndex (0,3,7),true,(33303/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[59, 15, 85, 88, 10, 108],⟨areaIndex (0,4,7),false,(68669/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[60, 16, 86, 89, 103, 21, 20],⟨areaIndex (1,2,7),true,(122449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[61, 17, 87, 90, 14, 96],⟨areaIndex (2,3,7),true,(23541/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(23541/200000)⟩, ⟨areaIndex (1,2,7),true,(122449/1000000)⟩, ⟨areaIndex (0,4,7),false,(68669/125000)⟩,
   ⟨areaIndex (0,3,7),true,(33303/200000)⟩, ⟨areaIndex (0,1,8),true,(60569/500000)⟩, ⟨areaIndex (2,7,9),false,(253927/500000)⟩,
   ⟨areaIndex (2,7,8),true,(63981/500000)⟩, ⟨areaIndex (0,3,8),true,(144147/1000000)⟩, ⟨areaIndex (1,2,7),true,(28913/250000)⟩,
   ⟨areaIndex (0,3,7),false,(232361/500000)⟩, ⟨areaIndex (2,3,4),false,(313219/500000)⟩, ⟨areaIndex (2,4,5),false,(10881/15625)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,4, false⟩,[62, 18, 88, 91, 10, 14],⟨areaIndex (2,4,7),false,(72369/200000)⟩⟩, .regular ⟨.polynomial 16,[5, 110, 101],⟨areaIndex (0,1,4),true,(153569/500000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 109, 89],⟨areaIndex (0,3,5),true,(330147/1000000)⟩⟩, .regular ⟨.polynomial 18,[3, 98, 94],⟨areaIndex (2,3,4),true,(60741/200000)⟩⟩,
   .regular ⟨.polynomial 19,[97, 10, 86],⟨areaIndex (2,5,7),true,(156981/500000)⟩⟩, .regular ⟨.polynomial 2,[126, 118, 3, 121, 81],⟨areaIndex (0,1,3),true,(41067/250000)⟩⟩,
   .regular ⟨.polynomial 26,[127, 13, 10, 122, 53],⟨areaIndex (0,2,8),true,(28171/200000)⟩⟩, .regular ⟨.polynomial 20,[120, 113, 10, 116, 9],⟨areaIndex (0,3,8),true,(36419/250000)⟩⟩,
   .regular ⟨.polynomial 3,[129, 38, 6, 113, 55],⟨areaIndex (1,2,4),true,(20897/100000)⟩⟩, .regular ⟨.polynomial 27,[125, 98, 122, 105, 19],⟨areaIndex (0,3,9),true,(139423/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[123, 98, 7, 101, 72],⟨areaIndex (0,3,7),true,(166611/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 99, 108, 102, 73],⟨areaIndex (2,3,7),true,(117719/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(117719/1000000)⟩, ⟨areaIndex (0,3,7),true,(166611/1000000)⟩, ⟨areaIndex (0,3,9),true,(139423/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(20897/100000)⟩, ⟨areaIndex (0,3,8),true,(36419/250000)⟩, ⟨areaIndex (0,2,8),true,(28171/200000)⟩,
   ⟨areaIndex (0,1,3),true,(41067/250000)⟩, ⟨areaIndex (2,5,7),true,(156981/500000)⟩, ⟨areaIndex (2,3,4),true,(60741/200000)⟩,
   ⟨areaIndex (0,3,5),true,(330147/1000000)⟩, ⟨areaIndex (0,1,4),true,(153569/500000)⟩, ⟨areaIndex (2,4,7),false,(72369/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 6,[122, 100, 120, 103, 21],⟨areaIndex (4,5,7),true,(55833/500000)⟩⟩, .regular ⟨.polynomial 9,[5, 120, 100],⟨areaIndex (0,3,5),true,(82919/250000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 109, 105],⟨areaIndex (2,3,4),true,(303719/1000000)⟩⟩, .regular ⟨.polynomial 12,[9],⟨areaIndex (0,3,4),false,(208933/250000)⟩⟩,
   .support 28 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [6, 63] ⟨areaIndex (1,3,9),true,(48859/500000)⟩, .regular ⟨.polynomial 14,[2],⟨areaIndex (2,4,5),false,(696281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[94, 35, 127, 11, 8, 114, 107],⟨areaIndex (3,8,9),true,(25807/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[3, 110, 129, 8, 3],⟨areaIndex (0,3,7),false,(115933/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[22, 103, 126, 129, 133, 9],⟨areaIndex (0,3,8),true,(145693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[86, 105, 120, 121, 22, 116, 16],⟨areaIndex (2,7,8),true,(65023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[4, 106, 115, 39, 143, 20, 141],⟨areaIndex (0,1,8),true,(121601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[5, 107, 116, 40, 33, 85],⟨areaIndex (3,4,8),false,(132003/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(132003/250000)⟩, ⟨areaIndex (0,1,8),true,(121601/1000000)⟩, ⟨areaIndex (2,7,8),true,(65023/500000)⟩,
   ⟨areaIndex (0,3,8),true,(145693/1000000)⟩, ⟨areaIndex (0,3,7),false,(115933/250000)⟩, ⟨areaIndex (3,8,9),true,(25807/250000)⟩,
   ⟨areaIndex (2,4,5),false,(696281/1000000)⟩, ⟨areaIndex (1,3,9),true,(48859/500000)⟩, ⟨areaIndex (0,3,4),false,(208933/250000)⟩,
   ⟨areaIndex (2,3,4),true,(303719/1000000)⟩, ⟨areaIndex (0,3,5),true,(82919/250000)⟩, ⟨areaIndex (4,5,7),true,(55833/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[86, 11, 112, 115, 137, 10],⟨areaIndex (0,3,7),true,(166859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[87, 12, 113, 116, 9, 136],⟨areaIndex (0,4,7),false,(137171/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[88, 13, 114, 117, 131, 17, 48],⟨areaIndex (1,2,7),true,(122619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[89, 14, 115, 118, 12, 124],⟨areaIndex (2,3,7),true,(58861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,3,4, true⟩,[4, 111, 114, 119, 4],⟨areaIndex (3,4,7),false,(85503/250000)⟩⟩, .regular ⟨.polynomial 16,[6, 138, 129],⟨areaIndex (0,1,4),true,(307601/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 137, 117],⟨areaIndex (0,3,5),true,(331693/1000000)⟩⟩, .regular ⟨.polynomial 18,[3, 126, 122],⟨areaIndex (2,3,4),true,(151861/500000)⟩⟩,
   .regular ⟨.polynomial 19,[125, 10, 114],⟨areaIndex (2,5,7),true,(158023/500000)⟩⟩, .regular ⟨.polynomial 2,[154, 146, 3, 149, 109],⟨areaIndex (0,1,3),true,(164401/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[147, 140, 9, 143, 8],⟨areaIndex (0,3,8),true,(18239/125000)⟩⟩, .regular ⟨.polynomial 3,[156, 65, 5, 140, 82],⟨areaIndex (1,2,4),true,(209111/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(209111/1000000)⟩, ⟨areaIndex (0,3,8),true,(18239/125000)⟩, ⟨areaIndex (0,1,3),true,(164401/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(158023/500000)⟩, ⟨areaIndex (2,3,4),true,(151861/500000)⟩, ⟨areaIndex (0,3,5),true,(331693/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(307601/1000000)⟩, ⟨areaIndex (3,4,7),false,(85503/250000)⟩, ⟨areaIndex (2,3,7),true,(58861/500000)⟩,
   ⟨areaIndex (1,2,7),true,(122619/1000000)⟩, ⟨areaIndex (0,4,7),false,(137171/250000)⟩, ⟨areaIndex (0,3,7),true,(166859/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 4,[149, 124, 5, 127, 98],⟨areaIndex (0,3,7),true,(83431/500000)⟩⟩, .regular ⟨.polynomial 6,[147, 125, 145, 128, 17],⟨areaIndex (4,5,7),true,(22381/200000)⟩⟩,
   .regular ⟨.polynomial 29,[21, 147, 28, 138, 155, 128, 85],⟨areaIndex (4,8,9),true,(78433/500000)⟩⟩, .regular ⟨.polynomial 9,[4, 146, 126],⟨areaIndex (0,3,5),true,(41489/125000)⟩⟩,
   .regular ⟨.polynomial 12,[6],⟨areaIndex (0,3,4),false,(835599/1000000)⟩⟩, .regular ⟨.polynomial 14,[9],⟨areaIndex (2,4,5),false,(348139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[1, 133, 152, 5, 1],⟨areaIndex (0,3,7),false,(463599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[76, 125, 149, 150, 159, 140, 15],⟨areaIndex (2,3,8),true,(22019/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[109, 128, 143, 144, 17, 139, 11],⟨areaIndex (2,7,8),true,(130379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[3, 129, 138, 62, 166, 15, 164],⟨areaIndex (0,1,8),true,(121663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[4, 130, 139, 63, 4],⟨areaIndex (4,5,8),false,(103929/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[109, 9, 135, 138, 160, 7],⟨areaIndex (0,3,7),true,(83449/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(83449/500000)⟩, ⟨areaIndex (4,5,8),false,(103929/250000)⟩, ⟨areaIndex (0,1,8),true,(121663/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(130379/1000000)⟩, ⟨areaIndex (2,3,8),true,(22019/125000)⟩, ⟨areaIndex (0,3,7),false,(463599/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(348139/500000)⟩, ⟨areaIndex (0,3,4),false,(835599/1000000)⟩, ⟨areaIndex (0,3,5),true,(41489/125000)⟩,
   ⟨areaIndex (4,8,9),true,(78433/500000)⟩, ⟨areaIndex (4,5,7),true,(22381/200000)⟩, ⟨areaIndex (0,3,7),true,(83431/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[110, 10, 136, 139, 7, 159],⟨areaIndex (0,4,7),false,(109719/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[111, 11, 137, 140, 154, 13, 71],⟨areaIndex (1,2,7),true,(61321/500000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 159, 150],⟨areaIndex (0,1,4),true,(307663/1000000)⟩⟩, .regular ⟨.polynomial 19,[144, 6, 133],⟨areaIndex (2,5,7),true,(316379/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[173, 165, 1, 168, 128],⟨areaIndex (0,1,3),true,(164419/1000000)⟩⟩, .regular ⟨.polynomial 20,[166, 159, 5, 162, 4],⟨areaIndex (0,3,8),true,(72971/500000)⟩⟩,
   .regular ⟨.polynomial 3,[175, 84, 3, 159, 101],⟨areaIndex (1,2,4),true,(20913/100000)⟩⟩, .regular ⟨.polynomial 6,[165, 143, 163, 146, 12],⟨areaIndex (4,5,7),true,(111937/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 163, 143],⟨areaIndex (0,3,5),true,(165971/500000)⟩⟩, .regular ⟨.polynomial 12,[4],⟨areaIndex (0,3,4),false,(835581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[0, 149, 168, 10, 0],⟨areaIndex (0,3,7),false,(463581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[10, 142, 165, 168, 180, 4, 9],⟨areaIndex (1,2,8),true,(117711/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(117711/1000000)⟩, ⟨areaIndex (0,3,7),false,(463581/1000000)⟩, ⟨areaIndex (0,3,4),false,(835581/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(165971/500000)⟩, ⟨areaIndex (4,5,7),true,(111937/1000000)⟩, ⟨areaIndex (1,2,4),true,(20913/100000)⟩,
   ⟨areaIndex (0,3,8),true,(72971/500000)⟩, ⟨areaIndex (0,1,3),true,(164419/1000000)⟩, ⟨areaIndex (2,5,7),true,(316379/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(307663/1000000)⟩, ⟨areaIndex (1,2,7),true,(61321/500000)⟩, ⟨areaIndex (0,4,7),false,(109719/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[11, 143, 166, 169, 7, 90, 80],⟨areaIndex (1,3,8),true,(179561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[126, 145, 160, 161, 11, 156, 9],⟨areaIndex (2,7,8),true,(2038/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[72, 153, 157, 34, 2, 1, 162],⟨areaIndex (1,7,8),true,(109519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[21, 147, 156, 80, 184, 12, 182],⟨areaIndex (0,1,8),true,(121671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[126, 8, 152, 155, 177, 7],⟨areaIndex (0,3,7),true,(166903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[127, 9, 153, 156, 7, 176],⟨areaIndex (0,4,7),false,(274291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,2, false⟩,[128, 10, 154, 157, 171, 11, 88],⟨areaIndex (1,2,7),true,(24529/200000)⟩⟩, .regular ⟨.polynomial 16,[3, 176, 167],⟨areaIndex (0,1,4),true,(307671/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[167, 5, 150],⟨areaIndex (1,5,7),true,(295519/1000000)⟩⟩, .regular ⟨.polynomial 19,[162, 7, 151],⟨areaIndex (2,5,7),true,(19777/62500)⟩⟩,
   .regular ⟨.polynomial 2,[191, 183, 2, 186, 146],⟨areaIndex (0,1,3),true,(164421/1000000)⟩⟩, .regular ⟨.polynomial 2,[192, 184, 3, 187, 118],⟨areaIndex (0,2,4),true,(228701/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(228701/500000)⟩, ⟨areaIndex (0,1,3),true,(164421/1000000)⟩, ⟨areaIndex (2,5,7),true,(19777/62500)⟩,
   ⟨areaIndex (1,5,7),true,(295519/1000000)⟩, ⟨areaIndex (0,1,4),true,(307671/1000000)⟩, ⟨areaIndex (1,2,7),true,(24529/200000)⟩,
   ⟨areaIndex (0,4,7),false,(274291/500000)⟩, ⟨areaIndex (0,3,7),true,(166903/1000000)⟩, ⟨areaIndex (0,1,8),true,(121671/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(109519/1000000)⟩, ⟨areaIndex (2,7,8),true,(2038/15625)⟩, ⟨areaIndex (1,3,8),true,(179561/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 2,[119, 148, 193, 185, 4],⟨areaIndex (0,2,3),false,(636859/1000000)⟩⟩, .regular ⟨.polynomial 31,[120, 143, 190, 186, 5],⟨areaIndex (0,3,9),false,(665581/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[121, 144, 6, 64, 187],⟨areaIndex (0,1,9),false,(163131/500000)⟩⟩, .regular ⟨.polynomial 32,[194, 65, 192, 18, 122],⟨areaIndex (0,5,9),true,(143257/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[189, 182, 11, 185, 10],⟨areaIndex (0,3,8),true,(145947/1000000)⟩⟩, .regular ⟨.polynomial 3,[198, 107, 9, 182, 124],⟨areaIndex (1,2,4),true,(52283/250000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 174, 192, 46, 5],⟨areaIndex (2,4,9),true,(55573/500000)⟩⟩, .regular ⟨.polynomial 6,[189, 167, 187, 170, 20],⟨areaIndex (4,5,7),true,(111941/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[48, 197, 193, 184, 8, 63, 7],⟨areaIndex (1,4,9),true,(215879/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 188, 168],⟨areaIndex (0,3,5),true,(331947/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[173, 170, 2],⟨areaIndex (3,4,5),true,(297941/1000000)⟩⟩, .regular ⟨.polynomial 12,[12],⟨areaIndex (0,3,4),false,(835579/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(835579/1000000)⟩, ⟨areaIndex (3,4,5),true,(297941/1000000)⟩, ⟨areaIndex (0,3,5),true,(331947/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(215879/1000000)⟩, ⟨areaIndex (4,5,7),true,(111941/1000000)⟩, ⟨areaIndex (2,4,9),true,(55573/500000)⟩,
   ⟨areaIndex (1,2,4),true,(52283/250000)⟩, ⟨areaIndex (0,3,8),true,(145947/1000000)⟩, ⟨areaIndex (0,5,9),true,(143257/1000000)⟩,
   ⟨areaIndex (0,1,9),false,(163131/500000)⟩, ⟨areaIndex (0,3,9),false,(665581/1000000)⟩, ⟨areaIndex (0,2,3),false,(636859/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 36,[16],⟨areaIndex (1,3,4),false,(692329/1000000)⟩⟩, .regular ⟨.polynomial 37,[2],⟨areaIndex (3,5,9),false,(145549/250000)⟩⟩,
   .support 38 ⟨areaIndex (1,3,5), areaIndex (3,5,9), areaIndex (1,5,9), (1023/1000)⟩ [188, 0] ⟨areaIndex (1,5,9),true,(46373/250000)⟩, .regular ⟨.polynomial 39,[4],⟨areaIndex (2,3,5),false,(702059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[166, 188, 197, 24, 202, 192, 9],⟨areaIndex (2,8,9),true,(48393/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,1, true⟩,[5, 180, 199, 24, 136, 167],⟨areaIndex (0,1,7),false,(85131/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[6, 181, 200, 25, 6],⟨areaIndex (0,3,7),false,(463579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, true⟩,[7, 182, 201, 26, 138, 6],⟨areaIndex (1,3,7),false,(209081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,3,5, false⟩,[8, 183, 202, 27, 10, 154],⟨areaIndex (3,5,7),false,(140107/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,5,9, true⟩,[9, 184, 203, 28, 17, 7, 153],⟨areaIndex (5,7,9),false,(598879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, true⟩,[10, 184, 203, 17, 20, 164],⟨areaIndex (0,8,9),false,(562379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[29, 178, 201, 204, 216, 17, 28],⟨areaIndex (1,2,8),true,(117713/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(117713/1000000)⟩, ⟨areaIndex (0,8,9),false,(562379/1000000)⟩, ⟨areaIndex (5,7,9),false,(598879/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(140107/500000)⟩, ⟨areaIndex (1,3,7),false,(209081/500000)⟩, ⟨areaIndex (0,3,7),false,(463579/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(85131/200000)⟩, ⟨areaIndex (2,8,9),true,(48393/500000)⟩, ⟨areaIndex (2,3,5),false,(702059/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(46373/250000)⟩, ⟨areaIndex (3,5,9),false,(145549/250000)⟩, ⟨areaIndex (1,3,4),false,(692329/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[30, 179, 202, 205, 25, 126, 116],⟨areaIndex (1,3,8),true,(179563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,5, false⟩,[12, 188, 142, 117, 119, 9, 55],⟨areaIndex (2,5,7),false,(1829/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[163, 182, 197, 198, 31, 193, 28],⟨areaIndex (2,7,8),true,(3261/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,9, true⟩,[109, 190, 194, 71, 213, 25, 169],⟨areaIndex (0,7,9),false,(351907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[58, 184, 193, 117, 221, 32, 219],⟨areaIndex (0,1,8),true,(121673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,4, true⟩,[3, 183, 2, 194, 59, 196],⟨areaIndex (2,4,8),false,(230113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,3, false⟩,[164, 22, 190, 193, 215, 20],⟨areaIndex (0,3,7),true,(20863/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[165, 23, 191, 194, 19, 214],⟨areaIndex (0,4,7),false,(548581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[166, 24, 192, 195, 19, 205],⟨areaIndex (1,4,7),false,(421681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[167, 25, 193, 196, 88, 24, 18],⟨areaIndex (1,7,9),true,(6561/50000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 215, 206],⟨areaIndex (0,1,4),true,(307673/1000000)⟩⟩, .regular ⟨.polynomial 19,[200, 8, 189],⟨areaIndex (2,5,7),true,(7911/25000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(7911/25000)⟩, ⟨areaIndex (0,1,4),true,(307673/1000000)⟩, ⟨areaIndex (1,7,9),true,(6561/50000)⟩,
   ⟨areaIndex (1,4,7),false,(421681/1000000)⟩, ⟨areaIndex (0,4,7),false,(548581/1000000)⟩, ⟨areaIndex (0,3,7),true,(20863/125000)⟩,
   ⟨areaIndex (2,4,8),false,(230113/500000)⟩, ⟨areaIndex (0,1,8),true,(121673/1000000)⟩, ⟨areaIndex (0,7,9),false,(351907/500000)⟩,
   ⟨areaIndex (2,7,8),true,(3261/25000)⟩, ⟨areaIndex (2,5,7),false,(1829/3125)⟩, ⟨areaIndex (1,3,8),true,(179563/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 2,[229, 221, 1, 224, 184],⟨areaIndex (0,1,3),true,(82211/500000)⟩⟩, .regular ⟨.polynomial 2,[230, 222, 2, 225, 156],⟨areaIndex (0,2,4),true,(114351/250000)⟩⟩,
   .regular ⟨.polynomial 2,[157, 186, 231, 223, 3],⟨areaIndex (0,2,3),false,(318427/500000)⟩⟩, .regular ⟨.polynomial 40,[232, 29, 230, 227, 158],⟨areaIndex (0,2,5),true,(175389/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[233, 35, 11, 228, 159],⟨areaIndex (0,2,8),true,(141831/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 103, 230, 226, 160],⟨areaIndex (0,4,9),true,(175553/500000)⟩⟩,
   .regular ⟨.polynomial 31,[161, 184, 231, 227, 7],⟨areaIndex (0,3,9),false,(665577/1000000)⟩⟩, .regular ⟨.polynomial 32,[234, 105, 232, 33, 162],⟨areaIndex (0,5,9),true,(143259/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 106, 233, 39, 163],⟨areaIndex (0,8,9),true,(49897/500000)⟩⟩, .regular ⟨.polynomial 3,[238, 147, 10, 222, 164],⟨areaIndex (1,2,4),true,(209133/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 214, 232, 86, 7],⟨areaIndex (2,4,9),true,(111147/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 34, 10, 87, 232],⟨areaIndex (1,2,3),false,(563363/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(563363/1000000)⟩, ⟨areaIndex (2,4,9),true,(111147/1000000)⟩, ⟨areaIndex (1,2,4),true,(209133/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(49897/500000)⟩, ⟨areaIndex (0,5,9),true,(143259/1000000)⟩, ⟨areaIndex (0,3,9),false,(665577/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(175553/500000)⟩, ⟨areaIndex (0,2,8),true,(141831/1000000)⟩, ⟨areaIndex (0,2,5),true,(175389/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(318427/500000)⟩, ⟨areaIndex (0,2,4),true,(114351/250000)⟩, ⟨areaIndex (0,1,3),true,(82211/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 6,[230, 208, 228, 211, 29],⟨areaIndex (4,5,7),true,(55971/500000)⟩⟩, .regular ⟨.polynomial 43,[52, 206, 15, 209, 29],⟨areaIndex (5,7,9),true,(94907/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[90, 239, 235, 226, 12, 105, 11],⟨areaIndex (1,4,9),true,(215881/1000000)⟩⟩, .regular ⟨.polynomial 44,[224, 208, 36, 214, 0, 211, 31],⟨areaIndex (4,5,9),true,(37829/250000)⟩⟩,
   .regular ⟨.polynomial 35,[215, 212, 3],⟨areaIndex (3,4,5),true,(148971/500000)⟩⟩, .regular ⟨.polynomial 12,[16],⟨areaIndex (0,3,4),false,(417789/500000)⟩⟩,
   .regular ⟨.polynomial 36,[19],⟨areaIndex (1,3,4),false,(692327/1000000)⟩⟩, .regular ⟨.polynomial 37,[2],⟨areaIndex (3,5,9),false,(116439/200000)⟩⟩,
   .regular ⟨.polynomial 39,[3],⟨areaIndex (2,3,5),false,(351029/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, true⟩,[3, 220, 239, 26, 18, 205],⟨areaIndex (0,2,7),false,(684923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[4, 221, 240, 27, 4],⟨areaIndex (0,3,7),false,(231789/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,3, true⟩,[5, 222, 241, 28, 178, 4],⟨areaIndex (1,3,7),false,(418161/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(418161/1000000)⟩, ⟨areaIndex (0,3,7),false,(231789/500000)⟩, ⟨areaIndex (0,2,7),false,(684923/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(351029/500000)⟩, ⟨areaIndex (3,5,9),false,(116439/200000)⟩, ⟨areaIndex (1,3,4),false,(692327/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(417789/500000)⟩, ⟨areaIndex (3,4,5),true,(148971/500000)⟩, ⟨areaIndex (4,5,9),true,(37829/250000)⟩,
   ⟨areaIndex (1,4,9),true,(215881/1000000)⟩, ⟨areaIndex (5,7,9),true,(94907/1000000)⟩, ⟨areaIndex (4,5,7),true,(55971/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,2,3, true⟩,[6, 223, 242, 29, 21, 142],⟨areaIndex (2,3,7),false,(26383/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,3,9, false⟩,[7, 224, 243, 30, 18, 194],⟨areaIndex (3,7,9),false,(45911/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[8, 224, 243, 57, 181, 212],⟨areaIndex (0,1,8),false,(357539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[9, 225, 244, 58, 24, 211],⟨areaIndex (0,2,8),false,(543159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,3, true⟩,[10, 226, 245, 59, 10],⟨areaIndex (0,3,8),false,(231789/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[11, 227, 246, 60, 184, 10],⟨areaIndex (1,3,8),false,(486277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,9, false⟩,[12, 228, 247, 61, 208, 227],⟨areaIndex (4,8,9),false,(618097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,7, true⟩,[35, 222, 245, 248, 49, 34],⟨areaIndex (1,7,8),false,(352821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[36, 223, 246, 249, 257, 17, 34],⟨areaIndex (1,8,9),true,(120311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,5, false⟩,[14, 232, 186, 161, 163, 12, 99],⟨areaIndex (2,5,7),false,(585279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[207, 226, 241, 242, 75, 237, 34],⟨areaIndex (2,7,8),true,(130441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[14, 230, 236, 99, 14],⟨areaIndex (2,3,8),false,(258029/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(258029/500000)⟩, ⟨areaIndex (2,7,8),true,(130441/1000000)⟩, ⟨areaIndex (2,5,7),false,(585279/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(120311/1000000)⟩, ⟨areaIndex (1,7,8),false,(352821/1000000)⟩, ⟨areaIndex (4,8,9),false,(618097/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(486277/1000000)⟩, ⟨areaIndex (0,3,8),false,(231789/500000)⟩, ⟨areaIndex (0,2,8),false,(543159/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(357539/1000000)⟩, ⟨areaIndex (3,7,9),false,(45911/100000)⟩, ⟨areaIndex (2,3,7),false,(26383/62500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[15, 231, 237, 100, 207, 16],⟨areaIndex (3,8,9),false,(97621/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,7, false⟩,[16, 232, 238, 101, 144, 236, 203],⟨areaIndex (4,7,8),false,(159551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[104, 230, 239, 163, 17, 21],⟨areaIndex (3,5,8),false,(94843/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,5,7, false⟩,[105, 231, 240, 164, 5, 26],⟨areaIndex (5,7,8),false,(83623/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,7, true⟩,[6, 230, 5, 241, 6],⟨areaIndex (2,7,8),false,(399279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,2, false⟩,[211, 28, 237, 240, 265, 39, 37],⟨areaIndex (0,2,7),true,(234927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[212, 29, 238, 241, 24, 261],⟨areaIndex (0,4,7),false,(27429/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[213, 30, 239, 242, 141, 37, 35],⟨areaIndex (0,7,9),true,(43621/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,1,4, false⟩,[214, 31, 240, 243, 25, 253],⟨areaIndex (1,4,7),false,(421679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[129, 236, 239, 244, 44, 46, 52],⟨areaIndex (0,1,7),true,(161963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,2,9, false⟩,[130, 237, 240, 245, 250, 35, 65],⟨areaIndex (2,7,9),true,(96863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,8,9, true⟩,[131, 238, 241, 246, 10, 16],⟨areaIndex (7,8,9),false,(97267/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(97267/200000)⟩, ⟨areaIndex (2,7,9),true,(96863/1000000)⟩, ⟨areaIndex (0,1,7),true,(161963/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(421679/1000000)⟩, ⟨areaIndex (0,7,9),true,(43621/250000)⟩, ⟨areaIndex (0,4,7),false,(27429/50000)⟩,
   ⟨areaIndex (0,2,7),true,(234927/1000000)⟩, ⟨areaIndex (2,7,8),false,(399279/1000000)⟩, ⟨areaIndex (5,7,8),false,(83623/250000)⟩,
   ⟨areaIndex (3,5,8),false,(94843/250000)⟩, ⟨areaIndex (4,7,8),false,(159551/500000)⟩, ⟨areaIndex (3,8,9),false,(97621/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 45,[30, 242],⟨areaIndex (0,7,8),false,(14733/62500)⟩⟩, .regular ⟨.polynomial 45,[31, 263],⟨areaIndex (3,7,8),false,(14733/62500)⟩⟩,
   .regular ⟨.polynomial 46,[7, 264, 241],⟨areaIndex (0,4,8),false,(18129/50000)⟩⟩, .regular ⟨.polynomial 19,[252, 16, 241],⟨areaIndex (2,5,7),true,(316441/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[182, 256, 264, 257, 40],⟨areaIndex (2,5,9),true,(47791/500000)⟩⟩, .regular ⟨.polynomial 42,[50, 34, 52, 129, 274],⟨areaIndex (1,2,3),false,(281681/500000)⟩⟩,
   .regular ⟨.polynomial 48,[47, 35, 53, 251, 275],⟨areaIndex (1,3,9),false,(32097/50000)⟩⟩, .regular ⟨.polynomial 49,[265, 248, 146, 251, 31],⟨areaIndex (3,5,9),true,(117473/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[240, 37, 57, 132, 277],⟨areaIndex (1,2,4),false,(178639/250000)⟩⟩, .regular ⟨.polynomial 51,[235, 38, 58, 254, 278],⟨areaIndex (1,4,9),false,(418393/500000)⟩⟩,
   .regular ⟨.polynomial 52,[242, 28, 282, 266, 134, 65, 279],⟨areaIndex (1,2,8),false,(255183/500000)⟩⟩, .regular ⟨.polynomial 53,[237, 29, 256, 66, 157, 267, 280],⟨areaIndex (1,8,9),false,(581713/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(581713/1000000)⟩, ⟨areaIndex (1,2,8),false,(255183/500000)⟩, ⟨areaIndex (1,4,9),false,(418393/500000)⟩,
   ⟨areaIndex (1,2,4),false,(178639/250000)⟩, ⟨areaIndex (3,5,9),true,(117473/1000000)⟩, ⟨areaIndex (1,3,9),false,(32097/50000)⟩,
   ⟨areaIndex (1,2,3),false,(281681/500000)⟩, ⟨areaIndex (2,5,9),true,(47791/500000)⟩, ⟨areaIndex (2,5,7),true,(316441/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(18129/50000)⟩, ⟨areaIndex (3,7,8),false,(14733/62500)⟩, ⟨areaIndex (0,7,8),false,(14733/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 54,[238, 39, 257, 56, 158, 182, 281],⟨areaIndex (2,5,9),false,(395903/500000)⟩⟩, .regular ⟨.polynomial 55,[239, 25, 258, 56, 159, 186, 282],⟨areaIndex (2,8,9),false,(597783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,4, true⟩,[19, 253, 276, 279, 248, 215],⟨areaIndex (1,4,8),false,(365029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[236, 255, 270, 271, 104, 266, 11],⟨areaIndex (2,7,8),true,(65221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, true⟩,[182, 263, 267, 144, 10, 7],⟨areaIndex (1,2,7),false,(586029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,9, true⟩,[183, 264, 268, 145, 277, 10, 7],⟨areaIndex (1,7,9),false,(26793/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[32, 256, 2, 267, 32],⟨areaIndex (2,5,8),false,(361837/1000000)⟩⟩, .regular ⟨.polynomial 19,[268, 3, 257],⟨areaIndex (2,5,7),true,(158221/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(158221/500000)⟩, ⟨areaIndex (2,5,8),false,(361837/1000000)⟩, ⟨areaIndex (1,7,9),false,(26793/40000)⟩,
   ⟨areaIndex (1,2,7),false,(586029/1000000)⟩, ⟨areaIndex (2,7,8),true,(65221/500000)⟩, ⟨areaIndex (1,4,8),false,(365029/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(597783/1000000)⟩, ⟨areaIndex (2,5,9),false,(395903/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(28417066191/125000000000)⟩, ⟨areaIndex (0,1,3),true,(82211/500000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,1,4),true,(307673/1000000)⟩, ⟨areaIndex (0,1,4),false,(145764953699/250000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(31034510757/62500000000)⟩, ⟨areaIndex (0,1,7),true,(161963/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(85131/200000)⟩, ⟨areaIndex (0,1,8),true,(121673/1000000)⟩, ⟨areaIndex (0,1,8),false,(357539/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,9),false,(163131/500000)⟩, ⟨areaIndex (0,2,3),true,(15321410737/62500000000)⟩,
   ⟨areaIndex (0,2,3),false,(318427/500000)⟩, ⟨areaIndex (0,2,4),true,(114351/250000)⟩, ⟨areaIndex (0,2,4),false,(106407176803/125000000000)⟩,
   ⟨areaIndex (0,2,5),true,(175389/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(234927/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(684923/1000000)⟩, ⟨areaIndex (0,2,8),true,(141831/1000000)⟩, ⟨areaIndex (0,2,8),false,(543159/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,9),false,(692174131407/1000000000000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),false,(417789/500000)⟩, ⟨areaIndex (0,3,5),true,(331947/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(20863/125000)⟩, ⟨areaIndex (0,3,7),false,(231789/500000)⟩, ⟨areaIndex (0,3,8),true,(145947/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(231789/500000)⟩, ⟨areaIndex (0,3,9),true,(139423/1000000)⟩, ⟨areaIndex (0,3,9),false,(665577/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),false,(4426208973/8000000000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,7),false,(27429/50000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(18129/50000)⟩,
   ⟨areaIndex (0,4,9),true,(175553/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,5,7),false,(34189/50000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),false,(22799/50000)⟩,
   ⟨areaIndex (0,5,9),true,(143259/1000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),false,(14733/62500)⟩, ⟨areaIndex (0,7,9),true,(43621/250000)⟩, ⟨areaIndex (0,7,9),false,(351907/500000)⟩,
   ⟨areaIndex (0,8,9),true,(49897/500000)⟩, ⟨areaIndex (0,8,9),false,(562379/1000000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),false,(281681/500000)⟩, ⟨areaIndex (1,2,4),true,(209133/1000000)⟩, ⟨areaIndex (1,2,4),false,(178639/250000)⟩,
   ⟨areaIndex (1,2,5),true,(159097/1000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(24529/200000)⟩,
   ⟨areaIndex (1,2,7),false,(586029/1000000)⟩, ⟨areaIndex (1,2,8),true,(117713/1000000)⟩, ⟨areaIndex (1,2,8),false,(255183/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(57864891619/100000000000)⟩, ⟨areaIndex (1,3,4),true,(380443/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(692327/1000000)⟩, ⟨areaIndex (1,3,5),true,(26905170829/62500000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(131923/1000000)⟩, ⟨areaIndex (1,3,7),false,(418161/1000000)⟩, ⟨areaIndex (1,3,8),true,(179563/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(486277/1000000)⟩, ⟨areaIndex (1,3,9),true,(48859/500000)⟩, ⟨areaIndex (1,3,9),false,(32097/50000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,4,5),false,(5029/8000)⟩, ⟨areaIndex (1,4,7),true,(119983/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(421679/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),false,(365029/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(215881/1000000)⟩, ⟨areaIndex (1,4,9),false,(418393/500000)⟩, ⟨areaIndex (1,5,7),true,(295519/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(77027/100000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),false,(51657/125000)⟩,
   ⟨areaIndex (1,5,9),true,(46373/250000)⟩, ⟨areaIndex (1,5,9),false,(38925272101/40000000000)⟩, ⟨areaIndex (1,7,8),true,(109519/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(352821/1000000)⟩, ⟨areaIndex (1,7,9),true,(6561/50000)⟩, ⟨areaIndex (1,7,9),false,(26793/40000)⟩,
   ⟨areaIndex (1,8,9),true,(120311/1000000)⟩, ⟨areaIndex (1,8,9),false,(581713/1000000)⟩, ⟨areaIndex (2,3,4),true,(151861/500000)⟩,
   ⟨areaIndex (2,3,4),false,(313219/500000)⟩, ⟨areaIndex (2,3,5),true,(419909788553/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(351029/500000)⟩,
   ⟨areaIndex (2,3,7),true,(58861/500000)⟩, ⟨areaIndex (2,3,7),false,(26383/62500)⟩, ⟨areaIndex (2,3,8),true,(22019/125000)⟩,
   ⟨areaIndex (2,3,8),false,(258029/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(56762810481/125000000000)⟩,
   ⟨areaIndex (2,4,5),true,(186781/500000)⟩, ⟨areaIndex (2,4,5),false,(348139/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),false,(72369/200000)⟩, ⟨areaIndex (2,4,8),true,(93781/500000)⟩, ⟨areaIndex (2,4,8),false,(230113/500000)⟩,
   ⟨areaIndex (2,4,9),true,(111147/1000000)⟩, ⟨areaIndex (2,4,9),false,(313219/500000)⟩, ⟨areaIndex (2,5,7),true,(158221/500000)⟩,
   ⟨areaIndex (2,5,7),false,(585279/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(361837/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(47791/500000)⟩, ⟨areaIndex (2,5,9),false,(395903/500000)⟩, ⟨areaIndex (2,7,8),true,(65221/500000)⟩,
   ⟨areaIndex (2,7,8),false,(399279/1000000)⟩, ⟨areaIndex (2,7,9),true,(96863/1000000)⟩, ⟨areaIndex (2,7,9),false,(253927/500000)⟩,
   ⟨areaIndex (2,8,9),true,(48393/500000)⟩, ⟨areaIndex (2,8,9),false,(597783/1000000)⟩, ⟨areaIndex (3,4,5),true,(148971/500000)⟩,
   ⟨areaIndex (3,4,5),false,(4573313019/8000000000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(85503/250000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,8),false,(132003/250000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(140107/500000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),false,(94843/250000)⟩, ⟨areaIndex (3,5,9),true,(117473/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(116439/200000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(14733/62500)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),false,(45911/100000)⟩, ⟨areaIndex (3,8,9),true,(25807/250000)⟩,
   ⟨areaIndex (3,8,9),false,(97621/200000)⟩, ⟨areaIndex (4,5,7),true,(55971/500000)⟩, ⟨areaIndex (4,5,7),false,(77133/200000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(103929/250000)⟩, ⟨areaIndex (4,5,9),true,(37829/250000)⟩,
   ⟨areaIndex (4,5,9),false,(6062409977/8000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(159551/500000)⟩,
   ⟨areaIndex (4,8,9),true,(78433/500000)⟩, ⟨areaIndex (4,8,9),false,(618097/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),false,(83623/250000)⟩, ⟨areaIndex (5,7,9),true,(94907/1000000)⟩, ⟨areaIndex (5,7,9),false,(598879/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),false,(97267/200000)⟩]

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
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmpStage0
