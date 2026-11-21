module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmppmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmpmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(233597/500000)), ((21139/200000),(201211/500000)), ((306447/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((306447/500000),(881577/1000000)), ((652669/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(11254/15625)), ((212863/1000000),(259647/500000)), ((57509/200000),(163337/250000)), ((512431/1000000),(219409/250000)), ((766587/1000000),(1)), ((119863/1000000),(136691/250000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(624745718771/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(471500429/500000000)⟩,
   ⟨areaIndex (1,2,8),false,(85117746869/125000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,8),false,(149269499869/200000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(62628034107/100000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(80836668343/500000000000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(19809778607/31250000000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(17171068721/125000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(72541572969/500000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(306447/500000)⟩, ⟨areaIndex (0,2,3),true,(104462709253/250000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(166489393737/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (624745718771/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (471500429/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (85117746869/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (149269499869/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (62628034107/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (80836668343/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (19809778607/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (17171068721/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (72541572969/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (306447/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (104462709253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (166489393737/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 4 1 3 5 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 9 1 3 5 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 0 2 4 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 1 3 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 5 0 3 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 0 2 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 4 8 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 8 2 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (4,5,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def terms23 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (3,5,9) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 3 5 0 1 4 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,2,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 0 4 2 3 5 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,3,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,5,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 3 7 0 1 2 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,3,9) 7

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

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   clause41_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 25, 16],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[57, 45, 54, 49, 14],⟨areaIndex (0,2,5),true,(66221/500000)⟩⟩,
   .regular ⟨.polynomial 2,[33, 26, 32, 28, 2],⟨areaIndex (2,3,7),true,(7961/62500)⟩⟩, .regular ⟨.polynomial 3,[31, 27, 30, 29, 3],⟨areaIndex (2,4,7),true,(117153/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 23, 39, 29, 6],⟨areaIndex (1,5,8),true,(201099/1000000)⟩⟩, .regular ⟨.polynomial 5,[33, 24, 30, 28, 7],⟨areaIndex (4,5,8),true,(47979/500000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 0, 49, 31, 5],⟨areaIndex (0,5,8),true,(3233/31250)⟩⟩, .regular ⟨.polynomial 7,[42, 50, 26, 61, 2, 52, 14],⟨areaIndex (1,3,8),true,(66769/500000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 48, 28, 58, 42, 50, 16],⟨areaIndex (1,5,7),true,(17603/125000)⟩⟩, .regular ⟨.polynomial 9,[57, 43, 5, 64, 56, 45, 15],⟨areaIndex (0,4,7),true,(1661/12500)⟩⟩,
   .regular ⟨.polynomial 10,[36, 2, 34, 45, 35, 44, 16],⟨areaIndex (5,7,8),true,(14023/100000)⟩⟩, .regular ⟨.polynomial 11,[66, 7, 45, 59, 63, 43, 16],⟨areaIndex (0,3,7),true,(28379/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(28379/250000)⟩, ⟨areaIndex (5,7,8),true,(14023/100000)⟩, ⟨areaIndex (0,4,7),true,(1661/12500)⟩,
   ⟨areaIndex (1,5,7),true,(17603/125000)⟩, ⟨areaIndex (1,3,8),true,(66769/500000)⟩, ⟨areaIndex (0,5,8),true,(3233/31250)⟩,
   ⟨areaIndex (4,5,8),true,(47979/500000)⟩, ⟨areaIndex (1,5,8),true,(201099/1000000)⟩, ⟨areaIndex (2,4,7),true,(117153/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(7961/62500)⟩, ⟨areaIndex (0,2,5),true,(66221/500000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[57, 37, 34, 10, 55, 43, 13],⟨areaIndex (0,3,8),true,(133099/1000000)⟩⟩, .regular ⟨.polynomial 13,[61, 32, 56, 44, 59, 36, 22],⟨areaIndex (2,4,8),true,(83787/500000)⟩⟩,
   .regular ⟨.polynomial 14,[69, 8, 49, 57, 67, 36, 23],⟨areaIndex (1,4,8),true,(2387/25000)⟩⟩, .regular ⟨.polynomial 15,[47, 4, 38, 39, 46, 30, 16],⟨areaIndex (3,7,8),true,(5093/50000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 9, 35],⟨areaIndex (0,3,5),true,(65911/200000)⟩⟩, .regular ⟨.polynomial 17,[5, 57, 34],⟨areaIndex (0,3,9),true,(74879/250000)⟩⟩,
   .regular ⟨.polynomial 18,[61, 11, 12],⟨areaIndex (0,4,5),true,(146207/500000)⟩⟩, .regular ⟨.polynomial 19,[57, 53, 16],⟨areaIndex (1,2,3),true,(9793/31250)⟩⟩,
   .regular ⟨.polynomial 20,[46, 44, 9],⟨areaIndex (2,5,8),true,(32623/100000)⟩⟩, .regular ⟨.polynomial 21,[40, 5, 10],⟨areaIndex (3,5,7),true,(33509/100000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 37, 11],⟨areaIndex (4,5,7),true,(82297/250000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(146207/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(146207/500000)⟩, ⟨areaIndex (4,5,7),true,(82297/250000)⟩, ⟨areaIndex (3,5,7),true,(33509/100000)⟩,
   ⟨areaIndex (2,5,8),true,(32623/100000)⟩, ⟨areaIndex (1,2,3),true,(9793/31250)⟩, ⟨areaIndex (0,4,5),true,(146207/500000)⟩,
   ⟨areaIndex (0,3,9),true,(74879/250000)⟩, ⟨areaIndex (0,3,5),true,(65911/200000)⟩, ⟨areaIndex (3,7,8),true,(5093/50000)⟩,
   ⟨areaIndex (1,4,8),true,(2387/25000)⟩, ⟨areaIndex (2,4,8),true,(83787/500000)⟩, ⟨areaIndex (0,3,8),true,(133099/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[37, 21, 15, 72, 7, 54, 46],⟨areaIndex (3,7,9),true,(120443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[36, 50, 67, 73, 71, 58, 48],⟨areaIndex (3,4,7),true,(102657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[36, 46, 20, 14, 79, 61, 18],⟨areaIndex (1,7,8),true,(12529/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[36, 2, 68, 16, 84, 8, 65],⟨areaIndex (1,2,7),true,(119037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[36, 23, 22, 72, 84, 65, 64],⟨areaIndex (1,3,8),true,(55113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[37, 24, 23, 73, 79, 62, 61],⟨areaIndex (2,3,8),true,(112221/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[38, 25, 24, 74, 19, 4, 9],⟨areaIndex (3,7,8),true,(131859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[39, 26, 25, 75, 14, 53, 50],⟨areaIndex (3,8,9),true,(70417/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[39, 30, 67, 4, 87, 81, 78],⟨areaIndex (0,4,7),true,(211701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[40, 31, 68, 5, 85, 80, 21],⟨areaIndex (0,7,8),true,(62401/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[41, 32, 69, 6, 20, 21, 57],⟨areaIndex (4,7,8),true,(12931/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(12931/125000)⟩, ⟨areaIndex (0,7,8),true,(62401/500000)⟩, ⟨areaIndex (0,4,7),true,(211701/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(70417/500000)⟩, ⟨areaIndex (3,7,8),true,(131859/1000000)⟩, ⟨areaIndex (2,3,8),true,(112221/500000)⟩,
   ⟨areaIndex (1,3,8),true,(55113/250000)⟩, ⟨areaIndex (1,2,7),true,(119037/1000000)⟩, ⟨areaIndex (1,7,8),true,(12529/125000)⟩,
   ⟨areaIndex (3,4,7),true,(102657/1000000)⟩, ⟨areaIndex (3,7,9),true,(120443/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[39, 60, 8, 7, 72, 68, 58],⟨areaIndex (3,4,7),true,(1063/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 15, 63, 34, 93, 92, 90],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[13, 57, 17, 7, 94, 93, 91],⟨areaIndex (0,1,8),true,(24229/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[14, 58, 18, 8, 15, 22],⟨areaIndex (0,5,8),true,(148517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[15, 59, 19, 9, 72, 41],⟨areaIndex (2,4,8),false,(26969/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[16, 60, 20, 10, 16],⟨areaIndex (2,5,8),false,(294779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[43, 19, 68, 38, 90, 18],⟨areaIndex (0,2,7),true,(51757/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 32, 67, 69, 71, 29],⟨areaIndex (2,4,7),true,(135909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[2, 33, 68, 70, 73, 62, 11],⟨areaIndex (3,7,9),true,(64943/500000)⟩⟩, .regular ⟨.polynomial 25,[69, 13],⟨areaIndex (2,3,5),true,(731709/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[70, 10],⟨areaIndex (2,4,5),true,(351649/500000)⟩⟩, .regular ⟨.polynomial 27,[4, 12, 71],⟨areaIndex (0,2,8),true,(80329/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(80329/250000)⟩, ⟨areaIndex (2,4,5),true,(351649/500000)⟩, ⟨areaIndex (2,3,5),true,(731709/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(64943/500000)⟩, ⟨areaIndex (2,4,7),true,(135909/1000000)⟩, ⟨areaIndex (0,2,7),true,(51757/500000)⟩,
   ⟨areaIndex (2,5,8),false,(294779/500000)⟩, ⟨areaIndex (2,4,8),false,(26969/62500)⟩, ⟨areaIndex (0,5,8),true,(148517/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(24229/200000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩, ⟨areaIndex (3,4,7),true,(1063/10000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[35, 8, 67],⟨areaIndex (0,3,5),true,(46827/125000)⟩⟩, .regular ⟨.polynomial 29,[68, 16, 63],⟨areaIndex (3,5,9),true,(163417/500000)⟩⟩,
   .regular ⟨.polynomial 30,[98, 76, 26, 6, 51],⟨areaIndex (0,2,7),true,(13717/125000)⟩⟩, .regular ⟨.polynomial 2,[5, 75, 20, 77, 9],⟨areaIndex (2,3,7),true,(37707/250000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 76, 38, 78, 10],⟨areaIndex (2,4,7),true,(1099/8000)⟩⟩, .regular ⟨.polynomial 31,[101, 75, 96, 85, 12],⟨areaIndex (0,3,4),true,(157617/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[30, 73, 5, 33, 29],⟨areaIndex (0,5,8),true,(41181/250000)⟩⟩, .regular ⟨.polynomial 5,[8, 74, 34, 78, 30],⟨areaIndex (4,5,8),true,(105563/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[82, 26, 80, 91, 35, 90, 62],⟨areaIndex (5,7,8),true,(79103/500000)⟩⟩, .regular ⟨.polynomial 11,[112, 4, 91, 105, 19, 89, 62],⟨areaIndex (0,3,7),true,(29801/250000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 37, 80, 34, 101, 12, 59],⟨areaIndex (0,3,8),true,(41591/250000)⟩⟩, .regular ⟨.polynomial 33,[113, 78, 102, 94, 20, 82, 68],⟨areaIndex (1,4,8),true,(779/8000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(779/8000)⟩, ⟨areaIndex (0,3,8),true,(41591/250000)⟩, ⟨areaIndex (0,3,7),true,(29801/250000)⟩,
   ⟨areaIndex (5,7,8),true,(79103/500000)⟩, ⟨areaIndex (4,5,8),true,(105563/1000000)⟩, ⟨areaIndex (0,5,8),true,(41181/250000)⟩,
   ⟨areaIndex (0,3,4),true,(157617/1000000)⟩, ⟨areaIndex (2,4,7),true,(1099/8000)⟩, ⟨areaIndex (2,3,7),true,(37707/250000)⟩,
   ⟨areaIndex (0,2,7),true,(13717/125000)⟩, ⟨areaIndex (3,5,9),true,(163417/500000)⟩, ⟨areaIndex (0,3,5),true,(46827/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 13,[108, 79, 103, 14, 12, 83, 69],⟨areaIndex (2,4,8),true,(176029/1000000)⟩⟩, .regular ⟨.polynomial 34,[10, 26, 85],⟨areaIndex (0,2,8),true,(163769/500000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 7, 81],⟨areaIndex (0,3,5),true,(53011/125000)⟩⟩, .regular ⟨.polynomial 17,[5, 103, 18],⟨areaIndex (0,3,9),true,(34209/100000)⟩⟩,
   .regular ⟨.polynomial 18,[107, 9, 8],⟨areaIndex (0,4,5),true,(363287/1000000)⟩⟩, .regular ⟨.polynomial 19,[36, 99, 13],⟨areaIndex (1,2,3),true,(72573/200000)⟩⟩,
   .regular ⟨.polynomial 20,[92, 90, 9],⟨areaIndex (2,5,8),true,(172103/500000)⟩⟩, .regular ⟨.polynomial 21,[86, 35, 10],⟨areaIndex (3,5,7),true,(76613/200000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 32, 11],⟨areaIndex (4,5,7),true,(367217/1000000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(363287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[82, 17, 36, 19, 6, 99, 91],⟨areaIndex (3,7,9),true,(26363/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[79, 0, 111, 13, 127, 5, 108],⟨areaIndex (1,2,7),true,(31221/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(31221/250000)⟩, ⟨areaIndex (3,7,9),true,(26363/200000)⟩, ⟨areaIndex (0,2,5),true,(363287/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(367217/1000000)⟩, ⟨areaIndex (3,5,7),true,(76613/200000)⟩, ⟨areaIndex (2,5,8),true,(172103/500000)⟩,
   ⟨areaIndex (1,2,3),true,(72573/200000)⟩, ⟨areaIndex (0,4,5),true,(363287/1000000)⟩, ⟨areaIndex (0,3,9),true,(34209/100000)⟩,
   ⟨areaIndex (0,3,5),true,(53011/125000)⟩, ⟨areaIndex (0,2,8),true,(163769/500000)⟩, ⟨areaIndex (2,4,8),true,(176029/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[79, 16, 17, 115, 127, 108, 107],⟨areaIndex (1,3,8),true,(110277/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[80, 17, 18, 116, 122, 105, 27],⟨areaIndex (2,3,8),true,(58167/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[81, 18, 19, 117, 16, 37, 6],⟨areaIndex (3,7,8),true,(35307/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[82, 19, 20, 118, 11, 96, 25],⟨areaIndex (3,8,9),true,(38729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[82, 24, 110, 4, 37, 14, 17],⟨areaIndex (0,7,8),true,(156939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[83, 25, 111, 5, 17, 16, 99],⟨areaIndex (4,7,8),true,(105077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[53, 97, 11, 4, 134, 133, 131],⟨areaIndex (0,1,8),true,(15337/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[54, 98, 12, 5, 9, 16],⟨areaIndex (0,5,8),true,(198191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[55, 99, 13, 6, 112, 81],⟨areaIndex (2,4,8),false,(82337/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[56, 100, 14, 7, 56],⟨areaIndex (2,5,8),false,(145333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[83, 13, 108, 29, 130, 12],⟨areaIndex (0,2,7),true,(60633/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 26, 107, 109, 36, 22],⟨areaIndex (2,4,7),true,(2198/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(2198/15625)⟩, ⟨areaIndex (0,2,7),true,(60633/500000)⟩, ⟨areaIndex (2,5,8),false,(145333/250000)⟩,
   ⟨areaIndex (2,4,8),false,(82337/200000)⟩, ⟨areaIndex (0,5,8),true,(198191/1000000)⟩, ⟨areaIndex (0,1,8),true,(15337/125000)⟩,
   ⟨areaIndex (4,7,8),true,(105077/1000000)⟩, ⟨areaIndex (0,7,8),true,(156939/1000000)⟩, ⟨areaIndex (3,8,9),true,(38729/250000)⟩,
   ⟨areaIndex (3,7,8),true,(35307/250000)⟩, ⟨areaIndex (2,3,8),true,(58167/250000)⟩, ⟨areaIndex (1,3,8),true,(110277/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[2, 27, 108, 110, 113, 34, 8],⟨areaIndex (3,7,9),true,(140313/1000000)⟩⟩, .regular ⟨.polynomial 25,[109, 10],⟨areaIndex (2,3,5),true,(370539/500000)⟩⟩,
   .regular ⟨.polynomial 26,[110, 8],⟨areaIndex (2,4,5),true,(704927/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 10, 111],⟨areaIndex (0,2,8),true,(74241/200000)⟩⟩,
   .regular ⟨.polynomial 28,[29, 8, 107],⟨areaIndex (0,3,5),true,(91511/200000)⟩⟩, .regular ⟨.polynomial 29,[108, 13, 103],⟨areaIndex (3,5,9),true,(85229/250000)⟩⟩,
   .regular ⟨.polynomial 30,[138, 116, 20, 6, 91],⟨areaIndex (0,2,7),true,(981/8000)⟩⟩, .regular ⟨.polynomial 2,[5, 115, 17, 117, 9],⟨areaIndex (2,3,7),true,(155777/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 116, 31, 118, 10],⟨areaIndex (2,4,7),true,(140933/1000000)⟩⟩, .regular ⟨.polynomial 31,[141, 115, 136, 125, 12],⟨areaIndex (0,3,4),true,(33041/200000)⟩⟩,
   .regular ⟨.polynomial 32,[24, 113, 5, 27, 69],⟨areaIndex (0,5,8),true,(210891/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 114, 28, 118, 70],⟨areaIndex (4,5,8),true,(107573/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(107573/1000000)⟩, ⟨areaIndex (0,5,8),true,(210891/1000000)⟩, ⟨areaIndex (0,3,4),true,(33041/200000)⟩,
   ⟨areaIndex (2,4,7),true,(140933/1000000)⟩, ⟨areaIndex (2,3,7),true,(155777/1000000)⟩, ⟨areaIndex (0,2,7),true,(981/8000)⟩,
   ⟨areaIndex (3,5,9),true,(85229/250000)⟩, ⟨areaIndex (0,3,5),true,(91511/200000)⟩, ⟨areaIndex (0,2,8),true,(74241/200000)⟩,
   ⟨areaIndex (2,4,5),true,(704927/1000000)⟩, ⟨areaIndex (2,3,5),true,(370539/500000)⟩, ⟨areaIndex (3,7,9),true,(140313/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 35,[10, 139, 115, 144, 29, 2, 103],⟨areaIndex (2,3,8),true,(117787/500000)⟩⟩, .regular ⟨.polynomial 10,[123, 24, 121, 132, 30, 131, 103],⟨areaIndex (5,7,8),true,(160629/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[153, 5, 132, 146, 60, 130, 103],⟨areaIndex (0,3,7),true,(119989/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 32, 121, 29, 142, 13, 100],⟨areaIndex (0,3,8),true,(36201/200000)⟩⟩,
   .regular ⟨.polynomial 13,[148, 119, 143, 14, 12, 123, 109],⟨areaIndex (2,4,8),true,(182291/1000000)⟩⟩, .regular ⟨.polynomial 14,[156, 5, 136, 144, 154, 123, 110],⟨areaIndex (1,4,8),true,(4887/50000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 25, 126],⟨areaIndex (0,2,8),true,(93141/250000)⟩⟩, .regular ⟨.polynomial 16,[3, 8, 122],⟨areaIndex (0,3,5),true,(15153/31250)⟩⟩,
   .regular ⟨.polynomial 17,[5, 144, 19],⟨areaIndex (0,3,9),true,(176651/500000)⟩⟩, .regular ⟨.polynomial 18,[148, 10, 9],⟨areaIndex (0,4,5),true,(51433/125000)⟩⟩,
   .regular ⟨.polynomial 19,[34, 140, 14],⟨areaIndex (1,2,3),true,(373661/1000000)⟩⟩, .regular ⟨.polynomial 36,[82, 10, 126],⟨areaIndex (2,5,8),false,(289213/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(289213/500000)⟩, ⟨areaIndex (1,2,3),true,(373661/1000000)⟩, ⟨areaIndex (0,4,5),true,(51433/125000)⟩,
   ⟨areaIndex (0,3,9),true,(176651/500000)⟩, ⟨areaIndex (0,3,5),true,(15153/31250)⟩, ⟨areaIndex (0,2,8),true,(93141/250000)⟩,
   ⟨areaIndex (1,4,8),true,(4887/50000)⟩, ⟨areaIndex (2,4,8),true,(182291/1000000)⟩, ⟨areaIndex (0,3,8),true,(36201/200000)⟩,
   ⟨areaIndex (0,3,7),true,(119989/1000000)⟩, ⟨areaIndex (5,7,8),true,(160629/1000000)⟩, ⟨areaIndex (2,3,8),true,(117787/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[134, 132, 10],⟨areaIndex (2,5,8),true,(346629/1000000)⟩⟩, .regular ⟨.polynomial 21,[128, 34, 11],⟨areaIndex (3,5,7),true,(394857/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 32, 12],⟨areaIndex (4,5,7),true,(373279/1000000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (0,2,5),true,(51433/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[122, 136, 35, 21, 18, 144, 134],⟨areaIndex (3,4,7),true,(107343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[121, 28, 153, 14, 169, 6, 150],⟨areaIndex (1,2,7),true,(1577/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[121, 18, 19, 157, 169, 150, 149],⟨areaIndex (1,3,8),true,(8823/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[122, 19, 20, 158, 16, 2, 5],⟨areaIndex (3,7,8),true,(143557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[123, 20, 21, 159, 11, 137, 26],⟨areaIndex (3,8,9),true,(158803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[123, 25, 151, 3, 38, 14, 17],⟨areaIndex (0,7,8),true,(166779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[124, 26, 152, 4, 16, 17, 140],⟨areaIndex (4,7,8),true,(106029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[94, 138, 10, 22, 175, 174, 172],⟨areaIndex (0,1,8),true,(24581/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(24581/200000)⟩, ⟨areaIndex (4,7,8),true,(106029/1000000)⟩, ⟨areaIndex (0,7,8),true,(166779/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(158803/1000000)⟩, ⟨areaIndex (3,7,8),true,(143557/1000000)⟩, ⟨areaIndex (1,3,8),true,(8823/40000)⟩,
   ⟨areaIndex (1,2,7),true,(1577/12500)⟩, ⟨areaIndex (3,4,7),true,(107343/1000000)⟩, ⟨areaIndex (0,2,5),true,(51433/125000)⟩,
   ⟨areaIndex (4,5,7),true,(373279/1000000)⟩, ⟨areaIndex (3,5,7),true,(394857/1000000)⟩, ⟨areaIndex (2,5,8),true,(346629/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[95, 139, 11, 23, 8, 16],⟨areaIndex (0,5,8),true,(113751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[96, 140, 12, 24, 153, 122],⟨areaIndex (2,4,8),false,(409013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[123, 11, 148, 29, 170, 10],⟨areaIndex (0,2,7),true,(65217/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 25, 147, 149, 36, 22],⟨areaIndex (2,4,7),true,(142647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 26, 148, 150, 153, 34, 7],⟨areaIndex (3,7,9),true,(1793/12500)⟩⟩, .regular ⟨.polynomial 25,[149, 9],⟨areaIndex (2,3,5),true,(743407/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[150, 7],⟨areaIndex (2,4,5),true,(705879/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 9, 151],⟨areaIndex (0,2,8),true,(390213/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[28, 7, 147],⟨areaIndex (0,3,5),true,(501507/1000000)⟩⟩, .regular ⟨.polynomial 29,[148, 12, 143],⟨areaIndex (3,5,9),true,(344803/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[178, 156, 18, 6, 131],⟨areaIndex (0,2,7),true,(65617/500000)⟩⟩, .regular ⟨.polynomial 2,[5, 155, 34, 157, 23],⟨areaIndex (2,3,7),true,(157401/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(157401/1000000)⟩, ⟨areaIndex (0,2,7),true,(65617/500000)⟩, ⟨areaIndex (3,5,9),true,(344803/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(501507/1000000)⟩, ⟨areaIndex (0,2,8),true,(390213/1000000)⟩, ⟨areaIndex (2,4,5),true,(705879/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(743407/1000000)⟩, ⟨areaIndex (3,7,9),true,(1793/12500)⟩, ⟨areaIndex (2,4,7),true,(142647/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(65217/500000)⟩, ⟨areaIndex (2,4,8),false,(409013/1000000)⟩, ⟨areaIndex (0,5,8),true,(113751/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 3,[5, 156, 31, 158, 24],⟨areaIndex (2,4,7),true,(357/2500)⟩⟩, .regular ⟨.polynomial 31,[181, 155, 176, 165, 11],⟨areaIndex (0,3,4),true,(41571/250000)⟩⟩,
   .regular ⟨.polynomial 32,[22, 153, 5, 25, 109],⟨areaIndex (0,5,8),true,(233851/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 154, 26, 158, 110],⟨areaIndex (4,5,8),true,(107919/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 179, 155, 184, 27, 2, 143],⟨areaIndex (2,3,8),true,(236851/1000000)⟩⟩, .regular ⟨.polynomial 10,[163, 22, 161, 172, 28, 171, 143],⟨areaIndex (5,7,8),true,(40239/250000)⟩⟩,
   .regular ⟨.polynomial 11,[193, 5, 172, 186, 100, 170, 143],⟨areaIndex (0,3,7),true,(120401/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 30, 161, 27, 182, 13, 140],⟨areaIndex (0,3,8),true,(46803/250000)⟩⟩,
   .regular ⟨.polynomial 13,[188, 159, 183, 14, 12, 163, 149],⟨areaIndex (2,4,8),true,(92273/500000)⟩⟩, .regular ⟨.polynomial 14,[196, 5, 176, 184, 194, 163, 150],⟨areaIndex (1,4,8),true,(97807/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 24, 166],⟨areaIndex (0,2,8),true,(391013/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 8, 162],⟨areaIndex (0,3,5),true,(514063/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(514063/1000000)⟩, ⟨areaIndex (0,2,8),true,(391013/1000000)⟩, ⟨areaIndex (1,4,8),true,(97807/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(92273/500000)⟩, ⟨areaIndex (0,3,8),true,(46803/250000)⟩, ⟨areaIndex (0,3,7),true,(120401/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(40239/250000)⟩, ⟨areaIndex (2,3,8),true,(236851/1000000)⟩, ⟨areaIndex (4,5,8),true,(107919/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(233851/1000000)⟩, ⟨areaIndex (0,3,4),true,(41571/250000)⟩, ⟨areaIndex (2,4,7),true,(357/2500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 17,[5, 184, 19],⟨areaIndex (0,3,9),true,(356841/1000000)⟩⟩, .regular ⟨.polynomial 18,[188, 10, 9],⟨areaIndex (0,4,5),true,(43477/100000)⟩⟩,
   .regular ⟨.polynomial 19,[32, 180, 14],⟨areaIndex (1,2,3),true,(376561/1000000)⟩⟩, .regular ⟨.polynomial 20,[173, 171, 9],⟨areaIndex (2,5,8),true,(86739/250000)⟩⟩,
   .regular ⟨.polynomial 21,[167, 32, 10],⟨areaIndex (3,5,7),true,(397513/1000000)⟩⟩, .regular ⟨.polynomial 22,[13, 30, 11],⟨areaIndex (4,5,7),true,(46863/125000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (0,2,5),true,(43477/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[161, 175, 33, 20, 17, 183, 173],⟨areaIndex (3,4,7),true,(26953/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[161, 171, 17, 12, 1, 127],⟨areaIndex (2,5,8),false,(71537/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[161, 28, 193, 14, 209, 6, 190],⟨areaIndex (1,2,7),true,(63251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[161, 18, 19, 197, 166, 165],⟨areaIndex (0,2,8),false,(93287/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[162, 19, 20, 198, 210, 191, 190],⟨areaIndex (1,3,8),true,(220579/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(220579/1000000)⟩, ⟨areaIndex (0,2,8),false,(93287/125000)⟩, ⟨areaIndex (1,2,7),true,(63251/500000)⟩,
   ⟨areaIndex (2,5,8),false,(71537/125000)⟩, ⟨areaIndex (3,4,7),true,(26953/250000)⟩, ⟨areaIndex (0,2,5),true,(43477/100000)⟩,
   ⟨areaIndex (4,5,7),true,(46863/125000)⟩, ⟨areaIndex (3,5,7),true,(397513/1000000)⟩, ⟨areaIndex (2,5,8),true,(86739/250000)⟩,
   ⟨areaIndex (1,2,3),true,(376561/1000000)⟩, ⟨areaIndex (0,4,5),true,(43477/100000)⟩, ⟨areaIndex (0,3,9),true,(356841/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[163, 20, 21, 199, 17, 4, 7],⟨areaIndex (3,7,8),true,(72143/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[164, 21, 22, 200, 12, 178, 27],⟨areaIndex (3,8,9),true,(159877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[164, 26, 192, 4, 38, 15, 18],⟨areaIndex (0,7,8),true,(85277/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[165, 27, 193, 5, 17, 18, 181],⟨areaIndex (4,7,8),true,(106357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[135, 179, 12, 23, 216, 215, 213],⟨areaIndex (0,1,8),true,(122933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[136, 180, 13, 24, 10, 17],⟨areaIndex (0,5,8),true,(30153/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[137, 181, 14, 25, 194, 163],⟨areaIndex (2,4,8),false,(408653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[164, 13, 189, 30, 211, 12],⟨areaIndex (0,2,7),true,(3377/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[11, 26, 188, 190, 37, 23],⟨areaIndex (2,4,7),true,(144697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[12, 27, 189, 191, 194, 35, 7],⟨areaIndex (3,7,9),true,(72393/500000)⟩⟩,
   .regular ⟨.polynomial 25,[190, 9],⟨areaIndex (2,3,5),true,(93017/125000)⟩⟩, .regular ⟨.polynomial 26,[191, 7],⟨areaIndex (2,4,5),true,(706207/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(706207/1000000)⟩, ⟨areaIndex (2,3,5),true,(93017/125000)⟩, ⟨areaIndex (3,7,9),true,(72393/500000)⟩,
   ⟨areaIndex (2,4,7),true,(144697/1000000)⟩, ⟨areaIndex (0,2,7),true,(3377/25000)⟩, ⟨areaIndex (2,4,8),false,(408653/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(30153/125000)⟩, ⟨areaIndex (0,1,8),true,(122933/1000000)⟩, ⟨areaIndex (4,7,8),true,(106357/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(85277/500000)⟩, ⟨areaIndex (3,8,9),true,(159877/1000000)⟩, ⟨areaIndex (3,7,8),true,(72143/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 27,[4, 9, 192],⟨areaIndex (0,2,8),true,(199317/500000)⟩⟩, .regular ⟨.polynomial 28,[29, 7, 188],⟨areaIndex (0,3,5),true,(130359/250000)⟩⟩,
   .regular ⟨.polynomial 29,[189, 12, 184],⟨areaIndex (3,5,9),true,(345877/1000000)⟩⟩, .regular ⟨.polynomial 30,[219, 197, 20, 6, 172],⟨areaIndex (0,2,7),true,(8501/62500)⟩⟩,
   .regular ⟨.polynomial 2,[5, 196, 35, 198, 19],⟨areaIndex (2,3,7),true,(159413/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 197, 32, 199, 20],⟨areaIndex (2,4,7),true,(579/4000)⟩⟩,
   .regular ⟨.polynomial 31,[222, 196, 217, 206, 11],⟨areaIndex (0,3,4),true,(16643/100000)⟩⟩, .regular ⟨.polynomial 32,[24, 194, 5, 27, 150],⟨areaIndex (0,5,8),true,(48809/200000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 195, 28, 199, 151],⟨areaIndex (4,5,8),true,(53993/500000)⟩⟩, .regular ⟨.polynomial 35,[10, 220, 196, 225, 29, 2, 184],⟨areaIndex (2,3,8),true,(237073/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[204, 22, 202, 213, 30, 212, 184],⟨areaIndex (5,7,8),true,(161/1000)⟩⟩, .regular ⟨.polynomial 11,[234, 5, 213, 227, 141, 211, 184],⟨areaIndex (0,3,7),true,(120831/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(120831/1000000)⟩, ⟨areaIndex (5,7,8),true,(161/1000)⟩, ⟨areaIndex (2,3,8),true,(237073/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(53993/500000)⟩, ⟨areaIndex (0,5,8),true,(48809/200000)⟩, ⟨areaIndex (0,3,4),true,(16643/100000)⟩,
   ⟨areaIndex (2,4,7),true,(579/4000)⟩, ⟨areaIndex (2,3,7),true,(159413/1000000)⟩, ⟨areaIndex (0,2,7),true,(8501/62500)⟩,
   ⟨areaIndex (3,5,9),true,(345877/1000000)⟩, ⟨areaIndex (0,3,5),true,(130359/250000)⟩, ⟨areaIndex (0,2,8),true,(199317/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 12,[5, 32, 202, 29, 223, 13, 181],⟨areaIndex (0,3,8),true,(94933/500000)⟩⟩, .regular ⟨.polynomial 13,[229, 200, 224, 14, 12, 204, 190],⟨areaIndex (2,4,8),true,(23189/125000)⟩⟩,
   .regular ⟨.polynomial 14,[237, 5, 217, 225, 235, 204, 191],⟨areaIndex (1,4,8),true,(4891/50000)⟩⟩, .regular ⟨.polynomial 34,[11, 24, 207],⟨areaIndex (0,2,8),true,(39957/100000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 8, 203],⟨areaIndex (0,3,5),true,(526911/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 225, 19],⟨areaIndex (0,3,9),true,(358617/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[229, 10, 9],⟨areaIndex (0,4,5),true,(445031/1000000)⟩⟩, .regular ⟨.polynomial 19,[33, 221, 14],⟨areaIndex (1,2,3),true,(75783/200000)⟩⟩,
   .regular ⟨.polynomial 20,[214, 212, 9],⟨areaIndex (2,5,8),true,(347/1000)⟩⟩, .regular ⟨.polynomial 21,[208, 32, 10],⟨areaIndex (3,5,7),true,(199143/500000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (0,2,5),true,(445031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[36, 215, 32, 19, 16, 223, 213],⟨areaIndex (3,4,7),true,(2699/25000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(2699/25000)⟩, ⟨areaIndex (0,2,5),true,(445031/1000000)⟩, ⟨areaIndex (3,5,7),true,(199143/500000)⟩,
   ⟨areaIndex (2,5,8),true,(347/1000)⟩, ⟨areaIndex (1,2,3),true,(75783/200000)⟩, ⟨areaIndex (0,4,5),true,(445031/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(358617/1000000)⟩, ⟨areaIndex (0,3,5),true,(526911/1000000)⟩, ⟨areaIndex (0,2,8),true,(39957/100000)⟩,
   ⟨areaIndex (1,4,8),true,(4891/50000)⟩, ⟨areaIndex (2,4,8),true,(23189/125000)⟩, ⟨areaIndex (0,3,8),true,(94933/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[201, 211, 16, 11, 1, 167],⟨areaIndex (2,5,8),false,(568477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[201, 27, 233, 13, 249, 5, 230],⟨areaIndex (1,2,7),true,(6339/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[201, 17, 18, 237, 206, 205],⟨areaIndex (0,2,8),false,(37311/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[202, 18, 19, 238, 250, 231, 230],⟨areaIndex (1,3,8),true,(11029/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[203, 19, 20, 239, 16, 4, 6],⟨areaIndex (3,7,8),true,(144549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[204, 20, 21, 240, 11, 218, 26],⟨areaIndex (3,8,9),true,(40069/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[204, 25, 232, 4, 37, 14, 17],⟨areaIndex (0,7,8),true,(172231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[205, 26, 233, 5, 16, 17, 221],⟨areaIndex (4,7,8),true,(13313/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[175, 219, 11, 22, 256, 255, 253],⟨areaIndex (0,1,8),true,(122937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[176, 220, 12, 23, 10, 16],⟨areaIndex (0,5,8),true,(247217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[177, 221, 13, 24, 234, 203],⟨areaIndex (2,4,8),false,(102151/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[10, 24, 227, 229, 12, 19],⟨areaIndex (0,2,7),true,(34543/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(34543/250000)⟩, ⟨areaIndex (2,4,8),false,(102151/250000)⟩, ⟨areaIndex (0,5,8),true,(247217/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(122937/1000000)⟩, ⟨areaIndex (4,7,8),true,(13313/125000)⟩, ⟨areaIndex (0,7,8),true,(172231/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(40069/250000)⟩, ⟨areaIndex (3,7,8),true,(144549/1000000)⟩, ⟨areaIndex (1,3,8),true,(11029/50000)⟩,
   ⟨areaIndex (0,2,8),false,(37311/50000)⟩, ⟨areaIndex (1,2,7),true,(6339/50000)⟩, ⟨areaIndex (2,5,8),false,(568477/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 25, 228, 230, 233, 33, 6],⟨areaIndex (3,7,9),true,(1163/8000)⟩⟩, .regular ⟨.polynomial 25,[229, 8],⟨areaIndex (2,3,5),true,(744399/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[230, 6],⟨areaIndex (2,4,5),true,(353177/500000)⟩⟩, .regular ⟨.polynomial 27,[3, 8, 231],⟨areaIndex (0,2,8),true,(403403/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[27, 6, 227],⟨areaIndex (0,3,5),true,(530083/1000000)⟩⟩, .regular ⟨.polynomial 29,[228, 11, 223],⟨areaIndex (3,5,9),true,(86569/250000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 234, 2, 236, 17],⟨areaIndex (0,2,7),true,(138799/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 235, 33, 237, 18],⟨areaIndex (2,3,7),true,(160563/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 236, 30, 238, 19],⟨areaIndex (2,4,7),true,(9119/62500)⟩⟩, .regular ⟨.polynomial 31,[261, 235, 256, 245, 10],⟨areaIndex (0,3,4),true,(3329/20000)⟩⟩,
   .regular ⟨.polynomial 32,[23, 233, 5, 25, 189],⟨areaIndex (0,5,8),true,(24843/100000)⟩⟩, .regular ⟨.polynomial 5,[8, 234, 26, 238, 190],⟨areaIndex (4,5,8),true,(54003/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(54003/500000)⟩, ⟨areaIndex (0,5,8),true,(24843/100000)⟩, ⟨areaIndex (0,3,4),true,(3329/20000)⟩,
   ⟨areaIndex (2,4,7),true,(9119/62500)⟩, ⟨areaIndex (2,3,7),true,(160563/1000000)⟩, ⟨areaIndex (0,2,7),true,(138799/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(86569/250000)⟩, ⟨areaIndex (0,3,5),true,(530083/1000000)⟩, ⟨areaIndex (0,2,8),true,(403403/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(353177/500000)⟩, ⟨areaIndex (2,3,5),true,(744399/1000000)⟩, ⟨areaIndex (3,7,9),true,(1163/8000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[10, 259, 235, 264, 27, 2, 223],⟨areaIndex (2,3,8),true,(237123/1000000)⟩⟩, .regular ⟨.polynomial 10,[243, 21, 241, 252, 28, 251, 223],⟨areaIndex (5,7,8),true,(80503/500000)⟩⟩,
   .regular ⟨.polynomial 11,[273, 5, 252, 266, 180, 250, 223],⟨areaIndex (0,3,7),true,(60543/500000)⟩⟩, .regular ⟨.polynomial 12,[5, 30, 241, 28, 262, 13, 220],⟨areaIndex (0,3,8),true,(190993/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[268, 239, 263, 14, 12, 243, 229],⟨areaIndex (2,4,8),true,(46511/250000)⟩⟩, .regular ⟨.polynomial 14,[276, 5, 256, 264, 274, 243, 230],⟨areaIndex (1,4,8),true,(3057/31250)⟩⟩,
   .regular ⟨.polynomial 34,[11, 23, 246],⟨areaIndex (0,2,8),true,(40403/100000)⟩⟩, .regular ⟨.polynomial 16,[3, 8, 242],⟨areaIndex (0,3,5),true,(532423/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 264, 19],⟨areaIndex (0,3,9),true,(359461/1000000)⟩⟩, .regular ⟨.polynomial 18,[268, 10, 9],⟨areaIndex (0,4,5),true,(112359/250000)⟩⟩,
   .regular ⟨.polynomial 19,[32, 260, 14],⟨areaIndex (1,2,3),true,(380343/1000000)⟩⟩, .regular ⟨.polynomial 20,[253, 251, 9],⟨areaIndex (2,5,8),true,(173503/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(173503/500000)⟩, ⟨areaIndex (1,2,3),true,(380343/1000000)⟩, ⟨areaIndex (0,4,5),true,(112359/250000)⟩,
   ⟨areaIndex (0,3,9),true,(359461/1000000)⟩, ⟨areaIndex (0,3,5),true,(532423/1000000)⟩, ⟨areaIndex (0,2,8),true,(40403/100000)⟩,
   ⟨areaIndex (1,4,8),true,(3057/31250)⟩, ⟨areaIndex (2,4,8),true,(46511/250000)⟩, ⟨areaIndex (0,3,8),true,(190993/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(60543/500000)⟩, ⟨areaIndex (5,7,8),true,(80503/500000)⟩, ⟨areaIndex (2,3,8),true,(237123/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 21,[247, 31, 10],⟨areaIndex (3,5,7),true,(79711/200000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (0,2,5),true,(112359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[35, 254, 31, 19, 16, 262, 252],⟨areaIndex (3,4,7),true,(108021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[240, 250, 16, 11, 1, 206],⟨areaIndex (2,5,8),false,(11337/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[240, 27, 272, 13, 288, 5, 269],⟨areaIndex (1,2,7),true,(126949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[240, 17, 18, 276, 245, 244],⟨areaIndex (0,2,8),false,(746197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[241, 18, 19, 277, 15, 3, 5],⟨areaIndex (3,7,8),true,(72331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[242, 19, 20, 278, 10, 256, 25],⟨areaIndex (3,8,9),true,(2507/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[242, 24, 270, 3, 35, 13, 16],⟨areaIndex (0,7,8),true,(86527/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[243, 25, 271, 4, 15, 16, 259],⟨areaIndex (4,7,8),true,(13323/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[213, 257, 10, 21, 294, 293, 291],⟨areaIndex (0,1,8),true,(61469/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[214, 258, 11, 22, 9, 15],⟨areaIndex (0,5,8),true,(249781/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(249781/1000000)⟩, ⟨areaIndex (0,1,8),true,(61469/500000)⟩, ⟨areaIndex (4,7,8),true,(13323/125000)⟩,
   ⟨areaIndex (0,7,8),true,(86527/500000)⟩, ⟨areaIndex (3,8,9),true,(2507/15625)⟩, ⟨areaIndex (3,7,8),true,(72331/500000)⟩,
   ⟨areaIndex (0,2,8),false,(746197/1000000)⟩, ⟨areaIndex (1,2,7),true,(126949/1000000)⟩, ⟨areaIndex (2,5,8),false,(11337/20000)⟩,
   ⟨areaIndex (3,4,7),true,(108021/1000000)⟩, ⟨areaIndex (0,2,5),true,(112359/250000)⟩, ⟨areaIndex (3,5,7),true,(79711/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[215, 259, 12, 23, 272, 241],⟨areaIndex (2,4,8),false,(204299/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[9, 23, 265, 267, 11, 18],⟨areaIndex (0,2,7),true,(140023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 24, 266, 268, 271, 32, 6],⟨areaIndex (3,7,9),true,(145619/1000000)⟩⟩, .regular ⟨.polynomial 25,[267, 8],⟨areaIndex (2,3,5),true,(11633/15625)⟩⟩,
   .regular ⟨.polynomial 26,[268, 6],⟨areaIndex (2,4,5),true,(353217/500000)⟩⟩, .regular ⟨.polynomial 27,[3, 8, 269],⟨areaIndex (0,2,8),true,(406077/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[26, 6, 265],⟨areaIndex (0,3,5),true,(266887/500000)⟩⟩, .regular ⟨.polynomial 29,[266, 11, 261],⟨areaIndex (3,5,9),true,(21653/62500)⟩⟩,
   .regular ⟨.polynomial 37,[18, 272, 2, 274, 16],⟨areaIndex (0,2,7),true,(140359/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 273, 32, 275, 17],⟨areaIndex (2,3,7),true,(161051/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 274, 29, 276, 18],⟨areaIndex (2,4,7),true,(18303/125000)⟩⟩, .regular ⟨.polynomial 31,[299, 273, 294, 283, 10],⟨areaIndex (0,3,4),true,(166453/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(166453/1000000)⟩, ⟨areaIndex (2,4,7),true,(18303/125000)⟩, ⟨areaIndex (2,3,7),true,(161051/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(140359/1000000)⟩, ⟨areaIndex (3,5,9),true,(21653/62500)⟩, ⟨areaIndex (0,3,5),true,(266887/500000)⟩,
   ⟨areaIndex (0,2,8),true,(406077/1000000)⟩, ⟨areaIndex (2,4,5),true,(353217/500000)⟩, ⟨areaIndex (2,3,5),true,(11633/15625)⟩,
   ⟨areaIndex (3,7,9),true,(145619/1000000)⟩, ⟨areaIndex (0,2,7),true,(140023/1000000)⟩, ⟨areaIndex (2,4,8),false,(204299/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 32,[22, 271, 5, 24, 227],⟨areaIndex (0,5,8),true,(125149/500000)⟩⟩, .regular ⟨.polynomial 5,[8, 272, 25, 276, 228],⟨areaIndex (4,5,8),true,(21603/200000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 297, 273, 302, 26, 2, 261],⟨areaIndex (2,3,8),true,(237139/1000000)⟩⟩, .regular ⟨.polynomial 10,[281, 59, 279, 290, 27, 289, 261],⟨areaIndex (5,7,8),true,(161007/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[311, 5, 290, 304, 218, 288, 261],⟨areaIndex (0,3,7),true,(121201/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 29, 279, 27, 300, 13, 258],⟨areaIndex (0,3,8),true,(11967/62500)⟩⟩,
   .regular ⟨.polynomial 13,[306, 277, 301, 14, 12, 281, 267],⟨areaIndex (2,4,8),true,(186339/1000000)⟩⟩, .regular ⟨.polynomial 14,[314, 5, 294, 302, 312, 281, 268],⟨areaIndex (1,4,8),true,(48913/500000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 23, 284],⟨areaIndex (0,2,8),true,(406413/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 8, 280],⟨areaIndex (0,3,5),true,(53477/100000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 302, 19],⟨areaIndex (0,3,9),true,(17991/50000)⟩⟩, .regular ⟨.polynomial 18,[306, 10, 9],⟨areaIndex (0,4,5),true,(451313/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(451313/1000000)⟩, ⟨areaIndex (0,3,9),true,(17991/50000)⟩, ⟨areaIndex (0,3,5),true,(53477/100000)⟩,
   ⟨areaIndex (0,2,8),true,(406413/1000000)⟩, ⟨areaIndex (1,4,8),true,(48913/500000)⟩, ⟨areaIndex (2,4,8),true,(186339/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(11967/62500)⟩, ⟨areaIndex (0,3,7),true,(121201/1000000)⟩, ⟨areaIndex (5,7,8),true,(161007/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(237139/1000000)⟩, ⟨areaIndex (4,5,8),true,(21603/200000)⟩, ⟨areaIndex (0,5,8),true,(125149/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 19,[31, 298, 14],⟨areaIndex (1,2,3),true,(381/1000)⟩⟩, .regular ⟨.polynomial 20,[291, 289, 9],⟨areaIndex (2,5,8),true,(347007/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[285, 31, 10],⟨areaIndex (3,5,7),true,(398669/1000000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (0,2,5),true,(451313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[34, 292, 31, 19, 16, 300, 290],⟨areaIndex (3,4,7),true,(2161/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[278, 288, 16, 11, 1, 244],⟨areaIndex (2,5,8),false,(283079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[278, 27, 310, 13, 326, 5, 307],⟨areaIndex (1,2,7),true,(127027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[278, 17, 18, 314, 283, 282],⟨areaIndex (0,2,8),false,(746187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[279, 18, 19, 315, 15, 3, 5],⟨areaIndex (3,7,8),true,(72357/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[280, 19, 20, 316, 10, 294, 25],⟨areaIndex (3,8,9),true,(80261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[280, 24, 308, 3, 35, 13, 16],⟨areaIndex (0,7,8),true,(173469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[281, 25, 309, 4, 15, 16, 297],⟨areaIndex (4,7,8),true,(106627/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(106627/1000000)⟩, ⟨areaIndex (0,7,8),true,(173469/1000000)⟩, ⟨areaIndex (3,8,9),true,(80261/500000)⟩,
   ⟨areaIndex (3,7,8),true,(72357/500000)⟩, ⟨areaIndex (0,2,8),false,(746187/1000000)⟩, ⟨areaIndex (1,2,7),true,(127027/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(283079/500000)⟩, ⟨areaIndex (3,4,7),true,(2161/20000)⟩, ⟨areaIndex (0,2,5),true,(451313/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(398669/1000000)⟩, ⟨areaIndex (2,5,8),true,(347007/1000000)⟩, ⟨areaIndex (1,2,3),true,(381/1000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[251, 295, 10, 21, 8, 14],⟨areaIndex (0,5,8),true,(31359/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[7, 21, 301, 303, 9, 16],⟨areaIndex (0,2,7),true,(70447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 22, 302, 304, 307, 30, 4],⟨areaIndex (3,7,9),true,(36431/250000)⟩⟩, .regular ⟨.polynomial 25,[303, 6],⟨areaIndex (2,3,5),true,(186141/250000)⟩⟩,
   .regular ⟨.polynomial 26,[304, 4],⟨areaIndex (2,4,5),true,(706477/1000000)⟩⟩, .regular ⟨.polynomial 27,[3, 6, 305],⟨areaIndex (0,2,8),true,(407363/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[24, 5, 301],⟨areaIndex (0,3,5),true,(33459/62500)⟩⟩, .regular ⟨.polynomial 38,[302, 10, 27],⟨areaIndex (3,5,7),true,(398721/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[303, 10, 298],⟨areaIndex (3,5,9),true,(173261/500000)⟩⟩, .regular ⟨.polynomial 37,[17, 309, 3, 311, 15],⟨areaIndex (0,2,7),true,(2821/20000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 310, 31, 312, 16],⟨areaIndex (2,3,7),true,(161259/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 311, 28, 313, 17],⟨areaIndex (2,4,7),true,(73329/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(73329/500000)⟩, ⟨areaIndex (2,3,7),true,(161259/1000000)⟩, ⟨areaIndex (0,2,7),true,(2821/20000)⟩,
   ⟨areaIndex (3,5,9),true,(173261/500000)⟩, ⟨areaIndex (3,5,7),true,(398721/1000000)⟩, ⟨areaIndex (0,3,5),true,(33459/62500)⟩,
   ⟨areaIndex (0,2,8),true,(407363/1000000)⟩, ⟨areaIndex (2,4,5),true,(706477/1000000)⟩, ⟨areaIndex (2,3,5),true,(186141/250000)⟩,
   ⟨areaIndex (3,7,9),true,(36431/250000)⟩, ⟨areaIndex (0,2,7),true,(70447/500000)⟩, ⟨areaIndex (0,5,8),true,(31359/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 32,[20, 307, 5, 22, 263],⟨areaIndex (0,5,8),true,(251091/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 308, 23, 312, 264],⟨areaIndex (4,5,8),true,(108019/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 333, 309, 338, 24, 38, 297],⟨areaIndex (2,3,8),true,(118573/500000)⟩⟩, .regular ⟨.polynomial 11,[346, 3, 325, 339, 253, 323, 296],⟨areaIndex (0,3,7),true,(121253/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[40, 26, 314, 24, 335, 12, 293],⟨areaIndex (0,3,8),true,(7667/40000)⟩⟩, .regular ⟨.polynomial 13,[341, 312, 336, 13, 11, 316, 302],⟨areaIndex (2,4,8),true,(2331/12500)⟩⟩,
   .regular ⟨.polynomial 14,[349, 4, 329, 337, 347, 316, 303],⟨areaIndex (1,4,8),true,(97827/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 20, 319],⟨areaIndex (0,2,8),true,(407519/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 7, 315],⟨areaIndex (0,3,5),true,(267883/500000)⟩⟩, .regular ⟨.polynomial 17,[5, 337, 18],⟨areaIndex (0,3,9),true,(359977/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[341, 9, 8],⟨areaIndex (0,4,5),true,(45211/100000)⟩⟩, .regular ⟨.polynomial 19,[28, 333, 12],⟨areaIndex (1,2,3),true,(190643/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(190643/500000)⟩, ⟨areaIndex (0,4,5),true,(45211/100000)⟩, ⟨areaIndex (0,3,9),true,(359977/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(267883/500000)⟩, ⟨areaIndex (0,2,8),true,(407519/1000000)⟩, ⟨areaIndex (1,4,8),true,(97827/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(2331/12500)⟩, ⟨areaIndex (0,3,8),true,(7667/40000)⟩, ⟨areaIndex (0,3,7),true,(121253/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(118573/500000)⟩, ⟨areaIndex (4,5,8),true,(108019/1000000)⟩, ⟨areaIndex (0,5,8),true,(251091/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 23,[1],⟨areaIndex (0,2,5),true,(45211/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[29, 325, 26, 15, 49, 333, 323],⟨areaIndex (3,4,7),true,(3377/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[311, 321, 13, 9, 1, 277],⟨areaIndex (2,5,8),false,(70733/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[311, 24, 343, 11, 359, 3, 340],⟨areaIndex (1,2,7),true,(6353/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[311, 14, 15, 347, 316, 315],⟨areaIndex (0,2,8),false,(373091/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[312, 15, 16, 348, 13, 3, 21],⟨areaIndex (3,7,8),true,(72369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[313, 16, 17, 349, 8, 327, 21],⟨areaIndex (3,8,9),true,(80277/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[313, 20, 341, 3, 68, 11, 14],⟨areaIndex (0,7,8),true,(86829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[314, 21, 342, 4, 13, 14, 330],⟨areaIndex (4,7,8),true,(13331/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[284, 328, 43, 18, 8, 12],⟨areaIndex (0,5,8),true,(125667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[7, 54, 334, 336, 9, 14],⟨areaIndex (0,2,7),true,(883/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 55, 335, 337, 340, 26, 4],⟨areaIndex (3,7,9),true,(18221/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(18221/125000)⟩, ⟨areaIndex (0,2,7),true,(883/6250)⟩, ⟨areaIndex (0,5,8),true,(125667/500000)⟩,
   ⟨areaIndex (4,7,8),true,(13331/125000)⟩, ⟨areaIndex (0,7,8),true,(86829/500000)⟩, ⟨areaIndex (3,8,9),true,(80277/500000)⟩,
   ⟨areaIndex (3,7,8),true,(72369/500000)⟩, ⟨areaIndex (0,2,8),false,(373091/500000)⟩, ⟨areaIndex (1,2,7),true,(6353/50000)⟩,
   ⟨areaIndex (2,5,8),false,(70733/125000)⟩, ⟨areaIndex (3,4,7),true,(3377/31250)⟩, ⟨areaIndex (0,2,5),true,(45211/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 25,[336, 6],⟨areaIndex (2,3,5),true,(186147/250000)⟩⟩, .regular ⟨.polynomial 26,[337, 4],⟨areaIndex (2,4,5),true,(353249/500000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 6, 338],⟨areaIndex (0,2,8),true,(203969/500000)⟩⟩, .regular ⟨.polynomial 28,[22, 5, 334],⟨areaIndex (0,3,5),true,(536009/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[335, 10, 60],⟨areaIndex (3,5,7),true,(79749/200000)⟩⟩, .regular ⟨.polynomial 29,[336, 10, 331],⟨areaIndex (3,5,9),true,(173277/500000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 342, 3, 344, 15],⟨areaIndex (0,2,7),true,(141349/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 343, 28, 345, 16],⟨areaIndex (2,3,7),true,(40337/250000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 339, 4, 54, 295],⟨areaIndex (0,5,8),true,(251427/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 340, 55, 344, 296],⟨areaIndex (4,5,8),true,(54011/500000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 365, 341, 370, 56, 70, 329],⟨areaIndex (2,3,8),true,(237149/1000000)⟩⟩, .regular ⟨.polynomial 12,[71, 57, 345, 22, 366, 10, 324],⟨areaIndex (0,3,8),true,(95881/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(95881/500000)⟩, ⟨areaIndex (2,3,8),true,(237149/1000000)⟩, ⟨areaIndex (4,5,8),true,(54011/500000)⟩,
   ⟨areaIndex (0,5,8),true,(251427/1000000)⟩, ⟨areaIndex (2,3,7),true,(40337/250000)⟩, ⟨areaIndex (0,2,7),true,(141349/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(173277/500000)⟩, ⟨areaIndex (3,5,7),true,(79749/200000)⟩, ⟨areaIndex (0,3,5),true,(536009/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(203969/500000)⟩, ⟨areaIndex (2,4,5),true,(353249/500000)⟩, ⟨areaIndex (2,3,5),true,(186147/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 13,[372, 343, 367, 11, 9, 347, 333],⟨areaIndex (2,4,8),true,(186543/1000000)⟩⟩, .regular ⟨.polynomial 39,[381, 8, 24, 359, 378, 5, 329],⟨areaIndex (0,3,7),true,(60663/500000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 5, 345],⟨areaIndex (0,3,5),true,(536189/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 367, 15],⟨areaIndex (0,3,9),true,(180047/500000)⟩⟩,
   .regular ⟨.polynomial 18,[371, 7, 6],⟨areaIndex (0,4,5),true,(452449/1000000)⟩⟩, .regular ⟨.polynomial 19,[25, 363, 9],⟨areaIndex (1,2,3),true,(11919/31250)⟩⟩,
   .regular ⟨.polynomial 23,[1],⟨areaIndex (0,2,5),true,(452449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[26, 355, 23, 12, 79, 363, 353],⟨areaIndex (3,4,7),true,(108071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[341, 351, 11, 8, 1, 307],⟨areaIndex (2,5,8),false,(565739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[341, 21, 373, 7, 389, 3, 370],⟨areaIndex (1,2,7),true,(5083/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[341, 12, 13, 377, 8, 2, 17],⟨areaIndex (3,7,8),true,(36189/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[342, 13, 14, 378, 7, 356, 17],⟨areaIndex (3,8,9),true,(6423/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(6423/40000)⟩, ⟨areaIndex (3,7,8),true,(36189/250000)⟩, ⟨areaIndex (1,2,7),true,(5083/40000)⟩,
   ⟨areaIndex (2,5,8),false,(565739/1000000)⟩, ⟨areaIndex (3,4,7),true,(108071/1000000)⟩, ⟨areaIndex (0,2,5),true,(452449/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(11919/31250)⟩, ⟨areaIndex (0,4,5),true,(452449/1000000)⟩, ⟨areaIndex (0,3,9),true,(180047/500000)⟩,
   ⟨areaIndex (0,3,5),true,(536189/1000000)⟩, ⟨areaIndex (0,3,7),true,(60663/500000)⟩, ⟨areaIndex (2,4,8),true,(186543/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[342, 16, 370, 2, 41, 11, 358],⟨areaIndex (4,7,8),true,(106657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[312, 356, 71, 14, 6, 10],⟨areaIndex (0,5,8),true,(251531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 82, 362, 364, 367, 20, 2],⟨areaIndex (3,7,9),true,(145789/1000000)⟩⟩, .regular ⟨.polynomial 25,[363, 4],⟨areaIndex (2,3,5),true,(372303/500000)⟩⟩,
   .regular ⟨.polynomial 26,[364, 3],⟨areaIndex (2,4,5),true,(706507/1000000)⟩⟩, .regular ⟨.polynomial 28,[17, 3, 360],⟨areaIndex (0,3,5),true,(536293/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[376, 375, 3],⟨areaIndex (1,3,9),true,(331789/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 367, 20, 369, 10],⟨areaIndex (2,3,7),true,(161387/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 363, 2, 78, 319],⟨areaIndex (0,5,8),true,(251571/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 388, 364, 393, 79, 93, 352],⟨areaIndex (2,3,8),true,(237151/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[94, 80, 368, 15, 389, 6, 347],⟨areaIndex (0,3,8),true,(959/5000)⟩⟩, .regular ⟨.polynomial 16,[0, 2, 366],⟨areaIndex (0,3,5),true,(536371/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(536371/1000000)⟩, ⟨areaIndex (0,3,8),true,(959/5000)⟩, ⟨areaIndex (2,3,8),true,(237151/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(251571/1000000)⟩, ⟨areaIndex (2,3,7),true,(161387/1000000)⟩, ⟨areaIndex (1,3,9),true,(331789/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(536293/1000000)⟩, ⟨areaIndex (2,4,5),true,(706507/1000000)⟩, ⟨areaIndex (2,3,5),true,(372303/500000)⟩,
   ⟨areaIndex (3,7,9),true,(145789/1000000)⟩, ⟨areaIndex (0,5,8),true,(251531/1000000)⟩, ⟨areaIndex (4,7,8),true,(106657/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 19,[14, 382, 4],⟨areaIndex (1,2,3),true,(190731/500000)⟩⟩, .regular ⟨.polynomial 41,[0],⟨areaIndex (1,2,5),true,(190731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[325, 369, 84, 4, 0, 385],⟨areaIndex (1,5,8),true,(7041/25000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(7041/25000)⟩, ⟨areaIndex (1,2,5),true,(190731/500000)⟩, ⟨areaIndex (1,2,3),true,(190731/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(536371/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(331789/1000000)⟩, ⟨areaIndex (1,5,8),true,(7041/25000)⟩, ⟨areaIndex (2,4,5),true,(706507/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(54011/500000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmpmpmStage0
