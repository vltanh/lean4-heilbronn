module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmppmpmpm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmpmpmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(57811/125000)), ((21139/200000),(201211/500000)), ((615401/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((615401/1000000),(881577/1000000)), ((5259/8000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(720161/1000000)), ((212863/1000000),(259599/500000)), ((147707/500000),(209/320)), ((520287/1000000),(877413/1000000)), ((768763/1000000),(1)), ((119863/1000000),(535921/1000000))]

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
  [⟨areaIndex (2,5,8),false,(623328486801/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(942767707/1000000000)⟩,
   ⟨areaIndex (1,2,8),false,(340384476633/500000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,8),false,(29844967129/40000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(15600635941/25000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(165886191913/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(159181279373/250000000000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(1120056561/8000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(4551263893/31250000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(615401/1000000)⟩, ⟨areaIndex (0,2,3),true,(209534867699/500000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(83394945139/500000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (623328486801/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (942767707/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (340384476633/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (29844967129/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (15600635941/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (165886191913/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (159181279373/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2, 5]), ((1),[1, 5])] (1120056561/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (4551263893/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (615401/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (209534867699/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (83394945139/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def terms23 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,2,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (3,5,9) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 3 5 0 1 4 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,2,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 0 4 2 3 5 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,3,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (3,5,7) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,2,3,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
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
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 26, 16],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[57, 45, 54, 49, 14],⟨areaIndex (0,2,5),true,(66647/500000)⟩⟩,
   .regular ⟨.polynomial 2,[34, 26, 33, 29, 2],⟨areaIndex (2,3,7),true,(64147/500000)⟩⟩, .regular ⟨.polynomial 3,[32, 27, 31, 30, 3],⟨areaIndex (2,4,7),true,(117419/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 23, 39, 30, 6],⟨areaIndex (1,5,8),true,(202241/1000000)⟩⟩, .regular ⟨.polynomial 5,[34, 24, 31, 28, 7],⟨areaIndex (4,5,8),true,(47991/500000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 0, 49, 32, 5],⟨areaIndex (0,5,8),true,(10347/100000)⟩⟩, .regular ⟨.polynomial 7,[42, 50, 26, 61, 2, 52, 14],⟨areaIndex (1,3,8),true,(13427/100000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 48, 28, 58, 42, 50, 16],⟨areaIndex (1,5,7),true,(35289/250000)⟩⟩, .regular ⟨.polynomial 9,[57, 43, 5, 64, 56, 45, 14],⟨areaIndex (0,4,7),true,(66641/500000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 2, 34, 45, 36, 44, 15],⟨areaIndex (5,7,8),true,(28141/200000)⟩⟩, .regular ⟨.polynomial 11,[66, 7, 45, 59, 63, 44, 15],⟨areaIndex (0,3,7),true,(911/8000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(911/8000)⟩, ⟨areaIndex (5,7,8),true,(28141/200000)⟩, ⟨areaIndex (0,4,7),true,(66641/500000)⟩,
   ⟨areaIndex (1,5,7),true,(35289/250000)⟩, ⟨areaIndex (1,3,8),true,(13427/100000)⟩, ⟨areaIndex (0,5,8),true,(10347/100000)⟩,
   ⟨areaIndex (4,5,8),true,(47991/500000)⟩, ⟨areaIndex (1,5,8),true,(202241/1000000)⟩, ⟨areaIndex (2,4,7),true,(117419/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(64147/500000)⟩, ⟨areaIndex (0,2,5),true,(66647/500000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[57, 38, 34, 10, 55, 44, 13],⟨areaIndex (0,3,8),true,(26673/200000)⟩⟩, .regular ⟨.polynomial 13,[61, 32, 56, 45, 59, 36, 22],⟨areaIndex (2,4,8),true,(83919/500000)⟩⟩,
   .regular ⟨.polynomial 14,[69, 8, 49, 57, 67, 36, 23],⟨areaIndex (1,4,8),true,(47891/500000)⟩⟩, .regular ⟨.polynomial 15,[48, 4, 38, 39, 47, 30, 16],⟨areaIndex (3,7,8),true,(101923/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 9, 35],⟨areaIndex (0,3,5),true,(65967/200000)⟩⟩, .regular ⟨.polynomial 17,[5, 57, 34],⟨areaIndex (0,3,9),true,(2399/8000)⟩⟩,
   .regular ⟨.polynomial 18,[61, 11, 12],⟨areaIndex (0,4,5),true,(73113/250000)⟩⟩, .regular ⟨.polynomial 19,[57, 53, 16],⟨areaIndex (1,2,3),true,(157147/500000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 44, 9],⟨areaIndex (2,5,8),true,(65341/200000)⟩⟩, .regular ⟨.polynomial 21,[40, 5, 10],⟨areaIndex (3,5,7),true,(83907/250000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 37, 11],⟨areaIndex (4,5,7),true,(329687/1000000)⟩⟩, .regular ⟨.polynomial 23,[48],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(721/1000)⟩, ⟨areaIndex (4,5,7),true,(329687/1000000)⟩, ⟨areaIndex (3,5,7),true,(83907/250000)⟩,
   ⟨areaIndex (2,5,8),true,(65341/200000)⟩, ⟨areaIndex (1,2,3),true,(157147/500000)⟩, ⟨areaIndex (0,4,5),true,(73113/250000)⟩,
   ⟨areaIndex (0,3,9),true,(2399/8000)⟩, ⟨areaIndex (0,3,5),true,(65967/200000)⟩, ⟨areaIndex (3,7,8),true,(101923/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(47891/500000)⟩, ⟨areaIndex (2,4,8),true,(83919/500000)⟩, ⟨areaIndex (0,3,8),true,(26673/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[47],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (0,2,5),true,(73113/250000)⟩⟩,
   .regular ⟨.polynomial 26,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[39, 23, 17, 74, 9, 57, 48],⟨areaIndex (3,7,9),true,(60277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[38, 52, 69, 75, 73, 61, 50],⟨areaIndex (3,4,7),true,(10273/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[38, 48, 22, 16, 81, 63, 20],⟨areaIndex (1,7,8),true,(12537/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[38, 2, 70, 18, 86, 10, 67],⟨areaIndex (1,2,7),true,(23829/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[38, 25, 24, 74, 86, 67, 66],⟨areaIndex (1,3,8),true,(220789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[39, 26, 25, 75, 81, 65, 64],⟨areaIndex (2,3,8),true,(112301/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[40, 27, 26, 76, 21, 4, 11],⟨areaIndex (3,7,8),true,(132023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[41, 28, 27, 77, 16, 55, 52],⟨areaIndex (3,8,9),true,(35221/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[40, 32, 69, 4, 89, 83, 80],⟨areaIndex (0,4,7),true,(17/80)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(17/80)⟩, ⟨areaIndex (3,8,9),true,(35221/250000)⟩, ⟨areaIndex (3,7,8),true,(132023/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(112301/500000)⟩, ⟨areaIndex (1,3,8),true,(220789/1000000)⟩, ⟨areaIndex (1,2,7),true,(23829/200000)⟩,
   ⟨areaIndex (1,7,8),true,(12537/125000)⟩, ⟨areaIndex (3,4,7),true,(10273/100000)⟩, ⟨areaIndex (3,7,9),true,(60277/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(73113/250000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[41, 33, 70, 5, 87, 82, 23],⟨areaIndex (0,7,8),true,(62427/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[42, 34, 71, 6, 22, 23, 59],⟨areaIndex (4,7,8),true,(103543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[41, 62, 8, 7, 74, 71, 60],⟨areaIndex (3,4,7),true,(53153/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 17, 66, 36, 95, 94, 92],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[13, 59, 19, 7, 96, 95, 93],⟨areaIndex (0,1,8),true,(60593/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[14, 60, 20, 8, 15, 24],⟨areaIndex (0,5,8),true,(74397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[15, 61, 21, 9, 75, 43],⟨areaIndex (2,4,8),false,(21549/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[16, 62, 22, 10, 16],⟨areaIndex (2,5,8),false,(294699/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[45, 21, 71, 40, 92, 18],⟨areaIndex (0,2,7),true,(1623/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 34, 69, 72, 74, 31],⟨areaIndex (2,4,7),true,(135987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[2, 35, 70, 73, 76, 64, 11],⟨areaIndex (3,7,9),true,(8119/62500)⟩⟩, .regular ⟨.polynomial 27,[71, 13],⟨areaIndex (2,3,5),true,(731873/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(731873/1000000)⟩, ⟨areaIndex (3,7,9),true,(8119/62500)⟩, ⟨areaIndex (2,4,7),true,(135987/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(1623/15625)⟩, ⟨areaIndex (2,5,8),false,(294699/500000)⟩, ⟨areaIndex (2,4,8),false,(21549/50000)⟩,
   ⟨areaIndex (0,5,8),true,(74397/500000)⟩, ⟨areaIndex (0,1,8),true,(60593/500000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(53153/500000)⟩, ⟨areaIndex (4,7,8),true,(103543/1000000)⟩, ⟨areaIndex (0,7,8),true,(62427/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[72, 10],⟨areaIndex (2,4,5),true,(703393/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 12, 73],⟨areaIndex (0,2,8),true,(160863/500000)⟩⟩,
   .regular ⟨.polynomial 30,[37, 8, 69],⟨areaIndex (0,3,5),true,(375159/1000000)⟩⟩, .regular ⟨.polynomial 31,[70, 16, 65],⟨areaIndex (3,5,9),true,(81721/250000)⟩⟩,
   .regular ⟨.polynomial 32,[100, 79, 26, 6, 53],⟨areaIndex (0,2,7),true,(6877/62500)⟩⟩, .regular ⟨.polynomial 2,[5, 77, 20, 80, 9],⟨areaIndex (2,3,7),true,(3773/25000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 78, 40, 81, 10],⟨areaIndex (2,4,7),true,(137469/1000000)⟩⟩, .regular ⟨.polynomial 33,[103, 77, 98, 88, 12],⟨areaIndex (0,3,4),true,(158349/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[30, 75, 5, 35, 29],⟨areaIndex (0,5,8),true,(516/3125)⟩⟩, .regular ⟨.polynomial 5,[8, 76, 36, 80, 30],⟨areaIndex (4,5,8),true,(105621/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[85, 26, 82, 93, 37, 92, 63],⟨areaIndex (5,7,8),true,(39673/250000)⟩⟩, .regular ⟨.polynomial 11,[114, 4, 93, 107, 19, 92, 63],⟨areaIndex (0,3,7),true,(4781/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(4781/40000)⟩, ⟨areaIndex (5,7,8),true,(39673/250000)⟩, ⟨areaIndex (4,5,8),true,(105621/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(516/3125)⟩, ⟨areaIndex (0,3,4),true,(158349/1000000)⟩, ⟨areaIndex (2,4,7),true,(137469/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(3773/25000)⟩, ⟨areaIndex (0,2,7),true,(6877/62500)⟩, ⟨areaIndex (3,5,9),true,(81721/250000)⟩,
   ⟨areaIndex (0,3,5),true,(375159/1000000)⟩, ⟨areaIndex (0,2,8),true,(160863/500000)⟩, ⟨areaIndex (2,4,5),true,(703393/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 12,[4, 39, 82, 34, 103, 12, 61],⟨areaIndex (0,3,8),true,(166741/1000000)⟩⟩, .regular ⟨.polynomial 35,[115, 80, 104, 96, 20, 84, 70],⟨areaIndex (1,4,8),true,(24427/250000)⟩⟩,
   .regular ⟨.polynomial 13,[110, 81, 105, 14, 12, 85, 71],⟨areaIndex (2,4,8),true,(35271/200000)⟩⟩, .regular ⟨.polynomial 36,[10, 26, 87],⟨areaIndex (0,2,8),true,(163943/500000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 7, 83],⟨areaIndex (0,3,5),true,(424861/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 105, 18],⟨areaIndex (0,3,9),true,(342429/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[109, 9, 8],⟨areaIndex (0,4,5),true,(363741/1000000)⟩⟩, .regular ⟨.polynomial 19,[36, 101, 13],⟨areaIndex (1,2,3),true,(72613/200000)⟩⟩,
   .regular ⟨.polynomial 20,[95, 92, 9],⟨areaIndex (2,5,8),true,(86173/250000)⟩⟩, .regular ⟨.polynomial 21,[88, 35, 10],⟨areaIndex (3,5,7),true,(76743/200000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 32, 11],⟨areaIndex (4,5,7),true,(22991/62500)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(363741/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(363741/1000000)⟩, ⟨areaIndex (4,5,7),true,(22991/62500)⟩, ⟨areaIndex (3,5,7),true,(76743/200000)⟩,
   ⟨areaIndex (2,5,8),true,(86173/250000)⟩, ⟨areaIndex (1,2,3),true,(72613/200000)⟩, ⟨areaIndex (0,4,5),true,(363741/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(342429/1000000)⟩, ⟨areaIndex (0,3,5),true,(424861/1000000)⟩, ⟨areaIndex (0,2,8),true,(163943/500000)⟩,
   ⟨areaIndex (2,4,8),true,(35271/200000)⟩, ⟨areaIndex (1,4,8),true,(24427/250000)⟩, ⟨areaIndex (0,3,8),true,(166741/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[84, 17, 36, 19, 6, 102, 93],⟨areaIndex (3,7,9),true,(65947/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[81, 0, 113, 13, 129, 5, 110],⟨areaIndex (1,2,7),true,(31227/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[81, 16, 17, 117, 129, 110, 109],⟨areaIndex (1,3,8),true,(55223/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[82, 17, 18, 118, 124, 108, 27],⟨areaIndex (2,3,8),true,(58219/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[83, 18, 19, 119, 16, 37, 6],⟨areaIndex (3,7,8),true,(28271/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[84, 19, 20, 120, 11, 98, 25],⟨areaIndex (3,8,9),true,(77493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[83, 24, 112, 4, 37, 14, 17],⟨areaIndex (0,7,8),true,(39271/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[84, 25, 113, 5, 17, 16, 101],⟨areaIndex (4,7,8),true,(105193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[53, 99, 11, 4, 136, 135, 133],⟨areaIndex (0,1,8),true,(61369/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[54, 100, 12, 5, 9, 16],⟨areaIndex (0,5,8),true,(99379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[55, 101, 13, 6, 115, 83],⟨areaIndex (2,4,8),false,(411149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[56, 102, 14, 7, 56],⟨areaIndex (2,5,8),false,(145281/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(145281/250000)⟩, ⟨areaIndex (2,4,8),false,(411149/1000000)⟩, ⟨areaIndex (0,5,8),true,(99379/500000)⟩,
   ⟨areaIndex (0,1,8),true,(61369/500000)⟩, ⟨areaIndex (4,7,8),true,(105193/1000000)⟩, ⟨areaIndex (0,7,8),true,(39271/250000)⟩,
   ⟨areaIndex (3,8,9),true,(77493/500000)⟩, ⟨areaIndex (3,7,8),true,(28271/200000)⟩, ⟨areaIndex (2,3,8),true,(58219/250000)⟩,
   ⟨areaIndex (1,3,8),true,(55223/250000)⟩, ⟨areaIndex (1,2,7),true,(31227/250000)⟩, ⟨areaIndex (3,7,9),true,(65947/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[85, 13, 111, 29, 132, 12],⟨areaIndex (0,2,7),true,(3041/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 26, 109, 112, 36, 22],⟨areaIndex (2,4,7),true,(14079/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[2, 27, 110, 113, 116, 34, 8],⟨areaIndex (3,7,9),true,(140349/1000000)⟩⟩, .regular ⟨.polynomial 27,[111, 10],⟨areaIndex (2,3,5),true,(148241/200000)⟩⟩,
   .regular ⟨.polynomial 28,[112, 8],⟨areaIndex (2,4,5),true,(705043/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 10, 113],⟨areaIndex (0,2,8),true,(92931/250000)⟩⟩,
   .regular ⟨.polynomial 30,[29, 8, 109],⟨areaIndex (0,3,5),true,(458499/1000000)⟩⟩, .regular ⟨.polynomial 31,[110, 13, 105],⟨areaIndex (3,5,9),true,(170493/500000)⟩⟩,
   .regular ⟨.polynomial 32,[140, 119, 20, 6, 93],⟨areaIndex (0,2,7),true,(12301/100000)⟩⟩, .regular ⟨.polynomial 2,[5, 117, 17, 120, 9],⟨areaIndex (2,3,7),true,(77943/500000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 118, 31, 121, 10],⟨areaIndex (2,4,7),true,(70527/500000)⟩⟩, .regular ⟨.polynomial 33,[143, 117, 138, 128, 12],⟨areaIndex (0,3,4),true,(165987/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(165987/1000000)⟩, ⟨areaIndex (2,4,7),true,(70527/500000)⟩, ⟨areaIndex (2,3,7),true,(77943/500000)⟩,
   ⟨areaIndex (0,2,7),true,(12301/100000)⟩, ⟨areaIndex (3,5,9),true,(170493/500000)⟩, ⟨areaIndex (0,3,5),true,(458499/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(92931/250000)⟩, ⟨areaIndex (2,4,5),true,(705043/1000000)⟩, ⟨areaIndex (2,3,5),true,(148241/200000)⟩,
   ⟨areaIndex (3,7,9),true,(140349/1000000)⟩, ⟨areaIndex (2,4,7),true,(14079/100000)⟩, ⟨areaIndex (0,2,7),true,(3041/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[24, 115, 5, 27, 69],⟨areaIndex (0,5,8),true,(105771/500000)⟩⟩, .regular ⟨.polynomial 5,[8, 116, 28, 120, 70],⟨areaIndex (4,5,8),true,(21527/200000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 141, 117, 146, 29, 2, 105],⟨areaIndex (2,3,8),true,(11817/50000)⟩⟩, .regular ⟨.polynomial 10,[126, 24, 123, 134, 30, 133, 104],⟨areaIndex (5,7,8),true,(40279/250000)⟩⟩,
   .regular ⟨.polynomial 11,[155, 5, 134, 148, 60, 133, 104],⟨areaIndex (0,3,7),true,(30079/250000)⟩⟩, .regular ⟨.polynomial 12,[5, 32, 123, 29, 144, 13, 102],⟨areaIndex (0,3,8),true,(181463/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[150, 121, 145, 14, 12, 125, 111],⟨areaIndex (2,4,8),true,(5707/31250)⟩⟩, .regular ⟨.polynomial 14,[158, 5, 138, 146, 156, 125, 112],⟨areaIndex (1,4,8),true,(98049/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 25, 128],⟨areaIndex (0,2,8),true,(186547/500000)⟩⟩, .regular ⟨.polynomial 16,[3, 8, 124],⟨areaIndex (0,3,5),true,(97201/200000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 146, 19],⟨areaIndex (0,3,9),true,(70733/200000)⟩⟩, .regular ⟨.polynomial 18,[150, 10, 9],⟨areaIndex (0,4,5),true,(412177/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(412177/1000000)⟩, ⟨areaIndex (0,3,9),true,(70733/200000)⟩, ⟨areaIndex (0,3,5),true,(97201/200000)⟩,
   ⟨areaIndex (0,2,8),true,(186547/500000)⟩, ⟨areaIndex (1,4,8),true,(98049/1000000)⟩, ⟨areaIndex (2,4,8),true,(5707/31250)⟩,
   ⟨areaIndex (0,3,8),true,(181463/1000000)⟩, ⟨areaIndex (0,3,7),true,(30079/250000)⟩, ⟨areaIndex (5,7,8),true,(40279/250000)⟩,
   ⟨areaIndex (2,3,8),true,(11817/50000)⟩, ⟨areaIndex (4,5,8),true,(21527/200000)⟩, ⟨areaIndex (0,5,8),true,(105771/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 19,[34, 142, 14],⟨areaIndex (1,2,3),true,(186897/500000)⟩⟩, .regular ⟨.polynomial 38,[82, 10, 128],⟨areaIndex (2,5,8),false,(28883/50000)⟩⟩,
   .regular ⟨.polynomial 20,[137, 134, 10],⟨areaIndex (2,5,8),true,(86779/250000)⟩⟩, .regular ⟨.polynomial 21,[130, 34, 11],⟨areaIndex (3,5,7),true,(395471/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 32, 12],⟨areaIndex (4,5,7),true,(46743/125000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (0,2,5),true,(412177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[124, 138, 35, 21, 18, 147, 136],⟨areaIndex (3,4,7),true,(107449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[123, 28, 155, 14, 171, 6, 152],⟨areaIndex (1,2,7),true,(5047/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[123, 18, 19, 159, 171, 152, 151],⟨areaIndex (1,3,8),true,(220913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[124, 19, 20, 160, 16, 2, 5],⟨areaIndex (3,7,8),true,(35939/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[125, 20, 21, 161, 11, 139, 26],⟨areaIndex (3,8,9),true,(158883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[124, 25, 153, 3, 38, 14, 17],⟨areaIndex (0,7,8),true,(166963/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(166963/1000000)⟩, ⟨areaIndex (3,8,9),true,(158883/1000000)⟩, ⟨areaIndex (3,7,8),true,(35939/250000)⟩,
   ⟨areaIndex (1,3,8),true,(220913/1000000)⟩, ⟨areaIndex (1,2,7),true,(5047/40000)⟩, ⟨areaIndex (3,4,7),true,(107449/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(412177/1000000)⟩, ⟨areaIndex (4,5,7),true,(46743/125000)⟩, ⟨areaIndex (3,5,7),true,(395471/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(86779/250000)⟩, ⟨areaIndex (2,5,8),false,(28883/50000)⟩, ⟨areaIndex (1,2,3),true,(186897/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[125, 26, 154, 4, 16, 17, 142],⟨areaIndex (4,7,8),true,(3317/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[94, 140, 10, 22, 177, 176, 174],⟨areaIndex (0,1,8),true,(122947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[95, 141, 11, 23, 8, 16],⟨areaIndex (0,5,8),true,(11413/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[96, 142, 12, 24, 156, 124],⟨areaIndex (2,4,8),false,(102119/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[125, 11, 151, 29, 172, 10],⟨areaIndex (0,2,7),true,(130869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[15, 25, 149, 152, 36, 22],⟨areaIndex (2,4,7),true,(142909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[16, 26, 150, 153, 156, 34, 7],⟨areaIndex (3,7,9),true,(143531/1000000)⟩⟩, .regular ⟨.polynomial 27,[151, 9],⟨areaIndex (2,3,5),true,(371803/500000)⟩⟩,
   .regular ⟨.polynomial 28,[152, 7],⟨areaIndex (2,4,5),true,(352997/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 9, 153],⟨areaIndex (0,2,8),true,(24427/62500)⟩⟩,
   .regular ⟨.polynomial 30,[28, 7, 149],⟨areaIndex (0,3,5),true,(502723/1000000)⟩⟩, .regular ⟨.polynomial 31,[150, 12, 145],⟨areaIndex (3,5,9),true,(344883/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(344883/1000000)⟩, ⟨areaIndex (0,3,5),true,(502723/1000000)⟩, ⟨areaIndex (0,2,8),true,(24427/62500)⟩,
   ⟨areaIndex (2,4,5),true,(352997/500000)⟩, ⟨areaIndex (2,3,5),true,(371803/500000)⟩, ⟨areaIndex (3,7,9),true,(143531/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(142909/1000000)⟩, ⟨areaIndex (0,2,7),true,(130869/1000000)⟩, ⟨areaIndex (2,4,8),false,(102119/250000)⟩,
   ⟨areaIndex (0,5,8),true,(11413/50000)⟩, ⟨areaIndex (0,1,8),true,(122947/1000000)⟩, ⟨areaIndex (4,7,8),true,(3317/31250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 32,[180, 159, 18, 6, 133],⟨areaIndex (0,2,7),true,(16467/125000)⟩⟩, .regular ⟨.polynomial 2,[5, 157, 34, 160, 23],⟨areaIndex (2,3,7),true,(31553/200000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 158, 31, 161, 24],⟨areaIndex (2,4,7),true,(71531/500000)⟩⟩, .regular ⟨.polynomial 33,[183, 157, 178, 168, 11],⟨areaIndex (0,3,4),true,(167073/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[22, 155, 5, 25, 109],⟨areaIndex (0,5,8),true,(117329/500000)⟩⟩, .regular ⟨.polynomial 5,[8, 156, 26, 160, 110],⟨areaIndex (4,5,8),true,(107981/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 181, 157, 186, 27, 2, 145],⟨areaIndex (2,3,8),true,(3713/15625)⟩⟩, .regular ⟨.polynomial 10,[166, 22, 163, 174, 28, 173, 144],⟨areaIndex (5,7,8),true,(161443/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[195, 5, 174, 188, 100, 173, 144],⟨areaIndex (0,3,7),true,(120759/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 30, 163, 27, 184, 13, 142],⟨areaIndex (0,3,8),true,(18771/100000)⟩⟩,
   .regular ⟨.polynomial 13,[190, 161, 185, 14, 12, 165, 151],⟨areaIndex (2,4,8),true,(184897/1000000)⟩⟩, .regular ⟨.polynomial 14,[198, 5, 178, 186, 196, 165, 152],⟨areaIndex (1,4,8),true,(24529/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(24529/250000)⟩, ⟨areaIndex (2,4,8),true,(184897/1000000)⟩, ⟨areaIndex (0,3,8),true,(18771/100000)⟩,
   ⟨areaIndex (0,3,7),true,(120759/1000000)⟩, ⟨areaIndex (5,7,8),true,(161443/1000000)⟩, ⟨areaIndex (2,3,8),true,(3713/15625)⟩,
   ⟨areaIndex (4,5,8),true,(107981/1000000)⟩, ⟨areaIndex (0,5,8),true,(117329/500000)⟩, ⟨areaIndex (0,3,4),true,(167073/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(71531/500000)⟩, ⟨areaIndex (2,3,7),true,(31553/200000)⟩, ⟨areaIndex (0,2,7),true,(16467/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 36,[11, 24, 168],⟨areaIndex (0,2,8),true,(391699/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 8, 164],⟨areaIndex (0,3,5),true,(64421/125000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 186, 19],⟨areaIndex (0,3,9),true,(35729/100000)⟩⟩, .regular ⟨.polynomial 18,[190, 10, 9],⟨areaIndex (0,4,5),true,(435639/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[32, 182, 14],⟨areaIndex (1,2,3),true,(18847/50000)⟩⟩, .regular ⟨.polynomial 20,[176, 173, 9],⟨areaIndex (2,5,8),true,(347443/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[169, 32, 10],⟨areaIndex (3,5,7),true,(398199/1000000)⟩⟩, .regular ⟨.polynomial 22,[13, 30, 11],⟨areaIndex (4,5,7),true,(23473/62500)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (0,2,5),true,(435639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[163, 177, 33, 20, 17, 186, 175],⟨areaIndex (3,4,7),true,(107921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[163, 173, 17, 12, 1, 127],⟨areaIndex (2,5,8),false,(571691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[163, 28, 195, 14, 211, 6, 192],⟨areaIndex (1,2,7),true,(126547/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(126547/1000000)⟩, ⟨areaIndex (2,5,8),false,(571691/1000000)⟩, ⟨areaIndex (3,4,7),true,(107921/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(435639/1000000)⟩, ⟨areaIndex (4,5,7),true,(23473/62500)⟩, ⟨areaIndex (3,5,7),true,(398199/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(347443/1000000)⟩, ⟨areaIndex (1,2,3),true,(18847/50000)⟩, ⟨areaIndex (0,4,5),true,(435639/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(35729/100000)⟩, ⟨areaIndex (0,3,5),true,(64421/125000)⟩, ⟨areaIndex (0,2,8),true,(391699/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[163, 18, 19, 199, 211, 192, 191],⟨areaIndex (1,3,8),true,(220917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[164, 19, 20, 200, 16, 3, 6],⟨areaIndex (3,7,8),true,(289/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[165, 20, 21, 201, 11, 179, 26],⟨areaIndex (3,8,9),true,(159971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[164, 25, 193, 3, 37, 14, 17],⟨areaIndex (0,7,8),true,(17077/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[165, 26, 194, 4, 16, 17, 182],⟨areaIndex (4,7,8),true,(106477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[134, 180, 11, 22, 217, 216, 214],⟨areaIndex (0,1,8),true,(4919/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[135, 181, 12, 23, 9, 16],⟨areaIndex (0,5,8),true,(242089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[136, 182, 13, 24, 196, 164],⟨areaIndex (2,4,8),false,(102029/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[165, 12, 191, 29, 212, 11],⟨areaIndex (0,2,7),true,(27123/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 25, 189, 192, 36, 22],⟨areaIndex (2,4,7),true,(5797/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 26, 190, 193, 196, 34, 7],⟨areaIndex (3,7,9),true,(144869/1000000)⟩⟩, .regular ⟨.polynomial 27,[191, 9],⟨areaIndex (2,3,5),true,(14887/20000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(14887/20000)⟩, ⟨areaIndex (3,7,9),true,(144869/1000000)⟩, ⟨areaIndex (2,4,7),true,(5797/40000)⟩,
   ⟨areaIndex (0,2,7),true,(27123/200000)⟩, ⟨areaIndex (2,4,8),false,(102029/250000)⟩, ⟨areaIndex (0,5,8),true,(242089/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(4919/40000)⟩, ⟨areaIndex (4,7,8),true,(106477/1000000)⟩, ⟨areaIndex (0,7,8),true,(17077/100000)⟩,
   ⟨areaIndex (3,8,9),true,(159971/1000000)⟩, ⟨areaIndex (3,7,8),true,(289/2000)⟩, ⟨areaIndex (1,3,8),true,(220917/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[192, 7],⟨areaIndex (2,4,5),true,(706327/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 9, 193],⟨areaIndex (0,2,8),true,(79877/200000)⟩⟩,
   .regular ⟨.polynomial 30,[28, 7, 189],⟨areaIndex (0,3,5),true,(522799/1000000)⟩⟩, .regular ⟨.polynomial 31,[190, 12, 185],⟨areaIndex (3,5,9),true,(345971/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[220, 199, 19, 6, 173],⟨areaIndex (0,2,7),true,(17067/125000)⟩⟩, .regular ⟨.polynomial 2,[5, 197, 34, 200, 18],⟨areaIndex (2,3,7),true,(2496/15625)⟩⟩,
   .regular ⟨.polynomial 3,[5, 198, 31, 201, 19],⟨areaIndex (2,4,7),true,(7249/50000)⟩⟩, .regular ⟨.polynomial 33,[223, 197, 218, 208, 11],⟨areaIndex (0,3,4),true,(167221/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[23, 195, 5, 26, 149],⟨areaIndex (0,5,8),true,(30617/125000)⟩⟩, .regular ⟨.polynomial 5,[8, 196, 27, 200, 150],⟨areaIndex (4,5,8),true,(108049/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 221, 197, 226, 28, 2, 185],⟨areaIndex (2,3,8),true,(118929/500000)⟩⟩, .regular ⟨.polynomial 10,[206, 22, 203, 214, 29, 213, 184],⟨areaIndex (5,7,8),true,(10093/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(10093/62500)⟩, ⟨areaIndex (2,3,8),true,(118929/500000)⟩, ⟨areaIndex (4,5,8),true,(108049/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(30617/125000)⟩, ⟨areaIndex (0,3,4),true,(167221/1000000)⟩, ⟨areaIndex (2,4,7),true,(7249/50000)⟩,
   ⟨areaIndex (2,3,7),true,(2496/15625)⟩, ⟨areaIndex (0,2,7),true,(17067/125000)⟩, ⟨areaIndex (3,5,9),true,(345971/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(522799/1000000)⟩, ⟨areaIndex (0,2,8),true,(79877/200000)⟩, ⟨areaIndex (2,4,5),true,(706327/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 11,[235, 5, 214, 228, 140, 213, 184],⟨areaIndex (0,3,7),true,(121183/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 31, 203, 28, 224, 13, 182],⟨areaIndex (0,3,8),true,(11899/62500)⟩⟩,
   .regular ⟨.polynomial 13,[230, 201, 225, 14, 12, 205, 191],⟨areaIndex (2,4,8),true,(185879/1000000)⟩⟩, .regular ⟨.polynomial 14,[238, 5, 218, 226, 236, 205, 192],⟨areaIndex (1,4,8),true,(9813/100000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 24, 208],⟨areaIndex (0,2,8),true,(200153/500000)⟩⟩, .regular ⟨.polynomial 16,[3, 8, 204],⟨areaIndex (0,3,5),true,(1651/3125)⟩⟩,
   .regular ⟨.polynomial 17,[5, 226, 19],⟨areaIndex (0,3,9),true,(89763/250000)⟩⟩, .regular ⟨.polynomial 18,[230, 10, 9],⟨areaIndex (0,4,5),true,(89197/200000)⟩⟩,
   .regular ⟨.polynomial 19,[32, 222, 14],⟨areaIndex (1,2,3),true,(379291/1000000)⟩⟩, .regular ⟨.polynomial 20,[216, 213, 9],⟨areaIndex (2,5,8),true,(10859/31250)⟩⟩,
   .regular ⟨.polynomial 21,[209, 32, 10],⟨areaIndex (3,5,7),true,(99747/250000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (0,2,5),true,(89197/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(89197/200000)⟩, ⟨areaIndex (3,5,7),true,(99747/250000)⟩, ⟨areaIndex (2,5,8),true,(10859/31250)⟩,
   ⟨areaIndex (1,2,3),true,(379291/1000000)⟩, ⟨areaIndex (0,4,5),true,(89197/200000)⟩, ⟨areaIndex (0,3,9),true,(89763/250000)⟩,
   ⟨areaIndex (0,3,5),true,(1651/3125)⟩, ⟨areaIndex (0,2,8),true,(200153/500000)⟩, ⟨areaIndex (1,4,8),true,(9813/100000)⟩,
   ⟨areaIndex (2,4,8),true,(185879/1000000)⟩, ⟨areaIndex (0,3,8),true,(11899/62500)⟩, ⟨areaIndex (0,3,7),true,(121183/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[202, 216, 32, 19, 16, 225, 214],⟨areaIndex (3,4,7),true,(108069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[202, 212, 16, 11, 1, 166],⟨areaIndex (2,5,8),false,(283921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[202, 27, 234, 13, 250, 5, 231],⟨areaIndex (1,2,7),true,(5073/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[202, 17, 18, 238, 14, 2, 4],⟨areaIndex (3,7,8),true,(36191/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[203, 18, 19, 239, 9, 217, 24],⟨areaIndex (3,8,9),true,(160369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[202, 23, 231, 2, 35, 12, 15],⟨areaIndex (0,7,8),true,(172457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[203, 24, 232, 3, 14, 15, 220],⟨areaIndex (4,7,8),true,(106627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[172, 218, 9, 20, 255, 254, 252],⟨areaIndex (0,1,8),true,(122979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[173, 219, 10, 21, 8, 14],⟨areaIndex (0,5,8),true,(124069/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[174, 220, 11, 22, 234, 202],⟨areaIndex (2,4,8),false,(204033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[8, 22, 226, 229, 10, 17],⟨areaIndex (0,2,7),true,(138603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 23, 227, 230, 233, 31, 6],⟨areaIndex (3,7,9),true,(18183/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(18183/125000)⟩, ⟨areaIndex (0,2,7),true,(138603/1000000)⟩, ⟨areaIndex (2,4,8),false,(204033/500000)⟩,
   ⟨areaIndex (0,5,8),true,(124069/500000)⟩, ⟨areaIndex (0,1,8),true,(122979/1000000)⟩, ⟨areaIndex (4,7,8),true,(106627/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(172457/1000000)⟩, ⟨areaIndex (3,8,9),true,(160369/1000000)⟩, ⟨areaIndex (3,7,8),true,(36191/250000)⟩,
   ⟨areaIndex (1,2,7),true,(5073/40000)⟩, ⟨areaIndex (2,5,8),false,(283921/500000)⟩, ⟨areaIndex (3,4,7),true,(108069/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 27,[228, 8],⟨areaIndex (2,3,5),true,(372307/500000)⟩⟩, .regular ⟨.polynomial 28,[229, 6],⟨areaIndex (2,4,5),true,(706477/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 8, 230],⟨areaIndex (0,2,8),true,(20203/50000)⟩⟩, .regular ⟨.polynomial 30,[25, 6, 226],⟨areaIndex (0,3,5),true,(265761/500000)⟩⟩,
   .regular ⟨.polynomial 31,[227, 11, 222],⟨areaIndex (3,5,9),true,(346369/1000000)⟩⟩, .regular ⟨.polynomial 39,[17, 233, 2, 236, 15],⟨areaIndex (0,2,7),true,(69609/500000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 234, 31, 237, 16],⟨areaIndex (2,3,7),true,(160907/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 235, 28, 238, 17],⟨areaIndex (2,4,7),true,(36537/250000)⟩⟩,
   .regular ⟨.polynomial 33,[260, 234, 255, 245, 10],⟨areaIndex (0,3,4),true,(167241/1000000)⟩⟩, .regular ⟨.polynomial 34,[21, 232, 5, 23, 186],⟨areaIndex (0,5,8),true,(49873/200000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 233, 24, 237, 187],⟨areaIndex (4,5,8),true,(108069/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 258, 234, 263, 25, 2, 222],⟨areaIndex (2,3,8),true,(237909/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(237909/1000000)⟩, ⟨areaIndex (4,5,8),true,(108069/1000000)⟩, ⟨areaIndex (0,5,8),true,(49873/200000)⟩,
   ⟨areaIndex (0,3,4),true,(167241/1000000)⟩, ⟨areaIndex (2,4,7),true,(36537/250000)⟩, ⟨areaIndex (2,3,7),true,(160907/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(69609/500000)⟩, ⟨areaIndex (3,5,9),true,(346369/1000000)⟩, ⟨areaIndex (0,3,5),true,(265761/500000)⟩,
   ⟨areaIndex (0,2,8),true,(20203/50000)⟩, ⟨areaIndex (2,4,5),true,(706477/1000000)⟩, ⟨areaIndex (2,3,5),true,(372307/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 10,[243, 59, 240, 251, 26, 250, 221],⟨areaIndex (5,7,8),true,(80747/500000)⟩⟩, .regular ⟨.polynomial 11,[272, 5, 251, 265, 177, 250, 221],⟨areaIndex (0,3,7),true,(759/6250)⟩⟩,
   .regular ⟨.polynomial 12,[5, 28, 240, 26, 261, 13, 219],⟨areaIndex (0,3,8),true,(1197/6250)⟩⟩, .regular ⟨.polynomial 13,[267, 238, 262, 14, 12, 242, 228],⟨areaIndex (2,4,8),true,(186401/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[275, 5, 255, 263, 273, 242, 229],⟨areaIndex (1,4,8),true,(49067/500000)⟩⟩, .regular ⟨.polynomial 36,[11, 23, 245],⟨areaIndex (0,2,8),true,(16187/40000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 8, 241],⟨areaIndex (0,3,5),true,(106777/200000)⟩⟩, .regular ⟨.polynomial 17,[5, 263, 19],⟨areaIndex (0,3,9),true,(11247/31250)⟩⟩,
   .regular ⟨.polynomial 18,[267, 10, 9],⟨areaIndex (0,4,5),true,(225217/500000)⟩⟩, .regular ⟨.polynomial 19,[30, 259, 14],⟨areaIndex (1,2,3),true,(95183/250000)⟩⟩,
   .regular ⟨.polynomial 20,[253, 250, 9],⟨areaIndex (2,5,8),true,(173747/500000)⟩⟩, .regular ⟨.polynomial 21,[246, 31, 10],⟨areaIndex (3,5,7),true,(199629/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(199629/500000)⟩, ⟨areaIndex (2,5,8),true,(173747/500000)⟩, ⟨areaIndex (1,2,3),true,(95183/250000)⟩,
   ⟨areaIndex (0,4,5),true,(225217/500000)⟩, ⟨areaIndex (0,3,9),true,(11247/31250)⟩, ⟨areaIndex (0,3,5),true,(106777/200000)⟩,
   ⟨areaIndex (0,2,8),true,(16187/40000)⟩, ⟨areaIndex (1,4,8),true,(49067/500000)⟩, ⟨areaIndex (2,4,8),true,(186401/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(1197/6250)⟩, ⟨areaIndex (0,3,7),true,(759/6250)⟩, ⟨areaIndex (5,7,8),true,(80747/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 25,[3],⟨areaIndex (0,2,5),true,(225217/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[239, 253, 31, 19, 16, 262, 251],⟨areaIndex (3,4,7),true,(108129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[239, 249, 16, 11, 1, 203],⟨areaIndex (2,5,8),false,(566201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[239, 27, 271, 13, 287, 5, 268],⟨areaIndex (1,2,7),true,(25399/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[239, 17, 18, 275, 287, 268, 267],⟨areaIndex (1,3,8),true,(110459/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[240, 18, 19, 276, 15, 3, 5],⟨areaIndex (3,7,8),true,(144877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[241, 19, 20, 277, 10, 255, 25],⟨areaIndex (3,8,9),true,(160543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[240, 24, 269, 3, 35, 13, 16],⟨areaIndex (0,7,8),true,(17327/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[241, 25, 270, 4, 15, 16, 258],⟨areaIndex (4,7,8),true,(53353/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[210, 256, 10, 21, 293, 292, 290],⟨areaIndex (0,1,8),true,(6149/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[211, 257, 11, 22, 9, 15],⟨areaIndex (0,5,8),true,(25073/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[212, 258, 12, 23, 272, 240],⟨areaIndex (2,4,8),false,(20403/50000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(20403/50000)⟩, ⟨areaIndex (0,5,8),true,(25073/100000)⟩, ⟨areaIndex (0,1,8),true,(6149/50000)⟩,
   ⟨areaIndex (4,7,8),true,(53353/500000)⟩, ⟨areaIndex (0,7,8),true,(17327/100000)⟩, ⟨areaIndex (3,8,9),true,(160543/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(144877/1000000)⟩, ⟨areaIndex (1,3,8),true,(110459/500000)⟩, ⟨areaIndex (1,2,7),true,(25399/200000)⟩,
   ⟨areaIndex (2,5,8),false,(566201/1000000)⟩, ⟨areaIndex (3,4,7),true,(108129/1000000)⟩, ⟨areaIndex (0,2,5),true,(225217/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[9, 23, 264, 267, 11, 18],⟨areaIndex (0,2,7),true,(140453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 24, 265, 268, 271, 32, 6],⟨areaIndex (3,7,9),true,(14571/100000)⟩⟩,
   .regular ⟨.polynomial 27,[266, 8],⟨areaIndex (2,3,5),true,(744727/1000000)⟩⟩, .regular ⟨.polynomial 28,[267, 6],⟨areaIndex (2,4,5),true,(176639/250000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 8, 268],⟨areaIndex (0,2,8),true,(406723/1000000)⟩⟩, .regular ⟨.polynomial 30,[26, 6, 264],⟨areaIndex (0,3,5),true,(2141/4000)⟩⟩,
   .regular ⟨.polynomial 31,[265, 11, 260],⟨areaIndex (3,5,9),true,(346543/1000000)⟩⟩, .regular ⟨.polynomial 39,[18, 271, 2, 274, 16],⟨areaIndex (0,2,7),true,(14079/100000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 272, 32, 275, 17],⟨areaIndex (2,3,7),true,(807/5000)⟩⟩, .regular ⟨.polynomial 3,[5, 273, 29, 276, 18],⟨areaIndex (2,4,7),true,(14667/100000)⟩⟩,
   .regular ⟨.polynomial 33,[298, 272, 293, 283, 10],⟨areaIndex (0,3,4),true,(41811/250000)⟩⟩, .regular ⟨.polynomial 34,[22, 270, 5, 24, 224],⟨areaIndex (0,5,8),true,(251253/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(251253/1000000)⟩, ⟨areaIndex (0,3,4),true,(41811/250000)⟩, ⟨areaIndex (2,4,7),true,(14667/100000)⟩,
   ⟨areaIndex (2,3,7),true,(807/5000)⟩, ⟨areaIndex (0,2,7),true,(14079/100000)⟩, ⟨areaIndex (3,5,9),true,(346543/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(2141/4000)⟩, ⟨areaIndex (0,2,8),true,(406723/1000000)⟩, ⟨areaIndex (2,4,5),true,(176639/250000)⟩,
   ⟨areaIndex (2,3,5),true,(744727/1000000)⟩, ⟨areaIndex (3,7,9),true,(14571/100000)⟩, ⟨areaIndex (0,2,7),true,(140453/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 5,[8, 271, 25, 275, 225],⟨areaIndex (4,5,8),true,(108077/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 296, 272, 301, 26, 2, 260],⟨areaIndex (2,3,8),true,(9517/40000)⟩⟩,
   .regular ⟨.polynomial 10,[281, 21, 278, 289, 27, 288, 259],⟨areaIndex (5,7,8),true,(32299/200000)⟩⟩, .regular ⟨.polynomial 11,[310, 5, 289, 303, 215, 288, 259],⟨areaIndex (0,3,7),true,(30389/250000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 29, 278, 27, 299, 13, 257],⟨areaIndex (0,3,8),true,(192003/1000000)⟩⟩, .regular ⟨.polynomial 13,[305, 276, 300, 14, 12, 280, 266],⟨areaIndex (2,4,8),true,(93347/500000)⟩⟩,
   .regular ⟨.polynomial 14,[313, 5, 293, 301, 311, 280, 267],⟨areaIndex (1,4,8),true,(19627/200000)⟩⟩, .regular ⟨.polynomial 36,[11, 23, 283],⟨areaIndex (0,2,8),true,(20353/50000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 8, 279],⟨areaIndex (0,3,5),true,(8379/15625)⟩⟩, .regular ⟨.polynomial 17,[5, 301, 19],⟨areaIndex (0,3,9),true,(180133/500000)⟩⟩,
   .regular ⟨.polynomial 18,[305, 10, 9],⟨areaIndex (0,4,5),true,(45233/100000)⟩⟩, .regular ⟨.polynomial 19,[31, 297, 14],⟨areaIndex (1,2,3),true,(76279/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(76279/200000)⟩, ⟨areaIndex (0,4,5),true,(45233/100000)⟩, ⟨areaIndex (0,3,9),true,(180133/500000)⟩,
   ⟨areaIndex (0,3,5),true,(8379/15625)⟩, ⟨areaIndex (0,2,8),true,(20353/50000)⟩, ⟨areaIndex (1,4,8),true,(19627/200000)⟩,
   ⟨areaIndex (2,4,8),true,(93347/500000)⟩, ⟨areaIndex (0,3,8),true,(192003/1000000)⟩, ⟨areaIndex (0,3,7),true,(30389/250000)⟩,
   ⟨areaIndex (5,7,8),true,(32299/200000)⟩, ⟨areaIndex (2,3,8),true,(9517/40000)⟩, ⟨areaIndex (4,5,8),true,(108077/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 20,[291, 288, 9],⟨areaIndex (2,5,8),true,(69499/200000)⟩⟩, .regular ⟨.polynomial 21,[284, 31, 10],⟨areaIndex (3,5,7),true,(99843/250000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (0,2,5),true,(45233/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[277, 291, 31, 19, 16, 300, 289],⟨areaIndex (3,4,7),true,(108157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[277, 287, 16, 11, 1, 241],⟨areaIndex (2,5,8),false,(565503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[277, 27, 309, 13, 325, 5, 306],⟨areaIndex (1,2,7),true,(127073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[277, 17, 18, 313, 282, 281],⟨areaIndex (0,2,8),false,(186529/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[278, 18, 19, 314, 15, 3, 5],⟨areaIndex (3,7,8),true,(4529/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[279, 19, 20, 315, 10, 293, 25],⟨areaIndex (3,8,9),true,(160617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[278, 24, 307, 3, 35, 13, 16],⟨areaIndex (0,7,8),true,(86843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[279, 25, 308, 4, 15, 16, 296],⟨areaIndex (4,7,8),true,(106749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[248, 294, 10, 21, 8, 14],⟨areaIndex (0,5,8),true,(251833/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(251833/1000000)⟩, ⟨areaIndex (4,7,8),true,(106749/1000000)⟩, ⟨areaIndex (0,7,8),true,(86843/500000)⟩,
   ⟨areaIndex (3,8,9),true,(160617/1000000)⟩, ⟨areaIndex (3,7,8),true,(4529/31250)⟩, ⟨areaIndex (0,2,8),false,(186529/250000)⟩,
   ⟨areaIndex (1,2,7),true,(127073/1000000)⟩, ⟨areaIndex (2,5,8),false,(565503/1000000)⟩, ⟨areaIndex (3,4,7),true,(108157/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(45233/100000)⟩, ⟨areaIndex (3,5,7),true,(99843/250000)⟩, ⟨areaIndex (2,5,8),true,(69499/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[7, 21, 300, 303, 9, 16],⟨areaIndex (0,2,7),true,(141331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 22, 301, 304, 307, 30, 4],⟨areaIndex (3,7,9),true,(18227/125000)⟩⟩,
   .regular ⟨.polynomial 27,[302, 6],⟨areaIndex (2,3,5),true,(372389/500000)⟩⟩, .regular ⟨.polynomial 28,[303, 4],⟨areaIndex (2,4,5),true,(706599/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3, 6, 304],⟨areaIndex (0,2,8),true,(408017/1000000)⟩⟩, .regular ⟨.polynomial 30,[24, 5, 300],⟨areaIndex (0,3,5),true,(134209/250000)⟩⟩,
   .regular ⟨.polynomial 40,[301, 10, 27],⟨areaIndex (3,5,7),true,(399423/1000000)⟩⟩, .regular ⟨.polynomial 31,[302, 10, 297],⟨areaIndex (3,5,9),true,(346617/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 308, 3, 311, 15],⟨areaIndex (0,2,7),true,(8843/62500)⟩⟩, .regular ⟨.polynomial 2,[6, 309, 31, 312, 16],⟨areaIndex (2,3,7),true,(16161/100000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 310, 28, 313, 17],⟨areaIndex (2,4,7),true,(73453/500000)⟩⟩, .regular ⟨.polynomial 34,[20, 306, 5, 22, 260],⟨areaIndex (0,5,8),true,(50411/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(50411/200000)⟩, ⟨areaIndex (2,4,7),true,(73453/500000)⟩, ⟨areaIndex (2,3,7),true,(16161/100000)⟩,
   ⟨areaIndex (0,2,7),true,(8843/62500)⟩, ⟨areaIndex (3,5,9),true,(346617/1000000)⟩, ⟨areaIndex (3,5,7),true,(399423/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(134209/250000)⟩, ⟨areaIndex (0,2,8),true,(408017/1000000)⟩, ⟨areaIndex (2,4,5),true,(706599/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(372389/500000)⟩, ⟨areaIndex (3,7,9),true,(18227/125000)⟩, ⟨areaIndex (0,2,7),true,(141331/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 5,[8, 307, 23, 311, 261],⟨areaIndex (4,5,8),true,(54041/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 332, 308, 337, 24, 38, 296],⟨areaIndex (2,3,8),true,(237931/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[345, 3, 324, 338, 250, 323, 294],⟨areaIndex (0,3,7),true,(15201/125000)⟩⟩, .regular ⟨.polynomial 12,[40, 26, 313, 24, 334, 12, 292],⟨areaIndex (0,3,8),true,(192209/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[340, 311, 335, 13, 11, 315, 301],⟨areaIndex (2,4,8),true,(186837/1000000)⟩⟩, .regular ⟨.polynomial 14,[348, 4, 328, 336, 346, 315, 302],⟨areaIndex (1,4,8),true,(12267/125000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 20, 318],⟨areaIndex (0,2,8),true,(204087/500000)⟩⟩, .regular ⟨.polynomial 16,[3, 7, 314],⟨areaIndex (0,3,5),true,(33579/62500)⟩⟩,
   .regular ⟨.polynomial 17,[5, 336, 18],⟨areaIndex (0,3,9),true,(45053/125000)⟩⟩, .regular ⟨.polynomial 18,[340, 9, 8],⟨areaIndex (0,4,5),true,(453137/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[28, 332, 12],⟨areaIndex (1,2,3),true,(381683/1000000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (0,2,5),true,(453137/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(453137/1000000)⟩, ⟨areaIndex (1,2,3),true,(381683/1000000)⟩, ⟨areaIndex (0,4,5),true,(453137/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(45053/125000)⟩, ⟨areaIndex (0,3,5),true,(33579/62500)⟩, ⟨areaIndex (0,2,8),true,(204087/500000)⟩,
   ⟨areaIndex (1,4,8),true,(12267/125000)⟩, ⟨areaIndex (2,4,8),true,(186837/1000000)⟩, ⟨areaIndex (0,3,8),true,(192209/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(15201/125000)⟩, ⟨areaIndex (2,3,8),true,(237931/1000000)⟩, ⟨areaIndex (4,5,8),true,(54041/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[29, 324, 26, 15, 49, 333, 322],⟨areaIndex (3,4,7),true,(27043/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[310, 320, 13, 9, 1, 274],⟨areaIndex (2,5,8),false,(282603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[310, 24, 342, 11, 358, 3, 339],⟨areaIndex (1,2,7),true,(127107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[310, 14, 15, 346, 315, 314],⟨areaIndex (0,2,8),false,(746111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[311, 15, 16, 347, 13, 3, 21],⟨areaIndex (3,7,8),true,(18119/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[312, 16, 17, 348, 8, 326, 21],⟨areaIndex (3,8,9),true,(160649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[311, 20, 340, 3, 68, 11, 14],⟨areaIndex (0,7,8),true,(173877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[312, 21, 341, 4, 13, 14, 329],⟨areaIndex (4,7,8),true,(10677/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[281, 327, 43, 18, 8, 12],⟨areaIndex (0,5,8),true,(126151/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[7, 54, 333, 336, 9, 14],⟨areaIndex (0,2,7),true,(141721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 55, 334, 337, 340, 26, 4],⟨areaIndex (3,7,9),true,(145861/1000000)⟩⟩, .regular ⟨.polynomial 27,[335, 6],⟨areaIndex (2,3,5),true,(372401/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(372401/500000)⟩, ⟨areaIndex (3,7,9),true,(145861/1000000)⟩, ⟨areaIndex (0,2,7),true,(141721/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(126151/500000)⟩, ⟨areaIndex (4,7,8),true,(10677/100000)⟩, ⟨areaIndex (0,7,8),true,(173877/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(160649/1000000)⟩, ⟨areaIndex (3,7,8),true,(18119/125000)⟩, ⟨areaIndex (0,2,8),false,(746111/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(127107/1000000)⟩, ⟨areaIndex (2,5,8),false,(282603/500000)⟩, ⟨areaIndex (3,4,7),true,(27043/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 28,[336, 4],⟨areaIndex (2,4,5),true,(35331/50000)⟩⟩, .regular ⟨.polynomial 29,[3, 6, 337],⟨areaIndex (0,2,8),true,(204299/500000)⟩⟩,
   .regular ⟨.polynomial 30,[22, 5, 333],⟨areaIndex (0,3,5),true,(537511/1000000)⟩⟩, .regular ⟨.polynomial 40,[334, 10, 60],⟨areaIndex (3,5,7),true,(399447/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[335, 10, 330],⟨areaIndex (3,5,9),true,(346649/1000000)⟩⟩, .regular ⟨.polynomial 39,[17, 341, 3, 344, 15],⟨areaIndex (0,2,7),true,(141791/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 342, 28, 345, 16],⟨areaIndex (2,3,7),true,(1617/10000)⟩⟩, .regular ⟨.polynomial 3,[6, 343, 26, 346, 17],⟨areaIndex (2,4,7),true,(147011/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 339, 5, 55, 293],⟨areaIndex (0,5,8),true,(252397/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 340, 56, 344, 294],⟨areaIndex (4,5,8),true,(27021/250000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 365, 341, 370, 57, 71, 329],⟨areaIndex (2,3,8),true,(118967/500000)⟩⟩, .regular ⟨.polynomial 11,[378, 3, 357, 371, 283, 356, 327],⟨areaIndex (0,3,7),true,(121631/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(121631/1000000)⟩, ⟨areaIndex (2,3,8),true,(118967/500000)⟩, ⟨areaIndex (4,5,8),true,(27021/250000)⟩,
   ⟨areaIndex (0,5,8),true,(252397/1000000)⟩, ⟨areaIndex (2,4,7),true,(147011/1000000)⟩, ⟨areaIndex (2,3,7),true,(1617/10000)⟩,
   ⟨areaIndex (0,2,7),true,(141791/1000000)⟩, ⟨areaIndex (3,5,9),true,(346649/1000000)⟩, ⟨areaIndex (3,5,7),true,(399447/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(537511/1000000)⟩, ⟨areaIndex (0,2,8),true,(204299/500000)⟩, ⟨areaIndex (2,4,5),true,(35331/50000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 12,[73, 59, 346, 24, 367, 12, 325],⟨areaIndex (0,3,8),true,(192297/1000000)⟩⟩, .regular ⟨.polynomial 13,[373, 344, 368, 13, 11, 348, 334],⟨areaIndex (2,4,8),true,(186901/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 19, 350],⟨areaIndex (0,2,8),true,(102167/250000)⟩⟩, .regular ⟨.polynomial 16,[2, 6, 346],⟨areaIndex (0,3,5),true,(268847/500000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 368, 17],⟨areaIndex (0,3,9),true,(90123/250000)⟩⟩, .regular ⟨.polynomial 18,[372, 8, 7],⟨areaIndex (0,4,5),true,(453481/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[27, 364, 11],⟨areaIndex (1,2,3),true,(381807/1000000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (0,2,5),true,(453481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[28, 356, 25, 14, 81, 365, 354],⟨areaIndex (3,4,7),true,(54089/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[342, 352, 12, 8, 1, 306],⟨areaIndex (2,5,8),false,(565079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[342, 23, 374, 10, 390, 3, 371],⟨areaIndex (1,2,7),true,(63561/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[342, 13, 14, 378, 11, 2, 19],⟨areaIndex (3,7,8),true,(144963/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(144963/1000000)⟩, ⟨areaIndex (1,2,7),true,(63561/500000)⟩, ⟨areaIndex (2,5,8),false,(565079/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(54089/500000)⟩, ⟨areaIndex (0,2,5),true,(453481/1000000)⟩, ⟨areaIndex (1,2,3),true,(381807/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(453481/1000000)⟩, ⟨areaIndex (0,3,9),true,(90123/250000)⟩, ⟨areaIndex (0,3,5),true,(268847/500000)⟩,
   ⟨areaIndex (0,2,8),true,(102167/250000)⟩, ⟨areaIndex (2,4,8),true,(186901/1000000)⟩, ⟨areaIndex (0,3,8),true,(192297/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[343, 14, 15, 379, 7, 357, 19],⟨areaIndex (3,8,9),true,(160663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[342, 18, 371, 2, 99, 10, 12],⟨areaIndex (0,7,8),true,(4349/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[343, 19, 372, 3, 44, 12, 360],⟨areaIndex (4,7,8),true,(106779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[312, 358, 74, 16, 7, 11],⟨areaIndex (0,5,8),true,(126251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,2, false⟩,[6, 85, 364, 367, 8, 13],⟨areaIndex (0,2,7),true,(141891/1000000)⟩⟩, .regular ⟨.polynomial 27,[365, 5],⟨areaIndex (2,3,5),true,(744813/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[366, 3],⟨areaIndex (2,4,5),true,(706629/1000000)⟩⟩, .regular ⟨.polynomial 29,[2, 5, 367],⟨areaIndex (0,2,8),true,(408851/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 4, 363],⟨areaIndex (0,3,5),true,(537799/1000000)⟩⟩, .regular ⟨.polynomial 31,[364, 8, 359],⟨areaIndex (3,5,9),true,(346663/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 370, 2, 373, 12],⟨areaIndex (0,2,7),true,(141921/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 371, 24, 374, 13],⟨areaIndex (2,3,7),true,(161739/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(161739/1000000)⟩, ⟨areaIndex (0,2,7),true,(141921/1000000)⟩, ⟨areaIndex (3,5,9),true,(346663/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(537799/1000000)⟩, ⟨areaIndex (0,2,8),true,(408851/1000000)⟩, ⟨areaIndex (2,4,5),true,(706629/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(744813/1000000)⟩, ⟨areaIndex (0,2,7),true,(141891/1000000)⟩, ⟨areaIndex (0,5,8),true,(126251/500000)⟩,
   ⟨areaIndex (4,7,8),true,(106779/1000000)⟩, ⟨areaIndex (0,7,8),true,(4349/25000)⟩, ⟨areaIndex (3,8,9),true,(160663/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 3,[5, 372, 22, 375, 14],⟨areaIndex (2,4,7),true,(9191/62500)⟩⟩, .regular ⟨.polynomial 34,[17, 368, 4, 84, 322],⟨areaIndex (0,5,8),true,(126271/500000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 369, 85, 373, 323],⟨areaIndex (4,5,8),true,(21617/200000)⟩⟩, .regular ⟨.polynomial 37,[9, 394, 370, 399, 86, 100, 358],⟨areaIndex (2,3,8),true,(47587/200000)⟩⟩,
   .regular ⟨.polynomial 11,[407, 3, 386, 400, 312, 385, 356],⟨areaIndex (0,3,7),true,(121641/1000000)⟩⟩, .regular ⟨.polynomial 12,[102, 88, 375, 21, 396, 11, 354],⟨areaIndex (0,3,8),true,(96167/500000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 1, 6],⟨areaIndex (0,2,3),true,(425301/1000000)⟩⟩, .regular ⟨.polynomial 18,[398, 5, 4],⟨areaIndex (0,4,5),true,(453627/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[21, 390, 8],⟨areaIndex (1,2,3),true,(381861/1000000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (0,2,5),true,(453627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[367, 377, 8, 4, 0, 331],⟨areaIndex (2,5,8),false,(22601/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,5,8, false⟩,[0, 104, 383, 386, 0],⟨areaIndex (5,7,8),false,(15161/40000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(15161/40000)⟩, ⟨areaIndex (2,5,8),false,(22601/40000)⟩, ⟨areaIndex (0,2,5),true,(453627/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(381861/1000000)⟩, ⟨areaIndex (0,4,5),true,(453627/1000000)⟩, ⟨areaIndex (0,2,3),true,(425301/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(96167/500000)⟩, ⟨areaIndex (0,3,7),true,(121641/1000000)⟩, ⟨areaIndex (2,3,8),true,(47587/200000)⟩,
   ⟨areaIndex (4,5,8),true,(21617/200000)⟩, ⟨areaIndex (0,5,8),true,(126271/500000)⟩, ⟨areaIndex (2,4,7),true,(9191/62500)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(425301/1000000)⟩, ⟨areaIndex (0,2,4),true,(615401/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,5),true,(453627/1000000)⟩, ⟨areaIndex (0,3,4),true,(41811/250000)⟩,
   ⟨areaIndex (0,3,8),true,(96167/500000)⟩, ⟨areaIndex (0,4,5),true,(453627/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (1,2,3),true,(381861/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,3,5),true,(159181279373/250000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(110459/500000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (2,3,5),true,(744813/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,8),true,(47587/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(706629/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(69499/200000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(346663/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(721/1000)⟩, ⟨areaIndex (5,7,8),true,(32299/200000)⟩,
   ⟨areaIndex (5,7,8),false,(15161/40000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmpmpmStage2
