module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmppppmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(575303/1000000)), ((21139/200000),(536213/1000000)), ((347/500),(881577/1000000)), ((299/500),(907/1000)), ((347/500),(881577/1000000)), ((299/500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((254893/1000000),(659799/1000000)), ((13553/62500),(64321/100000)), ((210423/1000000),(268143/500000)), ((134931/250000),(441959/500000)), ((418487/500000),(1)), ((119863/1000000),(565481/1000000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(349221907/500000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(467729/500000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,8),false,(171454016419/250000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(152811/200000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,8),false,(737854163553/1000000000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(183725486323/250000000000)⟩,
   ⟨areaIndex (0,1,3),false,(753163243461/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(37635463/250000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(157787/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (349221907/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (467729/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (171454016419/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (152811/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (737854163553/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (183725486323/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (753163243461/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (37635463/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (157787/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 4 2 3 5 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 2 3 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 7 2 4 5 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 5 0 3 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 0 3 4 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 5 1 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 7 1 4 5 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 5 1 4 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 3 9 1 4 5 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 2 3 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,1,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,5,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (4,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (4,5,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,3,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,2,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,4,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,5,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,5,7) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (3,5,9) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 1 7 2 3 4 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 1 7 2 3 5 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 1 7 2 3 5 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,4,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,4,5,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,5,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def terms49 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation50 : Relation := .six 2 5 0 4 7 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 4 8 1 3 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,3,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 42, 24],⟨areaIndex (1,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 34, 27],⟨areaIndex (2,3,8),false,(281729/500000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 35, 26],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[64, 57, 63, 61, 20],⟨areaIndex (0,2,5),true,(12313/100000)⟩⟩,
   .regular ⟨.polynomial 4,[65, 48, 64, 54, 21],⟨areaIndex (1,2,5),true,(107791/1000000)⟩⟩, .regular ⟨.polynomial 5,[66, 40, 63, 52, 12],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 43, 53, 44, 6],⟨areaIndex (1,2,3),true,(106761/1000000)⟩⟩, .regular ⟨.polynomial 7,[46, 39, 44, 43, 9],⟨areaIndex (2,4,9),true,(52157/500000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 33, 53, 45, 10],⟨areaIndex (1,3,9),true,(25209/250000)⟩⟩, .regular ⟨.polynomial 9,[67, 37, 62, 48, 6],⟨areaIndex (0,3,4),true,(14827/100000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 34, 54, 43, 11],⟨areaIndex (1,5,8),true,(231007/1000000)⟩⟩, .regular ⟨.polynomial 11,[47, 37, 44, 41, 13],⟨areaIndex (4,5,8),true,(24183/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(24183/250000)⟩, ⟨areaIndex (1,5,8),true,(231007/1000000)⟩, ⟨areaIndex (0,3,4),true,(14827/100000)⟩,
   ⟨areaIndex (1,3,9),true,(25209/250000)⟩, ⟨areaIndex (2,4,9),true,(52157/500000)⟩, ⟨areaIndex (1,2,3),true,(106761/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,5),true,(107791/1000000)⟩, ⟨areaIndex (0,2,5),true,(12313/100000)⟩,
   ⟨areaIndex (2,4,8),false,(509577/1000000)⟩, ⟨areaIndex (2,3,8),false,(281729/500000)⟩, ⟨areaIndex (1,5,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[68, 0, 65, 45, 9],⟨areaIndex (0,5,8),true,(2597/25000)⟩⟩, .regular ⟨.polynomial 13,[51, 66, 39, 71, 46, 3, 11],⟨areaIndex (0,4,5),true,(302509/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 64, 46, 60, 51, 58, 16],⟨areaIndex (1,4,9),true,(80477/500000)⟩⟩, .regular ⟨.polynomial 15,[51, 56, 3, 64, 48, 58, 12],⟨areaIndex (1,5,7),true,(19523/100000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 50, 45, 12, 71, 52, 18],⟨areaIndex (0,4,7),true,(11997/125000)⟩⟩, .regular ⟨.polynomial 17,[7, 50, 45, 13, 70, 55, 18],⟨areaIndex (0,3,8),true,(213/1600)⟩⟩,
   .regular ⟨.polynomial 18,[64, 52, 47, 13, 61, 56, 19],⟨areaIndex (1,3,7),true,(6279/62500)⟩⟩, .regular ⟨.polynomial 19,[63, 50, 7, 68, 61, 53, 18],⟨areaIndex (2,4,7),true,(19523/100000)⟩⟩,
   .regular ⟨.polynomial 20,[62, 45, 60, 50, 5, 46, 24],⟨areaIndex (4,8,9),true,(23987/200000)⟩⟩, .regular ⟨.polynomial 21,[9, 12, 10, 48, 63, 46, 24],⟨areaIndex (3,8,9),true,(123731/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[61, 44, 52, 53, 60, 45, 23],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 23,[82, 6, 66],⟨areaIndex (0,1,4),true,(35247/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(35247/125000)⟩, ⟨areaIndex (3,7,8),true,(19103/200000)⟩, ⟨areaIndex (3,8,9),true,(123731/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(23987/200000)⟩, ⟨areaIndex (2,4,7),true,(19523/100000)⟩, ⟨areaIndex (1,3,7),true,(6279/62500)⟩,
   ⟨areaIndex (0,3,8),true,(213/1600)⟩, ⟨areaIndex (0,4,7),true,(11997/125000)⟩, ⟨areaIndex (1,5,7),true,(19523/100000)⟩,
   ⟨areaIndex (1,4,9),true,(80477/500000)⟩, ⟨areaIndex (0,4,5),true,(302509/1000000)⟩, ⟨areaIndex (0,5,8),true,(2597/25000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[6, 11, 50],⟨areaIndex (0,3,5),true,(66001/200000)⟩⟩, .regular ⟨.polynomial 25,[51, 2, 47],⟨areaIndex (3,5,7),true,(56303/200000)⟩⟩,
   .regular ⟨.polynomial 26,[52, 4, 46],⟨areaIndex (3,5,9),true,(309731/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 50, 49],⟨areaIndex (4,5,7),true,(70683/250000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 7, 48],⟨areaIndex (4,5,9),true,(309667/1000000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,5,9),false,(690333/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[16],⟨areaIndex (0,2,5),true,(302509/1000000)⟩⟩, .regular ⟨.polynomial 31,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[50, 13, 87, 91, 85, 74, 60],⟨areaIndex (4,7,8),true,(115967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[47, 64, 85, 90, 23, 72, 61],⟨areaIndex (3,4,7),true,(10317/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[46, 22, 21, 87, 89, 0, 8],⟨areaIndex (3,7,8),true,(29239/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[44, 54, 86, 87, 96, 83, 82],⟨areaIndex (1,2,7),true,(115639/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(115639/1000000)⟩, ⟨areaIndex (3,7,8),true,(29239/250000)⟩, ⟨areaIndex (3,4,7),true,(10317/100000)⟩,
   ⟨areaIndex (4,7,8),true,(115967/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(302509/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(690333/1000000)⟩, ⟨areaIndex (4,5,9),true,(309667/1000000)⟩, ⟨areaIndex (4,5,7),true,(70683/250000)⟩,
   ⟨areaIndex (3,5,9),true,(309731/1000000)⟩, ⟨areaIndex (3,5,7),true,(56303/200000)⟩, ⟨areaIndex (0,3,5),true,(66001/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[41, 67, 77, 0, 82, 75, 64],⟨areaIndex (3,4,7),true,(417/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[40, 9, 21, 80, 84, 29, 69],⟨areaIndex (2,7,9),true,(115127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[41, 26, 27, 80, 31, 77, 76],⟨areaIndex (2,3,8),true,(59133/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[42, 27, 28, 81, 30, 66, 12],⟨areaIndex (3,8,9),true,(3249/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[8, 66, 73, 1, 9, 15],⟨areaIndex (0,5,8),true,(13253/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[9, 67, 74, 2, 35, 54, 51],⟨areaIndex (0,8,9),false,(187903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, true⟩,[10, 68, 75, 3, 50, 48],⟨areaIndex (1,2,8),false,(671139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[11, 69, 76, 4, 36, 47],⟨areaIndex (1,3,8),false,(71639/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[12, 70, 77, 5, 12],⟨areaIndex (2,3,8),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[13, 71, 78, 6, 84, 46],⟨areaIndex (2,4,8),false,(483577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[14, 72, 79, 7, 82, 76],⟨areaIndex (4,5,8),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[48, 19, 81, 27, 108, 23, 107],⟨areaIndex (0,1,7),true,(22587/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(22587/200000)⟩, ⟨areaIndex (4,5,8),true,(99767/1000000)⟩, ⟨areaIndex (2,4,8),false,(483577/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,3,8),false,(71639/125000)⟩, ⟨areaIndex (1,2,8),false,(671139/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(187903/250000)⟩, ⟨areaIndex (0,5,8),true,(13253/100000)⟩, ⟨areaIndex (3,8,9),true,(3249/20000)⟩,
   ⟨areaIndex (2,3,8),true,(59133/200000)⟩, ⟨areaIndex (2,7,9),true,(115127/1000000)⟩, ⟨areaIndex (3,4,7),true,(417/4000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[79, 13],⟨areaIndex (2,3,5),true,(358403/500000)⟩⟩, .regular ⟨.polynomial 33,[80, 16],⟨areaIndex (2,4,5),true,(715817/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[32, 9, 76],⟨areaIndex (0,3,5),true,(71731/200000)⟩⟩, .regular ⟨.polynomial 35,[15, 92, 82],⟨areaIndex (1,2,8),true,(301639/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[55, 94, 5],⟨areaIndex (1,5,8),false,(50281/100000)⟩⟩, .regular ⟨.polynomial 36,[96, 94, 20],⟨areaIndex (1,4,8),true,(301967/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[88, 16, 75],⟨areaIndex (2,5,9),true,(301127/1000000)⟩⟩, .regular ⟨.polynomial 38,[81, 20, 77],⟨areaIndex (3,5,7),true,(75739/250000)⟩⟩,
   .regular ⟨.polynomial 39,[82, 16, 76],⟨areaIndex (3,5,9),true,(6969/20000)⟩⟩, .regular ⟨.polynomial 5,[118, 49, 115, 104, 64],⟨areaIndex (0,2,9),true,(11961/125000)⟩⟩,
   .regular ⟨.polynomial 40,[119, 91, 27, 6, 72],⟨areaIndex (1,2,5),true,(9927/62500)⟩⟩, .regular ⟨.polynomial 6,[0, 96, 106, 10, 29],⟨areaIndex (1,2,3),true,(117963/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(117963/1000000)⟩, ⟨areaIndex (1,2,5),true,(9927/62500)⟩, ⟨areaIndex (0,2,9),true,(11961/125000)⟩,
   ⟨areaIndex (3,5,9),true,(6969/20000)⟩, ⟨areaIndex (3,5,7),true,(75739/250000)⟩, ⟨areaIndex (2,5,9),true,(301127/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(301967/1000000)⟩, ⟨areaIndex (1,5,8),false,(50281/100000)⟩, ⟨areaIndex (1,2,8),true,(301639/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(71731/200000)⟩, ⟨areaIndex (2,4,5),true,(715817/1000000)⟩, ⟨areaIndex (2,3,5),true,(358403/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 7,[99, 5, 97, 10, 28],⟨areaIndex (2,4,9),true,(112713/1000000)⟩⟩, .regular ⟨.polynomial 8,[1, 4, 106, 98, 29],⟨areaIndex (1,3,9),true,(58239/500000)⟩⟩,
   .regular ⟨.polynomial 9,[120, 90, 115, 101, 16],⟨areaIndex (0,3,4),true,(78121/500000)⟩⟩, .regular ⟨.polynomial 41,[32, 89, 12, 96, 31],⟨areaIndex (0,5,8),true,(70671/500000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 90, 97, 94, 32],⟨areaIndex (4,5,8),true,(25501/250000)⟩⟩, .regular ⟨.polynomial 42,[13, 0, 11, 98, 19],⟨areaIndex (1,5,8),true,(118923/500000)⟩⟩,
   .regular ⟨.polynomial 43,[105, 50, 96, 30, 17, 109, 67],⟨areaIndex (1,3,7),true,(57021/500000)⟩⟩, .regular ⟨.polynomial 44,[18, 108, 93, 31, 100, 0, 22],⟨areaIndex (1,5,7),true,(204177/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 32, 13, 1, 105, 0, 36],⟨areaIndex (1,7,9),true,(103223/1000000)⟩⟩, .regular ⟨.polynomial 15,[19, 110, 4, 33, 102, 112, 23],⟨areaIndex (1,5,7),true,(6741/31250)⟩⟩,
   .regular ⟨.polynomial 16,[7, 104, 33, 39, 125, 20, 38],⟨areaIndex (0,4,7),true,(124187/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 104, 99, 40, 124, 22, 72],⟨areaIndex (0,3,8),true,(156977/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(156977/1000000)⟩, ⟨areaIndex (0,4,7),true,(124187/1000000)⟩, ⟨areaIndex (1,5,7),true,(6741/31250)⟩,
   ⟨areaIndex (1,7,9),true,(103223/1000000)⟩, ⟨areaIndex (1,5,7),true,(204177/1000000)⟩, ⟨areaIndex (1,3,7),true,(57021/500000)⟩,
   ⟨areaIndex (1,5,8),true,(118923/500000)⟩, ⟨areaIndex (4,5,8),true,(25501/250000)⟩, ⟨areaIndex (0,5,8),true,(70671/500000)⟩,
   ⟨areaIndex (0,3,4),true,(78121/500000)⟩, ⟨areaIndex (1,3,9),true,(58239/500000)⟩, ⟨areaIndex (2,4,9),true,(112713/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[116, 103, 7, 36, 18, 106, 19],⟨areaIndex (2,4,7),true,(103837/500000)⟩⟩, .regular ⟨.polynomial 23,[25, 2, 116],⟨areaIndex (0,1,4),true,(165061/500000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 10, 100],⟨areaIndex (0,3,5),true,(391319/1000000)⟩⟩, .regular ⟨.polynomial 46,[128, 11, 10],⟨areaIndex (0,4,5),true,(168173/500000)⟩⟩,
   .regular ⟨.polynomial 47,[79, 22, 11],⟨areaIndex (1,5,8),false,(238803/500000)⟩⟩, .regular ⟨.polynomial 48,[7, 8, 98],⟨areaIndex (1,5,9),true,(82387/200000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 45, 100],⟨areaIndex (4,5,7),true,(310971/1000000)⟩⟩, .support 49 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [27, 35] ⟨areaIndex (1,2,3),true,(33163/250000)⟩,
   .regular ⟨.polynomial 30,[4],⟨areaIndex (0,2,5),true,(168173/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[99, 14, 136, 33, 134, 27, 109],⟨areaIndex (4,7,8),true,(118803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[94, 17, 18, 135, 137, 45, 26],⟨areaIndex (3,7,8),true,(60107/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[41, 102, 134, 135, 144, 31, 130],⟨areaIndex (1,2,7),true,(23763/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(23763/200000)⟩, ⟨areaIndex (3,7,8),true,(60107/500000)⟩, ⟨areaIndex (4,7,8),true,(118803/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(168173/500000)⟩, ⟨areaIndex (1,2,3),true,(33163/250000)⟩, ⟨areaIndex (4,5,7),true,(310971/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(82387/200000)⟩, ⟨areaIndex (1,5,8),false,(238803/500000)⟩, ⟨areaIndex (0,4,5),true,(168173/500000)⟩,
   ⟨areaIndex (0,3,5),true,(391319/1000000)⟩, ⟨areaIndex (0,1,4),true,(165061/500000)⟩, ⟨areaIndex (2,4,7),true,(103837/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[41, 115, 125, 0, 130, 123, 112],⟨areaIndex (3,4,7),true,(6531/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[88, 6, 15, 128, 132, 24, 30],⟨areaIndex (2,7,9),true,(119779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[89, 21, 20, 32, 6, 125, 37],⟨areaIndex (2,3,8),true,(325033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[90, 22, 21, 33, 25, 114, 30],⟨areaIndex (3,8,9),true,(36643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[56, 114, 121, 1, 7, 13],⟨areaIndex (0,5,8),true,(7743/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[57, 115, 122, 2, 31, 102, 99],⟨areaIndex (0,8,9),false,(751473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[58, 116, 123, 3, 10, 94],⟨areaIndex (1,3,8),false,(285229/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[92, 12, 125, 18, 152, 17, 151],⟨areaIndex (0,1,7),true,(59007/500000)⟩⟩,
   .regular ⟨.polynomial 32,[123, 9],⟨areaIndex (2,3,5),true,(11251/15625)⟩⟩, .regular ⟨.polynomial 33,[124, 11],⟨areaIndex (2,4,5),true,(718653/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[22, 5, 120],⟨areaIndex (0,3,5),true,(404837/1000000)⟩⟩, .regular ⟨.polynomial 35,[11, 136, 126],⟨areaIndex (1,2,8),true,(60963/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(60963/200000)⟩, ⟨areaIndex (0,3,5),true,(404837/1000000)⟩, ⟨areaIndex (2,4,5),true,(718653/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(11251/15625)⟩, ⟨areaIndex (0,1,7),true,(59007/500000)⟩, ⟨areaIndex (1,3,8),false,(285229/500000)⟩,
   ⟨areaIndex (0,8,9),false,(751473/1000000)⟩, ⟨areaIndex (0,5,8),true,(7743/50000)⟩, ⟨areaIndex (3,8,9),true,(36643/200000)⟩,
   ⟨areaIndex (2,3,8),true,(325033/1000000)⟩, ⟨areaIndex (2,7,9),true,(119779/1000000)⟩, ⟨areaIndex (3,4,7),true,(6531/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 36,[139, 137, 14],⟨areaIndex (1,4,8),true,(304803/1000000)⟩⟩, .regular ⟨.polynomial 37,[131, 11, 118],⟨areaIndex (2,5,9),true,(305779/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[124, 15, 120],⟨areaIndex (3,5,7),true,(153107/500000)⟩⟩, .regular ⟨.polynomial 39,[125, 11, 119],⟨areaIndex (3,5,9),true,(73843/200000)⟩⟩,
   .regular ⟨.polynomial 7,[139, 2, 137, 6, 68],⟨areaIndex (2,4,9),true,(113611/1000000)⟩⟩, .regular ⟨.polynomial 8,[21, 1, 146, 138, 69],⟨areaIndex (1,3,9),true,(62579/500000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 128, 7, 135, 70],⟨areaIndex (0,5,8),true,(79509/500000)⟩⟩, .regular ⟨.polynomial 11,[9, 129, 136, 133, 71],⟨areaIndex (4,5,8),true,(20459/200000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 0, 7, 137, 58],⟨areaIndex (1,5,8),true,(15021/62500)⟩⟩, .regular ⟨.polynomial 43,[144, 35, 135, 21, 12, 148, 106],⟨areaIndex (1,3,7),true,(3671/31250)⟩⟩,
   .regular ⟨.polynomial 45,[6, 22, 8, 0, 143, 36, 74],⟨areaIndex (1,7,9),true,(13761/125000)⟩⟩, .regular ⟨.polynomial 15,[13, 148, 3, 23, 140, 150, 61],⟨areaIndex (1,5,7),true,(216999/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(216999/1000000)⟩, ⟨areaIndex (1,7,9),true,(13761/125000)⟩, ⟨areaIndex (1,3,7),true,(3671/31250)⟩,
   ⟨areaIndex (1,5,8),true,(15021/62500)⟩, ⟨areaIndex (4,5,8),true,(20459/200000)⟩, ⟨areaIndex (0,5,8),true,(79509/500000)⟩,
   ⟨areaIndex (1,3,9),true,(62579/500000)⟩, ⟨areaIndex (2,4,9),true,(113611/1000000)⟩, ⟨areaIndex (3,5,9),true,(73843/200000)⟩,
   ⟨areaIndex (3,5,7),true,(153107/500000)⟩, ⟨areaIndex (2,5,9),true,(305779/1000000)⟩, ⟨areaIndex (1,4,8),true,(304803/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[45, 142, 23, 27, 163, 14, 76],⟨areaIndex (0,4,7),true,(64229/500000)⟩⟩, .regular ⟨.polynomial 17,[46, 142, 137, 28, 162, 16, 110],⟨areaIndex (0,3,8),true,(16089/100000)⟩⟩,
   .regular ⟨.polynomial 50,[1, 143, 28, 29, 163, 144, 111],⟨areaIndex (0,7,8),true,(95791/1000000)⟩⟩, .regular ⟨.polynomial 19,[155, 142, 7, 27, 14, 145, 34],⟨areaIndex (2,4,7),true,(6873/31250)⟩⟩,
   .regular ⟨.polynomial 51,[12, 15, 34, 140, 10, 8, 116],⟨areaIndex (4,8,9),true,(6611/40000)⟩⟩, .regular ⟨.polynomial 23,[21, 4, 156],⟨areaIndex (0,1,4),true,(21217/62500)⟩⟩,
   .regular ⟨.polynomial 24,[4, 11, 140],⟨areaIndex (0,3,5),true,(103227/250000)⟩⟩, .regular ⟨.polynomial 46,[168, 12, 11],⟨areaIndex (0,4,5),true,(354313/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[119, 19, 12],⟨areaIndex (1,5,8),false,(474479/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 10, 138],⟨areaIndex (1,5,9),true,(420087/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 36, 140],⟨areaIndex (4,5,7),true,(157049/500000)⟩⟩, .regular ⟨.polynomial 29,[21],⟨areaIndex (4,5,9),false,(694221/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(694221/1000000)⟩, ⟨areaIndex (4,5,7),true,(157049/500000)⟩, ⟨areaIndex (1,5,9),true,(420087/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(474479/1000000)⟩, ⟨areaIndex (0,4,5),true,(354313/1000000)⟩, ⟨areaIndex (0,3,5),true,(103227/250000)⟩,
   ⟨areaIndex (0,1,4),true,(21217/62500)⟩, ⟨areaIndex (4,8,9),true,(6611/40000)⟩, ⟨areaIndex (2,4,7),true,(6873/31250)⟩,
   ⟨areaIndex (0,7,8),true,(95791/1000000)⟩, ⟨areaIndex (0,3,8),true,(16089/100000)⟩, ⟨areaIndex (0,4,7),true,(64229/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.support 49 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [24, 29] ⟨areaIndex (1,2,3),true,(3371/25000)⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (0,2,5),true,(354313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[140, 16, 177, 30, 175, 25, 150],⟨areaIndex (4,7,8),true,(119153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[135, 19, 20, 176, 178, 38, 24],⟨areaIndex (3,7,8),true,(120911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[34, 143, 175, 13, 185, 28, 171],⟨areaIndex (1,2,7),true,(119213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[128, 6, 17, 168, 172, 24, 27],⟨areaIndex (2,7,9),true,(3013/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[129, 22, 21, 29, 187, 142, 141],⟨areaIndex (0,2,8),false,(731957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[130, 23, 22, 30, 6, 166, 34],⟨areaIndex (2,3,8),true,(328343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[131, 24, 23, 31, 26, 155, 28],⟨areaIndex (3,8,9),true,(24029/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[97, 155, 162, 1, 7, 14],⟨areaIndex (0,5,8),true,(163343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[98, 156, 163, 2, 9, 134],⟨areaIndex (1,3,8),false,(570233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[132, 12, 165, 19, 192, 17, 191],⟨areaIndex (0,1,7),true,(119001/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(119001/1000000)⟩, ⟨areaIndex (1,3,8),false,(570233/1000000)⟩, ⟨areaIndex (0,5,8),true,(163343/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(24029/125000)⟩, ⟨areaIndex (2,3,8),true,(328343/1000000)⟩, ⟨areaIndex (0,2,8),false,(731957/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(3013/25000)⟩, ⟨areaIndex (1,2,7),true,(119213/1000000)⟩, ⟨areaIndex (3,7,8),true,(120911/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(119153/1000000)⟩, ⟨areaIndex (0,2,5),true,(354313/1000000)⟩, ⟨areaIndex (1,2,3),true,(3371/25000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[12, 152, 19, 28, 143, 142],⟨areaIndex (0,8,9),false,(750447/1000000)⟩⟩, .regular ⟨.polynomial 32,[164, 9],⟨areaIndex (2,3,5),true,(720761/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[165, 11],⟨areaIndex (2,4,5),true,(719003/1000000)⟩⟩, .regular ⟨.polynomial 34,[25, 5, 161],⟨areaIndex (0,3,5),true,(417233/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 177, 167],⟨areaIndex (1,2,8),true,(305213/1000000)⟩⟩, .regular ⟨.polynomial 36,[180, 178, 14],⟨areaIndex (1,4,8),true,(305153/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[172, 12, 159],⟨areaIndex (2,5,9),true,(7663/25000)⟩⟩, .regular ⟨.polynomial 38,[165, 15, 161],⟨areaIndex (3,5,7),true,(306911/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[166, 11, 160],⟨areaIndex (3,5,9),true,(47279/125000)⟩⟩, .regular ⟨.polynomial 40,[202, 174, 19, 4, 14],⟨areaIndex (1,2,5),true,(18319/100000)⟩⟩,
   .regular ⟨.polynomial 7,[181, 3, 179, 7, 110],⟨areaIndex (2,4,9),true,(7109/62500)⟩⟩, .regular ⟨.polynomial 8,[22, 2, 188, 180, 111],⟨areaIndex (1,3,9),true,(12739/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(12739/100000)⟩, ⟨areaIndex (2,4,9),true,(7109/62500)⟩, ⟨areaIndex (1,2,5),true,(18319/100000)⟩,
   ⟨areaIndex (3,5,9),true,(47279/125000)⟩, ⟨areaIndex (3,5,7),true,(306911/1000000)⟩, ⟨areaIndex (2,5,9),true,(7663/25000)⟩,
   ⟨areaIndex (1,4,8),true,(305153/1000000)⟩, ⟨areaIndex (1,2,8),true,(305213/1000000)⟩, ⟨areaIndex (0,3,5),true,(417233/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(719003/1000000)⟩, ⟨areaIndex (2,3,5),true,(720761/1000000)⟩, ⟨areaIndex (0,8,9),false,(750447/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 41,[22, 170, 8, 177, 112],⟨areaIndex (0,5,8),true,(164673/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 41, 189, 178, 146],⟨areaIndex (1,5,8),true,(60223/250000)⟩⟩,
   .regular ⟨.polynomial 11,[11, 172, 179, 176, 114],⟨areaIndex (4,5,8),true,(102331/1000000)⟩⟩, .regular ⟨.polynomial 43,[186, 39, 177, 22, 13, 190, 148],⟨areaIndex (1,3,7),true,(368/3125)⟩⟩,
   .regular ⟨.polynomial 45,[7, 23, 9, 0, 185, 40, 116],⟨areaIndex (1,7,9),true,(1397/12500)⟩⟩, .regular ⟨.polynomial 15,[14, 190, 2, 24, 182, 192, 103],⟨areaIndex (1,5,7),true,(217159/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[87, 184, 65, 28, 205, 15, 118],⟨areaIndex (0,4,7),true,(32641/250000)⟩⟩, .regular ⟨.polynomial 17,[88, 184, 179, 29, 204, 17, 152],⟨areaIndex (0,3,8),true,(162859/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[1, 185, 29, 30, 205, 186, 153],⟨areaIndex (0,7,8),true,(4951/50000)⟩⟩, .regular ⟨.polynomial 19,[197, 184, 6, 28, 15, 187, 36],⟨areaIndex (2,4,7),true,(221549/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 16, 36, 182, 10, 7, 158],⟨areaIndex (4,8,9),true,(33837/200000)⟩⟩, .regular ⟨.polynomial 23,[23, 4, 198],⟨areaIndex (0,1,4),true,(68513/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(68513/200000)⟩, ⟨areaIndex (4,8,9),true,(33837/200000)⟩, ⟨areaIndex (2,4,7),true,(221549/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(4951/50000)⟩, ⟨areaIndex (0,3,8),true,(162859/1000000)⟩, ⟨areaIndex (0,4,7),true,(32641/250000)⟩,
   ⟨areaIndex (1,5,7),true,(217159/1000000)⟩, ⟨areaIndex (1,7,9),true,(1397/12500)⟩, ⟨areaIndex (1,3,7),true,(368/3125)⟩,
   ⟨areaIndex (4,5,8),true,(102331/1000000)⟩, ⟨areaIndex (1,5,8),true,(60223/250000)⟩, ⟨areaIndex (0,5,8),true,(164673/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 24,[4, 11, 182],⟨areaIndex (0,3,5),true,(105133/250000)⟩⟩, .regular ⟨.polynomial 46,[210, 12, 10],⟨areaIndex (0,4,5),true,(90001/250000)⟩⟩,
   .regular ⟨.polynomial 47,[161, 20, 11],⟨areaIndex (1,5,8),false,(474093/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 10, 180],⟨areaIndex (1,5,9),true,(421919/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 37, 182],⟨areaIndex (4,5,7),true,(78621/250000)⟩⟩, .regular ⟨.polynomial 29,[22],⟨areaIndex (4,5,9),false,(17337/25000)⟩⟩,
   .support 49 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [25, 31] ⟨areaIndex (1,2,3),true,(135083/1000000)⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (0,2,5),true,(90001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[182, 16, 219, 32, 217, 26, 192],⟨areaIndex (4,7,8),true,(29799/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[177, 18, 20, 218, 220, 80, 25],⟨areaIndex (3,7,8),true,(121079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[33, 185, 217, 13, 227, 29, 213],⟨areaIndex (1,2,7),true,(59649/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[170, 6, 17, 210, 214, 24, 28],⟨areaIndex (2,7,9),true,(60317/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(60317/500000)⟩, ⟨areaIndex (1,2,7),true,(59649/500000)⟩, ⟨areaIndex (3,7,8),true,(121079/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(29799/250000)⟩, ⟨areaIndex (0,2,5),true,(90001/250000)⟩, ⟨areaIndex (1,2,3),true,(135083/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(17337/25000)⟩, ⟨areaIndex (4,5,7),true,(78621/250000)⟩, ⟨areaIndex (1,5,9),true,(421919/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(474093/1000000)⟩, ⟨areaIndex (0,4,5),true,(90001/250000)⟩, ⟨areaIndex (0,3,5),true,(105133/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[171, 21, 22, 30, 229, 184, 183],⟨areaIndex (0,2,8),false,(1171/1600)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[172, 22, 23, 31, 6, 208, 35],⟨areaIndex (2,3,8),true,(82213/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[173, 23, 24, 32, 26, 197, 29],⟨areaIndex (3,8,9),true,(195723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[139, 197, 204, 1, 7, 14],⟨areaIndex (0,5,8),true,(2598/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[140, 198, 205, 2, 9, 176],⟨areaIndex (1,3,8),false,(17819/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[174, 12, 207, 19, 234, 17, 233],⟨areaIndex (0,1,7),true,(119327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[175, 13, 208, 20, 232, 10],⟨areaIndex (0,2,7),true,(40921/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[13, 195, 20, 28, 186, 185],⟨areaIndex (0,8,9),false,(750263/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[207, 10],⟨areaIndex (2,3,5),true,(720929/1000000)⟩⟩, .regular ⟨.polynomial 33,[208, 12],⟨areaIndex (2,4,5),true,(359523/500000)⟩⟩,
   .regular ⟨.polynomial 34,[26, 6, 204],⟨areaIndex (0,3,5),true,(422131/1000000)⟩⟩, .regular ⟨.polynomial 35,[12, 220, 210],⟨areaIndex (1,2,8),true,(152649/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(152649/500000)⟩, ⟨areaIndex (0,3,5),true,(422131/1000000)⟩, ⟨areaIndex (2,4,5),true,(359523/500000)⟩,
   ⟨areaIndex (2,3,5),true,(720929/1000000)⟩, ⟨areaIndex (0,8,9),false,(750263/1000000)⟩, ⟨areaIndex (0,2,7),true,(40921/250000)⟩,
   ⟨areaIndex (0,1,7),true,(119327/1000000)⟩, ⟨areaIndex (1,3,8),false,(17819/31250)⟩, ⟨areaIndex (0,5,8),true,(2598/15625)⟩,
   ⟨areaIndex (3,8,9),true,(195723/1000000)⟩, ⟨areaIndex (2,3,8),true,(82213/250000)⟩, ⟨areaIndex (0,2,8),false,(1171/1600)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 36,[223, 221, 15],⟨areaIndex (1,4,8),true,(76299/250000)⟩⟩, .regular ⟨.polynomial 37,[215, 13, 202],⟨areaIndex (2,5,9),true,(153317/500000)⟩⟩,
   .regular ⟨.polynomial 38,[208, 16, 204],⟨areaIndex (3,5,7),true,(307079/1000000)⟩⟩, .regular ⟨.polynomial 39,[209, 12, 203],⟨areaIndex (3,5,9),true,(381723/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[245, 217, 20, 4, 15],⟨areaIndex (1,2,5),true,(92813/500000)⟩⟩, .regular ⟨.polynomial 7,[224, 3, 222, 7, 153],⟨areaIndex (2,4,9),true,(113763/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[23, 2, 231, 223, 154],⟨areaIndex (1,3,9),true,(128011/1000000)⟩⟩, .regular ⟨.polynomial 41,[23, 213, 8, 220, 155],⟨areaIndex (0,5,8),true,(166763/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 41, 232, 221, 189],⟨areaIndex (1,5,8),true,(120591/500000)⟩⟩, .regular ⟨.polynomial 11,[11, 215, 222, 219, 157],⟨areaIndex (4,5,8),true,(20467/200000)⟩⟩,
   .regular ⟨.polynomial 43,[229, 40, 220, 23, 13, 233, 191],⟨areaIndex (1,3,7),true,(117809/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 24, 9, 0, 228, 41, 159],⟨areaIndex (1,7,9),true,(112303/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(112303/1000000)⟩, ⟨areaIndex (1,3,7),true,(117809/1000000)⟩, ⟨areaIndex (4,5,8),true,(20467/200000)⟩,
   ⟨areaIndex (1,5,8),true,(120591/500000)⟩, ⟨areaIndex (0,5,8),true,(166763/1000000)⟩, ⟨areaIndex (1,3,9),true,(128011/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(113763/1000000)⟩, ⟨areaIndex (1,2,5),true,(92813/500000)⟩, ⟨areaIndex (3,5,9),true,(381723/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(307079/1000000)⟩, ⟨areaIndex (2,5,9),true,(153317/500000)⟩, ⟨areaIndex (1,4,8),true,(76299/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 15,[14, 233, 2, 25, 225, 235, 146],⟨areaIndex (1,5,7),true,(217187/1000000)⟩⟩, .regular ⟨.polynomial 16,[130, 227, 108, 29, 248, 15, 161],⟨areaIndex (0,4,7),true,(16403/125000)⟩⟩,
   .regular ⟨.polynomial 17,[131, 227, 222, 30, 247, 17, 195],⟨areaIndex (0,3,8),true,(163477/1000000)⟩⟩, .regular ⟨.polynomial 50,[1, 228, 30, 31, 248, 229, 196],⟨areaIndex (0,7,8),true,(20003/200000)⟩⟩,
   .regular ⟨.polynomial 19,[240, 227, 6, 29, 15, 230, 37],⟨areaIndex (2,4,7),true,(221757/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 16, 37, 225, 10, 7, 201],⟨areaIndex (4,8,9),true,(85257/500000)⟩⟩,
   .regular ⟨.polynomial 23,[24, 4, 241],⟨areaIndex (0,1,4),true,(343551/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 11, 225],⟨areaIndex (0,3,5),true,(10581/25000)⟩⟩,
   .regular ⟨.polynomial 46,[253, 12, 10],⟨areaIndex (0,4,5),true,(181049/500000)⟩⟩, .regular ⟨.polynomial 48,[8, 9, 222],⟨areaIndex (1,5,9),true,(42249/100000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 37, 224],⟨areaIndex (4,5,7),true,(314531/1000000)⟩⟩, .regular ⟨.polynomial 29,[21],⟨areaIndex (4,5,9),false,(346683/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(346683/500000)⟩, ⟨areaIndex (4,5,7),true,(314531/1000000)⟩, ⟨areaIndex (1,5,9),true,(42249/100000)⟩,
   ⟨areaIndex (0,4,5),true,(181049/500000)⟩, ⟨areaIndex (0,3,5),true,(10581/25000)⟩, ⟨areaIndex (0,1,4),true,(343551/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(85257/500000)⟩, ⟨areaIndex (2,4,7),true,(221757/1000000)⟩, ⟨areaIndex (0,7,8),true,(20003/200000)⟩,
   ⟨areaIndex (0,3,8),true,(163477/1000000)⟩, ⟨areaIndex (0,4,7),true,(16403/125000)⟩, ⟨areaIndex (1,5,7),true,(217187/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.support 49 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [24, 31] ⟨areaIndex (1,2,3),true,(16891/125000)⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (0,2,5),true,(181049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[224, 15, 261, 32, 259, 25, 234],⟨areaIndex (4,7,8),true,(119201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[38, 238, 11, 32, 144, 246, 235],⟨areaIndex (3,4,7),true,(10451/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[220, 18, 20, 261, 263, 0, 25],⟨areaIndex (3,7,8),true,(121133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[33, 228, 260, 13, 270, 29, 256],⟨areaIndex (1,2,7),true,(23863/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[213, 7, 17, 253, 257, 24, 28],⟨areaIndex (2,7,9),true,(30163/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[214, 21, 22, 30, 272, 227, 226],⟨areaIndex (0,2,8),false,(146373/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[215, 22, 23, 31, 7, 251, 35],⟨areaIndex (2,3,8),true,(65789/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[216, 23, 24, 32, 26, 240, 29],⟨areaIndex (3,8,9),true,(98509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[182, 240, 247, 1, 8, 14],⟨areaIndex (0,5,8),true,(167319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[183, 241, 248, 2, 10, 219],⟨areaIndex (1,3,8),false,(142551/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(142551/250000)⟩, ⟨areaIndex (0,5,8),true,(167319/1000000)⟩, ⟨areaIndex (3,8,9),true,(98509/500000)⟩,
   ⟨areaIndex (2,3,8),true,(65789/200000)⟩, ⟨areaIndex (0,2,8),false,(146373/200000)⟩, ⟨areaIndex (2,7,9),true,(30163/250000)⟩,
   ⟨areaIndex (1,2,7),true,(23863/200000)⟩, ⟨areaIndex (3,7,8),true,(121133/1000000)⟩, ⟨areaIndex (3,4,7),true,(10451/100000)⟩,
   ⟨areaIndex (4,7,8),true,(119201/1000000)⟩, ⟨areaIndex (0,2,5),true,(181049/500000)⟩, ⟨areaIndex (1,2,3),true,(16891/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[217, 13, 250, 19, 277, 17, 276],⟨areaIndex (0,1,7),true,(119431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[218, 14, 251, 20, 275, 11],⟨areaIndex (0,2,7),true,(20537/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[14, 238, 20, 28, 229, 228],⟨areaIndex (0,8,9),false,(750237/1000000)⟩⟩, .regular ⟨.polynomial 32,[250, 10],⟨areaIndex (2,3,5),true,(720983/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[251, 13],⟨areaIndex (2,4,5),true,(719051/1000000)⟩⟩, .regular ⟨.polynomial 34,[26, 6, 247],⟨areaIndex (0,3,5),true,(105949/250000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 263, 253],⟨areaIndex (1,2,8),true,(61063/200000)⟩⟩, .regular ⟨.polynomial 36,[266, 264, 16],⟨areaIndex (1,4,8),true,(305201/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[258, 13, 245],⟨areaIndex (2,5,9),true,(76663/250000)⟩⟩, .regular ⟨.polynomial 38,[251, 16, 247],⟨areaIndex (3,5,7),true,(307133/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[252, 12, 246],⟨areaIndex (3,5,9),true,(191509/500000)⟩⟩, .regular ⟨.polynomial 40,[288, 260, 21, 4, 15],⟨areaIndex (1,2,5),true,(186511/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(186511/1000000)⟩, ⟨areaIndex (3,5,9),true,(191509/500000)⟩, ⟨areaIndex (3,5,7),true,(307133/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(76663/250000)⟩, ⟨areaIndex (1,4,8),true,(305201/1000000)⟩, ⟨areaIndex (1,2,8),true,(61063/200000)⟩,
   ⟨areaIndex (0,3,5),true,(105949/250000)⟩, ⟨areaIndex (2,4,5),true,(719051/1000000)⟩, ⟨areaIndex (2,3,5),true,(720983/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(750237/1000000)⟩, ⟨areaIndex (0,2,7),true,(20537/125000)⟩, ⟨areaIndex (0,1,7),true,(119431/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 8,[23, 1, 273, 265, 196],⟨areaIndex (1,3,9),true,(128223/1000000)⟩⟩, .regular ⟨.polynomial 41,[23, 255, 7, 262, 197],⟨areaIndex (0,5,8),true,(16749/100000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 40, 274, 263, 231],⟨areaIndex (1,5,8),true,(120643/500000)⟩⟩, .regular ⟨.polynomial 43,[270, 38, 261, 21, 11, 274, 232],⟨areaIndex (1,3,7),true,(5891/50000)⟩⟩,
   .regular ⟨.polynomial 16,[169, 266, 24, 26, 287, 11, 200],⟨areaIndex (0,4,7),true,(8217/62500)⟩⟩, .regular ⟨.polynomial 17,[170, 266, 261, 27, 286, 13, 234],⟨areaIndex (0,3,8),true,(20463/125000)⟩⟩,
   .regular ⟨.polynomial 50,[1, 267, 27, 28, 287, 268, 235],⟨areaIndex (0,7,8),true,(100379/1000000)⟩⟩, .regular ⟨.polynomial 51,[8, 11, 33, 263, 6, 45, 239],⟨areaIndex (4,8,9),true,(170991/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 6, 262],⟨areaIndex (0,3,5),true,(212097/500000)⟩⟩, .regular ⟨.polynomial 46,[290, 7, 47],⟨areaIndex (0,4,5),true,(14513/40000)⟩⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (4,5,9),false,(173337/250000)⟩⟩, .support 49 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [16, 23] ⟨areaIndex (1,2,3),true,(135137/1000000)⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(135137/1000000)⟩, ⟨areaIndex (4,5,9),false,(173337/250000)⟩, ⟨areaIndex (0,4,5),true,(14513/40000)⟩,
   ⟨areaIndex (0,3,5),true,(212097/500000)⟩, ⟨areaIndex (4,8,9),true,(170991/1000000)⟩, ⟨areaIndex (0,7,8),true,(100379/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(20463/125000)⟩, ⟨areaIndex (0,4,7),true,(8217/62500)⟩, ⟨areaIndex (1,3,7),true,(5891/50000)⟩,
   ⟨areaIndex (1,5,8),true,(120643/500000)⟩, ⟨areaIndex (0,5,8),true,(16749/100000)⟩, ⟨areaIndex (1,3,9),true,(128223/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 30,[2],⟨areaIndex (0,2,5),true,(14513/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[259, 9, 296, 24, 294, 17, 269],⟨areaIndex (4,7,8),true,(59601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[30, 273, 7, 24, 179, 281, 270],⟨areaIndex (3,4,7),true,(104523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[255, 53, 13, 296, 298, 0, 17],⟨areaIndex (3,7,8),true,(121153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[25, 263, 295, 9, 305, 21, 291],⟨areaIndex (1,2,7),true,(59659/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[248, 55, 14, 21, 5, 284, 25],⟨areaIndex (2,3,8),true,(41121/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[249, 56, 15, 22, 17, 273, 19],⟨areaIndex (3,8,9),true,(49373/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[215, 273, 280, 1, 6, 10],⟨areaIndex (0,5,8),true,(167687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[216, 274, 281, 2, 8, 252],⟨areaIndex (1,3,8),false,(570203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,9, true⟩,[10, 269, 13, 59, 260, 259],⟨areaIndex (0,8,9),false,(750233/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[281, 6],⟨areaIndex (2,3,5),true,(721003/1000000)⟩⟩, .regular ⟨.polynomial 33,[282, 9],⟨areaIndex (2,4,5),true,(179763/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(179763/250000)⟩, ⟨areaIndex (2,3,5),true,(721003/1000000)⟩, ⟨areaIndex (0,8,9),false,(750233/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(570203/1000000)⟩, ⟨areaIndex (0,5,8),true,(167687/1000000)⟩, ⟨areaIndex (3,8,9),true,(49373/250000)⟩,
   ⟨areaIndex (2,3,8),true,(41121/125000)⟩, ⟨areaIndex (1,2,7),true,(59659/500000)⟩, ⟨areaIndex (3,7,8),true,(121153/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(104523/1000000)⟩, ⟨areaIndex (4,7,8),true,(59601/500000)⟩, ⟨areaIndex (0,2,5),true,(14513/40000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 34,[18, 4, 278],⟨areaIndex (0,3,5),true,(424391/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 294, 284],⟨areaIndex (1,2,8),true,(152659/500000)⟩⟩,
   .regular ⟨.polynomial 36,[297, 295, 12],⟨areaIndex (1,4,8),true,(152601/500000)⟩⟩, .regular ⟨.polynomial 39,[281, 8, 275],⟨areaIndex (3,5,9),true,(95873/250000)⟩⟩,
   .regular ⟨.polynomial 40,[317, 289, 15, 2, 44],⟨areaIndex (1,2,5),true,(37363/200000)⟩⟩, .regular ⟨.polynomial 8,[17, 1, 302, 294, 225],⟨areaIndex (1,3,9),true,(128297/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 284, 5, 291, 226],⟨areaIndex (0,5,8),true,(41937/250000)⟩⟩, .regular ⟨.polynomial 10,[2, 69, 303, 292, 260],⟨areaIndex (1,5,8),true,(241321/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 286, 293, 290, 228],⟨areaIndex (4,5,8),true,(1599/15625)⟩⟩, .regular ⟨.polynomial 16,[198, 295, 18, 20, 316, 9, 229],⟨areaIndex (0,4,7),true,(131561/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[199, 295, 290, 21, 315, 11, 263],⟨areaIndex (0,3,8),true,(163783/1000000)⟩⟩, .regular ⟨.polynomial 50,[1, 296, 21, 22, 316, 297, 264],⟨areaIndex (0,7,8),true,(50253/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(50253/500000)⟩, ⟨areaIndex (0,3,8),true,(163783/1000000)⟩, ⟨areaIndex (0,4,7),true,(131561/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(1599/15625)⟩, ⟨areaIndex (1,5,8),true,(241321/1000000)⟩, ⟨areaIndex (0,5,8),true,(41937/250000)⟩,
   ⟨areaIndex (1,3,9),true,(128297/1000000)⟩, ⟨areaIndex (1,2,5),true,(37363/200000)⟩, ⟨areaIndex (3,5,9),true,(95873/250000)⟩,
   ⟨areaIndex (1,4,8),true,(152601/500000)⟩, ⟨areaIndex (1,2,8),true,(152659/500000)⟩, ⟨areaIndex (0,3,5),true,(424391/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 24,[1, 5, 290],⟨areaIndex (0,3,5),true,(424531/1000000)⟩⟩, .regular ⟨.polynomial 46,[318, 6, 4],⟨areaIndex (0,4,5),true,(90771/250000)⟩⟩,
   .regular ⟨.polynomial 47,[269, 11, 5],⟨areaIndex (1,5,8),false,(474039/1000000)⟩⟩, .support 49 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [13, 18] ⟨areaIndex (1,2,3),true,(67569/500000)⟩,
   .regular ⟨.polynomial 30,[2],⟨areaIndex (0,2,5),true,(90771/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[19, 288, 320, 5, 330, 15, 316],⟨areaIndex (1,2,7),true,(119319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[273, 9, 10, 15, 331, 286, 285],⟨areaIndex (0,2,8),false,(731863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[274, 10, 11, 16, 3, 310, 20],⟨areaIndex (2,3,8),true,(20561/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[275, 11, 12, 17, 14, 299, 16],⟨areaIndex (3,8,9),true,(39533/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[241, 299, 306, 1, 4, 8],⟨areaIndex (0,5,8),true,(83909/500000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 0, 300],⟨areaIndex (0,3,5),true,(424601/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 316, 306],⟨areaIndex (1,2,8),true,(305319/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(305319/1000000)⟩, ⟨areaIndex (0,3,5),true,(424601/1000000)⟩, ⟨areaIndex (0,5,8),true,(83909/500000)⟩,
   ⟨areaIndex (3,8,9),true,(39533/200000)⟩, ⟨areaIndex (2,3,8),true,(20561/62500)⟩, ⟨areaIndex (0,2,8),false,(731863/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(119319/1000000)⟩, ⟨areaIndex (0,2,5),true,(90771/250000)⟩, ⟨areaIndex (1,2,3),true,(67569/500000)⟩,
   ⟨areaIndex (1,5,8),false,(474039/1000000)⟩, ⟨areaIndex (0,4,5),true,(90771/250000)⟩, ⟨areaIndex (0,3,5),true,(424531/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 39,[302, 3, 296],⟨areaIndex (3,5,9),true,(76733/200000)⟩⟩, .regular ⟨.polynomial 40,[338, 310, 8, 1, 6],⟨areaIndex (1,2,5),true,(46731/250000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 1, 323, 315, 246],⟨areaIndex (1,3,9),true,(128323/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 305, 4, 312, 247],⟨areaIndex (0,5,8),true,(167839/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 19, 324, 313, 281],⟨areaIndex (1,5,8),true,(120667/500000)⟩⟩, .regular ⟨.polynomial 19,[325, 312, 20, 11, 26, 315, 14],⟨areaIndex (2,4,7),true,(55447/250000)⟩⟩,
   .regular ⟨.polynomial 46,[335, 2, 21],⟨areaIndex (0,4,5),true,(14527/40000)⟩⟩, .support 49 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [7, 34] ⟨areaIndex (1,2,3),true,(135139/1000000)⟩,
   .regular ⟨.polynomial 30,[1],⟨areaIndex (0,2,5),true,(14527/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[288, 24, 4, 30, 6, 312, 8],⟨areaIndex (3,8,9),true,(6179/31250)⟩⟩,
   .regular ⟨.polynomial 39,[312, 0, 306],⟨areaIndex (3,5,9),true,(23983/62500)⟩⟩, .regular ⟨.polynomial 40,[348, 320, 2, 11, 16],⟨areaIndex (1,2,5),true,(93481/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(93481/500000)⟩, ⟨areaIndex (3,5,9),true,(23983/62500)⟩, ⟨areaIndex (3,8,9),true,(6179/31250)⟩,
   ⟨areaIndex (0,2,5),true,(14527/40000)⟩, ⟨areaIndex (1,2,3),true,(135139/1000000)⟩, ⟨areaIndex (0,4,5),true,(14527/40000)⟩,
   ⟨areaIndex (2,4,7),true,(55447/250000)⟩, ⟨areaIndex (1,5,8),true,(120667/500000)⟩, ⟨areaIndex (0,5,8),true,(167839/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(128323/1000000)⟩, ⟨areaIndex (1,2,5),true,(46731/250000)⟩, ⟨areaIndex (3,5,9),true,(76733/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 8,[4, 1, 333, 325, 256],⟨areaIndex (1,3,9),true,(128333/1000000)⟩⟩, .regular ⟨.polynomial 10,[1, 28, 333, 322, 290],⟨areaIndex (1,5,8),true,(241339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[293, 29, 0, 35, 2, 291],⟨areaIndex (2,5,8),false,(28271/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[294, 30, 1, 36, 2, 318, 4],⟨areaIndex (3,8,9),true,(197751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[1, 314, 323, 326, 329, 5, 0],⟨areaIndex (3,7,9),true,(17431/100000)⟩⟩, .regular ⟨.polynomial 52,[348, 344, 0],⟨areaIndex (0,3,9),true,(36031/100000)⟩⟩,
   .regular ⟨.polynomial 39,[320, 2, 314],⟨areaIndex (3,5,9),true,(383751/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(383751/1000000)⟩, ⟨areaIndex (0,3,9),true,(36031/100000)⟩, ⟨areaIndex (3,7,9),true,(17431/100000)⟩,
   ⟨areaIndex (3,8,9),true,(197751/1000000)⟩, ⟨areaIndex (2,5,8),false,(28271/62500)⟩, ⟨areaIndex (1,5,8),true,(241339/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(128333/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(36031/100000)⟩, ⟨areaIndex (1,2,8),true,(305319/1000000)⟩, ⟨areaIndex (2,4,7),true,(55447/250000)⟩,
   ⟨areaIndex (3,5,9),true,(383751/1000000)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppppmppmStage0
