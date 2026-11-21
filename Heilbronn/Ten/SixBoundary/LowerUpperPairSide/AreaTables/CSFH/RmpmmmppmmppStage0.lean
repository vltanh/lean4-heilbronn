module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(621477/1000000)), ((21139/200000),(201211/500000)), ((492549/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(32457/40000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((2609/6250),(881851/1000000)), ((11539/62500),(682119/1000000)), ((39739/200000),(758473/1000000)), ((53647/125000),(444261/500000)), ((159939/200000),(1)), ((119863/1000000),(297513/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(400265230637/500000000000)⟩, ⟨areaIndex (2,4,9),false,(184409797051/250000000000)⟩, ⟨areaIndex (2,3,5),false,(954192943/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(95719627307/100000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(115417490733/250000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(608448586401/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(123736252311/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (400265230637/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (184409797051/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (954192943/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95719627307/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (115417490733/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (608448586401/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (123736252311/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 9 1 2 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 9 2 4 5 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 4 0 5 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 4 2 5 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 4 8 0 5 7 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 5 8 1 4 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 9 0 1 3 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 8 0 2 5 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 1 2 5 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,4,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,4,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,2,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,2,5,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,4,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,4,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,7,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (2,3,4,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,4,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,4,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,7,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def terms39 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-1),[(4,5,7),(1,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(1,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .fan (0,4,7) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,2,3) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (1,2,4) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,4,7) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (2,3,4) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (2,4,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (2,4,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (2,5,9) 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (3,5,7) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (5,7,9) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨7,0,1,5,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 0 9 1 4 5 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 2 4 1 5 7 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 2 4 1 5 7 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 2 4 3 5 7 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 2 4 5 7 8 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 4 8 0 1 5 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 5 8 0 4 7 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 7 8 0 4 5 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 7 8 1 4 5 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (0,4,5,9)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (0,5,8,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (1,5,7,9)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (2,3,7,8)

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (2,5,8,9)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (4,5,7,8)

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (5,7,8,9)

def clause83 : Clause := [(relation83.index facts false).getD []]

def terms84 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause84 : Clause := [(terms84.index facts).getD []]

theorem clause84_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause84).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms84 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms84,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation85 : Relation := .fan (0,8,9) 7

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .fan (4,5,7) 8

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨0,4,5,7,9⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨7,0,1,4,5⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨7,0,4,5,8⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨8,0,1,4,7⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨8,0,4,7,9⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨8,0,5,7,9⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   clause39_holds S hbox hs,
   clause40_holds S hbox hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   clause84_holds S hs,
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 17],⟨areaIndex (0,7,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 55, 51],⟨areaIndex (4,7,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 52, 18],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 34, 31],⟨areaIndex (5,7,9),false,(614531/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 55, 65, 63, 17],⟨areaIndex (0,2,5),true,(118301/1000000)⟩⟩, .regular ⟨.polynomial 5,[69, 46, 67, 51, 11],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩,
   .regular ⟨.polynomial 6,[70, 36, 1, 52, 18],⟨areaIndex (1,2,5),true,(62079/500000)⟩⟩, .regular ⟨.polynomial 7,[41, 35, 40, 37, 8],⟨areaIndex (2,5,7),true,(122673/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[69, 38, 59, 1, 11],⟨areaIndex (0,2,5),true,(78723/500000)⟩⟩, .regular ⟨.polynomial 9,[43, 31, 39, 36, 11],⟨areaIndex (4,5,9),true,(94833/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 25, 40, 27, 6],⟨areaIndex (2,5,8),true,(123591/1000000)⟩⟩, .regular ⟨.polynomial 11,[69, 27, 61, 35, 8],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (2,5,8),true,(123591/1000000)⟩, ⟨areaIndex (4,5,9),true,(94833/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(78723/500000)⟩, ⟨areaIndex (2,5,7),true,(122673/1000000)⟩, ⟨areaIndex (1,2,5),true,(62079/500000)⟩,
   ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (0,2,5),true,(118301/1000000)⟩, ⟨areaIndex (5,7,9),false,(614531/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(508137/1000000)⟩, ⟨areaIndex (4,7,9),false,(508137/1000000)⟩, ⟨areaIndex (0,7,8),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[6, 42, 63, 58, 15],⟨areaIndex (0,2,9),true,(5477/40000)⟩⟩, .regular ⟨.polynomial 13,[7, 29, 63, 53, 21],⟨areaIndex (1,7,9),true,(103717/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 30, 64, 44, 22],⟨areaIndex (2,7,9),true,(1824/15625)⟩⟩, .regular ⟨.polynomial 15,[71, 5, 66, 40, 24],⟨areaIndex (3,5,9),true,(103393/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[68, 32, 66, 6, 24],⟨areaIndex (4,7,9),true,(46003/200000)⟩⟩, .regular ⟨.polynomial 17,[64, 66, 49, 11, 59, 4, 26],⟨areaIndex (1,2,8),true,(56519/500000)⟩⟩,
   .regular ⟨.polynomial 18,[52, 68, 38, 5, 51, 69, 27],⟨areaIndex (2,5,7),true,(146217/1000000)⟩⟩, .regular ⟨.polynomial 19,[35, 81, 69, 63, 70, 62, 23],⟨areaIndex (0,5,7),true,(10419/40000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 45, 36, 59, 5, 47, 20],⟨areaIndex (3,4,7),true,(15973/125000)⟩⟩, .regular ⟨.polynomial 21,[37, 74, 71, 40, 72, 39, 18],⟨areaIndex (4,8,9),true,(1951/10000)⟩⟩,
   .regular ⟨.polynomial 22,[65, 37, 8, 41, 63, 39, 20],⟨areaIndex (1,5,8),true,(98531/500000)⟩⟩, .regular ⟨.polynomial 23,[86, 39, 68, 74, 83, 7, 26],⟨areaIndex (0,3,7),true,(127389/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(127389/1000000)⟩, ⟨areaIndex (1,5,8),true,(98531/500000)⟩, ⟨areaIndex (4,8,9),true,(1951/10000)⟩,
   ⟨areaIndex (3,4,7),true,(15973/125000)⟩, ⟨areaIndex (0,5,7),true,(10419/40000)⟩, ⟨areaIndex (2,5,7),true,(146217/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(56519/500000)⟩, ⟨areaIndex (4,7,9),true,(46003/200000)⟩, ⟨areaIndex (3,5,9),true,(103393/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(1824/15625)⟩, ⟨areaIndex (1,7,9),true,(103717/1000000)⟩, ⟨areaIndex (0,2,9),true,(5477/40000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[15, 38, 75, 53, 11, 41, 24],⟨areaIndex (0,7,8),true,(114821/1000000)⟩⟩, .regular ⟨.polynomial 25,[18, 39, 65, 54, 71, 42, 25],⟨areaIndex (1,7,8),true,(105851/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[79, 1, 44],⟨areaIndex (0,4,7),true,(300821/1000000)⟩⟩, .regular ⟨.polynomial 27,[0, 36, 77],⟨areaIndex (4,7,9),false,(121579/250000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 36, 78],⟨areaIndex (5,7,9),false,(263331/500000)⟩⟩, .regular ⟨.polynomial 29,[4, 79, 43],⟨areaIndex (0,8,9),true,(300821/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 72, 62],⟨areaIndex (1,2,4),true,(149519/500000)⟩⟩, .regular ⟨.polynomial 31,[36, 34, 61],⟨areaIndex (1,2,5),false,(724867/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[74, 6, 50],⟨areaIndex (1,4,7),true,(291851/1000000)⟩⟩, .regular ⟨.polynomial 33,[37, 19, 16],⟨areaIndex (1,4,7),false,(560573/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 20, 48],⟨areaIndex (1,8,9),true,(37821/125000)⟩⟩, .regular ⟨.polynomial 35,[72, 68, 14],⟨areaIndex (2,3,4),true,(39223/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(39223/125000)⟩, ⟨areaIndex (1,8,9),true,(37821/125000)⟩, ⟨areaIndex (1,4,7),false,(560573/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(291851/1000000)⟩, ⟨areaIndex (1,2,5),false,(724867/1000000)⟩, ⟨areaIndex (1,2,4),true,(149519/500000)⟩,
   ⟨areaIndex (0,8,9),true,(300821/1000000)⟩, ⟨areaIndex (5,7,9),false,(263331/500000)⟩, ⟨areaIndex (4,7,9),false,(121579/250000)⟩,
   ⟨areaIndex (0,4,7),true,(300821/1000000)⟩, ⟨areaIndex (1,7,8),true,(105851/1000000)⟩, ⟨areaIndex (0,7,8),true,(114821/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[68, 25, 55],⟨areaIndex (2,4,5),true,(309591/1000000)⟩⟩, .regular ⟨.polynomial 37,[70, 22, 20],⟨areaIndex (2,4,9),true,(439751/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[67, 23, 52],⟨areaIndex (2,8,9),true,(18921/62500)⟩⟩, .regular ⟨.polynomial 39,[2],⟨areaIndex (2,4,9),false,(690409/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[2],⟨areaIndex (2,4,5),false,(560249/1000000)⟩⟩, .regular ⟨.polynomial 40,[71],⟨areaIndex (4,5,9),false,(153/500)⟩⟩,
   .support 41 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [62, 8] ⟨areaIndex (1,4,5),true,(31529/250000)⟩, .support 42 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [63, 14] ⟨areaIndex (4,5,9),true,(33841/250000)⟩,
   .regular ⟨.polynomial 43,[92],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 44,[72],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 45,[9],⟨areaIndex (2,3,4),false,(690409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[58, 73, 100, 104, 107, 92, 14],⟨areaIndex (1,7,8),true,(57657/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(57657/500000)⟩, ⟨areaIndex (2,3,4),false,(690409/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(33841/250000)⟩, ⟨areaIndex (1,4,5),true,(31529/250000)⟩,
   ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(560249/1000000)⟩, ⟨areaIndex (2,4,9),false,(690409/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(18921/62500)⟩, ⟨areaIndex (2,4,9),true,(439751/1000000)⟩, ⟨areaIndex (2,4,5),true,(309591/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[58, 36, 98, 24, 112, 96, 94],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, false⟩,[58, 32, 99, 22, 57, 5],⟨areaIndex (5,7,9),false,(472013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[59, 28, 20, 103, 114, 19, 96],⟨areaIndex (1,2,8),true,(163421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,4, false⟩,[59, 67, 101, 31, 113, 8, 55],⟨areaIndex (1,4,7),false,(234743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[60, 68, 102, 32, 104, 8],⟨areaIndex (4,7,9),true,(117149/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[59, 85, 95, 2, 60, 6],⟨areaIndex (2,3,8),false,(610059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[2, 72, 6, 96, 2],⟨areaIndex (1,7,8),false,(141743/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,7,9, true⟩,[3, 73, 7, 97, 41, 27],⟨areaIndex (7,8,9),false,(17069/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[60, 3, 42, 23, 117, 111, 107],⟨areaIndex (0,5,7),true,(72283/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[61, 35, 22, 99, 119, 109],⟨areaIndex (0,4,8),true,(23807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,9, true⟩,[62, 36, 23, 100, 63, 18],⟨areaIndex (2,8,9),false,(71089/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[13, 82, 48, 95, 123, 122, 120],⟨areaIndex (0,1,8),true,(51831/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(51831/500000)⟩, ⟨areaIndex (2,8,9),false,(71089/125000)⟩, ⟨areaIndex (0,4,8),true,(23807/250000)⟩,
   ⟨areaIndex (0,5,7),true,(72283/250000)⟩, ⟨areaIndex (7,8,9),false,(17069/62500)⟩, ⟨areaIndex (1,7,8),false,(141743/500000)⟩,
   ⟨areaIndex (2,3,8),false,(610059/1000000)⟩, ⟨areaIndex (4,7,9),true,(117149/500000)⟩, ⟨areaIndex (1,4,7),false,(234743/500000)⟩,
   ⟨areaIndex (1,2,8),true,(163421/1000000)⟩, ⟨areaIndex (5,7,9),false,(472013/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[6, 81, 89, 97, 124, 123, 0],⟨areaIndex (0,1,7),true,(53277/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[21, 8, 46, 94, 20, 19],⟨areaIndex (4,5,7),false,(431273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[22, 9, 47, 95, 22],⟨areaIndex (4,7,9),false,(480673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[63, 79, 48, 44, 27, 90, 88],⟨areaIndex (3,4,7),true,(169947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[64, 79, 25, 53, 102, 48],⟨areaIndex (3,5,8),true,(48293/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[6, 79, 50, 94, 20, 42, 105],⟨areaIndex (1,5,7),true,(72931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[4, 83, 84, 85, 39, 9],⟨areaIndex (0,7,8),true,(127217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 84, 85, 86, 36, 22, 18],⟨areaIndex (1,2,8),true,(47509/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[6, 85, 86, 87, 35, 2],⟨areaIndex (1,7,8),true,(62921/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[7, 86, 87, 88, 5, 93],⟨areaIndex (3,7,8),true,(96811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[8, 87, 88, 89, 28, 7],⟨areaIndex (4,8,9),false,(169677/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[9, 88, 89, 90, 18, 87],⟨areaIndex (7,8,9),true,(110687/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(110687/1000000)⟩, ⟨areaIndex (4,8,9),false,(169677/500000)⟩, ⟨areaIndex (3,7,8),true,(96811/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(62921/500000)⟩, ⟨areaIndex (1,2,8),true,(47509/250000)⟩, ⟨areaIndex (0,7,8),true,(127217/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(72931/250000)⟩, ⟨areaIndex (3,5,8),true,(48293/500000)⟩, ⟨areaIndex (3,4,7),true,(169947/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(480673/1000000)⟩, ⟨areaIndex (4,5,7),false,(431273/1000000)⟩, ⟨areaIndex (0,1,7),true,(53277/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[22, 0, 87, 89, 53, 102],⟨areaIndex (2,5,8),true,(82773/500000)⟩⟩, .regular ⟨.polynomial 46,[91, 1],⟨areaIndex (0,4,9),true,(710537/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 91],⟨areaIndex (0,5,9),true,(727067/1000000)⟩⟩, .regular ⟨.polynomial 47,[93, 3],⟨areaIndex (1,4,9),true,(710537/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 93],⟨areaIndex (1,5,9),true,(181423/250000)⟩⟩, .regular ⟨.polynomial 49,[19, 10, 95],⟨areaIndex (0,4,7),true,(63089/200000)⟩⟩,
   .regular ⟨.polynomial 1,[87, 0, 128],⟨areaIndex (4,7,9),false,(117923/250000)⟩⟩, .regular ⟨.polynomial 50,[30, 124, 116],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 122, 112],⟨areaIndex (1,2,4),true,(94009/250000)⟩⟩, .regular ⟨.polynomial 52,[123, 12, 99],⟨areaIndex (1,4,7),true,(155921/500000)⟩⟩,
   .regular ⟨.polynomial 53,[119, 115, 18],⟨areaIndex (2,3,4),true,(355947/1000000)⟩⟩, .regular ⟨.polynomial 54,[115, 10, 102],⟨areaIndex (2,4,5),true,(175773/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(175773/500000)⟩, ⟨areaIndex (2,3,4),true,(355947/1000000)⟩, ⟨areaIndex (1,4,7),true,(155921/500000)⟩,
   ⟨areaIndex (1,2,4),true,(94009/250000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (4,7,9),false,(117923/250000)⟩,
   ⟨areaIndex (0,4,7),true,(63089/200000)⟩, ⟨areaIndex (1,5,9),true,(181423/250000)⟩, ⟨areaIndex (1,4,9),true,(710537/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(727067/1000000)⟩, ⟨areaIndex (0,4,9),true,(710537/1000000)⟩, ⟨areaIndex (2,5,8),true,(82773/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[117, 69, 31],⟨areaIndex (2,4,9),true,(222017/500000)⟩⟩, .regular ⟨.polynomial 56,[85, 12, 100],⟨areaIndex (2,8,9),false,(108397/200000)⟩⟩,
   .regular ⟨.polynomial 57,[21, 16, 103],⟨areaIndex (3,5,7),true,(286397/1000000)⟩⟩, .regular ⟨.polynomial 58,[104, 102, 15],⟨areaIndex (5,7,9),true,(296687/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[152, 11, 149, 134, 56],⟨areaIndex (0,1,9),true,(105037/1000000)⟩⟩, .regular ⟨.polynomial 60,[16, 74, 119, 118, 3],⟨areaIndex (2,5,7),true,(7737/50000)⟩⟩,
   .regular ⟨.polynomial 61,[128, 115, 125, 117, 43],⟨areaIndex (3,5,9),true,(106011/1000000)⟩⟩, .regular ⟨.polynomial 62,[153, 69, 17, 133, 95],⟨areaIndex (0,4,8),true,(96947/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[153, 122, 17, 47, 95],⟨areaIndex (0,2,5),true,(5587/20000)⟩⟩, .regular ⟨.polynomial 63,[36, 108, 18, 110, 43],⟨areaIndex (0,5,8),true,(10011/50000)⟩⟩,
   .regular ⟨.polynomial 64,[28, 109, 17, 111, 44],⟨areaIndex (1,5,8),true,(200459/1000000)⟩⟩, .regular ⟨.polynomial 65,[133, 110, 22, 4, 95],⟨areaIndex (3,5,8),true,(51273/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(51273/500000)⟩, ⟨areaIndex (1,5,8),true,(200459/1000000)⟩, ⟨areaIndex (0,5,8),true,(10011/50000)⟩,
   ⟨areaIndex (0,2,5),true,(5587/20000)⟩, ⟨areaIndex (0,4,8),true,(96947/1000000)⟩, ⟨areaIndex (3,5,9),true,(106011/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(7737/50000)⟩, ⟨areaIndex (0,1,9),true,(105037/1000000)⟩, ⟨areaIndex (5,7,9),true,(296687/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(286397/1000000)⟩, ⟨areaIndex (2,8,9),false,(108397/200000)⟩, ⟨areaIndex (2,4,9),true,(222017/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 10,[6, 111, 126, 113, 46],⟨areaIndex (2,5,8),true,(6689/40000)⟩⟩, .regular ⟨.polynomial 66,[36, 9, 147, 31, 94],⟨areaIndex (1,7,9),true,(23121/200000)⟩⟩,
   .regular ⟨.polynomial 67,[6, 115, 4, 116, 97],⟨areaIndex (4,5,8),true,(493/5000)⟩⟩, .regular ⟨.polynomial 12,[10, 129, 24, 145, 102],⟨areaIndex (0,2,9),true,(36699/250000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 12, 150, 130, 108],⟨areaIndex (2,7,9),true,(24563/200000)⟩⟩, .regular ⟨.polynomial 16,[27, 13, 151, 57, 109],⟨areaIndex (4,7,9),true,(253819/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[59, 152, 122, 13, 20, 27, 111],⟨areaIndex (1,5,7),true,(30423/100000)⟩⟩, .regular ⟨.polynomial 69,[0, 135, 120, 22, 8, 136, 62],⟨areaIndex (1,7,8),true,(73099/500000)⟩⟩,
   .regular ⟨.polynomial 70,[16, 23, 6, 20, 27, 137, 64],⟨areaIndex (1,5,7),true,(318209/1000000)⟩⟩, .regular ⟨.polynomial 71,[18, 137, 122, 22, 9, 138, 64],⟨areaIndex (3,7,8),true,(123649/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[123, 21, 121, 139, 18, 138, 65],⟨areaIndex (7,8,9),true,(27679/200000)⟩⟩, .regular ⟨.polynomial 73,[168, 85, 32, 149, 18, 8, 110],⟨areaIndex (0,4,8),true,(1569/15625)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(1569/15625)⟩, ⟨areaIndex (7,8,9),true,(27679/200000)⟩, ⟨areaIndex (3,7,8),true,(123649/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(318209/1000000)⟩, ⟨areaIndex (1,7,8),true,(73099/500000)⟩, ⟨areaIndex (1,5,7),true,(30423/100000)⟩,
   ⟨areaIndex (4,7,9),true,(253819/1000000)⟩, ⟨areaIndex (2,7,9),true,(24563/200000)⟩, ⟨areaIndex (0,2,9),true,(36699/250000)⟩,
   ⟨areaIndex (4,5,8),true,(493/5000)⟩, ⟨areaIndex (1,7,9),true,(23121/200000)⟩, ⟨areaIndex (2,5,8),true,(6689/40000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 21,[20, 0, 158, 9, 33, 126, 37],⟨areaIndex (0,5,7),true,(19629/62500)⟩⟩, .regular ⟨.polynomial 74,[31, 124, 159, 10, 35, 126, 30],⟨areaIndex (0,5,8),true,(8869/40000)⟩⟩,
   .regular ⟨.polynomial 22,[28, 125, 12, 11, 34, 127, 31],⟨areaIndex (1,5,8),true,(11287/50000)⟩⟩, .regular ⟨.polynomial 24,[18, 4, 36, 140, 11, 128, 111],⟨areaIndex (0,7,8),true,(149813/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[37, 130, 38, 129, 70, 111, 56],⟨areaIndex (0,4,5),true,(87749/500000)⟩⟩, .regular ⟨.polynomial 76,[36, 131, 37, 130, 71, 58, 57],⟨areaIndex (1,4,5),true,(34289/200000)⟩⟩,
   .regular ⟨.polynomial 77,[40, 122, 72],⟨areaIndex (0,4,5),false,(1189/2500)⟩⟩, .regular ⟨.polynomial 26,[7, 3, 133],⟨areaIndex (0,4,7),true,(343229/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[6, 124, 131],⟨areaIndex (0,8,9),false,(141353/250000)⟩⟩, .regular ⟨.polynomial 32,[159, 13, 135],⟨areaIndex (1,4,7),true,(166099/500000)⟩⟩,
   .regular ⟨.polynomial 79,[13, 20, 30],⟨areaIndex (1,5,9),true,(730501/1000000)⟩⟩, .regular ⟨.polynomial 34,[15, 21, 12],⟨areaIndex (1,8,9),true,(200099/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(200099/500000)⟩, ⟨areaIndex (1,5,9),true,(730501/1000000)⟩, ⟨areaIndex (1,4,7),true,(166099/500000)⟩,
   ⟨areaIndex (0,8,9),false,(141353/250000)⟩, ⟨areaIndex (0,4,7),true,(343229/1000000)⟩, ⟨areaIndex (0,4,5),false,(1189/2500)⟩,
   ⟨areaIndex (1,4,5),true,(34289/200000)⟩, ⟨areaIndex (0,4,5),true,(87749/500000)⟩, ⟨areaIndex (0,7,8),true,(149813/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(11287/50000)⟩, ⟨areaIndex (0,5,8),true,(8869/40000)⟩, ⟨areaIndex (0,5,7),true,(19629/62500)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 80,[157, 149, 14],⟨areaIndex (2,3,8),true,(309649/1000000)⟩⟩, .regular ⟨.polynomial 36,[153, 24, 22],⟨areaIndex (2,4,5),true,(14353/40000)⟩⟩,
   .regular ⟨.polynomial 81,[25, 122, 137],⟨areaIndex (2,8,9),false,(270153/500000)⟩⟩, .regular ⟨.polynomial 38,[152, 22, 16],⟨areaIndex (2,8,9),true,(35421/100000)⟩⟩,
   .regular ⟨.polynomial 38,[153, 1, 17],⟨areaIndex (2,7,9),false,(308911/1000000)⟩⟩, .regular ⟨.polynomial 82,[26, 143, 142],⟨areaIndex (4,5,7),true,(1423/5000)⟩⟩,
   .regular ⟨.polynomial 83,[143, 141, 19],⟨areaIndex (5,7,9),true,(64879/200000)⟩⟩, .regular ⟨.polynomial 39,[5],⟨areaIndex (2,4,9),false,(25647/40000)⟩⟩,
   .support 84 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [4, 11] ⟨areaIndex (0,2,9),true,(79219/500000)⟩, .support 42 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [3, 79] ⟨areaIndex (4,5,9),true,(30657/200000)⟩,
   .regular ⟨.polynomial 43,[50],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 45,[9],⟨areaIndex (2,3,4),false,(25647/40000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(25647/40000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩, ⟨areaIndex (4,5,9),true,(30657/200000)⟩,
   ⟨areaIndex (0,2,9),true,(79219/500000)⟩, ⟨areaIndex (2,4,9),false,(25647/40000)⟩, ⟨areaIndex (5,7,9),true,(64879/200000)⟩,
   ⟨areaIndex (4,5,7),true,(1423/5000)⟩, ⟨areaIndex (2,7,9),false,(308911/1000000)⟩, ⟨areaIndex (2,8,9),true,(35421/100000)⟩,
   ⟨areaIndex (2,8,9),false,(270153/500000)⟩, ⟨areaIndex (2,4,5),true,(14353/40000)⟩, ⟨areaIndex (2,3,8),true,(309649/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,4,5, true⟩,[141, 30, 182, 16, 17, 90],⟨areaIndex (4,5,7),false,(359207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,0,4, false⟩,[141, 6, 183, 24, 20, 142],⟨areaIndex (0,4,7),false,(222099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,0,5, false⟩,[142, 7, 184, 25, 142],⟨areaIndex (0,5,7),false,(231371/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,4, false⟩,[143, 8, 185, 26, 197, 21, 139],⟨areaIndex (1,4,7),false,(413119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[144, 9, 186, 27, 197, 139],⟨areaIndex (1,5,7),false,(23449/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,9, false⟩,[145, 10, 187, 28, 48, 18],⟨areaIndex (1,7,9),true,(57951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,2,9, false⟩,[146, 11, 188, 29, 9, 168],⟨areaIndex (2,7,9),true,(131727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[147, 12, 189, 30, 65, 9],⟨areaIndex (4,7,9),true,(278081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,4, true⟩,[4, 158, 36, 182, 202, 24],⟨areaIndex (0,4,8),true,(5053/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,7, true⟩,[5, 159, 37, 183, 80, 7],⟨areaIndex (0,7,8),false,(220219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,1,7, true⟩,[6, 160, 38, 184, 6],⟨areaIndex (1,7,8),false,(227119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, true⟩,[7, 161, 39, 185, 148, 15, 18],⟨areaIndex (2,8,9),false,(32873/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(32873/62500)⟩, ⟨areaIndex (1,7,8),false,(227119/1000000)⟩, ⟨areaIndex (0,7,8),false,(220219/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(5053/50000)⟩, ⟨areaIndex (4,7,9),true,(278081/1000000)⟩, ⟨areaIndex (2,7,9),true,(131727/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(57951/500000)⟩, ⟨areaIndex (1,5,7),false,(23449/50000)⟩, ⟨areaIndex (1,4,7),false,(413119/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(231371/500000)⟩, ⟨areaIndex (0,4,7),false,(222099/500000)⟩, ⟨areaIndex (4,5,7),false,(359207/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,4,5, false⟩,[8, 162, 40, 186, 30, 18],⟨areaIndex (4,5,8),true,(102663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,4,9, true⟩,[9, 163, 41, 187, 69, 5],⟨areaIndex (4,8,9),true,(111277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[150, 6, 8, 28, 207, 33, 71],⟨areaIndex (0,5,7),true,(339221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[151, 1, 27, 189, 154, 15, 182],⟨areaIndex (2,3,8),false,(14713/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[102, 52, 51, 27, 212, 211, 209],⟨areaIndex (0,1,8),true,(107427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 43, 178, 186, 213, 212, 0],⟨areaIndex (0,1,7),true,(21529/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[22, 10, 11, 183, 22],⟨areaIndex (4,7,9),false,(6507/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[7, 44, 12, 180, 20, 40, 32],⟨areaIndex (1,5,7),true,(167393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[19, 169, 170, 7, 36, 5],⟨areaIndex (0,7,8),true,(11043/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,7, false⟩,[20, 170, 171, 8, 35, 1],⟨areaIndex (1,7,8),true,(43171/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[21, 171, 172, 9, 21],⟨areaIndex (4,5,8),false,(173207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[22, 172, 173, 10, 113, 4],⟨areaIndex (4,8,9),false,(280033/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(280033/1000000)⟩, ⟨areaIndex (4,5,8),false,(173207/1000000)⟩, ⟨areaIndex (1,7,8),true,(43171/250000)⟩,
   ⟨areaIndex (0,7,8),true,(11043/62500)⟩, ⟨areaIndex (1,5,7),true,(167393/500000)⟩, ⟨areaIndex (4,7,9),false,(6507/15625)⟩,
   ⟨areaIndex (0,1,7),true,(21529/200000)⟩, ⟨areaIndex (0,1,8),true,(107427/1000000)⟩, ⟨areaIndex (2,3,8),false,(14713/25000)⟩,
   ⟨areaIndex (0,5,7),true,(339221/1000000)⟩, ⟨areaIndex (4,8,9),true,(111277/500000)⟩, ⟨areaIndex (4,5,8),true,(102663/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[23, 173, 174, 11, 16, 29],⟨areaIndex (7,8,9),true,(155983/1000000)⟩⟩, .regular ⟨.polynomial 0,[4, 174],⟨areaIndex (0,5,9),true,(388269/500000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 5, 176],⟨areaIndex (0,4,7),true,(92687/250000)⟩⟩, .regular ⟨.polynomial 85,[6, 209, 2],⟨areaIndex (0,8,9),true,(425671/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[202, 6, 178],⟨areaIndex (1,4,7),true,(89671/250000)⟩⟩, .regular ⟨.polynomial 86,[16, 179, 178],⟨areaIndex (4,5,7),true,(288663/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[179, 177, 5],⟨areaIndex (5,7,9),true,(341983/1000000)⟩⟩, .regular ⟨.polynomial 87,[50, 213, 4, 5, 172],⟨areaIndex (0,5,7),true,(86413/250000)⟩⟩,
   .regular ⟨.polynomial 88,[14, 2, 0, 3, 30],⟨areaIndex (1,5,7),true,(174531/500000)⟩⟩, .regular ⟨.polynomial 66,[15, 2, 215, 0, 30],⟨areaIndex (1,7,9),true,(74853/500000)⟩⟩,
   .regular ⟨.polynomial 89,[7, 183, 2, 184, 33],⟨areaIndex (0,7,8),true,(92739/500000)⟩⟩, .regular ⟨.polynomial 89,[8, 184, 3, 185, 25],⟨areaIndex (4,5,7),true,(15127/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(15127/50000)⟩, ⟨areaIndex (0,7,8),true,(92739/500000)⟩, ⟨areaIndex (1,7,9),true,(74853/500000)⟩,
   ⟨areaIndex (1,5,7),true,(174531/500000)⟩, ⟨areaIndex (0,5,7),true,(86413/250000)⟩, ⟨areaIndex (5,7,9),true,(341983/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(288663/1000000)⟩, ⟨areaIndex (1,4,7),true,(89671/250000)⟩, ⟨areaIndex (0,8,9),true,(425671/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(92687/250000)⟩, ⟨areaIndex (0,5,9),true,(388269/500000)⟩, ⟨areaIndex (7,8,9),true,(155983/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 90,[7, 5, 2, 0, 31],⟨areaIndex (4,7,9),true,(35813/100000)⟩⟩, .regular ⟨.polynomial 91,[187, 6, 0, 186, 36],⟨areaIndex (7,8,9),true,(181261/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[21, 188, 3, 212, 27],⟨areaIndex (0,4,8),true,(119937/1000000)⟩⟩, .regular ⟨.polynomial 67,[29, 16, 0, 188, 189],⟨areaIndex (0,5,8),false,(9069/31250)⟩⟩,
   .regular ⟨.polynomial 93,[1, 2, 12, 190, 16],⟨areaIndex (0,7,8),true,(219/1000)⟩⟩, .regular ⟨.polynomial 93,[31, 17, 13, 191, 2],⟨areaIndex (7,8,9),false,(184107/1000000)⟩⟩,
   .regular ⟨.polynomial 94,[1, 189, 14, 191, 0],⟨areaIndex (0,5,8),true,(325649/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(325649/1000000)⟩, ⟨areaIndex (7,8,9),false,(184107/1000000)⟩, ⟨areaIndex (0,7,8),true,(219/1000)⟩,
   ⟨areaIndex (0,5,8),false,(9069/31250)⟩, ⟨areaIndex (0,4,8),true,(119937/1000000)⟩, ⟨areaIndex (7,8,9),true,(181261/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(35813/100000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  exact false_of_endpoints (l := 0) (u := 3)
    (index := areaIndex (0,5,8)) (low := (325649/1000000))
    (high := (9069/31250)) hb15
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmppStage0
