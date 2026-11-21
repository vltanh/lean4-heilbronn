module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmpppppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppppStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((130583/1000000),(706151/1000000)), ((13371/125000),(201211/500000)), ((98489/200000),(102393/125000)), ((24277/40000),(907/1000)), ((328099/1000000),(67153/100000)), ((60691/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((499559/1000000),(102393/125000)), ((130583/1000000),(417/800)), ((13371/125000),(545553/1000000)), ((147847/500000),(87719/100000)), ((418503/500000),(1)), ((78559/200000),(721311/1000000))]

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
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(172552199079/200000000000)⟩, ⟨areaIndex (2,4,9),false,(313049788803/500000000000)⟩, ⟨areaIndex (2,4,5),false,(36477779363/50000000000)⟩,
   ⟨areaIndex (2,3,5),false,(190840523/200000000)⟩, ⟨areaIndex (2,3,4),false,(328308411/500000000)⟩, ⟨areaIndex (1,5,9),false,(121273649381/125000000000)⟩,
   ⟨areaIndex (1,4,5),false,(67153/100000)⟩, ⟨areaIndex (1,3,5),false,(123756497/125000000)⟩, ⟨areaIndex (1,2,9),false,(32106273921/62500000000)⟩,
   ⟨areaIndex (1,2,3),false,(40371477/62500000)⟩, ⟨areaIndex (0,5,9),false,(869417/1000000)⟩, ⟨areaIndex (0,3,4),false,(356564833071/500000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(399934060519/500000000000)⟩, ⟨areaIndex (0,1,4),false,(148113220827/250000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(1984632789/20000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(328099/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(15172790113/25000000000)⟩,
   ⟨areaIndex (1,3,4),true,(88374261/250000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(188195953877/500000000000)⟩, ⟨areaIndex (0,2,3),true,(36515523619/100000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(11346021941/62500000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (172552199079/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (313049788803/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (36477779363/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (190840523/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (328308411/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (121273649381/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (67153/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (123756497/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (32106273921/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (40371477/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (869417/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (356564833071/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (399934060519/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (148113220827/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (1984632789/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (328099/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (15172790113/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (88374261/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (188195953877/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (36515523619/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (11346021941/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 4 2 3 5 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 5 7 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 5 1 3 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 5 1 3 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 1 4 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 3 4 1 2 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 4 8 1 2 5 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 9 2 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (5,7,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,1,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,4,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,4,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (4,5,7) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (5,7,9) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 5 0 3 8 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 4 8 1 2 3 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 4 8 2 3 5 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 5 7 0 1 4 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,1,4,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,5,8,9)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,4,5,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,4,7,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (3,5,7,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def terms51 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((1),[(0,1,4),(0,3,4)]), ((-1156/625),[(0,1,4)]), ((1156/625),[(0,1,3)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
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
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation53 : Relation := .six 2 7 0 1 3 4

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 4 8 0 1 2 3

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,2,3,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,2,4,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (0,2,3) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 0 8 2 3 5 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hbox hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   clause51_holds S hbox hs,
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[34, 31, 25],⟨areaIndex (2,3,4),true,(285231/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 30, 28],⟨areaIndex (5,7,9),false,(676761/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[60, 32, 54, 45, 14],⟨areaIndex (1,2,4),true,(188703/1000000)⟩⟩, .regular ⟨.polynomial 3,[61, 31, 54, 46, 15],⟨areaIndex (1,2,5),true,(130387/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 35, 56, 38, 8],⟨areaIndex (0,2,7),true,(105029/1000000)⟩⟩, .regular ⟨.polynomial 5,[37, 32, 36, 33, 6],⟨areaIndex (2,5,7),true,(151821/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 30, 39, 32, 10],⟨areaIndex (3,5,9),true,(55733/500000)⟩⟩, .regular ⟨.polynomial 7,[57, 45, 55, 49, 21],⟨areaIndex (3,4,8),true,(19857/200000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 28, 47, 39, 10],⟨areaIndex (1,4,7),true,(10773/100000)⟩⟩, .regular ⟨.polynomial 9,[64, 37, 55, 5, 14],⟨areaIndex (0,2,5),true,(5201/50000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 3, 38, 36, 13],⟨areaIndex (4,5,9),true,(52983/500000)⟩⟩, .regular ⟨.polynomial 11,[5, 26, 39, 28, 9],⟨areaIndex (2,5,8),true,(14529/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(14529/125000)⟩, ⟨areaIndex (4,5,9),true,(52983/500000)⟩, ⟨areaIndex (0,2,5),true,(5201/50000)⟩,
   ⟨areaIndex (1,4,7),true,(10773/100000)⟩, ⟨areaIndex (3,4,8),true,(19857/200000)⟩, ⟨areaIndex (3,5,9),true,(55733/500000)⟩,
   ⟨areaIndex (2,5,7),true,(151821/1000000)⟩, ⟨areaIndex (0,2,7),true,(105029/1000000)⟩, ⟨areaIndex (1,2,5),true,(130387/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(188703/1000000)⟩, ⟨areaIndex (5,7,9),false,(676761/1000000)⟩, ⟨areaIndex (2,3,4),true,(285231/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45, 1, 40, 36, 13],⟨areaIndex (3,5,9),true,(4753/40000)⟩⟩, .regular ⟨.polynomial 13,[0, 10, 41, 55, 46, 52, 16],⟨areaIndex (1,4,9),true,(19237/62500)⟩⟩,
   .regular ⟨.polynomial 14,[31, 0, 29, 5, 30, 52, 20],⟨areaIndex (7,8,9),true,(12023/125000)⟩⟩, .regular ⟨.polynomial 15,[57, 3, 7, 11, 53, 50, 17],⟨areaIndex (1,3,8),true,(16253/100000)⟩⟩,
   .regular ⟨.polynomial 16,[38, 12, 52, 51, 56, 10, 16],⟨areaIndex (1,3,7),true,(26307/250000)⟩⟩, .regular ⟨.polynomial 17,[55, 45, 35, 13, 3, 5, 19],⟨areaIndex (1,8,9),true,(1233/8000)⟩⟩,
   .regular ⟨.polynomial 18,[62, 42, 45, 60, 54, 17, 26],⟨areaIndex (3,4,7),true,(132471/1000000)⟩⟩, .regular ⟨.polynomial 19,[15, 37, 47, 57, 62, 38, 24],⟨areaIndex (2,4,8),true,(13221/125000)⟩⟩,
   .regular ⟨.polynomial 20,[19, 36, 46, 47, 52, 42, 23],⟨areaIndex (4,7,9),true,(3111/25000)⟩⟩, .regular ⟨.polynomial 21,[70, 69, 13],⟨areaIndex (0,3,4),true,(57057/200000)⟩⟩,
   .regular ⟨.polynomial 22,[66, 5, 56],⟨areaIndex (1,2,3),true,(72807/250000)⟩⟩, .regular ⟨.polynomial 23,[57, 54, 4],⟨areaIndex (2,3,4),true,(318471/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(318471/1000000)⟩, ⟨areaIndex (1,2,3),true,(72807/250000)⟩, ⟨areaIndex (0,3,4),true,(57057/200000)⟩,
   ⟨areaIndex (4,7,9),true,(3111/25000)⟩, ⟨areaIndex (2,4,8),true,(13221/125000)⟩, ⟨areaIndex (3,4,7),true,(132471/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(1233/8000)⟩, ⟨areaIndex (1,3,7),true,(26307/250000)⟩, ⟨areaIndex (1,3,8),true,(16253/100000)⟩,
   ⟨areaIndex (7,8,9),true,(12023/125000)⟩, ⟨areaIndex (1,4,9),true,(19237/62500)⟩, ⟨areaIndex (3,5,9),true,(4753/40000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[18, 24, 51],⟨areaIndex (5,7,9),false,(30897/50000)⟩⟩, .regular ⟨.polynomial 25,[42, 40, 10],⟨areaIndex (5,7,9),true,(35273/125000)⟩⟩,
   .regular ⟨.polynomial 26,[54],⟨areaIndex (4,5,9),false,(153/500)⟩⟩, .support 27 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [47, 2] ⟨areaIndex (4,5,9),true,(11047/100000)⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (1,2,5),true,(72807/250000)⟩⟩, .regular ⟨.polynomial 29,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (2,4,5),false,(681529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[45, 69, 79, 85, 84, 8, 7],⟨areaIndex (2,3,8),true,(307109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[42, 47, 77, 79, 10, 58, 56],⟨areaIndex (3,4,8),true,(3549/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[42, 67, 16, 77, 71, 13, 0],⟨areaIndex (4,7,8),true,(98041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,5, true⟩,[42, 61, 70, 78, 89, 24, 80],⟨areaIndex (0,5,7),true,(32167/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[43, 62, 71, 79, 77, 11, 59],⟨areaIndex (3,4,7),true,(180979/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(180979/1000000)⟩, ⟨areaIndex (0,5,7),true,(32167/250000)⟩, ⟨areaIndex (4,7,8),true,(98041/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(3549/31250)⟩, ⟨areaIndex (2,3,8),true,(307109/1000000)⟩, ⟨areaIndex (2,4,5),false,(681529/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(72807/250000)⟩, ⟨areaIndex (4,5,9),true,(11047/100000)⟩,
   ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (5,7,9),true,(35273/125000)⟩, ⟨areaIndex (5,7,9),false,(30897/50000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[44, 63, 72, 80, 20, 4, 57],⟨areaIndex (3,7,8),true,(144349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[44, 60, 74, 21, 73, 59, 11],⟨areaIndex (7,8,9),true,(124057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[44, 57, 75, 76, 82, 69, 32],⟨areaIndex (2,7,8),true,(50573/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[44, 54, 21, 76, 81, 65, 63],⟨areaIndex (3,4,8),true,(11797/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[44, 4, 71, 74, 98, 97, 96],⟨areaIndex (0,1,7),true,(131883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[45, 5, 72, 75, 12, 82, 80],⟨areaIndex (1,5,7),true,(164407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[46, 6, 73, 76, 12, 68],⟨areaIndex (3,5,7),false,(318451/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[47, 7, 74, 77, 43, 30, 15],⟨areaIndex (5,7,9),false,(585891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[45, 23, 71, 75, 13, 17],⟨areaIndex (4,5,7),false,(131129/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 62, 8, 68, 86, 3],⟨areaIndex (1,5,8),true,(68317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[1, 63, 12, 65, 102, 101, 5],⟨areaIndex (0,1,8),true,(132873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 64, 13, 66, 99, 37, 42],⟨areaIndex (0,2,8),true,(38123/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(38123/250000)⟩, ⟨areaIndex (0,1,8),true,(132873/1000000)⟩, ⟨areaIndex (1,5,8),true,(68317/500000)⟩,
   ⟨areaIndex (4,5,7),false,(131129/250000)⟩, ⟨areaIndex (5,7,9),false,(585891/1000000)⟩, ⟨areaIndex (3,5,7),false,(318451/500000)⟩,
   ⟨areaIndex (1,5,7),true,(164407/500000)⟩, ⟨areaIndex (0,1,7),true,(131883/1000000)⟩, ⟨areaIndex (3,4,8),true,(11797/100000)⟩,
   ⟨areaIndex (2,7,8),true,(50573/500000)⟩, ⟨areaIndex (7,8,9),true,(124057/1000000)⟩, ⟨areaIndex (3,7,8),true,(144349/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 65, 14, 67, 72, 35, 70],⟨areaIndex (3,8,9),true,(97827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[5, 11, 64, 66, 43, 77],⟨areaIndex (2,5,8),true,(134259/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 67],⟨areaIndex (2,3,5),true,(175249/250000)⟩⟩, .regular ⟨.polynomial 32,[12, 68],⟨areaIndex (2,5,9),true,(175249/250000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 100, 90],⟨areaIndex (0,1,4),true,(318873/1000000)⟩⟩, .regular ⟨.polynomial 34,[102, 101, 13],⟨areaIndex (0,3,4),true,(30397/100000)⟩⟩,
   .regular ⟨.polynomial 35,[92, 8, 73],⟨areaIndex (1,4,5),true,(161317/500000)⟩⟩, .regular ⟨.polynomial 0,[89, 86, 19],⟨areaIndex (2,3,4),true,(366979/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[36, 6, 75],⟨areaIndex (2,4,5),true,(333027/1000000)⟩⟩, .regular ⟨.polynomial 37,[76, 23, 74],⟨areaIndex (4,5,7),true,(284041/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[75, 73, 20],⟨areaIndex (5,7,9),true,(310057/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 86, 90, 7, 60],⟨areaIndex (2,5,7),true,(19199/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(19199/125000)⟩, ⟨areaIndex (5,7,9),true,(310057/1000000)⟩, ⟨areaIndex (4,5,7),true,(284041/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(333027/1000000)⟩, ⟨areaIndex (2,3,4),true,(366979/1000000)⟩, ⟨areaIndex (1,4,5),true,(161317/500000)⟩,
   ⟨areaIndex (0,3,4),true,(30397/100000)⟩, ⟨areaIndex (0,1,4),true,(318873/1000000)⟩, ⟨areaIndex (2,5,9),true,(175249/250000)⟩,
   ⟨areaIndex (2,3,5),true,(175249/250000)⟩, ⟨areaIndex (2,5,8),true,(134259/1000000)⟩, ⟨areaIndex (3,8,9),true,(97827/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[113, 84, 6, 93, 64],⟨areaIndex (0,3,9),true,(94771/1000000)⟩⟩, .regular ⟨.polynomial 40,[102, 83, 44, 48, 18],⟨areaIndex (1,3,9),true,(27063/250000)⟩⟩,
   .regular ⟨.polynomial 9,[117, 10, 108, 33, 67],⟨areaIndex (0,2,5),true,(30189/200000)⟩⟩, .regular ⟨.polynomial 10,[6, 50, 11, 89, 33],⟨areaIndex (4,5,9),true,(57753/500000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 79, 14, 51, 64],⟨areaIndex (3,5,8),true,(94053/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 80, 13, 82, 21],⟨areaIndex (2,5,8),true,(2713/20000)⟩⟩,
   .regular ⟨.polynomial 12,[99, 2, 14, 90, 67],⟨areaIndex (3,5,9),true,(60641/500000)⟩⟩, .regular ⟨.polynomial 42,[116, 15, 18, 4, 6, 1, 37],⟨areaIndex (0,8,9),true,(102331/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[110, 2, 28, 39, 106, 17, 37],⟨areaIndex (1,3,8),true,(108213/500000)⟩⟩, .regular ⟨.polynomial 16,[91, 40, 105, 18, 7, 9, 69],⟨areaIndex (1,3,7),true,(63113/500000)⟩⟩,
   .regular ⟨.polynomial 43,[47, 89, 19, 108, 41, 30, 77],⟨areaIndex (2,4,8),true,(25581/200000)⟩⟩, .regular ⟨.polynomial 44,[4, 0, 19, 31, 104, 90, 41],⟨areaIndex (4,8,9),true,(58907/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(58907/500000)⟩, ⟨areaIndex (2,4,8),true,(25581/200000)⟩, ⟨areaIndex (1,3,7),true,(63113/500000)⟩,
   ⟨areaIndex (1,3,8),true,(108213/500000)⟩, ⟨areaIndex (0,8,9),true,(102331/1000000)⟩, ⟨areaIndex (3,5,9),true,(60641/500000)⟩,
   ⟨areaIndex (2,5,8),true,(2713/20000)⟩, ⟨areaIndex (3,5,8),true,(94053/1000000)⟩, ⟨areaIndex (4,5,9),true,(57753/500000)⟩,
   ⟨areaIndex (0,2,5),true,(30189/200000)⟩, ⟨areaIndex (1,3,9),true,(27063/250000)⟩, ⟨areaIndex (0,3,9),true,(94771/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[19, 89, 110, 37, 120, 30, 27],⟨areaIndex (0,1,8),true,(34413/250000)⟩⟩, .regular ⟨.polynomial 20,[17, 14, 99, 100, 16, 95, 43],⟨areaIndex (4,7,9),true,(84567/500000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 122, 112],⟨areaIndex (0,1,4),true,(80913/250000)⟩⟩, .regular ⟨.polynomial 47,[122, 7, 90],⟨areaIndex (0,5,9),true,(288331/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[120, 6, 110],⟨areaIndex (1,2,3),true,(156113/500000)⟩⟩, .regular ⟨.polynomial 48,[6, 11, 96],⟨areaIndex (2,4,5),true,(71311/200000)⟩⟩,
   .regular ⟨.polynomial 49,[109, 105, 4],⟨areaIndex (2,4,9),true,(177567/500000)⟩⟩, .regular ⟨.polynomial 50,[14, 42, 96],⟨areaIndex (3,5,7),true,(165701/500000)⟩⟩,
   .regular ⟨.polynomial 51,[5],⟨areaIndex (1,3,4),false,(169087/250000)⟩⟩, .regular ⟨.polynomial 26,[29],⟨areaIndex (4,5,9),false,(74751/250000)⟩⟩,
   .support 27 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [24, 38] ⟨areaIndex (4,5,9),true,(24273/200000)⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (1,2,5),true,(156113/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(156113/500000)⟩, ⟨areaIndex (4,5,9),true,(24273/200000)⟩, ⟨areaIndex (4,5,9),false,(74751/250000)⟩,
   ⟨areaIndex (1,3,4),false,(169087/250000)⟩, ⟨areaIndex (3,5,7),true,(165701/500000)⟩, ⟨areaIndex (2,4,9),true,(177567/500000)⟩,
   ⟨areaIndex (2,4,5),true,(71311/200000)⟩, ⟨areaIndex (1,2,3),true,(156113/500000)⟩, ⟨areaIndex (0,5,9),true,(288331/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(80913/250000)⟩, ⟨areaIndex (4,7,9),true,(84567/500000)⟩, ⟨areaIndex (0,1,8),true,(34413/250000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[28],⟨areaIndex (2,4,5),false,(633021/1000000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (2,3,4),false,(128689/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[99, 15, 134, 38, 98, 87],⟨areaIndex (2,8,9),false,(120073/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[95, 114, 123, 131, 144, 140, 26],⟨areaIndex (0,3,7),true,(159429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[96, 115, 124, 132, 130, 32, 112],⟨areaIndex (3,4,7),true,(189761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[97, 116, 125, 133, 127, 18, 17],⟨areaIndex (4,7,8),true,(103811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[97, 25, 44, 21, 126, 112, 31],⟨areaIndex (7,8,9),true,(4389/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[97, 110, 45, 129, 14, 35, 40],⟨areaIndex (2,3,8),true,(377207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[98, 111, 46, 130, 136, 123, 32],⟨areaIndex (2,7,8),true,(101391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[99, 112, 47, 131, 136, 14, 41],⟨areaIndex (2,8,9),true,(88233/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[100, 113, 48, 132, 24, 5, 14],⟨areaIndex (3,7,8),true,(10473/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[101, 114, 49, 133, 33, 119, 28],⟨areaIndex (3,8,9),true,(99029/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(99029/1000000)⟩, ⟨areaIndex (3,7,8),true,(10473/62500)⟩, ⟨areaIndex (2,8,9),true,(88233/250000)⟩,
   ⟨areaIndex (2,7,8),true,(101391/1000000)⟩, ⟨areaIndex (2,3,8),true,(377207/1000000)⟩, ⟨areaIndex (7,8,9),true,(4389/31250)⟩,
   ⟨areaIndex (4,7,8),true,(103811/1000000)⟩, ⟨areaIndex (3,4,7),true,(189761/1000000)⟩, ⟨areaIndex (0,3,7),true,(159429/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(120073/200000)⟩, ⟨areaIndex (2,3,4),false,(128689/200000)⟩, ⟨areaIndex (2,4,5),false,(633021/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[10, 7, 127, 130, 154, 153, 21],⟨areaIndex (0,1,7),true,(139133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[11, 8, 128, 131, 150, 149],⟨areaIndex (0,2,7),true,(107179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 9, 129, 132, 14, 139, 43],⟨areaIndex (1,5,7),true,(178161/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 10, 130, 133, 69, 125],⟨areaIndex (3,5,7),false,(631373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[14, 11, 131, 134, 100, 33, 17],⟨areaIndex (5,7,9),false,(578293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[102, 27, 128, 132, 23, 49],⟨areaIndex (2,5,7),true,(157087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[103, 28, 129, 133, 17, 20],⟨areaIndex (4,5,7),false,(489379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[103, 44, 130, 1, 47, 129, 127],⟨areaIndex (3,4,7),true,(191461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[104, 119, 10, 38, 48, 130, 128],⟨areaIndex (3,4,8),true,(122533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[105, 120, 11, 39, 54, 38],⟨areaIndex (3,5,8),true,(94631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[19, 15, 133, 13, 43, 153, 30],⟨areaIndex (0,5,7),true,(139543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 124, 12, 1, 148, 8],⟨areaIndex (1,5,8),true,(71401/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(71401/500000)⟩, ⟨areaIndex (0,5,7),true,(139543/1000000)⟩, ⟨areaIndex (3,5,8),true,(94631/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(122533/1000000)⟩, ⟨areaIndex (3,4,7),true,(191461/1000000)⟩, ⟨areaIndex (4,5,7),false,(489379/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(157087/1000000)⟩, ⟨areaIndex (5,7,9),false,(578293/1000000)⟩, ⟨areaIndex (3,5,7),false,(631373/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(178161/500000)⟩, ⟨areaIndex (0,2,7),true,(107179/1000000)⟩, ⟨areaIndex (0,1,7),true,(139133/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[5, 125, 18, 127, 33, 163, 11],⟨areaIndex (0,1,8),true,(145599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 126, 19, 128, 161, 46, 11],⟨areaIndex (0,2,8),true,(167623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[9, 19, 125, 127, 25, 141, 31],⟨areaIndex (2,4,8),false,(357351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[10, 20, 126, 128, 9, 59],⟨areaIndex (2,5,8),true,(27599/200000)⟩⟩,
   .support 52 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [37, 123] ⟨areaIndex (0,1,3),true,(39773/200000)⟩, .regular ⟨.polynomial 31,[20, 130],⟨areaIndex (2,3,5),true,(701241/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 131],⟨areaIndex (2,5,9),true,(701241/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 163, 153],⟨areaIndex (0,1,4),true,(331599/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[165, 164, 11],⟨areaIndex (0,3,4),true,(308533/1000000)⟩⟩, .regular ⟨.polynomial 35,[155, 9, 136],⟨areaIndex (1,4,5),true,(164401/500000)⟩⟩,
   .regular ⟨.polynomial 0,[152, 149, 14],⟨areaIndex (2,3,4),true,(377461/1000000)⟩⟩, .regular ⟨.polynomial 36,[48, 7, 138],⟨areaIndex (2,4,5),true,(3589/10000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(3589/10000)⟩, ⟨areaIndex (2,3,4),true,(377461/1000000)⟩, ⟨areaIndex (1,4,5),true,(164401/500000)⟩,
   ⟨areaIndex (0,3,4),true,(308533/1000000)⟩, ⟨areaIndex (0,1,4),true,(331599/1000000)⟩, ⟨areaIndex (2,5,9),true,(701241/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(701241/1000000)⟩, ⟨areaIndex (0,1,3),true,(39773/200000)⟩, ⟨areaIndex (2,5,8),true,(27599/200000)⟩,
   ⟨areaIndex (2,4,8),false,(357351/1000000)⟩, ⟨areaIndex (0,2,8),true,(167623/1000000)⟩, ⟨areaIndex (0,1,8),true,(145599/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 37,[139, 30, 137],⟨areaIndex (4,5,7),true,(289811/1000000)⟩⟩, .regular ⟨.polynomial 38,[138, 136, 30],⟨areaIndex (5,7,9),true,(20403/62500)⟩⟩,
   .regular ⟨.polynomial 5,[2, 149, 153, 7, 123],⟨areaIndex (2,5,7),true,(157471/1000000)⟩⟩, .regular ⟨.polynomial 39,[176, 147, 6, 156, 37],⟨areaIndex (0,3,9),true,(97371/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[165, 146, 54, 57, 24],⟨areaIndex (1,3,9),true,(113643/1000000)⟩⟩, .regular ⟨.polynomial 9,[180, 10, 49, 41, 130],⟨areaIndex (0,2,5),true,(160009/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 141, 14, 59, 126],⟨areaIndex (3,5,8),true,(94987/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 142, 12, 144, 26],⟨areaIndex (2,5,8),true,(8631/62500)⟩⟩,
   .regular ⟨.polynomial 12,[161, 45, 13, 152, 129],⟨areaIndex (3,5,9),true,(30547/250000)⟩⟩, .regular ⟨.polynomial 42,[178, 14, 33, 3, 5, 1, 99],⟨areaIndex (0,8,9),true,(104197/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[172, 2, 25, 46, 168, 16, 45],⟨areaIndex (1,3,8),true,(3759/15625)⟩⟩, .regular ⟨.polynomial 16,[153, 47, 167, 17, 6, 8, 131],⟨areaIndex (1,3,7),true,(129987/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(129987/1000000)⟩, ⟨areaIndex (1,3,8),true,(3759/15625)⟩, ⟨areaIndex (0,8,9),true,(104197/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(30547/250000)⟩, ⟨areaIndex (2,5,8),true,(8631/62500)⟩, ⟨areaIndex (3,5,8),true,(94987/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(160009/1000000)⟩, ⟨areaIndex (1,3,9),true,(113643/1000000)⟩, ⟨areaIndex (0,3,9),true,(97371/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(157471/1000000)⟩, ⟨areaIndex (5,7,9),true,(20403/62500)⟩, ⟨areaIndex (4,5,7),true,(289811/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 53,[19, 163, 15, 176, 16, 166, 51],⟨areaIndex (0,2,7),true,(28841/250000)⟩⟩, .regular ⟨.polynomial 54,[191, 28, 56, 181, 186, 171, 22],⟨areaIndex (0,1,3),true,(13011/62500)⟩⟩,
   .regular ⟨.polynomial 43,[57, 153, 20, 172, 50, 29, 141],⟨areaIndex (2,4,8),true,(133841/1000000)⟩⟩, .regular ⟨.polynomial 44,[6, 0, 20, 30, 168, 154, 105],⟨areaIndex (4,8,9),true,(61151/500000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 153, 174, 29, 184, 37, 33],⟨areaIndex (0,1,8),true,(2457/15625)⟩⟩, .regular ⟨.polynomial 20,[18, 15, 163, 164, 17, 159, 107],⟨areaIndex (4,7,9),true,(182191/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 186, 176],⟨areaIndex (0,1,4),true,(21453/62500)⟩⟩, .regular ⟨.polynomial 55,[6, 51, 173],⟨areaIndex (0,2,3),true,(367793/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[30, 188, 5],⟨areaIndex (0,2,4),true,(12327/31250)⟩⟩, .regular ⟨.polynomial 47,[188, 11, 156],⟨areaIndex (0,5,9),true,(290197/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[186, 10, 176],⟨areaIndex (1,2,3),true,(315987/1000000)⟩⟩, .regular ⟨.polynomial 48,[8, 15, 162],⟨areaIndex (2,4,5),true,(364937/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(364937/1000000)⟩, ⟨areaIndex (1,2,3),true,(315987/1000000)⟩, ⟨areaIndex (0,5,9),true,(290197/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(12327/31250)⟩, ⟨areaIndex (0,2,3),true,(367793/1000000)⟩, ⟨areaIndex (0,1,4),true,(21453/62500)⟩,
   ⟨areaIndex (4,7,9),true,(182191/1000000)⟩, ⟨areaIndex (0,1,8),true,(2457/15625)⟩, ⟨areaIndex (4,8,9),true,(61151/500000)⟩,
   ⟨areaIndex (2,4,8),true,(133841/1000000)⟩, ⟨areaIndex (0,1,3),true,(13011/62500)⟩, ⟨areaIndex (0,2,7),true,(28841/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 49,[175, 171, 6],⟨areaIndex (2,4,9),true,(368191/1000000)⟩⟩, .regular ⟨.polynomial 51,[6],⟨areaIndex (1,3,4),false,(41047/62500)⟩⟩,
   .regular ⟨.polynomial 26,[31],⟨areaIndex (4,5,9),false,(298759/1000000)⟩⟩, .support 27 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [26, 46] ⟨areaIndex (4,5,9),true,(125983/1000000)⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (1,2,5),true,(315987/1000000)⟩⟩, .regular ⟨.polynomial 30,[30],⟨areaIndex (2,4,5),false,(622539/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (2,3,4),false,(635063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[164, 16, 199, 41, 163, 152],⟨areaIndex (2,8,9),false,(14977/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[160, 179, 188, 196, 18, 12, 28],⟨areaIndex (0,3,7),true,(41597/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[161, 180, 189, 197, 195, 34, 177],⟨areaIndex (3,4,7),true,(95829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[162, 181, 190, 198, 23, 62, 58],⟨areaIndex (3,7,8),true,(35003/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[163, 182, 191, 199, 193, 20, 19],⟨areaIndex (4,7,8),true,(52849/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(52849/500000)⟩, ⟨areaIndex (3,7,8),true,(35003/200000)⟩, ⟨areaIndex (3,4,7),true,(95829/500000)⟩,
   ⟨areaIndex (0,3,7),true,(41597/250000)⟩, ⟨areaIndex (2,8,9),false,(14977/25000)⟩, ⟨areaIndex (2,3,4),false,(635063/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(622539/1000000)⟩, ⟨areaIndex (1,2,5),true,(315987/1000000)⟩, ⟨areaIndex (4,5,9),true,(125983/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(298759/1000000)⟩, ⟨areaIndex (1,3,4),false,(41047/62500)⟩, ⟨areaIndex (2,4,9),true,(368191/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[163, 29, 48, 25, 192, 178, 34],⟨areaIndex (7,8,9),true,(74863/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[163, 176, 49, 195, 201, 188, 34],⟨areaIndex (2,7,8),true,(12741/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[164, 177, 50, 196, 201, 13, 43],⟨areaIndex (2,8,9),true,(178221/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[8, 5, 190, 193, 10, 200, 41],⟨areaIndex (1,5,7),true,(360467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 6, 191, 194, 130, 186],⟨areaIndex (3,5,7),false,(125547/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[10, 7, 192, 195, 161, 32, 13],⟨areaIndex (5,7,9),false,(57373/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[163, 24, 189, 193, 18, 47],⟨areaIndex (2,5,7),true,(4949/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[164, 25, 190, 194, 13, 16],⟨areaIndex (4,5,7),false,(19279/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[164, 42, 191, 1, 45, 190, 188],⟨areaIndex (3,4,7),true,(200633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[165, 180, 6, 37, 46, 191, 189],⟨areaIndex (3,4,8),true,(123663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[166, 181, 7, 38, 52, 37],⟨areaIndex (3,5,8),true,(47573/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[15, 10, 194, 9, 41, 214, 25],⟨areaIndex (0,5,7),true,(71649/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(71649/500000)⟩, ⟨areaIndex (3,5,8),true,(47573/500000)⟩, ⟨areaIndex (3,4,8),true,(123663/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(200633/1000000)⟩, ⟨areaIndex (4,5,7),false,(19279/40000)⟩, ⟨areaIndex (2,5,7),true,(4949/31250)⟩,
   ⟨areaIndex (5,7,9),false,(57373/100000)⟩, ⟨areaIndex (3,5,7),false,(125547/200000)⟩, ⟨areaIndex (1,5,7),true,(360467/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(178221/500000)⟩, ⟨areaIndex (2,7,8),true,(12741/125000)⟩, ⟨areaIndex (7,8,9),true,(74863/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 185, 13, 1, 209, 8],⟨areaIndex (1,5,8),true,(144551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 186, 13, 188, 28, 43, 36],⟨areaIndex (0,2,8),true,(2797/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[8, 13, 185, 187, 20, 201, 25],⟨areaIndex (2,4,8),false,(172979/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[9, 14, 186, 188, 8, 56],⟨areaIndex (2,5,8),true,(6967/50000)⟩⟩,
   .support 52 ⟨areaIndex (0,1,4), areaIndex (0,3,4), areaIndex (0,1,3), (1156/625)⟩ [33, 183] ⟨areaIndex (0,1,3),true,(42181/200000)⟩, .regular ⟨.polynomial 31,[15, 190],⟨areaIndex (2,3,5),true,(350889/500000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 191],⟨areaIndex (2,5,9),true,(350889/500000)⟩⟩, .regular ⟨.polynomial 57,[42, 22, 209],⟨areaIndex (0,2,3),true,(11711/31250)⟩⟩,
   .regular ⟨.polynomial 34,[225, 224, 10],⟨areaIndex (0,3,4),true,(309663/1000000)⟩⟩, .regular ⟨.polynomial 35,[215, 8, 196],⟨areaIndex (1,4,5),true,(330551/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[212, 209, 13],⟨areaIndex (2,3,4),true,(386633/1000000)⟩⟩, .regular ⟨.polynomial 36,[44, 7, 198],⟨areaIndex (2,4,5),true,(366181/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(366181/1000000)⟩, ⟨areaIndex (2,3,4),true,(386633/1000000)⟩, ⟨areaIndex (1,4,5),true,(330551/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(309663/1000000)⟩, ⟨areaIndex (0,2,3),true,(11711/31250)⟩, ⟨areaIndex (2,5,9),true,(350889/500000)⟩,
   ⟨areaIndex (2,3,5),true,(350889/500000)⟩, ⟨areaIndex (0,1,3),true,(42181/200000)⟩, ⟨areaIndex (2,5,8),true,(6967/50000)⟩,
   ⟨areaIndex (2,4,8),false,(172979/500000)⟩, ⟨areaIndex (0,2,8),true,(2797/15625)⟩, ⟨areaIndex (1,5,8),true,(144551/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 37,[199, 24, 197],⟨areaIndex (4,5,7),true,(145849/500000)⟩⟩, .regular ⟨.polynomial 38,[198, 196, 24],⟨areaIndex (5,7,9),true,(167863/500000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 209, 213, 7, 183],⟨areaIndex (2,5,7),true,(158633/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 207, 6, 216, 32],⟨areaIndex (0,3,9),true,(100227/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[225, 206, 52, 55, 23],⟨areaIndex (1,3,9),true,(7201/62500)⟩⟩, .regular ⟨.polynomial 9,[240, 10, 43, 36, 190],⟨areaIndex (0,2,5),true,(80893/500000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 201, 14, 57, 186],⟨areaIndex (3,5,8),true,(95381/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 202, 12, 204, 25],⟨areaIndex (2,5,8),true,(13947/100000)⟩⟩,
   .regular ⟨.polynomial 12,[221, 40, 13, 212, 189],⟨areaIndex (3,5,9),true,(61477/500000)⟩⟩, .regular ⟨.polynomial 58,[0, 19, 14, 238, 222, 236, 159],⟨areaIndex (0,8,9),true,(105759/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[232, 2, 24, 41, 228, 16, 40],⟨areaIndex (1,3,8),true,(246801/1000000)⟩⟩, .regular ⟨.polynomial 16,[213, 42, 227, 17, 6, 8, 191],⟨areaIndex (1,3,7),true,(32723/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(32723/250000)⟩, ⟨areaIndex (1,3,8),true,(246801/1000000)⟩, ⟨areaIndex (0,8,9),true,(105759/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(61477/500000)⟩, ⟨areaIndex (2,5,8),true,(13947/100000)⟩, ⟨areaIndex (3,5,8),true,(95381/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(80893/500000)⟩, ⟨areaIndex (1,3,9),true,(7201/62500)⟩, ⟨areaIndex (0,3,9),true,(100227/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(158633/1000000)⟩, ⟨areaIndex (5,7,9),true,(167863/500000)⟩, ⟨areaIndex (4,5,7),true,(145849/500000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 53,[19, 223, 15, 236, 53, 226, 46],⟨areaIndex (0,2,7),true,(122321/1000000)⟩⟩, .regular ⟨.polynomial 54,[251, 27, 50, 241, 17, 231, 22],⟨areaIndex (0,1,3),true,(109463/500000)⟩⟩,
   .regular ⟨.polynomial 43,[51, 213, 20, 232, 45, 28, 201],⟨areaIndex (2,4,8),true,(135071/1000000)⟩⟩, .regular ⟨.polynomial 44,[6, 0, 20, 29, 228, 214, 165],⟨areaIndex (4,8,9),true,(15441/125000)⟩⟩,
   .regular ⟨.polynomial 45,[57, 213, 234, 28, 244, 36, 32],⟨areaIndex (0,1,8),true,(40859/250000)⟩⟩, .regular ⟨.polynomial 20,[18, 15, 223, 224, 17, 219, 167],⟨areaIndex (4,7,9),true,(95097/500000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 246, 236],⟨areaIndex (0,1,4),true,(87359/250000)⟩⟩, .regular ⟨.polynomial 55,[6, 46, 233],⟨areaIndex (0,2,3),true,(381709/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[30, 248, 5],⟨areaIndex (0,2,4),true,(407079/1000000)⟩⟩, .regular ⟨.polynomial 47,[248, 11, 216],⟨areaIndex (0,5,9),true,(291759/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[246, 10, 236],⟨areaIndex (1,2,3),true,(79223/250000)⟩⟩, .regular ⟨.polynomial 48,[8, 15, 222],⟨areaIndex (2,4,5),true,(367541/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(367541/1000000)⟩, ⟨areaIndex (1,2,3),true,(79223/250000)⟩, ⟨areaIndex (0,5,9),true,(291759/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(407079/1000000)⟩, ⟨areaIndex (0,2,3),true,(381709/1000000)⟩, ⟨areaIndex (0,1,4),true,(87359/250000)⟩,
   ⟨areaIndex (4,7,9),true,(95097/500000)⟩, ⟨areaIndex (0,1,8),true,(40859/250000)⟩, ⟨areaIndex (4,8,9),true,(15441/125000)⟩,
   ⟨areaIndex (2,4,8),true,(135071/1000000)⟩, ⟨areaIndex (0,1,3),true,(109463/500000)⟩, ⟨areaIndex (0,2,7),true,(122321/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 49,[235, 231, 6],⟨areaIndex (2,4,9),true,(188097/500000)⟩⟩, .regular ⟨.polynomial 50,[18, 50, 222],⟨areaIndex (3,5,7),true,(90849/250000)⟩⟩,
   .regular ⟨.polynomial 51,[7],⟨areaIndex (1,3,4),false,(162641/250000)⟩⟩, .regular ⟨.polynomial 26,[32],⟨areaIndex (4,5,9),false,(149111/500000)⟩⟩,
   .support 27 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [27, 46] ⟨areaIndex (4,5,9),true,(16013/125000)⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (1,2,5),true,(79223/250000)⟩⟩,
   .regular ⟨.polynomial 30,[31],⟨areaIndex (2,4,5),false,(613367/1000000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (2,3,4),false,(632459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[225, 17, 260, 42, 224, 213],⟨areaIndex (2,8,9),false,(299057/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[221, 240, 249, 257, 19, 13, 29],⟨areaIndex (0,3,7),true,(6907/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[222, 241, 250, 258, 252, 19, 18],⟨areaIndex (4,7,8),true,(106143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[222, 28, 46, 24, 251, 237, 33],⟨areaIndex (7,8,9),true,(76753/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(76753/500000)⟩, ⟨areaIndex (4,7,8),true,(106143/1000000)⟩, ⟨areaIndex (0,3,7),true,(6907/40000)⟩,
   ⟨areaIndex (2,8,9),false,(299057/500000)⟩, ⟨areaIndex (2,3,4),false,(632459/1000000)⟩, ⟨areaIndex (2,4,5),false,(613367/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(79223/250000)⟩, ⟨areaIndex (4,5,9),true,(16013/125000)⟩, ⟨areaIndex (4,5,9),false,(149111/500000)⟩,
   ⟨areaIndex (1,3,4),false,(162641/250000)⟩, ⟨areaIndex (3,5,7),true,(90849/250000)⟩, ⟨areaIndex (2,4,9),true,(188097/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[222, 235, 47, 254, 260, 247, 33],⟨areaIndex (2,7,8),true,(102089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[223, 236, 48, 255, 260, 12, 42],⟨areaIndex (2,8,9),true,(44809/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[224, 237, 49, 256, 26, 53, 12],⟨areaIndex (3,7,8),true,(178103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 54, 250, 253, 9, 260, 41],⟨areaIndex (1,5,7),true,(180773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 55, 251, 254, 190, 246],⟨areaIndex (3,5,7),false,(125317/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 56, 252, 255, 221, 32, 12],⟨areaIndex (5,7,9),false,(114423/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[223, 24, 249, 253, 18, 47],⟨areaIndex (2,5,7),true,(31767/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[224, 25, 250, 254, 12, 15],⟨areaIndex (4,5,7),false,(59431/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[224, 42, 251, 1, 45, 250, 248],⟨areaIndex (3,4,7),true,(207261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[225, 240, 7, 37, 46, 251, 249],⟨areaIndex (3,4,8),true,(124651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[226, 241, 8, 38, 52, 37],⟨areaIndex (3,5,8),true,(95523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[14, 11, 254, 10, 41, 274, 25],⟨areaIndex (0,5,7),true,(144579/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(144579/1000000)⟩, ⟨areaIndex (3,5,8),true,(95523/1000000)⟩, ⟨areaIndex (3,4,8),true,(124651/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(207261/1000000)⟩, ⟨areaIndex (4,5,7),false,(59431/125000)⟩, ⟨areaIndex (2,5,7),true,(31767/200000)⟩,
   ⟨areaIndex (5,7,9),false,(114423/200000)⟩, ⟨areaIndex (3,5,7),false,(125317/200000)⟩, ⟨areaIndex (1,5,7),true,(180773/500000)⟩,
   ⟨areaIndex (3,7,8),true,(178103/1000000)⟩, ⟨areaIndex (2,8,9),true,(44809/125000)⟩, ⟨areaIndex (2,7,8),true,(102089/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 245, 9, 1, 269, 8],⟨areaIndex (1,5,8),true,(145197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 246, 14, 248, 28, 43, 36],⟨areaIndex (0,2,8),true,(186831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[8, 14, 245, 247, 19, 261, 25],⟨areaIndex (2,4,8),false,(168843/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[9, 15, 246, 248, 8, 56],⟨areaIndex (2,5,8),true,(17487/125000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 249],⟨areaIndex (2,3,5),true,(701939/1000000)⟩⟩, .regular ⟨.polynomial 32,[16, 250],⟨areaIndex (2,5,9),true,(701939/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[41, 20, 268],⟨areaIndex (0,2,3),true,(96999/250000)⟩⟩, .regular ⟨.polynomial 34,[284, 283, 9],⟨areaIndex (0,3,4),true,(310651/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[274, 7, 255],⟨areaIndex (1,4,5),true,(331197/1000000)⟩⟩, .regular ⟨.polynomial 0,[271, 268, 12],⟨areaIndex (2,3,4),true,(393261/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[43, 6, 257],⟨areaIndex (2,4,5),true,(367967/1000000)⟩⟩, .regular ⟨.polynomial 37,[258, 24, 256],⟨areaIndex (4,5,7),true,(292143/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(292143/1000000)⟩, ⟨areaIndex (2,4,5),true,(367967/1000000)⟩, ⟨areaIndex (2,3,4),true,(393261/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(331197/1000000)⟩, ⟨areaIndex (0,3,4),true,(310651/1000000)⟩, ⟨areaIndex (0,2,3),true,(96999/250000)⟩,
   ⟨areaIndex (2,5,9),true,(701939/1000000)⟩, ⟨areaIndex (2,3,5),true,(701939/1000000)⟩, ⟨areaIndex (2,5,8),true,(17487/125000)⟩,
   ⟨areaIndex (2,4,8),false,(168843/500000)⟩, ⟨areaIndex (0,2,8),true,(186831/1000000)⟩, ⟨areaIndex (1,5,8),true,(145197/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 38,[257, 255, 24],⟨areaIndex (5,7,9),true,(169753/500000)⟩⟩, .regular ⟨.polynomial 5,[2, 268, 272, 7, 242],⟨areaIndex (2,5,7),true,(79461/500000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 266, 6, 275, 30],⟨areaIndex (0,3,9),true,(25683/250000)⟩⟩, .regular ⟨.polynomial 40,[284, 265, 51, 54, 22],⟨areaIndex (1,3,9),true,(28941/250000)⟩⟩,
   .regular ⟨.polynomial 9,[299, 10, 42, 34, 249],⟨areaIndex (0,2,5),true,(162583/1000000)⟩⟩, .regular ⟨.polynomial 41,[12, 260, 13, 56, 245],⟨areaIndex (3,5,8),true,(95601/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 261, 12, 263, 24],⟨areaIndex (2,5,8),true,(139937/1000000)⟩⟩, .regular ⟨.polynomial 12,[280, 38, 13, 271, 248],⟨areaIndex (3,5,9),true,(123293/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 18, 14, 297, 281, 295, 218],⟨areaIndex (0,8,9),true,(53453/500000)⟩⟩, .regular ⟨.polynomial 15,[291, 2, 23, 39, 287, 16, 38],⟨areaIndex (1,3,8),true,(125739/500000)⟩⟩,
   .regular ⟨.polynomial 16,[272, 40, 286, 17, 6, 8, 250],⟨areaIndex (1,3,7),true,(131147/1000000)⟩⟩, .regular ⟨.polynomial 53,[57, 282, 15, 295, 52, 285, 44],⟨areaIndex (0,2,7),true,(125657/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(125657/1000000)⟩, ⟨areaIndex (1,3,7),true,(131147/1000000)⟩, ⟨areaIndex (1,3,8),true,(125739/500000)⟩,
   ⟨areaIndex (0,8,9),true,(53453/500000)⟩, ⟨areaIndex (3,5,9),true,(123293/1000000)⟩, ⟨areaIndex (2,5,8),true,(139937/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(95601/1000000)⟩, ⟨areaIndex (0,2,5),true,(162583/1000000)⟩, ⟨areaIndex (1,3,9),true,(28941/250000)⟩,
   ⟨areaIndex (0,3,9),true,(25683/250000)⟩, ⟨areaIndex (2,5,7),true,(79461/500000)⟩, ⟨areaIndex (5,7,9),true,(169753/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 54,[310, 26, 49, 300, 17, 290, 21],⟨areaIndex (0,1,3),true,(114229/500000)⟩⟩, .regular ⟨.polynomial 43,[50, 272, 20, 291, 43, 27, 260],⟨areaIndex (2,4,8),true,(135601/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 0, 20, 28, 287, 273, 224],⟨areaIndex (4,8,9),true,(124437/1000000)⟩⟩, .regular ⟨.polynomial 45,[56, 272, 293, 27, 303, 35, 31],⟨areaIndex (0,1,8),true,(167351/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 15, 282, 283, 17, 278, 226],⟨areaIndex (4,7,9),true,(19447/100000)⟩⟩, .regular ⟨.polynomial 46,[1, 305, 295],⟨areaIndex (0,1,4),true,(353351/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 44, 292],⟨areaIndex (0,2,3),true,(97833/250000)⟩⟩, .regular ⟨.polynomial 56,[29, 307, 5],⟨areaIndex (0,2,4),true,(51929/125000)⟩⟩,
   .regular ⟨.polynomial 47,[307, 11, 275],⟨areaIndex (0,5,9),true,(146453/500000)⟩⟩, .regular ⟨.polynomial 22,[305, 10, 295],⟨areaIndex (1,2,3),true,(317147/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 15, 281],⟨areaIndex (2,4,5),true,(184269/500000)⟩⟩, .regular ⟨.polynomial 49,[294, 290, 6],⟨areaIndex (2,4,9),true,(38047/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(38047/100000)⟩, ⟨areaIndex (2,4,5),true,(184269/500000)⟩, ⟨areaIndex (1,2,3),true,(317147/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(146453/500000)⟩, ⟨areaIndex (0,2,4),true,(51929/125000)⟩, ⟨areaIndex (0,2,3),true,(97833/250000)⟩,
   ⟨areaIndex (0,1,4),true,(353351/1000000)⟩, ⟨areaIndex (4,7,9),true,(19447/100000)⟩, ⟨areaIndex (0,1,8),true,(167351/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(124437/1000000)⟩, ⟨areaIndex (2,4,8),true,(135601/1000000)⟩, ⟨areaIndex (0,1,3),true,(114229/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 50,[18, 45, 281],⟨areaIndex (3,5,7),true,(22919/62500)⟩⟩, .regular ⟨.polynomial 51,[7],⟨areaIndex (1,3,4),false,(646649/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[32],⟨areaIndex (4,5,9),false,(298061/1000000)⟩⟩, .support 27 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [27, 45] ⟨areaIndex (4,5,9),true,(128761/1000000)⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (1,2,5),true,(317147/1000000)⟩⟩, .regular ⟨.polynomial 30,[31],⟨areaIndex (2,4,5),false,(606739/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (2,3,4),false,(315731/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[284, 17, 319, 41, 283, 272],⟨areaIndex (2,8,9),false,(11949/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[280, 299, 308, 316, 19, 13, 29],⟨areaIndex (0,3,7),true,(177741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[281, 300, 309, 317, 311, 19, 18],⟨areaIndex (4,7,8),true,(106403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[281, 28, 45, 24, 310, 296, 33],⟨areaIndex (7,8,9),true,(155613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[281, 294, 46, 313, 319, 306, 33],⟨areaIndex (2,7,8),true,(102129/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(102129/1000000)⟩, ⟨areaIndex (7,8,9),true,(155613/1000000)⟩, ⟨areaIndex (4,7,8),true,(106403/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(177741/1000000)⟩, ⟨areaIndex (2,8,9),false,(11949/20000)⟩, ⟨areaIndex (2,3,4),false,(315731/500000)⟩,
   ⟨areaIndex (2,4,5),false,(606739/1000000)⟩, ⟨areaIndex (1,2,5),true,(317147/1000000)⟩, ⟨areaIndex (4,5,9),true,(128761/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(298061/1000000)⟩, ⟨areaIndex (1,3,4),false,(646649/1000000)⟩, ⟨areaIndex (3,5,7),true,(22919/62500)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[282, 295, 47, 314, 319, 12, 42],⟨areaIndex (2,8,9),true,(44939/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[283, 296, 48, 315, 26, 52, 12],⟨areaIndex (3,7,8),true,(90113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 53, 309, 312, 9, 319, 41],⟨areaIndex (1,5,7),true,(361891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 54, 310, 313, 249, 305],⟨areaIndex (3,5,7),false,(626143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 55, 311, 314, 280, 32, 12],⟨areaIndex (5,7,9),false,(57151/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[282, 24, 308, 312, 18, 47],⟨areaIndex (2,5,7),true,(159007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[283, 25, 309, 313, 12, 15],⟨areaIndex (4,5,7),false,(94153/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[283, 42, 310, 1, 45, 309, 307],⟨areaIndex (3,4,7),true,(52789/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[284, 299, 7, 37, 46, 310, 308],⟨areaIndex (3,4,8),true,(62683/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[285, 300, 8, 38, 52, 37],⟨areaIndex (3,5,8),true,(47831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[14, 11, 313, 10, 41, 333, 25],⟨areaIndex (0,5,7),true,(29059/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 304, 9, 1, 328, 8],⟨areaIndex (1,5,8),true,(145433/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(145433/1000000)⟩, ⟨areaIndex (0,5,7),true,(29059/200000)⟩, ⟨areaIndex (3,5,8),true,(47831/500000)⟩,
   ⟨areaIndex (3,4,8),true,(62683/500000)⟩, ⟨areaIndex (3,4,7),true,(52789/250000)⟩, ⟨areaIndex (4,5,7),false,(94153/200000)⟩,
   ⟨areaIndex (2,5,7),true,(159007/1000000)⟩, ⟨areaIndex (5,7,9),false,(57151/100000)⟩, ⟨areaIndex (3,5,7),false,(626143/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(361891/1000000)⟩, ⟨areaIndex (3,7,8),true,(90113/500000)⟩, ⟨areaIndex (2,8,9),true,(44939/125000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 305, 14, 307, 28, 43, 36],⟨areaIndex (0,2,8),true,(11953/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[8, 14, 304, 306, 19, 320, 25],⟨areaIndex (2,4,8),false,(83057/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[9, 15, 305, 307, 8, 56],⟨areaIndex (2,5,8),true,(70049/500000)⟩⟩, .regular ⟨.polynomial 31,[15, 308],⟨areaIndex (2,3,5),true,(701979/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 309],⟨areaIndex (2,5,9),true,(701979/1000000)⟩⟩, .regular ⟨.polynomial 57,[41, 20, 327],⟨areaIndex (0,2,3),true,(198199/500000)⟩⟩,
   .regular ⟨.polynomial 34,[343, 342, 9],⟨areaIndex (0,3,4),true,(155683/500000)⟩⟩, .regular ⟨.polynomial 35,[333, 7, 314],⟨areaIndex (1,4,5),true,(331433/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[330, 327, 12],⟨areaIndex (2,3,4),true,(99289/250000)⟩⟩, .regular ⟨.polynomial 36,[43, 6, 316],⟨areaIndex (2,4,5),true,(368699/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[317, 24, 315],⟨areaIndex (4,5,7),true,(292403/1000000)⟩⟩, .regular ⟨.polynomial 38,[316, 314, 24],⟨areaIndex (5,7,9),true,(341613/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(341613/1000000)⟩, ⟨areaIndex (4,5,7),true,(292403/1000000)⟩, ⟨areaIndex (2,4,5),true,(368699/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(99289/250000)⟩, ⟨areaIndex (1,4,5),true,(331433/1000000)⟩, ⟨areaIndex (0,3,4),true,(155683/500000)⟩,
   ⟨areaIndex (0,2,3),true,(198199/500000)⟩, ⟨areaIndex (2,5,9),true,(701979/1000000)⟩, ⟨areaIndex (2,3,5),true,(701979/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(70049/500000)⟩, ⟨areaIndex (2,4,8),false,(83057/250000)⟩, ⟨areaIndex (0,2,8),true,(11953/62500)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 5,[2, 327, 331, 7, 301],⟨areaIndex (2,5,7),true,(159037/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 325, 6, 334, 30],⟨areaIndex (0,3,9),true,(104237/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[343, 324, 51, 54, 22],⟨areaIndex (1,3,9),true,(115967/1000000)⟩⟩, .regular ⟨.polynomial 9,[358, 10, 42, 34, 308],⟨areaIndex (0,2,5),true,(81519/500000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 319, 13, 56, 304],⟨areaIndex (3,5,8),true,(95689/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 320, 12, 322, 24],⟨areaIndex (2,5,8),true,(14011/100000)⟩⟩,
   .regular ⟨.polynomial 12,[339, 38, 13, 330, 307],⟨areaIndex (3,5,9),true,(123397/1000000)⟩⟩, .regular ⟨.polynomial 58,[0, 18, 14, 356, 340, 354, 277],⟨areaIndex (0,8,9),true,(107533/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[350, 2, 23, 39, 346, 16, 38],⟨areaIndex (1,3,8),true,(127379/500000)⟩⟩, .regular ⟨.polynomial 16,[331, 40, 345, 17, 6, 8, 309],⟨areaIndex (1,3,7),true,(131231/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[57, 341, 15, 354, 52, 344, 44],⟨areaIndex (0,2,7),true,(64227/500000)⟩⟩, .regular ⟨.polynomial 54,[369, 26, 49, 359, 17, 349, 21],⟨areaIndex (0,1,3),true,(117417/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(117417/500000)⟩, ⟨areaIndex (0,2,7),true,(64227/500000)⟩, ⟨areaIndex (1,3,7),true,(131231/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(127379/500000)⟩, ⟨areaIndex (0,8,9),true,(107533/1000000)⟩, ⟨areaIndex (3,5,9),true,(123397/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(14011/100000)⟩, ⟨areaIndex (3,5,8),true,(95689/1000000)⟩, ⟨areaIndex (0,2,5),true,(81519/500000)⟩,
   ⟨areaIndex (1,3,9),true,(115967/1000000)⟩, ⟨areaIndex (0,3,9),true,(104237/1000000)⟩, ⟨areaIndex (2,5,7),true,(159037/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 43,[50, 331, 20, 350, 43, 27, 319],⟨areaIndex (2,4,8),true,(13589/100000)⟩⟩, .regular ⟨.polynomial 44,[6, 0, 20, 28, 346, 332, 283],⟨areaIndex (4,8,9),true,(125051/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[56, 331, 352, 27, 362, 35, 31],⟨areaIndex (0,1,8),true,(169999/1000000)⟩⟩, .regular ⟨.polynomial 20,[18, 15, 341, 342, 17, 337, 285],⟨areaIndex (4,7,9),true,(7877/40000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 364, 354],⟨areaIndex (0,1,4),true,(355999/1000000)⟩⟩, .regular ⟨.polynomial 55,[6, 44, 351],⟨areaIndex (0,2,3),true,(79839/200000)⟩⟩,
   .regular ⟨.polynomial 56,[29, 366, 5],⟨areaIndex (0,2,4),true,(210069/500000)⟩⟩, .regular ⟨.polynomial 47,[366, 11, 334],⟨areaIndex (0,5,9),true,(293533/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[364, 10, 354],⟨areaIndex (1,2,3),true,(317231/1000000)⟩⟩, .regular ⟨.polynomial 48,[8, 15, 340],⟨areaIndex (2,4,5),true,(369/1000)⟩⟩,
   .regular ⟨.polynomial 49,[353, 349, 6],⟨areaIndex (2,4,9),true,(15317/40000)⟩⟩, .regular ⟨.polynomial 50,[18, 45, 340],⟨areaIndex (3,5,7),true,(73783/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(73783/200000)⟩, ⟨areaIndex (2,4,9),true,(15317/40000)⟩, ⟨areaIndex (2,4,5),true,(369/1000)⟩,
   ⟨areaIndex (1,2,3),true,(317231/1000000)⟩, ⟨areaIndex (0,5,9),true,(293533/1000000)⟩, ⟨areaIndex (0,2,4),true,(210069/500000)⟩,
   ⟨areaIndex (0,2,3),true,(79839/200000)⟩, ⟨areaIndex (0,1,4),true,(355999/1000000)⟩, ⟨areaIndex (4,7,9),true,(7877/40000)⟩,
   ⟨areaIndex (0,1,8),true,(169999/1000000)⟩, ⟨areaIndex (4,8,9),true,(125051/1000000)⟩, ⟨areaIndex (2,4,8),true,(13589/100000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 51,[7],⟨areaIndex (1,3,4),false,(644001/1000000)⟩⟩, .regular ⟨.polynomial 26,[32],⟨areaIndex (4,5,9),false,(298021/1000000)⟩⟩,
   .support 27 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [27, 45] ⟨areaIndex (4,5,9),true,(16131/125000)⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (1,2,5),true,(317231/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[31],⟨areaIndex (2,4,5),false,(150711/250000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (2,3,4),false,(631/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[343, 17, 378, 41, 342, 331],⟨areaIndex (2,8,9),false,(23883/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[339, 358, 367, 375, 19, 13, 29],⟨areaIndex (0,3,7),true,(181279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[340, 359, 368, 376, 370, 19, 18],⟨areaIndex (4,7,8),true,(106567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[340, 28, 45, 24, 369, 355, 33],⟨areaIndex (7,8,9),true,(39243/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[340, 353, 46, 372, 378, 365, 33],⟨areaIndex (2,7,8),true,(20429/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[341, 354, 47, 373, 378, 12, 42],⟨areaIndex (2,8,9),true,(72017/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(72017/200000)⟩, ⟨areaIndex (2,7,8),true,(20429/200000)⟩, ⟨areaIndex (7,8,9),true,(39243/250000)⟩,
   ⟨areaIndex (4,7,8),true,(106567/1000000)⟩, ⟨areaIndex (0,3,7),true,(181279/1000000)⟩, ⟨areaIndex (2,8,9),false,(23883/40000)⟩,
   ⟨areaIndex (2,3,4),false,(631/1000)⟩, ⟨areaIndex (2,4,5),false,(150711/250000)⟩, ⟨areaIndex (1,2,5),true,(317231/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(16131/125000)⟩, ⟨areaIndex (4,5,9),false,(298021/1000000)⟩, ⟨areaIndex (1,3,4),false,(644001/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[342, 355, 48, 374, 26, 52, 12],⟨areaIndex (3,7,8),true,(181457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 53, 368, 371, 9, 378, 41],⟨areaIndex (1,5,7),true,(181009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 54, 369, 372, 308, 364],⟨areaIndex (3,5,7),false,(625937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 55, 370, 373, 339, 32, 12],⟨areaIndex (5,7,9),false,(571239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[341, 24, 367, 371, 18, 47],⟨areaIndex (2,5,7),true,(159081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[342, 25, 368, 372, 12, 15],⟨areaIndex (4,5,7),false,(468021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[342, 42, 369, 1, 45, 368, 366],⟨areaIndex (3,4,7),true,(213431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[343, 358, 7, 37, 46, 369, 367],⟨areaIndex (3,4,8),true,(62893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[344, 359, 8, 38, 52, 37],⟨areaIndex (3,5,8),true,(23927/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[14, 11, 372, 10, 41, 392, 25],⟨areaIndex (0,5,7),true,(145719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 363, 9, 1, 387, 8],⟨areaIndex (1,5,8),true,(145527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 364, 14, 366, 28, 43, 36],⟨areaIndex (0,2,8),true,(12143/62500)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(12143/62500)⟩, ⟨areaIndex (1,5,8),true,(145527/1000000)⟩, ⟨areaIndex (0,5,7),true,(145719/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(23927/250000)⟩, ⟨areaIndex (3,4,8),true,(62893/500000)⟩, ⟨areaIndex (3,4,7),true,(213431/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(468021/1000000)⟩, ⟨areaIndex (2,5,7),true,(159081/1000000)⟩, ⟨areaIndex (5,7,9),false,(571239/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(625937/1000000)⟩, ⟨areaIndex (1,5,7),true,(181009/500000)⟩, ⟨areaIndex (3,7,8),true,(181457/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[8, 14, 363, 365, 19, 379, 25],⟨areaIndex (2,4,8),false,(329071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[9, 15, 364, 366, 8, 56],⟨areaIndex (2,5,8),true,(17523/125000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 367],⟨areaIndex (2,3,5),true,(140399/200000)⟩⟩, .regular ⟨.polynomial 32,[16, 368],⟨areaIndex (2,5,9),true,(140399/200000)⟩⟩,
   .regular ⟨.polynomial 57,[41, 20, 386],⟨areaIndex (0,2,3),true,(402733/1000000)⟩⟩, .regular ⟨.polynomial 34,[402, 401, 9],⟨areaIndex (0,3,4),true,(155893/500000)⟩⟩,
   .regular ⟨.polynomial 35,[392, 7, 373],⟨areaIndex (1,4,5),true,(331527/1000000)⟩⟩, .regular ⟨.polynomial 0,[389, 386, 12],⟨areaIndex (2,3,4),true,(399431/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[43, 6, 375],⟨areaIndex (2,4,5),true,(184537/500000)⟩⟩, .regular ⟨.polynomial 37,[376, 24, 374],⟨areaIndex (4,5,7),true,(292567/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[375, 373, 24],⟨areaIndex (5,7,9),true,(85743/250000)⟩⟩, .regular ⟨.polynomial 5,[2, 386, 390, 7, 360],⟨areaIndex (2,5,7),true,(31819/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(31819/200000)⟩, ⟨areaIndex (5,7,9),true,(85743/250000)⟩, ⟨areaIndex (4,5,7),true,(292567/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(184537/500000)⟩, ⟨areaIndex (2,3,4),true,(399431/1000000)⟩, ⟨areaIndex (1,4,5),true,(331527/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(155893/500000)⟩, ⟨areaIndex (0,2,3),true,(402733/1000000)⟩, ⟨areaIndex (2,5,9),true,(140399/200000)⟩,
   ⟨areaIndex (2,3,5),true,(140399/200000)⟩, ⟨areaIndex (2,5,8),true,(17523/125000)⟩, ⟨areaIndex (2,4,8),false,(329071/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 39,[7, 384, 6, 393, 30],⟨areaIndex (0,3,9),true,(105309/1000000)⟩⟩, .regular ⟨.polynomial 40,[402, 383, 51, 54, 22],⟨areaIndex (1,3,9),true,(29011/250000)⟩⟩,
   .regular ⟨.polynomial 9,[417, 10, 42, 34, 367],⟨areaIndex (0,2,5),true,(16327/100000)⟩⟩, .regular ⟨.polynomial 41,[12, 378, 13, 56, 363],⟨areaIndex (3,5,8),true,(2393/25000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 379, 12, 381, 24],⟨areaIndex (2,5,8),true,(35047/250000)⟩⟩, .regular ⟨.polynomial 12,[398, 38, 13, 389, 366],⟨areaIndex (3,5,9),true,(61721/500000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 18, 14, 415, 399, 413, 336],⟨areaIndex (0,8,9),true,(107957/1000000)⟩⟩, .regular ⟨.polynomial 15,[409, 2, 23, 39, 405, 16, 38],⟨areaIndex (1,3,8),true,(256691/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[390, 40, 404, 17, 6, 8, 368],⟨areaIndex (1,3,7),true,(2051/15625)⟩⟩, .regular ⟨.polynomial 53,[57, 400, 15, 413, 52, 403, 44],⟨areaIndex (0,2,7),true,(65173/500000)⟩⟩,
   .regular ⟨.polynomial 54,[428, 26, 49, 418, 17, 408, 21],⟨areaIndex (0,1,3),true,(11951/50000)⟩⟩, .regular ⟨.polynomial 43,[50, 390, 20, 409, 43, 27, 378],⟨areaIndex (2,4,8),true,(34011/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(34011/250000)⟩, ⟨areaIndex (0,1,3),true,(11951/50000)⟩, ⟨areaIndex (0,2,7),true,(65173/500000)⟩,
   ⟨areaIndex (1,3,7),true,(2051/15625)⟩, ⟨areaIndex (1,3,8),true,(256691/1000000)⟩, ⟨areaIndex (0,8,9),true,(107957/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(61721/500000)⟩, ⟨areaIndex (2,5,8),true,(35047/250000)⟩, ⟨areaIndex (3,5,8),true,(2393/25000)⟩,
   ⟨areaIndex (0,2,5),true,(16327/100000)⟩, ⟨areaIndex (1,3,9),true,(29011/250000)⟩, ⟨areaIndex (0,3,9),true,(105309/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 44,[6, 0, 20, 28, 405, 391, 342],⟨areaIndex (4,8,9),true,(62703/500000)⟩⟩, .regular ⟨.polynomial 45,[56, 390, 411, 27, 421, 35, 31],⟨areaIndex (0,1,8),true,(10727/62500)⟩⟩,
   .regular ⟨.polynomial 20,[18, 15, 400, 401, 17, 396, 344],⟨areaIndex (4,7,9),true,(198419/1000000)⟩⟩, .regular ⟨.polynomial 46,[1, 423, 413],⟨areaIndex (0,1,4),true,(5588/15625)⟩⟩,
   .regular ⟨.polynomial 55,[6, 44, 410],⟨areaIndex (0,2,3),true,(3237/8000)⟩⟩, .regular ⟨.polynomial 56,[29, 425, 5],⟨areaIndex (0,2,4),true,(105833/250000)⟩⟩,
   .regular ⟨.polynomial 47,[425, 11, 393],⟨areaIndex (0,5,9),true,(293957/1000000)⟩⟩, .regular ⟨.polynomial 22,[423, 10, 413],⟨areaIndex (1,2,3),true,(19829/62500)⟩⟩,
   .regular ⟨.polynomial 48,[8, 15, 399],⟨areaIndex (2,4,5),true,(23077/62500)⟩⟩, .regular ⟨.polynomial 49,[412, 408, 6],⟨areaIndex (2,4,9),true,(384419/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[18, 45, 399],⟨areaIndex (3,5,7),true,(370177/1000000)⟩⟩, .regular ⟨.polynomial 51,[7],⟨areaIndex (1,3,4),false,(10037/15625)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(10037/15625)⟩, ⟨areaIndex (3,5,7),true,(370177/1000000)⟩, ⟨areaIndex (2,4,9),true,(384419/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(23077/62500)⟩, ⟨areaIndex (1,2,3),true,(19829/62500)⟩, ⟨areaIndex (0,5,9),true,(293957/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(105833/250000)⟩, ⟨areaIndex (0,2,3),true,(3237/8000)⟩, ⟨areaIndex (0,1,4),true,(5588/15625)⟩,
   ⟨areaIndex (4,7,9),true,(198419/1000000)⟩, ⟨areaIndex (0,1,8),true,(10727/62500)⟩, ⟨areaIndex (4,8,9),true,(62703/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 26,[32],⟨areaIndex (4,5,9),false,(59601/200000)⟩⟩, .support 27 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [27, 45] ⟨areaIndex (4,5,9),true,(64599/500000)⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (1,2,5),true,(19829/62500)⟩⟩, .regular ⟨.polynomial 30,[31],⟨areaIndex (2,4,5),false,(600569/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (2,3,4),false,(39423/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[402, 17, 437, 41, 401, 390],⟨areaIndex (2,8,9),false,(596817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[398, 417, 426, 434, 19, 13, 29],⟨areaIndex (0,3,7),true,(183703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[399, 418, 427, 435, 429, 19, 18],⟨areaIndex (4,7,8),true,(106659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[399, 28, 45, 24, 428, 414, 33],⟨areaIndex (7,8,9),true,(15781/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[399, 412, 46, 431, 437, 424, 33],⟨areaIndex (2,7,8),true,(102153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[400, 413, 47, 432, 437, 12, 42],⟨areaIndex (2,8,9),true,(14417/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[401, 414, 48, 433, 26, 52, 12],⟨areaIndex (3,7,8),true,(182157/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(182157/1000000)⟩, ⟨areaIndex (2,8,9),true,(14417/40000)⟩, ⟨areaIndex (2,7,8),true,(102153/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(15781/100000)⟩, ⟨areaIndex (4,7,8),true,(106659/1000000)⟩, ⟨areaIndex (0,3,7),true,(183703/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(596817/1000000)⟩, ⟨areaIndex (2,3,4),false,(39423/62500)⟩, ⟨areaIndex (2,4,5),false,(600569/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(19829/62500)⟩, ⟨areaIndex (4,5,9),true,(64599/500000)⟩, ⟨areaIndex (4,5,9),false,(59601/200000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 53, 427, 430, 9, 437, 41],⟨areaIndex (1,5,7),true,(45259/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 54, 428, 431, 367, 423],⟨areaIndex (3,5,7),false,(312917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[9, 55, 429, 432, 398, 32, 12],⟨areaIndex (5,7,9),false,(571103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[400, 24, 426, 430, 18, 47],⟨areaIndex (2,5,7),true,(79559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[401, 25, 427, 431, 12, 15],⟨areaIndex (4,5,7),false,(466419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[401, 42, 428, 1, 45, 427, 425],⟨areaIndex (3,4,7),true,(42963/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[402, 417, 7, 37, 46, 428, 426],⟨areaIndex (3,4,8),true,(126031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[403, 418, 8, 38, 52, 37],⟨areaIndex (3,5,8),true,(5983/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[14, 11, 431, 10, 41, 451, 25],⟨areaIndex (0,5,7),true,(145977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 422, 9, 1, 446, 8],⟨areaIndex (1,5,8),true,(14557/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 423, 14, 425, 28, 43, 36],⟨areaIndex (0,2,8),true,(196293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[8, 14, 422, 424, 19, 438, 25],⟨areaIndex (2,4,8),false,(327229/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(327229/1000000)⟩, ⟨areaIndex (0,2,8),true,(196293/1000000)⟩, ⟨areaIndex (1,5,8),true,(14557/100000)⟩,
   ⟨areaIndex (0,5,7),true,(145977/1000000)⟩, ⟨areaIndex (3,5,8),true,(5983/62500)⟩, ⟨areaIndex (3,4,8),true,(126031/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(42963/200000)⟩, ⟨areaIndex (4,5,7),false,(466419/1000000)⟩, ⟨areaIndex (2,5,7),true,(79559/500000)⟩,
   ⟨areaIndex (5,7,9),false,(571103/1000000)⟩, ⟨areaIndex (3,5,7),false,(312917/500000)⟩, ⟨areaIndex (1,5,7),true,(45259/125000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[9, 15, 423, 425, 8, 56],⟨areaIndex (2,5,8),true,(70113/500000)⟩⟩, .regular ⟨.polynomial 31,[15, 426],⟨areaIndex (2,3,5),true,(702003/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 427],⟨areaIndex (2,5,9),true,(702003/1000000)⟩⟩, .regular ⟨.polynomial 57,[41, 20, 445],⟨areaIndex (0,2,3),true,(407049/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[461, 460, 9],⟨areaIndex (0,3,4),true,(312031/1000000)⟩⟩, .regular ⟨.polynomial 35,[451, 7, 432],⟨areaIndex (1,4,5),true,(33157/100000)⟩⟩,
   .regular ⟨.polynomial 0,[448, 445, 12],⟨areaIndex (2,3,4),true,(80163/200000)⟩⟩, .regular ⟨.polynomial 36,[43, 6, 434],⟨areaIndex (2,4,5),true,(36927/100000)⟩⟩,
   .regular ⟨.polynomial 37,[435, 24, 433],⟨areaIndex (4,5,7),true,(292659/1000000)⟩⟩, .regular ⟨.polynomial 38,[434, 432, 24],⟨areaIndex (5,7,9),true,(34381/100000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 445, 449, 7, 419],⟨areaIndex (2,5,7),true,(1273/8000)⟩⟩, .regular ⟨.polynomial 40,[460, 441, 50, 53, 21],⟨areaIndex (1,3,9),true,(116079/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(116079/1000000)⟩, ⟨areaIndex (2,5,7),true,(1273/8000)⟩, ⟨areaIndex (5,7,9),true,(34381/100000)⟩,
   ⟨areaIndex (4,5,7),true,(292659/1000000)⟩, ⟨areaIndex (2,4,5),true,(36927/100000)⟩, ⟨areaIndex (2,3,4),true,(80163/200000)⟩,
   ⟨areaIndex (1,4,5),true,(33157/100000)⟩, ⟨areaIndex (0,3,4),true,(312031/1000000)⟩, ⟨areaIndex (0,2,3),true,(407049/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(702003/1000000)⟩, ⟨areaIndex (2,3,5),true,(702003/1000000)⟩, ⟨areaIndex (2,5,8),true,(70113/500000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 9,[475, 9, 41, 33, 425],⟨areaIndex (0,2,5),true,(163419/1000000)⟩⟩, .regular ⟨.polynomial 41,[11, 436, 12, 55, 421],⟨areaIndex (3,5,8),true,(47867/500000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 437, 11, 439, 23],⟨areaIndex (2,5,8),true,(35057/250000)⟩⟩, .regular ⟨.polynomial 12,[456, 37, 12, 447, 424],⟨areaIndex (3,5,9),true,(24693/200000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 17, 13, 473, 457, 471, 394],⟨areaIndex (0,8,9),true,(27059/250000)⟩⟩, .regular ⟨.polynomial 15,[467, 2, 22, 38, 463, 15, 37],⟨areaIndex (1,3,8),true,(8057/31250)⟩⟩,
   .regular ⟨.polynomial 16,[448, 39, 462, 16, 6, 7, 426],⟨areaIndex (1,3,7),true,(131279/1000000)⟩⟩, .regular ⟨.polynomial 53,[56, 458, 14, 471, 51, 461, 43],⟨areaIndex (0,2,7),true,(32889/250000)⟩⟩,
   .regular ⟨.polynomial 54,[486, 25, 48, 476, 16, 466, 20],⟨areaIndex (0,1,3),true,(241671/1000000)⟩⟩, .regular ⟨.polynomial 43,[49, 448, 19, 467, 42, 26, 436],⟨areaIndex (2,4,8),true,(136131/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 0, 19, 27, 463, 449, 400],⟨areaIndex (4,8,9),true,(31403/250000)⟩⟩, .regular ⟨.polynomial 45,[55, 448, 469, 26, 479, 34, 30],⟨areaIndex (0,1,8),true,(172609/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(172609/1000000)⟩, ⟨areaIndex (4,8,9),true,(31403/250000)⟩, ⟨areaIndex (2,4,8),true,(136131/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(241671/1000000)⟩, ⟨areaIndex (0,2,7),true,(32889/250000)⟩, ⟨areaIndex (1,3,7),true,(131279/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(8057/31250)⟩, ⟨areaIndex (0,8,9),true,(27059/250000)⟩, ⟨areaIndex (3,5,9),true,(24693/200000)⟩,
   ⟨areaIndex (2,5,8),true,(35057/250000)⟩, ⟨areaIndex (3,5,8),true,(47867/500000)⟩, ⟨areaIndex (0,2,5),true,(163419/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 20,[17, 14, 458, 459, 16, 454, 402],⟨areaIndex (4,7,9),true,(199333/1000000)⟩⟩, .regular ⟨.polynomial 46,[1, 481, 471],⟨areaIndex (0,1,4),true,(358609/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[27, 482, 4],⟨areaIndex (0,2,4),true,(26589/62500)⟩⟩, .regular ⟨.polynomial 47,[482, 10, 450],⟨areaIndex (0,5,9),true,(73559/250000)⟩⟩,
   .regular ⟨.polynomial 22,[480, 9, 470],⟨areaIndex (1,2,3),true,(317279/1000000)⟩⟩, .regular ⟨.polynomial 48,[7, 14, 456],⟨areaIndex (2,4,5),true,(369359/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[469, 465, 5],⟨areaIndex (2,4,9),true,(385333/1000000)⟩⟩, .regular ⟨.polynomial 50,[17, 43, 456],⟨areaIndex (3,5,7),true,(370891/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[6],⟨areaIndex (1,3,4),false,(641391/1000000)⟩⟩, .regular ⟨.polynomial 26,[30],⟨areaIndex (4,5,9),false,(297997/1000000)⟩⟩,
   .support 27 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [25, 43] ⟨areaIndex (4,5,9),true,(64639/500000)⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (1,2,5),true,(317279/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(317279/1000000)⟩, ⟨areaIndex (4,5,9),true,(64639/500000)⟩, ⟨areaIndex (4,5,9),false,(297997/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(641391/1000000)⟩, ⟨areaIndex (3,5,7),true,(370891/1000000)⟩, ⟨areaIndex (2,4,9),true,(385333/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(369359/1000000)⟩, ⟨areaIndex (1,2,3),true,(317279/1000000)⟩, ⟨areaIndex (0,5,9),true,(73559/250000)⟩,
   ⟨areaIndex (0,2,4),true,(26589/62500)⟩, ⟨areaIndex (0,1,4),true,(358609/1000000)⟩, ⟨areaIndex (4,7,9),true,(199333/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 30,[29],⟨areaIndex (2,4,5),false,(119837/200000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (2,3,4),false,(630641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[459, 16, 494, 39, 458, 447],⟨areaIndex (2,8,9),false,(298323/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[455, 474, 483, 491, 485, 17, 16],⟨areaIndex (4,7,8),true,(13339/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[455, 26, 42, 22, 484, 470, 30],⟨areaIndex (7,8,9),true,(79157/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[455, 468, 43, 487, 493, 480, 30],⟨areaIndex (2,7,8),true,(102157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[456, 469, 44, 488, 493, 11, 39],⟨areaIndex (2,8,9),true,(360631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[457, 470, 45, 489, 24, 49, 11],⟨areaIndex (3,7,8),true,(182571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 50, 483, 486, 8, 493, 38],⟨areaIndex (1,5,7),true,(181049/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 51, 484, 487, 423, 479],⟨areaIndex (3,5,7),false,(625777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[8, 52, 485, 488, 454, 30, 11],⟨areaIndex (5,7,9),false,(571029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[456, 22, 482, 486, 17, 44],⟨areaIndex (2,5,7),true,(79569/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(79569/500000)⟩, ⟨areaIndex (5,7,9),false,(571029/1000000)⟩, ⟨areaIndex (3,5,7),false,(625777/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(181049/500000)⟩, ⟨areaIndex (3,7,8),true,(182571/1000000)⟩, ⟨areaIndex (2,8,9),true,(360631/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(102157/1000000)⟩, ⟨areaIndex (7,8,9),true,(79157/500000)⟩, ⟨areaIndex (4,7,8),true,(13339/125000)⟩,
   ⟨areaIndex (2,8,9),false,(298323/500000)⟩, ⟨areaIndex (2,3,4),false,(630641/1000000)⟩, ⟨areaIndex (2,4,5),false,(119837/200000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[457, 23, 483, 487, 11, 14],⟨areaIndex (4,5,7),false,(93089/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[457, 39, 484, 1, 42, 483, 481],⟨areaIndex (3,4,7),true,(13479/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[458, 473, 7, 35, 43, 484, 482],⟨areaIndex (3,4,8),true,(6309/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[459, 474, 8, 36, 49, 35],⟨areaIndex (3,5,8),true,(47869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[13, 11, 487, 10, 39, 507, 24],⟨areaIndex (0,5,7),true,(7307/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 478, 9, 1, 502, 8],⟨areaIndex (1,5,8),true,(145593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 479, 14, 481, 27, 41, 34],⟨areaIndex (0,2,8),true,(98789/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[8, 14, 478, 480, 7, 52],⟨areaIndex (2,5,8),true,(17531/125000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 481],⟨areaIndex (2,3,5),true,(702007/1000000)⟩⟩, .regular ⟨.polynomial 32,[15, 482],⟨areaIndex (2,5,9),true,(702007/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[515, 514, 7],⟨areaIndex (0,3,4),true,(15609/50000)⟩⟩, .regular ⟨.polynomial 35,[505, 5, 486],⟨areaIndex (1,4,5),true,(331593/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(331593/1000000)⟩, ⟨areaIndex (0,3,4),true,(15609/50000)⟩, ⟨areaIndex (2,5,9),true,(702007/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(702007/1000000)⟩, ⟨areaIndex (2,5,8),true,(17531/125000)⟩, ⟨areaIndex (0,2,8),true,(98789/500000)⟩,
   ⟨areaIndex (1,5,8),true,(145593/1000000)⟩, ⟨areaIndex (0,5,7),true,(7307/50000)⟩, ⟨areaIndex (3,5,8),true,(47869/500000)⟩,
   ⟨areaIndex (3,4,8),true,(6309/50000)⟩, ⟨areaIndex (3,4,7),true,(13479/62500)⟩, ⟨areaIndex (4,5,7),false,(93089/200000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 0,[502, 499, 10],⟨areaIndex (2,3,4),true,(6276/15625)⟩⟩, .regular ⟨.polynomial 36,[39, 5, 488],⟨areaIndex (2,4,5),true,(369379/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[489, 22, 487],⟨areaIndex (4,5,7),true,(36589/125000)⟩⟩, .regular ⟨.polynomial 38,[488, 486, 22],⟨areaIndex (5,7,9),true,(172157/500000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 499, 503, 6, 473],⟨areaIndex (2,5,7),true,(79571/500000)⟩⟩, .regular ⟨.polynomial 40,[514, 495, 46, 49, 19],⟨areaIndex (1,3,9),true,(116097/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[529, 8, 38, 30, 479],⟨areaIndex (0,2,5),true,(40879/250000)⟩⟩, .regular ⟨.polynomial 41,[10, 490, 11, 51, 475],⟨areaIndex (3,5,8),true,(95741/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 491, 10, 493, 21],⟨areaIndex (2,5,8),true,(561/4000)⟩⟩, .regular ⟨.polynomial 12,[510, 34, 11, 501, 478],⟨areaIndex (3,5,9),true,(123477/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 15, 12, 527, 511, 525, 448],⟨areaIndex (0,8,9),true,(54207/500000)⟩⟩, .regular ⟨.polynomial 15,[521, 2, 20, 35, 517, 14, 34],⟨areaIndex (1,3,8),true,(51703/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(51703/200000)⟩, ⟨areaIndex (0,8,9),true,(54207/500000)⟩, ⟨areaIndex (3,5,9),true,(123477/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(561/4000)⟩, ⟨areaIndex (3,5,8),true,(95741/1000000)⟩, ⟨areaIndex (0,2,5),true,(40879/250000)⟩,
   ⟨areaIndex (1,3,9),true,(116097/1000000)⟩, ⟨areaIndex (2,5,7),true,(79571/500000)⟩, ⟨areaIndex (5,7,9),true,(172157/500000)⟩,
   ⟨areaIndex (4,5,7),true,(36589/125000)⟩, ⟨areaIndex (2,4,5),true,(369379/1000000)⟩, ⟨areaIndex (2,3,4),true,(6276/15625)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 16,[502, 36, 516, 15, 6, 7, 480],⟨areaIndex (1,3,7),true,(131287/1000000)⟩⟩, .regular ⟨.polynomial 53,[52, 512, 14, 525, 47, 515, 40],⟨areaIndex (0,2,7),true,(8269/62500)⟩⟩,
   .regular ⟨.polynomial 43,[45, 501, 17, 520, 38, 23, 489],⟨areaIndex (2,4,8),true,(68091/500000)⟩⟩, .regular ⟨.polynomial 44,[5, 0, 17, 24, 516, 502, 453],⟨areaIndex (4,8,9),true,(125737/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[50, 501, 522, 23, 532, 31, 27],⟨areaIndex (0,1,8),true,(173203/1000000)⟩⟩, .regular ⟨.polynomial 20,[16, 13, 511, 512, 15, 507, 455],⟨areaIndex (4,7,9),true,(199889/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 534, 524],⟨areaIndex (0,1,4),true,(359203/1000000)⟩⟩, .regular ⟨.polynomial 56,[24, 535, 4],⟨areaIndex (0,2,4),true,(10669/25000)⟩⟩,
   .regular ⟨.polynomial 47,[535, 9, 503],⟨areaIndex (0,5,9),true,(147207/500000)⟩⟩, .regular ⟨.polynomial 22,[533, 8, 523],⟨areaIndex (1,2,3),true,(317287/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 13, 509],⟨areaIndex (2,4,5),true,(46179/125000)⟩⟩, .regular ⟨.polynomial 49,[522, 518, 5],⟨areaIndex (2,4,9),true,(385889/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(385889/1000000)⟩, ⟨areaIndex (2,4,5),true,(46179/125000)⟩, ⟨areaIndex (1,2,3),true,(317287/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(147207/500000)⟩, ⟨areaIndex (0,2,4),true,(10669/25000)⟩, ⟨areaIndex (0,1,4),true,(359203/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(199889/1000000)⟩, ⟨areaIndex (0,1,8),true,(173203/1000000)⟩, ⟨areaIndex (4,8,9),true,(125737/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(68091/500000)⟩, ⟨areaIndex (0,2,7),true,(8269/62500)⟩, ⟨areaIndex (1,3,7),true,(131287/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 50,[16, 40, 509],⟨areaIndex (3,5,7),true,(23207/62500)⟩⟩, .regular ⟨.polynomial 26,[27],⟨areaIndex (4,5,9),false,(297993/1000000)⟩⟩,
   .support 27 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [23, 39] ⟨areaIndex (4,5,9),true,(64661/500000)⟩, .regular ⟨.polynomial 28,[5],⟨areaIndex (1,2,5),true,(317287/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[27],⟨areaIndex (2,4,5),false,(9349/15625)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (2,3,4),false,(78821/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[511, 15, 546, 35, 510, 499],⟨areaIndex (2,8,9),false,(596537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[507, 526, 535, 543, 537, 16, 15],⟨areaIndex (4,7,8),true,(13343/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[507, 24, 38, 20, 536, 522, 28],⟨areaIndex (7,8,9),true,(158621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[507, 520, 39, 539, 545, 532, 28],⟨areaIndex (2,7,8),true,(102159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[508, 521, 40, 540, 545, 10, 36],⟨areaIndex (2,8,9),true,(90189/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[509, 522, 41, 541, 22, 45, 10],⟨areaIndex (3,7,8),true,(182821/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(182821/1000000)⟩, ⟨areaIndex (2,8,9),true,(90189/250000)⟩, ⟨areaIndex (2,7,8),true,(102159/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(158621/1000000)⟩, ⟨areaIndex (4,7,8),true,(13343/125000)⟩, ⟨areaIndex (2,8,9),false,(596537/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(78821/125000)⟩, ⟨areaIndex (2,4,5),false,(9349/15625)⟩, ⟨areaIndex (1,2,5),true,(317287/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(64661/500000)⟩, ⟨areaIndex (4,5,9),false,(297993/1000000)⟩, ⟨areaIndex (3,5,7),true,(23207/62500)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 46, 535, 538, 8, 545, 36],⟨areaIndex (1,5,7),true,(5658/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 47, 536, 539, 475, 531],⟨areaIndex (3,5,7),false,(125149/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[8, 48, 537, 540, 506, 28, 11],⟨areaIndex (5,7,9),false,(570987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[508, 21, 534, 538, 16, 41],⟨areaIndex (2,5,7),true,(3183/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[509, 22, 535, 539, 11, 14],⟨areaIndex (4,5,7),false,(29053/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[509, 37, 536, 1, 40, 535, 533],⟨areaIndex (3,4,7),true,(108091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[510, 525, 7, 33, 41, 536, 534],⟨areaIndex (3,4,8),true,(126271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[511, 526, 8, 34, 46, 33],⟨areaIndex (3,5,8),true,(1496/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[13, 11, 539, 10, 37, 559, 23],⟨areaIndex (0,5,7),true,(146243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 530, 9, 1, 554, 8],⟨areaIndex (1,5,8),true,(72803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 531, 14, 533, 26, 39, 32],⟨areaIndex (0,2,8),true,(198381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[8, 14, 530, 532, 7, 49],⟨areaIndex (2,5,8),true,(140261/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(140261/1000000)⟩, ⟨areaIndex (0,2,8),true,(198381/1000000)⟩, ⟨areaIndex (1,5,8),true,(72803/500000)⟩,
   ⟨areaIndex (0,5,7),true,(146243/1000000)⟩, ⟨areaIndex (3,5,8),true,(1496/15625)⟩, ⟨areaIndex (3,4,8),true,(126271/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(108091/500000)⟩, ⟨areaIndex (4,5,7),false,(29053/62500)⟩, ⟨areaIndex (2,5,7),true,(3183/20000)⟩,
   ⟨areaIndex (5,7,9),false,(570987/1000000)⟩, ⟨areaIndex (3,5,7),false,(125149/200000)⟩, ⟨areaIndex (1,5,7),true,(5658/15625)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 31,[14, 533],⟨areaIndex (2,3,5),true,(702009/1000000)⟩⟩, .regular ⟨.polynomial 32,[15, 534],⟨areaIndex (2,5,9),true,(702009/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[552, 549, 8],⟨areaIndex (2,3,4),true,(201091/500000)⟩⟩, .regular ⟨.polynomial 36,[36, 3, 538],⟨areaIndex (2,4,5),true,(369443/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[537, 535, 19],⟨areaIndex (5,7,9),true,(344621/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 548, 552, 3, 522],⟨areaIndex (2,5,7),true,(9947/62500)⟩⟩,
   .regular ⟨.polynomial 41,[5, 537, 6, 44, 522],⟨areaIndex (3,5,8),true,(19149/200000)⟩⟩, .regular ⟨.polynomial 11,[1, 538, 5, 540, 16],⟨areaIndex (2,5,8),true,(70131/500000)⟩⟩,
   .regular ⟨.polynomial 12,[557, 29, 6, 548, 525],⟨areaIndex (3,5,9),true,(30871/250000)⟩⟩, .regular ⟨.polynomial 58,[0, 10, 7, 574, 558, 572, 495],⟨areaIndex (0,8,9),true,(4341/40000)⟩⟩,
   .regular ⟨.polynomial 15,[568, 2, 15, 30, 564, 9, 29],⟨areaIndex (1,3,8),true,(12947/50000)⟩⟩, .regular ⟨.polynomial 45,[40, 544, 565, 14, 575, 22, 18],⟨areaIndex (0,1,8),true,(2712/15625)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(2712/15625)⟩, ⟨areaIndex (1,3,8),true,(12947/50000)⟩, ⟨areaIndex (0,8,9),true,(4341/40000)⟩,
   ⟨areaIndex (3,5,9),true,(30871/250000)⟩, ⟨areaIndex (2,5,8),true,(70131/500000)⟩, ⟨areaIndex (3,5,8),true,(19149/200000)⟩,
   ⟨areaIndex (2,5,7),true,(9947/62500)⟩, ⟨areaIndex (5,7,9),true,(344621/1000000)⟩, ⟨areaIndex (2,4,5),true,(369443/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(201091/500000)⟩, ⟨areaIndex (2,5,9),true,(702009/1000000)⟩, ⟨areaIndex (2,3,5),true,(702009/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 46,[0, 576, 566],⟨areaIndex (0,1,4),true,(22473/62500)⟩⟩, .regular ⟨.polynomial 47,[576, 3, 544],⟨areaIndex (0,5,9),true,(11781/40000)⟩⟩,
   .regular ⟨.polynomial 51,[1],⟨areaIndex (1,3,4),false,(40027/62500)⟩⟩, .regular ⟨.polynomial 30,[12],⟨areaIndex (2,4,5),false,(298909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[540, 559, 568, 576, 4, 17, 6],⟨areaIndex (0,7,8),true,(136567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[540, 10, 19, 6, 569, 555, 12],⟨areaIndex (7,8,9),true,(158809/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(158809/1000000)⟩, ⟨areaIndex (0,7,8),true,(136567/1000000)⟩, ⟨areaIndex (2,4,5),false,(298909/500000)⟩,
   ⟨areaIndex (1,3,4),false,(40027/62500)⟩, ⟨areaIndex (0,5,9),true,(11781/40000)⟩, ⟨areaIndex (0,1,4),true,(22473/62500)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(11781/40000)⟩, ⟨areaIndex (0,7,8),true,(136567/1000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,3,4),false,(40027/62500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(201091/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(298909/500000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(702009/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(344621/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),true,(158809/1000000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hsub : exported.all (state44.contains) = true := by decide +kernel
  intro e he
  exact hb45 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppppStage1
