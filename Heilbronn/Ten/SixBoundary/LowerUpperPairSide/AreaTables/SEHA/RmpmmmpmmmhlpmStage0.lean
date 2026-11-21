module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmmHLpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhlpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((59991/500000),(49389/250000)), ((21139/200000),(361109/1000000)), ((626163/1000000),(880681/1000000)), ((766487/1000000),(14052/15625)), ((25139/62500),(333619/500000)), ((461213/500000),(1)), ((105679/1000000),(390509/1000000)), ((199371/500000),(774403/1000000)), ((39431/50000),(86477/100000)), ((27007/62500),(164837/250000)), ((166089/500000),(150757/250000)), ((431803/1000000),(380831/500000)), ((159347/200000),(1)), ((59991/500000),(112931/500000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) false,
   Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (0,6,7) false,
   Bracket.fact (1,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (4,8,9) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,7,9) false, Bracket.fact (6,7,9) false,
   Bracket.fact (5,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (0,6,8) false, Bracket.fact (1,6,8) false,
   Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(6120047433/12500000000)⟩, ⟨areaIndex (3,7,9),false,(4118453937/25000000000)⟩, ⟨areaIndex (3,5,9),false,(2499403419/3125000000)⟩,
   ⟨areaIndex (3,4,9),false,(15198044643/31250000000)⟩, ⟨areaIndex (1,5,7),false,(41438239343/50000000000)⟩, ⟨areaIndex (1,4,5),false,(333619/500000)⟩,
   ⟨areaIndex (1,3,9),false,(69697302453/100000000000)⟩, ⟨areaIndex (1,3,5),false,(3091748353/3125000000)⟩, ⟨areaIndex (1,3,4),false,(667019376377/1000000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387493/500000)⟩, ⟨areaIndex (1,2,4),false,(387493/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,7,9),false,(269683/500000)⟩, ⟨areaIndex (0,5,8),false,(66334436813/125000000000)⟩, ⟨areaIndex (0,5,7),false,(38050658293/50000000000)⟩,
   ⟨areaIndex (0,4,5),false,(146795362571/250000000000)⟩, ⟨areaIndex (0,3,5),false,(440009/500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(25139/62500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(785093485541/1000000000000)⟩,
   ⟨areaIndex (1,5,9),true,(222579664357/500000000000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(189610529677/500000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(866115023649/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(5680947167/15625000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(26422040517/250000000000)⟩, ⟨areaIndex (0,5,9),true,(11550585989/20000000000)⟩,
   ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(77556047689/125000000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(41774381783/125000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(12761078519/100000000000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(70636571239/500000000000)⟩, ⟨areaIndex (0,1,3),true,(7532573839/40000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (6120047433/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (4118453937/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (2499403419/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (15198044643/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (41438239343/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (333619/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (69697302453/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (3091748353/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (667019376377/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387493/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387493/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,7,9) false false
      [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12])] (269683/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (66334436813/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (38050658293/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (146795362571/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (440009/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (25139/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (785093485541/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (222579664357/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (189610529677/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (866115023649/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (5680947167/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,6) true true
      [((-1),[2, 7]), ((1),[1, 7])] (26422040517/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (11550585989/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (77556047689/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (41774381783/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (12761078519/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (70636571239/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (7532573839/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,5) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,6,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,1,2,3,6⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,4,6⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 1 5 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 6 1 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 3 5 2 4 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 7 0 1 3 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 9 0 3 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,5,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,5,8) 6

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,2,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,4,7) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,5,8) 6

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,3,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,4,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (5,7,9) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨5,1,4,7,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 1 5 0 3 4 6

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 5 7 0 1 4 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,3,4,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (3,8,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 0 6 1 2 3 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[46, 39, 30],⟨areaIndex (1,2,5),true,(36461/125000)⟩⟩, .regular ⟨.polynomial 1,[3, 25, 20],⟨areaIndex (3,5,7),false,(42781/100000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 35, 47, 37, 13],⟨areaIndex (2,5,9),true,(72147/500000)⟩⟩, .regular ⟨.polynomial 3,[46, 37, 45, 38, 14],⟨areaIndex (3,5,7),true,(221271/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 24, 53, 25, 17],⟨areaIndex (5,6,7),true,(431/3125)⟩⟩, .regular ⟨.polynomial 5,[48, 35, 44, 40, 14],⟨areaIndex (3,5,6),true,(49537/250000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 36, 45, 38, 15],⟨areaIndex (4,5,6),true,(3751/40000)⟩⟩, .regular ⟨.polynomial 7,[50, 27, 44, 3, 11],⟨areaIndex (3,5,8),true,(171681/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 27, 5, 4, 10],⟨areaIndex (2,5,7),true,(156893/500000)⟩⟩, .regular ⟨.polynomial 9,[44, 27, 6, 1, 11],⟨areaIndex (2,5,8),true,(122261/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 28, 36, 30, 10],⟨areaIndex (3,5,8),true,(34771/200000)⟩⟩, .regular ⟨.polynomial 11,[68, 7, 60, 53, 15],⟨areaIndex (0,3,7),true,(27987/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(27987/250000)⟩, ⟨areaIndex (3,5,8),true,(34771/200000)⟩, ⟨areaIndex (2,5,8),true,(122261/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(156893/500000)⟩, ⟨areaIndex (3,5,8),true,(171681/1000000)⟩, ⟨areaIndex (4,5,6),true,(3751/40000)⟩,
   ⟨areaIndex (3,5,6),true,(49537/250000)⟩, ⟨areaIndex (5,6,7),true,(431/3125)⟩, ⟨areaIndex (3,5,7),true,(221271/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(72147/500000)⟩, ⟨areaIndex (3,5,7),false,(42781/100000)⟩, ⟨areaIndex (1,2,5),true,(36461/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 3, 50, 46, 10],⟨areaIndex (1,2,7),true,(109539/500000)⟩⟩, .regular ⟨.polynomial 13,[47, 30, 42, 38, 14],⟨areaIndex (2,7,8),true,(52501/500000)⟩⟩,
   .regular ⟨.polynomial 14,[69, 36, 65, 43, 26],⟨areaIndex (2,4,9),true,(15377/125000)⟩⟩, .regular ⟨.polynomial 15,[60, 41, 51, 48, 21],⟨areaIndex (2,5,9),true,(76001/500000)⟩⟩,
   .regular ⟨.polynomial 16,[54, 69, 36, 77, 53, 4, 32],⟨areaIndex (1,7,8),true,(64367/500000)⟩⟩, .regular ⟨.polynomial 17,[61, 67, 45, 75, 60, 69, 22],⟨areaIndex (0,3,6),true,(92179/500000)⟩⟩,
   .regular ⟨.polynomial 18,[40, 53, 47, 46, 3, 14, 20],⟨areaIndex (2,4,7),true,(27227/200000)⟩⟩, .regular ⟨.polynomial 19,[80, 39, 72, 57, 75, 15, 33],⟨areaIndex (1,3,8),true,(8429/62500)⟩⟩,
   .regular ⟨.polynomial 20,[8, 38, 45, 67, 73, 39, 22],⟨areaIndex (0,7,8),true,(28153/250000)⟩⟩, .regular ⟨.polynomial 21,[8, 63, 55],⟨areaIndex (1,2,3),true,(202539/500000)⟩⟩,
   .regular ⟨.polynomial 22,[62, 5, 45],⟨areaIndex (1,4,7),true,(157367/500000)⟩⟩, .regular ⟨.polynomial 23,[57, 4, 50],⟨areaIndex (2,3,4),true,(64427/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(64427/200000)⟩, ⟨areaIndex (1,4,7),true,(157367/500000)⟩, ⟨areaIndex (1,2,3),true,(202539/500000)⟩,
   ⟨areaIndex (0,7,8),true,(28153/250000)⟩, ⟨areaIndex (1,3,8),true,(8429/62500)⟩, ⟨areaIndex (2,4,7),true,(27227/200000)⟩,
   ⟨areaIndex (0,3,6),true,(92179/500000)⟩, ⟨areaIndex (1,7,8),true,(64367/500000)⟩, ⟨areaIndex (2,5,9),true,(76001/500000)⟩,
   ⟨areaIndex (2,4,9),true,(15377/125000)⟩, ⟨areaIndex (2,7,8),true,(52501/500000)⟩, ⟨areaIndex (1,2,7),true,(109539/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[58, 10, 49],⟨areaIndex (2,3,8),true,(145501/500000)⟩⟩, .regular ⟨.polynomial 25,[15, 11, 45],⟨areaIndex (2,5,7),true,(320263/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(202539/500000)⟩⟩, .regular ⟨.polynomial 27,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,5),false,(135573/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[45, 23, 79, 11, 91, 7, 2],⟨areaIndex (1,2,6),true,(95679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[46, 19, 78, 83, 87, 72, 68],⟨areaIndex (1,7,8),true,(163351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[46, 24, 81, 83, 88, 8, 69],⟨areaIndex (1,6,7),true,(123477/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[47, 25, 82, 84, 88, 72, 69],⟨areaIndex (1,6,8),true,(122459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[47, 53, 12, 81, 87, 61, 60],⟨areaIndex (3,4,8),true,(4899/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[45, 68, 76, 21, 43, 41],⟨areaIndex (1,5,7),false,(828053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[46, 69, 77, 22, 76, 67, 63],⟨areaIndex (4,5,7),true,(172793/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(172793/1000000)⟩, ⟨areaIndex (1,5,7),false,(828053/1000000)⟩, ⟨areaIndex (3,4,8),true,(4899/40000)⟩,
   ⟨areaIndex (1,6,8),true,(122459/1000000)⟩, ⟨areaIndex (1,6,7),true,(123477/500000)⟩, ⟨areaIndex (1,7,8),true,(163351/1000000)⟩,
   ⟨areaIndex (1,2,6),true,(95679/500000)⟩, ⟨areaIndex (2,4,5),false,(135573/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(202539/500000)⟩, ⟨areaIndex (2,5,7),true,(320263/1000000)⟩, ⟨areaIndex (2,3,8),true,(145501/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[45, 66, 75, 6, 80, 12, 64],⟨areaIndex (3,4,6),true,(76483/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[45, 3, 77, 17, 95, 19, 89],⟨areaIndex (0,6,8),true,(105737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[3, 33, 6, 77, 97, 87],⟨areaIndex (0,5,6),true,(46717/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[4, 59, 8, 76, 84, 23, 68],⟨areaIndex (2,8,9),true,(104639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,5, false⟩,[5, 60, 9, 77, 81, 4],⟨areaIndex (4,5,8),true,(10081/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[13, 37, 15, 75, 13],⟨areaIndex (2,5,7),false,(592729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[14, 38, 16, 76, 75, 68],⟨areaIndex (3,7,9),true,(11731/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 32, 33, 18, 105, 104, 102],⟨areaIndex (0,1,8),true,(13231/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[15, 3, 34, 75, 73, 66, 63],⟨areaIndex (7,8,9),true,(59259/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 65, 31, 35, 21, 73, 72],⟨areaIndex (3,4,8),true,(128951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[49, 68, 3, 73, 21, 77, 6],⟨areaIndex (2,7,8),true,(4159/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[49, 66, 4, 43, 25, 20, 92],⟨areaIndex (1,2,7),true,(238481/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(238481/1000000)⟩, ⟨areaIndex (2,7,8),true,(4159/31250)⟩, ⟨areaIndex (3,4,8),true,(128951/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(59259/500000)⟩, ⟨areaIndex (0,1,8),true,(13231/125000)⟩, ⟨areaIndex (3,7,9),true,(11731/125000)⟩,
   ⟨areaIndex (2,5,7),false,(592729/1000000)⟩, ⟨areaIndex (4,5,8),true,(10081/100000)⟩, ⟨areaIndex (2,8,9),true,(104639/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(46717/500000)⟩, ⟨areaIndex (0,6,8),true,(105737/1000000)⟩, ⟨areaIndex (3,4,6),true,(76483/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[9, 10, 69],⟨areaIndex (0,5,8),true,(292171/1000000)⟩⟩, .regular ⟨.polynomial 30,[1, 91, 83],⟨areaIndex (1,2,3),true,(424481/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[90, 19, 73],⟨areaIndex (1,4,7),true,(349351/1000000)⟩⟩, .regular ⟨.polynomial 32,[90, 18, 72],⟨areaIndex (1,5,8),true,(308459/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[86, 5, 77],⟨areaIndex (2,3,8),true,(19943/62500)⟩⟩, .regular ⟨.polynomial 34,[80, 10, 75],⟨areaIndex (3,4,9),true,(34981/125000)⟩⟩,
   .regular ⟨.polynomial 35,[74, 72, 9],⟨areaIndex (5,7,9),true,(152259/500000)⟩⟩, .regular ⟨.polynomial 2,[28, 88, 100, 90, 66],⟨areaIndex (2,5,9),true,(159489/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[17, 76, 105, 77, 69],⟨areaIndex (5,6,7),true,(34499/250000)⟩⟩, .regular ⟨.polynomial 7,[100, 77, 5, 53, 22],⟨areaIndex (3,5,8),true,(1797/10000)⟩⟩,
   .regular ⟨.polynomial 36,[99, 78, 6, 22, 23],⟨areaIndex (4,5,8),true,(53479/500000)⟩⟩, .regular ⟨.polynomial 9,[94, 77, 3, 1, 61],⟨areaIndex (2,5,8),true,(63561/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(63561/500000)⟩, ⟨areaIndex (4,5,8),true,(53479/500000)⟩, ⟨areaIndex (3,5,8),true,(1797/10000)⟩,
   ⟨areaIndex (5,6,7),true,(34499/250000)⟩, ⟨areaIndex (2,5,9),true,(159489/1000000)⟩, ⟨areaIndex (5,7,9),true,(152259/500000)⟩,
   ⟨areaIndex (3,4,9),true,(34981/125000)⟩, ⟨areaIndex (2,3,8),true,(19943/62500)⟩, ⟨areaIndex (1,5,8),true,(308459/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(349351/1000000)⟩, ⟨areaIndex (1,2,3),true,(424481/1000000)⟩, ⟨areaIndex (0,5,8),true,(292171/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[114, 99, 23, 119, 112, 103, 65],⟨areaIndex (0,3,6),true,(9431/50000)⟩⟩, .regular ⟨.polynomial 19,[122, 81, 114, 99, 17, 57, 75],⟨areaIndex (1,3,8),true,(138599/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[122, 82, 102, 111, 18, 26, 27],⟨areaIndex (0,4,8),true,(57949/500000)⟩⟩, .regular ⟨.polynomial 39,[116, 0, 17],⟨areaIndex (0,3,4),true,(337849/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 17, 84],⟨areaIndex (2,5,7),true,(35321/100000)⟩⟩, .regular ⟨.polynomial 26,[15],⟨areaIndex (1,2,5),true,(424481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[82, 8, 17, 119, 123, 108, 104],⟨areaIndex (1,7,8),true,(163581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,7, false⟩,[82, 60, 28, 119, 124, 16, 105],⟨areaIndex (1,6,7),true,(252601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[83, 61, 29, 120, 24, 108, 16],⟨areaIndex (1,6,8),true,(129177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[77, 23, 109, 7, 127, 8, 121],⟨areaIndex (0,6,8),true,(106331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,0,5, true⟩,[35, 13, 2, 109, 129, 119],⟨areaIndex (0,5,6),true,(46721/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[36, 91, 4, 19, 116, 15, 100],⟨areaIndex (2,8,9),true,(53067/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(53067/500000)⟩, ⟨areaIndex (0,5,6),true,(46721/500000)⟩, ⟨areaIndex (0,6,8),true,(106331/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(129177/1000000)⟩, ⟨areaIndex (1,6,7),true,(252601/1000000)⟩, ⟨areaIndex (1,7,8),true,(163581/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(424481/1000000)⟩, ⟨areaIndex (2,5,7),true,(35321/100000)⟩, ⟨areaIndex (0,3,4),true,(337849/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(57949/500000)⟩, ⟨areaIndex (1,3,8),true,(138599/1000000)⟩, ⟨areaIndex (0,3,6),true,(9431/50000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[44, 68, 7, 106, 134, 133, 131],⟨areaIndex (0,1,7),true,(130117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[45, 15, 13, 20, 135, 134, 132],⟨areaIndex (0,1,8),true,(53179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[45, 15, 14, 105, 103, 96, 19],⟨areaIndex (7,8,9),true,(122019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[78, 97, 32, 102, 22, 106, 3],⟨areaIndex (2,7,8),true,(27749/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[78, 21, 33, 72, 26, 10, 121],⟨areaIndex (1,2,7),true,(129051/500000)⟩⟩, .regular ⟨.polynomial 29,[6, 7, 98],⟨areaIndex (0,5,8),true,(292773/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 120, 112],⟨areaIndex (1,2,3),true,(222051/500000)⟩⟩, .regular ⟨.polynomial 32,[118, 10, 100],⟨areaIndex (1,5,8),true,(315177/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[114, 4, 105],⟨areaIndex (2,3,8),true,(64949/200000)⟩⟩, .regular ⟨.polynomial 35,[101, 99, 6],⟨areaIndex (5,7,9),true,(308019/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[16, 115, 127, 117, 93],⟨areaIndex (2,5,9),true,(162089/1000000)⟩⟩, .regular ⟨.polynomial 7,[126, 103, 3, 79, 48],⟨areaIndex (3,5,8),true,(36299/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(36299/200000)⟩, ⟨areaIndex (2,5,9),true,(162089/1000000)⟩, ⟨areaIndex (5,7,9),true,(308019/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(64949/200000)⟩, ⟨areaIndex (1,5,8),true,(315177/1000000)⟩, ⟨areaIndex (1,2,3),true,(222051/500000)⟩,
   ⟨areaIndex (0,5,8),true,(292773/1000000)⟩, ⟨areaIndex (1,2,7),true,(129051/500000)⟩, ⟨areaIndex (2,7,8),true,(27749/200000)⟩,
   ⟨areaIndex (7,8,9),true,(122019/1000000)⟩, ⟨areaIndex (0,1,8),true,(53179/500000)⟩, ⟨areaIndex (0,1,7),true,(130117/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 36,[125, 104, 4, 48, 49],⟨areaIndex (4,5,8),true,(2709/25000)⟩⟩, .regular ⟨.polynomial 9,[120, 103, 2, 1, 87],⟨areaIndex (2,5,8),true,(12807/100000)⟩⟩,
   .regular ⟨.polynomial 37,[22, 125, 49, 145, 138, 129, 91],⟨areaIndex (0,3,6),true,(189129/1000000)⟩⟩, .regular ⟨.polynomial 19,[148, 107, 140, 125, 13, 83, 101],⟨areaIndex (1,3,8),true,(34687/250000)⟩⟩,
   .regular ⟨.polynomial 38,[148, 108, 128, 137, 14, 52, 53],⟨areaIndex (0,4,8),true,(23201/200000)⟩⟩, .regular ⟨.polynomial 25,[3, 13, 109],⟨areaIndex (2,5,7),true,(71963/200000)⟩⟩,
   .regular ⟨.polynomial 26,[11],⟨areaIndex (1,2,5),true,(222051/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[107, 7, 13, 144, 18, 133, 129],⟨areaIndex (1,7,8),true,(20521/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[107, 85, 21, 144, 18, 132, 12],⟨areaIndex (1,6,8),true,(65161/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[101, 47, 133, 5, 151, 6, 145],⟨areaIndex (0,6,8),true,(53201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[59, 114, 2, 14, 139, 11, 123],⟨areaIndex (2,8,9),true,(106697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[67, 91, 5, 129, 157, 156, 154],⟨areaIndex (0,1,7),true,(32703/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(32703/250000)⟩, ⟨areaIndex (2,8,9),true,(106697/1000000)⟩, ⟨areaIndex (0,6,8),true,(53201/500000)⟩,
   ⟨areaIndex (1,6,8),true,(65161/500000)⟩, ⟨areaIndex (1,7,8),true,(20521/125000)⟩, ⟨areaIndex (1,2,5),true,(222051/500000)⟩,
   ⟨areaIndex (2,5,7),true,(71963/200000)⟩, ⟨areaIndex (0,4,8),true,(23201/200000)⟩, ⟨areaIndex (1,3,8),true,(34687/250000)⟩,
   ⟨areaIndex (0,3,6),true,(189129/1000000)⟩, ⟨areaIndex (2,5,8),true,(12807/100000)⟩, ⟨areaIndex (4,5,8),true,(2709/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,5,9, true⟩,[68, 92, 6, 130, 13, 98],⟨areaIndex (5,7,9),false,(483137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[69, 13, 11, 16, 159, 158, 156],⟨areaIndex (0,1,8),true,(53229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[69, 13, 12, 129, 127, 120, 16],⟨areaIndex (7,8,9),true,(122499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[102, 121, 56, 126, 18, 130, 4],⟨areaIndex (2,7,8),true,(69967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[102, 18, 57, 96, 21, 9, 145],⟨areaIndex (1,2,7),true,(67353/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[4, 2, 119, 121, 129, 128, 47],⟨areaIndex (3,4,8),true,(64483/500000)⟩⟩,
   .regular ⟨.polynomial 40,[155, 13, 0],⟨areaIndex (0,3,4),true,(337971/1000000)⟩⟩, .regular ⟨.polynomial 29,[32, 9, 124],⟨areaIndex (0,5,8),true,(73211/250000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 146, 138],⟨areaIndex (1,2,3),true,(113853/250000)⟩⟩, .regular ⟨.polynomial 32,[144, 12, 126],⟨areaIndex (1,5,8),true,(158161/500000)⟩⟩,
   .regular ⟨.polynomial 33,[140, 6, 131],⟨areaIndex (2,3,8),true,(162967/500000)⟩⟩, .regular ⟨.polynomial 35,[127, 125, 8],⟨areaIndex (5,7,9),true,(308499/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(308499/1000000)⟩, ⟨areaIndex (2,3,8),true,(162967/500000)⟩, ⟨areaIndex (1,5,8),true,(158161/500000)⟩,
   ⟨areaIndex (1,2,3),true,(113853/250000)⟩, ⟨areaIndex (0,5,8),true,(73211/250000)⟩, ⟨areaIndex (0,3,4),true,(337971/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(64483/500000)⟩, ⟨areaIndex (1,2,7),true,(67353/250000)⟩, ⟨areaIndex (2,7,8),true,(69967/500000)⟩,
   ⟨areaIndex (7,8,9),true,(122499/1000000)⟩, ⟨areaIndex (0,1,8),true,(53229/500000)⟩, ⟨areaIndex (5,7,9),false,(483137/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 2,[17, 141, 153, 143, 119],⟨areaIndex (2,5,9),true,(164719/1000000)⟩⟩, .regular ⟨.polynomial 7,[152, 129, 3, 105, 74],⟨areaIndex (3,5,8),true,(181801/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[151, 130, 4, 74, 75],⟨areaIndex (4,5,8),true,(108599/1000000)⟩⟩, .regular ⟨.polynomial 9,[146, 129, 2, 1, 113],⟨areaIndex (2,5,8),true,(12873/100000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 151, 75, 171, 164, 155, 117],⟨areaIndex (0,3,6),true,(94573/500000)⟩⟩, .regular ⟨.polynomial 19,[174, 133, 166, 151, 15, 109, 127],⟨areaIndex (1,3,8),true,(138777/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[174, 134, 154, 163, 16, 78, 79],⟨areaIndex (0,4,8),true,(4641/40000)⟩⟩, .regular ⟨.polynomial 25,[3, 15, 135],⟨areaIndex (2,5,7),true,(5651/15625)⟩⟩,
   .regular ⟨.polynomial 26,[11],⟨areaIndex (1,2,5),true,(113853/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[133, 7, 13, 170, 21, 159, 155],⟨areaIndex (1,7,8),true,(41081/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[133, 111, 47, 170, 20, 158, 12],⟨areaIndex (1,6,8),true,(130519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[127, 17, 159, 5, 177, 6, 171],⟨areaIndex (0,6,8),true,(21281/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(21281/200000)⟩, ⟨areaIndex (1,6,8),true,(130519/1000000)⟩, ⟨areaIndex (1,7,8),true,(41081/250000)⟩,
   ⟨areaIndex (1,2,5),true,(113853/250000)⟩, ⟨areaIndex (2,5,7),true,(5651/15625)⟩, ⟨areaIndex (0,4,8),true,(4641/40000)⟩,
   ⟨areaIndex (1,3,8),true,(138777/1000000)⟩, ⟨areaIndex (0,3,6),true,(94573/500000)⟩, ⟨areaIndex (2,5,8),true,(12873/100000)⟩,
   ⟨areaIndex (4,5,8),true,(108599/1000000)⟩, ⟨areaIndex (3,5,8),true,(181801/1000000)⟩, ⟨areaIndex (2,5,9),true,(164719/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[85, 140, 2, 14, 165, 11, 149],⟨areaIndex (2,8,9),true,(3351/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[93, 117, 5, 155, 183, 182, 180],⟨areaIndex (0,1,7),true,(65503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, true⟩,[94, 118, 6, 156, 13, 124],⟨areaIndex (5,7,9),false,(96499/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[95, 13, 11, 16, 185, 184, 182],⟨areaIndex (0,1,8),true,(106527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[95, 13, 12, 155, 153, 146, 16],⟨areaIndex (7,8,9),true,(24513/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[128, 147, 82, 152, 18, 156, 4],⟨areaIndex (2,7,8),true,(17533/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[128, 18, 83, 122, 21, 9, 171],⟨areaIndex (1,2,7),true,(17207/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[4, 2, 145, 147, 155, 154, 73],⟨areaIndex (3,4,8),true,(64507/500000)⟩⟩,
   .regular ⟨.polynomial 40,[181, 13, 0],⟨areaIndex (0,3,4),true,(338039/1000000)⟩⟩, .regular ⟨.polynomial 29,[58, 9, 150],⟨areaIndex (0,5,8),true,(292847/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 172, 164],⟨areaIndex (1,2,3),true,(7208/15625)⟩⟩, .regular ⟨.polynomial 32,[170, 12, 152],⟨areaIndex (1,5,8),true,(316519/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(316519/1000000)⟩, ⟨areaIndex (1,2,3),true,(7208/15625)⟩, ⟨areaIndex (0,5,8),true,(292847/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(338039/1000000)⟩, ⟨areaIndex (3,4,8),true,(64507/500000)⟩, ⟨areaIndex (1,2,7),true,(17207/62500)⟩,
   ⟨areaIndex (2,7,8),true,(17533/125000)⟩, ⟨areaIndex (7,8,9),true,(24513/200000)⟩, ⟨areaIndex (0,1,8),true,(106527/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(96499/200000)⟩, ⟨areaIndex (0,1,7),true,(65503/500000)⟩, ⟨areaIndex (2,8,9),true,(3351/31250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 33,[166, 6, 157],⟨areaIndex (2,3,8),true,(40783/125000)⟩⟩, .regular ⟨.polynomial 41,[158, 90, 8],⟨areaIndex (3,8,9),true,(309413/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[154, 152, 9],⟨areaIndex (5,7,9),true,(61713/200000)⟩⟩, .regular ⟨.polynomial 2,[18, 168, 180, 170, 146],⟨areaIndex (2,5,9),true,(83117/500000)⟩⟩,
   .regular ⟨.polynomial 7,[179, 156, 4, 132, 101],⟨areaIndex (3,5,8),true,(90927/500000)⟩⟩, .regular ⟨.polynomial 36,[178, 157, 5, 101, 102],⟨areaIndex (4,5,8),true,(679/6250)⟩⟩,
   .regular ⟨.polynomial 9,[173, 156, 2, 1, 140],⟨areaIndex (2,5,8),true,(25817/200000)⟩⟩, .regular ⟨.polynomial 37,[10, 178, 102, 198, 191, 182, 144],⟨areaIndex (0,3,6),true,(47289/250000)⟩⟩,
   .regular ⟨.polynomial 19,[201, 160, 193, 178, 16, 136, 154],⟨areaIndex (1,3,8),true,(138797/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 15, 161],⟨areaIndex (2,5,7),true,(362349/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[11],⟨areaIndex (1,2,5),true,(7208/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[159, 6, 13, 196, 21, 185, 181],⟨areaIndex (1,7,8),true,(164367/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(164367/1000000)⟩, ⟨areaIndex (1,2,5),true,(7208/15625)⟩, ⟨areaIndex (2,5,7),true,(362349/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(138797/1000000)⟩, ⟨areaIndex (0,3,6),true,(47289/250000)⟩, ⟨areaIndex (2,5,8),true,(25817/200000)⟩,
   ⟨areaIndex (4,5,8),true,(679/6250)⟩, ⟨areaIndex (3,5,8),true,(90927/500000)⟩, ⟨areaIndex (2,5,9),true,(83117/500000)⟩,
   ⟨areaIndex (5,7,9),true,(61713/200000)⟩, ⟨areaIndex (3,8,9),true,(309413/1000000)⟩, ⟨areaIndex (2,3,8),true,(40783/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[159, 137, 73, 196, 20, 184, 12],⟨areaIndex (1,6,8),true,(65281/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[153, 17, 185, 4, 203, 5, 197],⟨areaIndex (0,6,8),true,(53203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[111, 166, 2, 14, 191, 10, 175],⟨areaIndex (2,8,9),true,(6721/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[119, 143, 5, 181, 209, 208, 206],⟨areaIndex (0,1,7),true,(65539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[120, 11, 9, 15, 210, 209, 207],⟨areaIndex (0,1,8),true,(21313/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[120, 11, 10, 180, 178, 171, 14],⟨areaIndex (7,8,9),true,(61287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[153, 172, 107, 177, 17, 181, 3],⟨areaIndex (2,7,8),true,(28077/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[153, 16, 108, 147, 20, 8, 196],⟨areaIndex (1,2,7),true,(278311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[154, 170, 18, 15, 21, 9, 197],⟨areaIndex (1,2,8),true,(278311/1000000)⟩⟩, .regular ⟨.polynomial 29,[82, 7, 174],⟨areaIndex (0,5,8),true,(18303/62500)⟩⟩,
   .regular ⟨.polynomial 30,[2, 196, 188],⟨areaIndex (1,2,3),true,(464311/1000000)⟩⟩, .regular ⟨.polynomial 32,[194, 10, 176],⟨areaIndex (1,5,8),true,(158281/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(158281/500000)⟩, ⟨areaIndex (1,2,3),true,(464311/1000000)⟩, ⟨areaIndex (0,5,8),true,(18303/62500)⟩,
   ⟨areaIndex (1,2,8),true,(278311/1000000)⟩, ⟨areaIndex (1,2,7),true,(278311/1000000)⟩, ⟨areaIndex (2,7,8),true,(28077/200000)⟩,
   ⟨areaIndex (7,8,9),true,(61287/500000)⟩, ⟨areaIndex (0,1,8),true,(21313/200000)⟩, ⟨areaIndex (0,1,7),true,(65539/500000)⟩,
   ⟨areaIndex (2,8,9),true,(6721/62500)⟩, ⟨areaIndex (0,6,8),true,(53203/500000)⟩, ⟨areaIndex (1,6,8),true,(65281/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 33,[190, 5, 181],⟨areaIndex (2,3,8),true,(65277/200000)⟩⟩, .regular ⟨.polynomial 35,[177, 175, 7],⟨areaIndex (5,7,9),true,(154287/500000)⟩⟩,
   .regular ⟨.polynomial 2,[15, 191, 203, 193, 169],⟨areaIndex (2,5,9),true,(6681/40000)⟩⟩, .regular ⟨.polynomial 7,[202, 179, 3, 155, 124],⟨areaIndex (3,5,8),true,(90933/500000)⟩⟩,
   .regular ⟨.polynomial 36,[201, 180, 4, 124, 125],⟨areaIndex (4,5,8),true,(108649/1000000)⟩⟩, .regular ⟨.polynomial 9,[196, 179, 2, 1, 163],⟨areaIndex (2,5,8),true,(32317/250000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 91, 197, 220, 19, 22, 169],⟨areaIndex (0,2,6),true,(4117/20000)⟩⟩, .regular ⟨.polynomial 25,[1, 12, 183],⟨areaIndex (2,5,7),true,(362653/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (1,2,5),true,(464311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[181, 5, 11, 218, 17, 207, 203],⟨areaIndex (1,7,8),true,(82191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[181, 159, 95, 218, 17, 206, 10],⟨areaIndex (1,6,8),true,(65287/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,6, true⟩,[177, 198, 207, 14, 225, 4, 219],⟨areaIndex (0,6,8),true,(53271/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(53271/500000)⟩, ⟨areaIndex (1,6,8),true,(65287/500000)⟩, ⟨areaIndex (1,7,8),true,(82191/500000)⟩,
   ⟨areaIndex (1,2,5),true,(464311/1000000)⟩, ⟨areaIndex (2,5,7),true,(362653/1000000)⟩, ⟨areaIndex (0,2,6),true,(4117/20000)⟩,
   ⟨areaIndex (2,5,8),true,(32317/250000)⟩, ⟨areaIndex (4,5,8),true,(108649/1000000)⟩, ⟨areaIndex (3,5,8),true,(90933/500000)⟩,
   ⟨areaIndex (2,5,9),true,(6681/40000)⟩, ⟨areaIndex (5,7,9),true,(154287/500000)⟩, ⟨areaIndex (2,3,8),true,(65277/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[133, 188, 2, 12, 213, 9, 197],⟨areaIndex (2,8,9),true,(21539/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[141, 165, 5, 203, 231, 230, 228],⟨areaIndex (0,1,7),true,(13111/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[142, 10, 8, 13, 232, 231, 229],⟨areaIndex (0,1,8),true,(13323/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[142, 10, 9, 202, 200, 193, 13],⟨areaIndex (7,8,9),true,(4903/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[175, 194, 129, 199, 15, 203, 3],⟨areaIndex (2,7,8),true,(140439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[175, 15, 130, 169, 18, 8, 218],⟨areaIndex (1,2,7),true,(17489/62500)⟩⟩,
   .regular ⟨.polynomial 29,[103, 6, 195],⟨areaIndex (0,5,8),true,(36623/125000)⟩⟩, .regular ⟨.polynomial 30,[1, 217, 209],⟨areaIndex (1,2,3),true,(14557/31250)⟩⟩,
   .regular ⟨.polynomial 32,[215, 9, 197],⟨areaIndex (1,5,8),true,(158287/500000)⟩⟩, .regular ⟨.polynomial 33,[211, 4, 202],⟨areaIndex (2,3,8),true,(326439/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[203, 135, 6],⟨areaIndex (3,8,9),true,(309423/1000000)⟩⟩, .regular ⟨.polynomial 35,[199, 197, 7],⟨areaIndex (5,7,9),true,(12343/40000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(12343/40000)⟩, ⟨areaIndex (3,8,9),true,(309423/1000000)⟩, ⟨areaIndex (2,3,8),true,(326439/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(158287/500000)⟩, ⟨areaIndex (1,2,3),true,(14557/31250)⟩, ⟨areaIndex (0,5,8),true,(36623/125000)⟩,
   ⟨areaIndex (1,2,7),true,(17489/62500)⟩, ⟨areaIndex (2,7,8),true,(140439/1000000)⟩, ⟨areaIndex (7,8,9),true,(4903/40000)⟩,
   ⟨areaIndex (0,1,8),true,(13323/125000)⟩, ⟨areaIndex (0,1,7),true,(13111/100000)⟩, ⟨areaIndex (2,8,9),true,(21539/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 2,[15, 213, 225, 215, 191],⟨areaIndex (2,5,9),true,(167427/1000000)⟩⟩, .regular ⟨.polynomial 7,[224, 201, 4, 177, 146],⟨areaIndex (3,5,8),true,(181869/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[217, 200, 1, 0, 184],⟨areaIndex (2,5,8),true,(1617/12500)⟩⟩, .regular ⟨.polynomial 38,[243, 203, 223, 232, 12, 147, 148],⟨areaIndex (0,4,8),true,(29013/250000)⟩⟩,
   .regular ⟨.polynomial 25,[1, 11, 204],⟨areaIndex (2,5,7),true,(362799/1000000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (1,2,5),true,(14557/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[202, 4, 11, 239, 16, 228, 224],⟨areaIndex (1,7,8),true,(164389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[202, 180, 116, 239, 16, 227, 10],⟨areaIndex (1,6,8),true,(130579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[153, 208, 1, 11, 233, 7, 217],⟨areaIndex (2,8,9),true,(4311/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, true⟩,[161, 185, 4, 223, 8, 191],⟨areaIndex (5,7,9),false,(240917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[162, 8, 7, 12, 252, 251, 249],⟨areaIndex (0,1,8),true,(53297/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[194, 213, 148, 218, 13, 222, 2],⟨areaIndex (2,7,8),true,(8779/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(8779/62500)⟩, ⟨areaIndex (0,1,8),true,(53297/500000)⟩, ⟨areaIndex (5,7,9),false,(240917/500000)⟩,
   ⟨areaIndex (2,8,9),true,(4311/40000)⟩, ⟨areaIndex (1,6,8),true,(130579/1000000)⟩, ⟨areaIndex (1,7,8),true,(164389/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(14557/31250)⟩, ⟨areaIndex (2,5,7),true,(362799/1000000)⟩, ⟨areaIndex (0,4,8),true,(29013/250000)⟩,
   ⟨areaIndex (2,5,8),true,(1617/12500)⟩, ⟨areaIndex (3,5,8),true,(181869/1000000)⟩, ⟨areaIndex (2,5,9),true,(167427/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[194, 12, 149, 188, 16, 6, 237],⟨areaIndex (1,2,7),true,(56117/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[3, 21, 211, 213, 221, 220, 139],⟨areaIndex (3,4,8),true,(16133/125000)⟩⟩,
   .regular ⟨.polynomial 40,[247, 10, 0],⟨areaIndex (0,3,4),true,(84529/250000)⟩⟩, .regular ⟨.polynomial 30,[2, 237, 229],⟨areaIndex (1,2,3),true,(93317/200000)⟩⟩,
   .regular ⟨.polynomial 32,[235, 8, 217],⟨areaIndex (1,5,8),true,(316579/1000000)⟩⟩, .regular ⟨.polynomial 33,[231, 5, 222],⟨areaIndex (2,3,8),true,(5101/15625)⟩⟩,
   .regular ⟨.polynomial 2,[12, 231, 243, 233, 209],⟨areaIndex (2,5,9),true,(16763/100000)⟩⟩, .regular ⟨.polynomial 7,[242, 219, 2, 195, 164],⟨areaIndex (3,5,8),true,(18187/100000)⟩⟩,
   .regular ⟨.polynomial 9,[235, 218, 1, 0, 202],⟨areaIndex (2,5,8),true,(64703/500000)⟩⟩, .regular ⟨.polynomial 37,[6, 240, 164, 260, 253, 244, 206],⟨areaIndex (0,3,6),true,(94583/500000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (1,2,5),true,(93317/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[218, 196, 132, 255, 12, 243, 6],⟨areaIndex (1,6,8),true,(65291/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(65291/500000)⟩, ⟨areaIndex (1,2,5),true,(93317/200000)⟩, ⟨areaIndex (0,3,6),true,(94583/500000)⟩,
   ⟨areaIndex (2,5,8),true,(64703/500000)⟩, ⟨areaIndex (3,5,8),true,(18187/100000)⟩, ⟨areaIndex (2,5,9),true,(16763/100000)⟩,
   ⟨areaIndex (2,3,8),true,(5101/15625)⟩, ⟨areaIndex (1,5,8),true,(316579/1000000)⟩, ⟨areaIndex (1,2,3),true,(93317/200000)⟩,
   ⟨areaIndex (0,3,4),true,(84529/250000)⟩, ⟨areaIndex (3,4,8),true,(16133/125000)⟩, ⟨areaIndex (1,2,7),true,(56117/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[176, 4, 3, 6, 266, 265, 263],⟨areaIndex (0,1,8),true,(53299/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[207, 25, 162, 201, 9, 2, 250],⟨areaIndex (1,2,7),true,(35121/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[208, 224, 27, 6, 10, 3, 251],⟨areaIndex (1,2,8),true,(35121/125000)⟩⟩, .regular ⟨.polynomial 30,[1, 249, 241],⟨areaIndex (1,2,3),true,(58371/125000)⟩⟩,
   .regular ⟨.polynomial 32,[247, 4, 229],⟨areaIndex (1,5,8),true,(158291/500000)⟩⟩, .regular ⟨.polynomial 42,[1, 138, 244, 267, 6, 7, 216],⟨areaIndex (0,2,6),true,(207113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,8, false⟩,[225, 203, 139, 262, 5, 250, 1],⟨areaIndex (1,6,8),true,(130583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,6, true⟩,[221, 242, 251, 4, 269, 1, 263],⟨areaIndex (0,6,8),true,(106693/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[141, 0, 233],⟨areaIndex (0,5,8),true,(58627/200000)⟩⟩, .regular ⟨.polynomial 32,[252, 2, 234],⟨areaIndex (1,5,8),true,(316583/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(316583/1000000)⟩, ⟨areaIndex (0,5,8),true,(58627/200000)⟩, ⟨areaIndex (0,6,8),true,(106693/1000000)⟩,
   ⟨areaIndex (1,6,8),true,(130583/1000000)⟩, ⟨areaIndex (0,2,6),true,(207113/1000000)⟩, ⟨areaIndex (1,5,8),true,(158291/500000)⟩,
   ⟨areaIndex (1,2,3),true,(58371/125000)⟩, ⟨areaIndex (1,2,8),true,(35121/125000)⟩, ⟨areaIndex (1,2,7),true,(35121/125000)⟩,
   ⟨areaIndex (0,1,8),true,(53299/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(46721/500000)⟩, ⟨areaIndex (0,5,7),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(58627/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(316583/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(34981/125000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,8,9),true,(309423/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(12343/40000)⟩]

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
  have hsub : exported.all (state17.contains) = true := by decide +kernel
  intro e he
  exact hb18 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhlpmStage0
