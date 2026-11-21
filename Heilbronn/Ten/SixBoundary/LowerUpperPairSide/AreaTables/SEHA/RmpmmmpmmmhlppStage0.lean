module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmmHLpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhlppStage0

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
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) true, Bracket.fact (1,5,6) true,
   Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (0,6,7) false,
   Bracket.fact (1,6,7) false, Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (4,8,9) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,7,9) false, Bracket.fact (6,7,9) false,
   Bracket.fact (5,6,9) true, Bracket.fact (1,6,8) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (0,6,8) false,
   Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(6120047433/12500000000)⟩, ⟨areaIndex (3,6,9),false,(348492747033/500000000000)⟩, ⟨areaIndex (3,5,9),false,(2499403419/3125000000)⟩,
   ⟨areaIndex (3,4,9),false,(15198044643/31250000000)⟩, ⟨areaIndex (2,5,6),false,(211918748349/500000000000)⟩, ⟨areaIndex (2,3,5),false,(14640045601/15625000000)⟩,
   ⟨areaIndex (1,5,7),false,(41438239343/50000000000)⟩, ⟨areaIndex (1,4,5),false,(333619/500000)⟩, ⟨areaIndex (1,3,5),false,(3091748353/3125000000)⟩,
   ⟨areaIndex (1,3,4),false,(667019376377/1000000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,7,9),false,(269683/500000)⟩,
   ⟨areaIndex (0,5,7),false,(38050658293/50000000000)⟩, ⟨areaIndex (0,4,9),false,(440009/500000)⟩, ⟨areaIndex (0,4,5),false,(146795362571/250000000000)⟩,
   ⟨areaIndex (0,3,9),false,(389673/500000)⟩, ⟨areaIndex (0,3,5),false,(440009/500000)⟩, ⟨areaIndex (0,2,5),false,(387507566129/500000000000)⟩,
   ⟨areaIndex (0,2,4),false,(427535840987/500000000000)⟩, ⟨areaIndex (0,2,3),false,(203898316683/250000000000)⟩, ⟨areaIndex (0,1,9),false,(103888775677/500000000000)⟩,
   ⟨areaIndex (0,1,5),false,(158891209981/500000000000)⟩, ⟨areaIndex (0,1,4),false,(105396655181/250000000000)⟩, ⟨areaIndex (0,1,3),false,(112743046287/250000000000)⟩,
   ⟨areaIndex (0,1,2),false,(19137891777/125000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(25139/62500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(785093485541/1000000000000)⟩, ⟨areaIndex (1,5,9),true,(222579664357/500000000000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(866115023649/1000000000000)⟩,
   ⟨areaIndex (1,3,4),true,(5680947167/15625000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(3579156689/31250000000)⟩,
   ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(11550585989/20000000000)⟩, ⟨areaIndex (0,5,8),true,(279/1000)⟩,
   ⟨areaIndex (0,5,7),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(77556047689/125000000000)⟩,
   ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(1822250693/6250000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(72487/100000)⟩, ⟨areaIndex (0,3,4),true,(41774381783/125000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(29006446203/100000000000)⟩, ⟨areaIndex (0,2,4),true,(145480626729/250000000000)⟩, ⟨areaIndex (0,2,3),true,(104959902063/200000000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,6,9) true false
      [((1),[6, 13]), ((-1),[3, 6]), ((-1),[13]), ((-1),[7, 12]), ((1),[7]), ((1),[3, 12])] (348492747033/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,5,6) true false
      [((-1),[2, 7]), ((-1),[5, 6]), ((1),[2, 5])] (211918748349/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (14640045601/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (38050658293/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440009/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (389673/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (387507566129/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (427535840987/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (203898316683/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (103888775677/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (158891209981/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (105396655181/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (112743046287/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (19137891777/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (25139/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (3579156689/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (1822250693/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (72487/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (41774381783/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (29006446203/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (145480626729/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (104959902063/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,5) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,1,3,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨0,1,4,5,6⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨0,1,5,6,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨0,3,4,5,6⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,0,1,3,6⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,0,1,4,6⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,0,1,6,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 0 1 3 5 8 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 3 2 5 7 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 6 1 2 3 5

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 6 1 3 4 5

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 2 3 0 5 7 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 3 5 2 4 7 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 3 8 0 1 2 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 6 0 1 2 3

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 5 6 0 1 2 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 5 6 1 3 4 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 5 7 0 1 4 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 5 9 1 2 3 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 7 9 1 2 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,1,2,5)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,1,5,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,2,5,6)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,3,5,6)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,4,5,6)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,5,6,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,2,3,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,3,4,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,3,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (2,5,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((-1),[(0,5,8),(0,1,5)]), ((1023/1000),[(0,5,8)]), ((-1023/1000),[(1,5,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 8) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (0,2,5) 6

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,3,4) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,3,5) 6

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,4,5) 6

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (0,5,8) 6

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (1,2,4) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (1,3,4) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (1,3,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (2,3,4) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (2,3,8) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (2,5,7) 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (3,8,9) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (5,7,9) 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨3,0,1,2,5⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨5,0,1,2,6⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨5,0,1,2,8⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨5,0,1,6,8⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨5,2,3,6,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 0 6 1 3 5 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 0 6 2 3 4 5

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 0 8 1 3 5 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 1 2 0 3 5 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 1 2 3 5 7 9

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 1 8 0 2 4 5

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 2 7 0 1 3 5

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 3 7 0 1 2 5

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 5 6 0 1 2 4

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 5 6 0 1 2 7

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 5 8 0 2 7 9

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 7 8 0 3 4 5

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (0,3,4,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (0,5,6,9)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (1,2,5,6)

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (1,3,4,8)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (1,3,7,9)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .fan (0,5,9) 6

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨3,0,1,5,9⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨6,0,1,3,5⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 0 2 1 3 5 9

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 0 3 2 4 7 9

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .six 0 4 1 2 3 5

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .six 0 4 2 5 8 9

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .six 0 6 4 5 7 8

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .six 0 8 1 3 5 9

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .six 1 8 0 4 5 9

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .six 4 8 2 3 5 9

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 5 6 0 1 3 9

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .affine (0,1,2,3)

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .affine (0,1,2,4)

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .affine (0,1,5,6)

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .affine (0,4,8,9)

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .affine (1,3,5,9)

def clause112 : Clause := [(relation112.index facts false).getD []]

def relation113 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .six 0 8 1 2 3 5

def clause115 : Clause := [(relation115.index facts false).getD []]

def relation116 : Relation := .six 1 9 0 2 3 5

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .affine (0,2,4,8)

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .affine (1,5,7,8)

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .fan (1,5,7) 8

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause120 : Clause := [(relation120.index facts true).getD []]

def relation121 : Relation := .plucker ⟨5,0,1,6,7⟩

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .six 5 7 2 4 8 9

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .affine (0,1,4,9)

def clause123 : Clause := [(relation123.index facts false).getD []]

def relation124 : Relation := .affine (0,2,3,7)

def clause124 : Clause := [(relation124.index facts true).getD []]

def relation125 : Relation := .fan (0,5,7) 8

def clause125 : Clause := [(relation125.index facts false).getD []]

def relation126 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause126 : Clause := [(relation126.index facts true).getD []]

def relation127 : Relation := .plucker ⟨3,2,5,7,9⟩

def clause127 : Clause := [(relation127.index facts false).getD []]

def relation128 : Relation := .six 1 3 2 5 7 8

def clause128 : Clause := [(relation128.index facts true).getD []]

def relation129 : Relation := .six 5 8 0 2 3 7

def clause129 : Clause := [(relation129.index facts false).getD []]

def relation130 : Relation := .six 7 9 0 2 3 5

def clause130 : Clause := [(relation130.index facts true).getD []]

def relation131 : Relation := .affine (3,7,8,9)

def clause131 : Clause := [(relation131.index facts true).getD []]

def relation132 : Relation := .fan (3,4,9) 7

def clause132 : Clause := [(relation132.index facts true).getD []]

def relation133 : Relation := .six 0 6 3 4 5 9

def clause133 : Clause := [(relation133.index facts true).getD []]

def relation134 : Relation := .affine (0,4,7,8)

def clause134 : Clause := [(relation134.index facts false).getD []]

def relation135 : Relation := .affine (1,4,7,8)

def clause135 : Clause := [(relation135.index facts false).getD []]

def relation136 : Relation := .plucker ⟨0,1,3,5,6⟩

def clause136 : Clause := [(relation136.index facts true).getD []]

def relation137 : Relation := .plucker ⟨6,0,4,5,7⟩

def clause137 : Clause := [(relation137.index facts true).getD []]

def relation138 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause138 : Clause := [(relation138.index facts false).getD []]

def relation139 : Relation := .six 4 6 0 1 3 5

def clause139 : Clause := [(relation139.index facts true).getD []]

def relation140 : Relation := .affine (0,1,3,9)

def clause140 : Clause := [(relation140.index facts false).getD []]

def relation141 : Relation := .affine (0,5,7,8)

def clause141 : Clause := [(relation141.index facts false).getD []]

def relation142 : Relation := .affine (1,4,8,9)

def clause142 : Clause := [(relation142.index facts true).getD []]

def relation143 : Relation := .fan (1,4,7) 8

def clause143 : Clause := [(relation143.index facts false).getD []]

def relation144 : Relation := .six 0 6 1 4 5 7

def clause144 : Clause := [(relation144.index facts false).getD []]

def relation145 : Relation := .six 1 3 0 2 4 5

def clause145 : Clause := [(relation145.index facts true).getD []]

def relation146 : Relation := .six 5 6 0 1 2 8

def clause146 : Clause := [(relation146.index facts false).getD []]

def relation147 : Relation := .six 5 8 0 2 4 9

def clause147 : Clause := [(relation147.index facts true).getD []]

def relation148 : Relation := .affine (0,3,5,8)

def clause148 : Clause := [(relation148.index facts true).getD []]

def relation149 : Relation := .fan (0,3,5) 8

def clause149 : Clause := [(relation149.index facts true).getD []]

def relation150 : Relation := .fan (2,3,5) 7

def clause150 : Clause := [(relation150.index facts true).getD []]

def relation151 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause151 : Clause := [(relation151.index facts true).getD []]

def relation152 : Relation := .six 0 4 1 3 5 9

def clause152 : Clause := [(relation152.index facts false).getD []]

def relation153 : Relation := .six 3 7 0 2 4 5

def clause153 : Clause := [(relation153.index facts false).getD []]

def relation154 : Relation := .six 5 7 0 1 2 3

def clause154 : Clause := [(relation154.index facts false).getD []]

def relation155 : Relation := .six 5 8 1 2 3 7

def clause155 : Clause := [(relation155.index facts false).getD []]

def relation156 : Relation := .affine (0,3,7,9)

def clause156 : Clause := [(relation156.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127, clause128, clause129, clause130, clause131, clause132, clause133, clause134, clause135, clause136, clause137, clause138, clause139, clause140, clause141, clause142, clause143, clause144, clause145, clause146, clause147, clause148, clause149, clause150, clause151, clause152, clause153, clause154, clause155, clause156]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation128 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation129 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation130 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation131 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation132 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation133 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation134 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation135 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation136 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation137 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation138 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation139 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation140 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation141 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation142 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation143 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation144 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation145 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation146 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation147 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation148 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation149 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation150 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation151 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation152 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation153 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation154 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation155 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation156 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[21, 55, 44],⟨areaIndex (0,1,6),false,(131783/1000000)⟩⟩, .regular ⟨.polynomial 1,[51, 47, 42],⟨areaIndex (1,2,3),true,(300533/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 32, 28],⟨areaIndex (3,5,7),false,(42781/100000)⟩⟩, .regular ⟨.polynomial 3,[71, 63, 70, 68, 20],⟨areaIndex (0,1,3),true,(137953/500000)⟩⟩,
   .regular ⟨.polynomial 4,[72, 62, 71, 68, 21],⟨areaIndex (0,1,4),true,(122237/500000)⟩⟩, .regular ⟨.polynomial 5,[73, 59, 72, 68, 22],⟨areaIndex (0,1,7),true,(187699/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[74, 58, 73, 68, 23],⟨areaIndex (0,1,9),true,(102781/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 60, 74, 66, 23],⟨areaIndex (0,1,8),true,(116957/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 63, 75, 65, 7],⟨areaIndex (0,4,5),true,(184709/500000)⟩⟩, .regular ⟨.polynomial 9,[76, 60, 1, 64, 8],⟨areaIndex (0,5,8),true,(279429/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[71, 65, 70, 67, 24],⟨areaIndex (0,3,6),true,(83869/500000)⟩⟩, .regular ⟨.polynomial 11,[79, 58, 78, 9, 34],⟨areaIndex (1,2,5),true,(18227/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(18227/50000)⟩, ⟨areaIndex (0,3,6),true,(83869/500000)⟩, ⟨areaIndex (0,5,8),true,(279429/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(184709/500000)⟩, ⟨areaIndex (0,1,8),true,(116957/1000000)⟩, ⟨areaIndex (0,1,9),true,(102781/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(187699/1000000)⟩, ⟨areaIndex (0,1,4),true,(122237/500000)⟩, ⟨areaIndex (0,1,3),true,(137953/500000)⟩,
   ⟨areaIndex (3,5,7),false,(42781/100000)⟩, ⟨areaIndex (1,2,3),true,(300533/1000000)⟩, ⟨areaIndex (0,1,6),false,(131783/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[0, 51, 61, 54, 22],⟨areaIndex (2,5,9),true,(154057/1000000)⟩⟩, .regular ⟨.polynomial 13,[60, 54, 59, 55, 10],⟨areaIndex (1,2,3),true,(358949/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[61, 55, 60, 56, 24],⟨areaIndex (3,5,7),true,(221271/1000000)⟩⟩, .regular ⟨.polynomial 14,[82, 50, 6, 62, 31],⟨areaIndex (1,4,5),true,(196533/500000)⟩⟩,
   .regular ⟨.polynomial 15,[76, 60, 71, 63, 37],⟨areaIndex (3,5,6),true,(232803/500000)⟩⟩, .regular ⟨.polynomial 16,[8, 61, 72, 1, 38],⟨areaIndex (4,5,6),true,(223143/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[73, 61, 70, 62, 39],⟨areaIndex (5,6,9),true,(74823/250000)⟩⟩, .regular ⟨.polynomial 18,[10, 4, 73, 54, 35],⟨areaIndex (4,5,7),true,(166227/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[80, 47, 10, 5, 32],⟨areaIndex (3,5,8),true,(169829/1000000)⟩⟩, .regular ⟨.polynomial 20,[63, 47, 8, 6, 23],⟨areaIndex (2,5,7),true,(316487/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[64, 47, 9, 1, 24],⟨areaIndex (2,5,8),true,(31/250)⟩⟩, .regular ⟨.polynomial 22,[8, 48, 55, 50, 23],⟨areaIndex (3,5,8),true,(34771/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(34771/200000)⟩, ⟨areaIndex (2,5,8),true,(31/250)⟩, ⟨areaIndex (2,5,7),true,(316487/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(169829/1000000)⟩, ⟨areaIndex (4,5,7),true,(166227/1000000)⟩, ⟨areaIndex (5,6,9),true,(74823/250000)⟩,
   ⟨areaIndex (4,5,6),true,(223143/1000000)⟩, ⟨areaIndex (3,5,6),true,(232803/500000)⟩, ⟨areaIndex (1,4,5),true,(196533/500000)⟩,
   ⟨areaIndex (3,5,7),true,(221271/1000000)⟩, ⟨areaIndex (1,2,3),true,(358949/1000000)⟩, ⟨areaIndex (2,5,9),true,(154057/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[18, 9, 78, 70, 30],⟨areaIndex (0,3,7),true,(12799/100000)⟩⟩, .regular ⟨.polynomial 24,[87, 53, 81, 61, 36],⟨areaIndex (2,4,9),true,(15377/125000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 19, 51, 22, 55, 93, 28],⟨areaIndex (0,1,8),true,(151747/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 86, 54, 92, 4, 2, 43],⟨areaIndex (2,7,8),true,(106941/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 83, 70, 94, 16, 17, 36],⟨areaIndex (0,2,6),true,(33869/200000)⟩⟩, .regular ⟨.polynomial 28,[77, 84, 64, 95, 76, 86, 36],⟨areaIndex (0,3,6),true,(92179/500000)⟩⟩,
   .regular ⟨.polynomial 29,[84, 69, 56, 95, 82, 71, 35],⟨areaIndex (0,7,9),true,(282477/1000000)⟩⟩, .regular ⟨.polynomial 30,[59, 73, 67, 66, 5, 16, 33],⟨areaIndex (2,4,7),true,(27227/200000)⟩⟩,
   .regular ⟨.polynomial 31,[100, 8, 20, 91, 99, 72, 49],⟨areaIndex (1,3,8),true,(41261/250000)⟩⟩, .regular ⟨.polynomial 32,[101, 16, 19, 88, 98, 77, 37],⟨areaIndex (0,1,3),true,(3701/12500)⟩⟩,
   .regular ⟨.polynomial 32,[102, 17, 20, 89, 99, 78, 57],⟨areaIndex (2,5,6),true,(55653/200000)⟩⟩, .regular ⟨.polynomial 33,[103, 16, 84, 90, 97, 79, 39],⟨areaIndex (0,1,9),true,(26621/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(26621/250000)⟩, ⟨areaIndex (2,5,6),true,(55653/200000)⟩, ⟨areaIndex (0,1,3),true,(3701/12500)⟩,
   ⟨areaIndex (1,3,8),true,(41261/250000)⟩, ⟨areaIndex (2,4,7),true,(27227/200000)⟩, ⟨areaIndex (0,7,9),true,(282477/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(92179/500000)⟩, ⟨areaIndex (0,2,6),true,(33869/200000)⟩, ⟨areaIndex (2,7,8),true,(106941/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(151747/1000000)⟩, ⟨areaIndex (2,4,9),true,(15377/125000)⟩, ⟨areaIndex (0,3,7),true,(12799/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[69, 80, 81, 19, 3, 18, 45],⟨areaIndex (5,6,8),true,(133097/1000000)⟩⟩, .regular ⟨.polynomial 35,[32, 64, 82, 91, 10, 17, 43],⟨areaIndex (0,4,8),true,(135747/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[24, 64, 79, 81, 84, 25, 40],⟨areaIndex (1,2,7),true,(24361/125000)⟩⟩, .regular ⟨.polynomial 37,[25, 65, 86, 75, 27, 69, 44],⟨areaIndex (1,7,9),true,(45807/200000)⟩⟩,
   .regular ⟨.polynomial 38,[64, 107, 57],⟨areaIndex (1,2,5),false,(649119/1000000)⟩⟩, .regular ⟨.polynomial 39,[62, 35, 95],⟨areaIndex (1,5,7),true,(140979/250000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 97, 7],⟨areaIndex (0,2,5),true,(54061/100000)⟩⟩, .regular ⟨.polynomial 41,[13, 98, 26],⟨areaIndex (0,3,5),true,(185741/250000)⟩⟩,
   .regular ⟨.polynomial 42,[101, 99, 26],⟨areaIndex (0,4,5),true,(409143/1000000)⟩⟩, .regular ⟨.polynomial 43,[100, 96, 8],⟨areaIndex (0,5,8),true,(319097/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 92, 87],⟨areaIndex (1,2,3),true,(47611/125000)⟩⟩, .regular ⟨.polynomial 45,[88, 15, 81],⟨areaIndex (2,3,4),true,(64427/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(64427/200000)⟩, ⟨areaIndex (1,2,3),true,(47611/125000)⟩, ⟨areaIndex (0,5,8),true,(319097/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(409143/1000000)⟩, ⟨areaIndex (0,3,5),true,(185741/250000)⟩, ⟨areaIndex (0,2,5),true,(54061/100000)⟩,
   ⟨areaIndex (1,5,7),true,(140979/250000)⟩, ⟨areaIndex (1,2,5),false,(649119/1000000)⟩, ⟨areaIndex (1,7,9),true,(45807/200000)⟩,
   ⟨areaIndex (1,2,7),true,(24361/125000)⟩, ⟨areaIndex (0,4,8),true,(135747/1000000)⟩, ⟨areaIndex (5,6,8),true,(133097/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[89, 20, 79],⟨areaIndex (2,3,8),true,(292941/1000000)⟩⟩, .regular ⟨.polynomial 47,[26, 21, 76],⟨areaIndex (2,5,7),true,(323941/1000000)⟩⟩,
   .support 48 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [4, 71] ⟨areaIndex (1,5,8),true,(219973/1000000)⟩, .regular ⟨.polynomial 49,[4],⟨areaIndex (1,2,5),true,(47611/125000)⟩⟩,
   .regular ⟨.polynomial 49,[11],⟨areaIndex (1,2,3),false,(649119/1000000)⟩⟩, .regular ⟨.polynomial 50,[88],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 51,[6],⟨areaIndex (2,4,5),false,(135573/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,0,2, true⟩,[76, 99, 110, 121, 123, 72],⟨areaIndex (0,2,6),false,(147089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[77, 100, 111, 122, 22, 72],⟨areaIndex (0,3,6),false,(27829/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, true⟩,[78, 101, 112, 123, 81, 16],⟨areaIndex (1,2,6),false,(39249/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,5, false⟩,[79, 102, 113, 124, 14, 105],⟨areaIndex (3,5,6),true,(470901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, false⟩,[80, 103, 114, 125, 14, 43],⟨areaIndex (4,5,6),true,(14673/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(14673/62500)⟩, ⟨areaIndex (3,5,6),true,(470901/1000000)⟩, ⟨areaIndex (1,2,6),false,(39249/125000)⟩,
   ⟨areaIndex (0,3,6),false,(27829/100000)⟩, ⟨areaIndex (0,2,6),false,(147089/500000)⟩, ⟨areaIndex (2,4,5),false,(135573/200000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,3),false,(649119/1000000)⟩, ⟨areaIndex (1,2,5),true,(47611/125000)⟩,
   ⟨areaIndex (1,5,8),true,(219973/1000000)⟩, ⟨areaIndex (2,5,7),true,(323941/1000000)⟩, ⟨areaIndex (2,3,8),true,(292941/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,5,7, true⟩,[81, 104, 115, 126, 114, 18],⟨areaIndex (5,6,7),true,(92033/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[80, 102, 36, 124, 128, 20, 69],⟨areaIndex (1,5,7),false,(791339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[81, 103, 37, 125, 17, 100, 97],⟨areaIndex (4,5,7),true,(7103/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,7, false⟩,[79, 39, 17, 122, 38, 117],⟨areaIndex (0,7,8),true,(119751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[80, 40, 18, 123, 132, 17, 12],⟨areaIndex (1,2,8),true,(56953/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[81, 41, 19, 124, 59, 111, 23],⟨areaIndex (1,7,8),true,(80737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[81, 96, 35, 41, 134, 19, 115],⟨areaIndex (1,2,7),true,(98673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[81, 7, 122, 124, 131, 24],⟨areaIndex (0,2,6),true,(17779/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,3,5, true⟩,[82, 8, 123, 125, 84, 103],⟨areaIndex (3,5,6),false,(18329/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[81, 96, 5, 23, 130, 104, 103],⟨areaIndex (3,4,8),true,(4899/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[82, 97, 6, 24, 26, 55],⟨areaIndex (3,5,8),true,(91787/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,5, false⟩,[83, 98, 7, 25, 26, 8],⟨areaIndex (4,5,8),true,(124457/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(124457/1000000)⟩, ⟨areaIndex (3,5,8),true,(91787/500000)⟩, ⟨areaIndex (3,4,8),true,(4899/40000)⟩,
   ⟨areaIndex (3,5,6),false,(18329/31250)⟩, ⟨areaIndex (0,2,6),true,(17779/100000)⟩, ⟨areaIndex (1,2,7),true,(98673/500000)⟩,
   ⟨areaIndex (1,7,8),true,(80737/500000)⟩, ⟨areaIndex (1,2,8),true,(56953/250000)⟩, ⟨areaIndex (0,7,8),true,(119751/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(7103/40000)⟩, ⟨areaIndex (1,5,7),false,(791339/1000000)⟩, ⟨areaIndex (5,6,7),true,(92033/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,9, true⟩,[19, 113, 118, 5, 36, 134, 87],⟨areaIndex (0,7,9),false,(527451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[20, 114, 119, 6, 121, 25],⟨areaIndex (3,4,7),true,(98243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[21, 115, 120, 7, 121, 116],⟨areaIndex (3,5,7),true,(23657/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[84, 5, 120, 42, 141, 45, 132],⟨areaIndex (0,6,8),true,(105737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,5,6, false⟩,[85, 6, 121, 43, 120, 17, 16],⟨areaIndex (5,6,8),true,(180767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[15, 104, 11, 26, 126, 64, 113],⟨areaIndex (2,8,9),true,(52729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[24, 3, 28, 119, 24],⟨areaIndex (2,5,7),false,(57743/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[25, 4, 29, 120, 118, 111],⟨areaIndex (3,7,9),true,(11927/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[25, 8, 57, 117, 116, 108, 106],⟨areaIndex (7,8,9),true,(59259/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 108, 53, 58, 33, 116, 7],⟨areaIndex (3,4,8),true,(13103/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[85, 110, 2, 8, 33, 119, 4],⟨areaIndex (2,7,8),true,(107/800)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[85, 109, 3, 8, 36, 31, 132],⟨areaIndex (1,2,7),true,(227769/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(227769/1000000)⟩, ⟨areaIndex (2,7,8),true,(107/800)⟩, ⟨areaIndex (3,4,8),true,(13103/100000)⟩,
   ⟨areaIndex (7,8,9),true,(59259/500000)⟩, ⟨areaIndex (3,7,9),true,(11927/125000)⟩, ⟨areaIndex (2,5,7),false,(57743/100000)⟩,
   ⟨areaIndex (2,8,9),true,(52729/500000)⟩, ⟨areaIndex (5,6,8),true,(180767/1000000)⟩, ⟨areaIndex (0,6,8),true,(105737/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(23657/100000)⟩, ⟨areaIndex (3,4,7),true,(98243/1000000)⟩, ⟨areaIndex (0,7,9),false,(527451/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[86, 109, 113, 13, 50, 151, 48],⟨areaIndex (0,1,8),true,(188709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[87, 110, 114, 14, 127, 72],⟨areaIndex (2,5,8),true,(15831/125000)⟩⟩,
   .regular ⟨.polynomial 52,[18, 141, 51],⟨areaIndex (0,2,5),true,(109811/200000)⟩⟩, .regular ⟨.polynomial 53,[146, 49, 5],⟨areaIndex (0,3,4),true,(359777/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[58, 143, 29],⟨areaIndex (0,3,5),true,(748259/1000000)⟩⟩, .regular ⟨.polynomial 55,[146, 144, 29],⟨areaIndex (0,4,5),true,(13149/31250)⟩⟩,
   .regular ⟨.polynomial 56,[145, 14, 13],⟨areaIndex (0,5,8),true,(23719/62500)⟩⟩, .regular ⟨.polynomial 1,[7, 137, 132],⟨areaIndex (1,2,3),true,(413769/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[27, 137, 129],⟨areaIndex (1,2,4),true,(103453/250000)⟩⟩, .regular ⟨.polynomial 58,[60, 138, 11],⟨areaIndex (1,3,4),true,(194537/500000)⟩⟩,
   .regular ⟨.polynomial 59,[140, 54, 14],⟨areaIndex (1,3,9),true,(417451/1000000)⟩⟩, .regular ⟨.polynomial 60,[136, 63, 21],⟨areaIndex (2,3,4),true,(163689/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(163689/500000)⟩, ⟨areaIndex (1,3,9),true,(417451/1000000)⟩, ⟨areaIndex (1,3,4),true,(194537/500000)⟩,
   ⟨areaIndex (1,2,4),true,(103453/250000)⟩, ⟨areaIndex (1,2,3),true,(413769/1000000)⟩, ⟨areaIndex (0,5,8),true,(23719/62500)⟩,
   ⟨areaIndex (0,4,5),true,(13149/31250)⟩, ⟨areaIndex (0,3,5),true,(748259/1000000)⟩, ⟨areaIndex (0,3,4),true,(359777/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(109811/200000)⟩, ⟨areaIndex (2,5,8),true,(15831/125000)⟩, ⟨areaIndex (0,1,8),true,(188709/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 61,[137, 13, 127],⟨areaIndex (2,3,8),true,(1279/4000)⟩⟩, .regular ⟨.polynomial 62,[11, 14, 124],⟨areaIndex (2,5,7),true,(176699/500000)⟩⟩,
   .regular ⟨.polynomial 63,[129, 18, 17],⟨areaIndex (3,8,9),true,(153467/500000)⟩⟩, .regular ⟨.polynomial 64,[126, 124, 18],⟨areaIndex (5,7,9),true,(152259/500000)⟩⟩,
   .regular ⟨.polynomial 11,[168, 147, 167, 8, 59],⟨areaIndex (0,1,3),true,(75483/250000)⟩⟩, .regular ⟨.polynomial 11,[169, 148, 168, 9, 124],⟨areaIndex (1,2,5),true,(217297/500000)⟩⟩,
   .regular ⟨.polynomial 65,[170, 89, 15, 151, 61],⟨areaIndex (0,2,9),true,(20147/200000)⟩⟩, .regular ⟨.polynomial 12,[1, 142, 152, 145, 50],⟨areaIndex (2,5,9),true,(34949/200000)⟩⟩,
   .regular ⟨.polynomial 66,[3, 146, 15, 12, 112],⟨areaIndex (0,2,3),true,(55253/100000)⟩⟩, .regular ⟨.polynomial 67,[11, 146, 151, 9, 52],⟨areaIndex (3,4,7),true,(51323/500000)⟩⟩,
   .regular ⟨.polynomial 68,[173, 148, 17, 4, 114],⟨areaIndex (0,2,5),true,(550083/1000000)⟩⟩, .regular ⟨.polynomial 69,[0, 151, 162, 5, 128],⟨areaIndex (2,5,6),true,(36021/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(36021/125000)⟩, ⟨areaIndex (0,2,5),true,(550083/1000000)⟩, ⟨areaIndex (3,4,7),true,(51323/500000)⟩,
   ⟨areaIndex (0,2,3),true,(55253/100000)⟩, ⟨areaIndex (2,5,9),true,(34949/200000)⟩, ⟨areaIndex (0,2,9),true,(20147/200000)⟩,
   ⟨areaIndex (1,2,5),true,(217297/500000)⟩, ⟨areaIndex (0,1,3),true,(75483/250000)⟩, ⟨areaIndex (5,7,9),true,(152259/500000)⟩,
   ⟨areaIndex (3,8,9),true,(153467/500000)⟩, ⟨areaIndex (2,5,7),true,(176699/500000)⟩, ⟨areaIndex (2,3,8),true,(1279/4000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 70,[175, 22, 17, 6, 125],⟨areaIndex (1,5,8),true,(258401/1000000)⟩⟩, .regular ⟨.polynomial 14,[176, 144, 19, 156, 125],⟨areaIndex (1,4,5),true,(88721/200000)⟩⟩,
   .regular ⟨.polynomial 15,[21, 154, 165, 157, 131],⟨areaIndex (3,5,6),true,(472451/1000000)⟩⟩, .regular ⟨.polynomial 16,[21, 155, 166, 1, 132],⟨areaIndex (4,5,6),true,(252961/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[167, 3, 21, 156, 133],⟨areaIndex (5,6,8),true,(46671/250000)⟩⟩, .regular ⟨.polynomial 18,[23, 38, 167, 148, 129],⟨areaIndex (4,5,7),true,(93227/500000)⟩⟩,
   .regular ⟨.polynomial 19,[25, 141, 23, 39, 126],⟨areaIndex (3,5,8),true,(104707/500000)⟩⟩, .regular ⟨.polynomial 72,[13, 147, 162, 11, 61],⟨areaIndex (1,5,9),true,(499401/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[8, 148, 12, 5, 62],⟨areaIndex (5,6,9),true,(155759/500000)⟩⟩, .regular ⟨.polynomial 24,[14, 145, 173, 153, 44],⟨areaIndex (2,4,9),true,(63579/500000)⟩⟩,
   .regular ⟨.polynomial 27,[26, 173, 160, 184, 16, 88, 126],⟨areaIndex (0,2,6),true,(7747/40000)⟩⟩, .regular ⟨.polynomial 28,[25, 174, 154, 185, 166, 176, 62],⟨areaIndex (1,4,5),true,(225271/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(225271/500000)⟩, ⟨areaIndex (0,2,6),true,(7747/40000)⟩, ⟨areaIndex (2,4,9),true,(63579/500000)⟩,
   ⟨areaIndex (5,6,9),true,(155759/500000)⟩, ⟨areaIndex (1,5,9),true,(499401/1000000)⟩, ⟨areaIndex (3,5,8),true,(104707/500000)⟩,
   ⟨areaIndex (4,5,7),true,(93227/500000)⟩, ⟨areaIndex (5,6,8),true,(46671/250000)⟩, ⟨areaIndex (4,5,6),true,(252961/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(472451/1000000)⟩, ⟨areaIndex (1,4,5),true,(88721/200000)⟩, ⟨areaIndex (1,5,8),true,(258401/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 28,[26, 175, 155, 186, 167, 177, 127],⟨areaIndex (0,3,6),true,(187911/1000000)⟩⟩, .regular ⟨.polynomial 74,[153, 187, 5, 0, 26, 176, 129],⟨areaIndex (0,6,9),true,(6229/31250)⟩⟩,
   .regular ⟨.polynomial 75,[26, 177, 157, 3, 164, 179, 65],⟨areaIndex (2,4,5),true,(109123/250000)⟩⟩, .regular ⟨.polynomial 76,[48, 38, 81, 182, 169, 32, 131],⟨areaIndex (0,7,8),true,(33451/250000)⟩⟩,
   .regular ⟨.polynomial 77,[9, 192, 33, 32, 183, 22, 140],⟨areaIndex (1,2,8),true,(123247/500000)⟩⟩, .regular ⟨.polynomial 78,[50, 174, 25, 33, 45, 23, 127],⟨areaIndex (1,2,7),true,(236891/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[3, 41, 36, 1, 19, 171, 144],⟨areaIndex (1,5,8),true,(55491/200000)⟩⟩, .regular ⟨.polynomial 80,[26, 29, 38, 1, 194, 168, 135],⟨areaIndex (0,2,7),true,(156619/500000)⟩⟩,
   .regular ⟨.polynomial 30,[156, 170, 164, 163, 10, 53, 130],⟨areaIndex (2,4,7),true,(139713/1000000)⟩⟩, .regular ⟨.polynomial 81,[197, 54, 22, 175, 196, 170, 88],⟨areaIndex (0,3,7),true,(152677/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[198, 15, 28, 189, 197, 33, 147],⟨areaIndex (1,3,8),true,(192387/1000000)⟩⟩, .regular ⟨.polynomial 32,[199, 20, 39, 186, 26, 175, 135],⟨areaIndex (0,1,3),true,(63139/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(63139/200000)⟩, ⟨areaIndex (1,3,8),true,(192387/1000000)⟩, ⟨areaIndex (0,3,7),true,(152677/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(139713/1000000)⟩, ⟨areaIndex (0,2,7),true,(156619/500000)⟩, ⟨areaIndex (1,5,8),true,(55491/200000)⟩,
   ⟨areaIndex (1,2,7),true,(236891/1000000)⟩, ⟨areaIndex (1,2,8),true,(123247/500000)⟩, ⟨areaIndex (0,7,8),true,(33451/250000)⟩,
   ⟨areaIndex (2,4,5),true,(109123/250000)⟩, ⟨areaIndex (0,6,9),true,(6229/31250)⟩, ⟨areaIndex (0,3,6),true,(187911/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 32,[200, 21, 40, 187, 27, 176, 155],⟨areaIndex (2,5,6),true,(2967/10000)⟩⟩, .regular ⟨.polynomial 82,[201, 21, 40, 188, 197, 177, 137],⟨areaIndex (0,1,4),true,(273993/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[202, 73, 8, 189, 6, 178, 138],⟨areaIndex (0,1,7),true,(12593/62500)⟩⟩, .regular ⟨.polynomial 33,[203, 18, 184, 190, 32, 179, 139],⟨areaIndex (0,1,9),true,(6929/62500)⟩⟩,
   .regular ⟨.polynomial 35,[2, 163, 181, 190, 51, 22, 74],⟨areaIndex (0,4,8),true,(9889/62500)⟩⟩, .regular ⟨.polynomial 84,[9, 162, 173, 46, 34, 164, 64],⟨areaIndex (2,5,8),true,(27981/200000)⟩⟩,
   .regular ⟨.polynomial 85,[50, 165, 173, 14, 48, 169, 154],⟨areaIndex (4,7,8),true,(24157/250000)⟩⟩, .regular ⟨.polynomial 37,[47, 39, 186, 175, 37, 59, 85],⟨areaIndex (1,7,9),true,(136723/500000)⟩⟩,
   .regular ⟨.polynomial 39,[161, 5, 194],⟨areaIndex (1,5,7),true,(115541/200000)⟩⟩, .regular ⟨.polynomial 40,[22, 196, 8],⟨areaIndex (0,2,5),true,(4667/8000)⟩⟩,
   .regular ⟨.polynomial 86,[201, 5, 60],⟨areaIndex (0,3,4),true,(191127/500000)⟩⟩, .regular ⟨.polynomial 41,[22, 198, 32],⟨areaIndex (0,3,5),true,(376681/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(376681/500000)⟩, ⟨areaIndex (0,3,4),true,(191127/500000)⟩, ⟨areaIndex (0,2,5),true,(4667/8000)⟩,
   ⟨areaIndex (1,5,7),true,(115541/200000)⟩, ⟨areaIndex (1,7,9),true,(136723/500000)⟩, ⟨areaIndex (4,7,8),true,(24157/250000)⟩,
   ⟨areaIndex (2,5,8),true,(27981/200000)⟩, ⟨areaIndex (0,4,8),true,(9889/62500)⟩, ⟨areaIndex (0,1,9),true,(6929/62500)⟩,
   ⟨areaIndex (0,1,7),true,(12593/62500)⟩, ⟨areaIndex (0,1,4),true,(273993/1000000)⟩, ⟨areaIndex (2,5,6),true,(2967/10000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 42,[201, 199, 32],⟨areaIndex (0,4,5),true,(438961/1000000)⟩⟩, .regular ⟨.polynomial 43,[200, 69, 32],⟨areaIndex (0,5,8),true,(385421/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[201, 24, 29],⟨areaIndex (0,5,9),true,(301923/500000)⟩⟩, .regular ⟨.polynomial 44,[21, 193, 188],⟨areaIndex (1,2,3),true,(422891/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[90, 192, 152],⟨areaIndex (1,2,5),false,(64483/100000)⟩⟩, .regular ⟨.polynomial 89,[18, 194, 67],⟨areaIndex (1,3,4),true,(416417/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[196, 10, 70],⟨areaIndex (1,3,9),true,(230931/500000)⟩⟩, .regular ⟨.polynomial 45,[192, 22, 45],⟨areaIndex (2,3,4),true,(335359/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 69, 179],⟨areaIndex (2,5,7),true,(73331/200000)⟩⟩, .regular ⟨.polynomial 49,[4],⟨areaIndex (1,2,3),false,(64483/100000)⟩⟩,
   .regular ⟨.polynomial 51,[2],⟨areaIndex (2,4,5),false,(664641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[176, 199, 210, 221, 23, 171],⟨areaIndex (0,3,6),false,(272549/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,6),false,(272549/1000000)⟩, ⟨areaIndex (2,4,5),false,(664641/1000000)⟩, ⟨areaIndex (1,2,3),false,(64483/100000)⟩,
   ⟨areaIndex (2,5,7),true,(73331/200000)⟩, ⟨areaIndex (2,3,4),true,(335359/1000000)⟩, ⟨areaIndex (1,3,9),true,(230931/500000)⟩,
   ⟨areaIndex (1,3,4),true,(416417/1000000)⟩, ⟨areaIndex (1,2,5),false,(64483/100000)⟩, ⟨areaIndex (1,2,3),true,(422891/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(301923/500000)⟩, ⟨areaIndex (0,5,8),true,(385421/1000000)⟩, ⟨areaIndex (0,4,5),true,(438961/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,1,2, true⟩,[177, 200, 211, 222, 180, 7],⟨areaIndex (1,2,6),false,(156107/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,5, false⟩,[178, 201, 212, 223, 15, 55],⟨areaIndex (2,5,6),true,(297911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,5, false⟩,[179, 202, 213, 224, 14, 205],⟨areaIndex (3,5,6),true,(59243/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, false⟩,[180, 203, 214, 225, 14, 39],⟨areaIndex (4,5,6),true,(52063/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,5,7, true⟩,[181, 204, 215, 226, 214, 19],⟨areaIndex (5,6,7),true,(46521/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,5,9, true⟩,[182, 205, 216, 227, 14, 45],⟨areaIndex (5,6,9),true,(80717/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[181, 203, 32, 34, 179, 178],⟨areaIndex (0,5,7),false,(47501/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[182, 204, 33, 35, 230, 14, 171],⟨areaIndex (1,5,7),false,(780237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[183, 205, 34, 36, 21, 12],⟨areaIndex (3,4,7),true,(21273/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[184, 206, 35, 37, 20, 42, 200],⟨areaIndex (4,5,7),true,(196749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,7, false⟩,[182, 51, 20, 225, 36, 220],⟨areaIndex (0,7,8),true,(140209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[183, 52, 21, 226, 235, 19, 65],⟨areaIndex (1,2,8),true,(273581/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(273581/1000000)⟩, ⟨areaIndex (0,7,8),true,(140209/1000000)⟩, ⟨areaIndex (4,5,7),true,(196749/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(21273/200000)⟩, ⟨areaIndex (1,5,7),false,(780237/1000000)⟩, ⟨areaIndex (0,5,7),false,(47501/62500)⟩,
   ⟨areaIndex (5,6,9),true,(80717/250000)⟩, ⟨areaIndex (5,6,7),true,(46521/125000)⟩, ⟨areaIndex (4,5,6),true,(52063/200000)⟩,
   ⟨areaIndex (3,5,6),true,(59243/125000)⟩, ⟨areaIndex (2,5,6),true,(297911/1000000)⟩, ⟨areaIndex (1,2,6),false,(156107/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[184, 53, 22, 227, 33, 214, 27],⟨areaIndex (1,7,8),true,(170039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[185, 54, 23, 228, 33, 18, 53],⟨areaIndex (1,8,9),true,(6113/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,3, false⟩,[184, 10, 225, 227, 38, 20, 217],⟨areaIndex (1,3,6),true,(16753/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[8, 198, 4, 25, 28, 206, 6],⟨areaIndex (3,4,8),true,(33793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[9, 199, 5, 26, 28, 97],⟨areaIndex (3,5,8),true,(42431/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,5, false⟩,[10, 200, 6, 27, 28, 7],⟨areaIndex (4,5,8),true,(153489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,9, true⟩,[20, 215, 220, 48, 38, 71, 189],⟨areaIndex (0,7,9),false,(131007/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[21, 216, 221, 49, 25, 23],⟨areaIndex (3,4,7),true,(13553/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[22, 217, 222, 50, 223, 218],⟨areaIndex (3,5,7),true,(238143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[186, 5, 222, 46, 243, 56, 234],⟨areaIndex (0,6,8),true,(106233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,5,6, false⟩,[187, 6, 223, 47, 222, 19, 18],⟨areaIndex (5,6,8),true,(194371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[15, 206, 10, 52, 228, 75, 215],⟨areaIndex (2,8,9),true,(55407/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(55407/500000)⟩, ⟨areaIndex (5,6,8),true,(194371/1000000)⟩, ⟨areaIndex (0,6,8),true,(106233/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(238143/1000000)⟩, ⟨areaIndex (3,4,7),true,(13553/125000)⟩, ⟨areaIndex (0,7,9),false,(131007/250000)⟩,
   ⟨areaIndex (4,5,8),true,(153489/1000000)⟩, ⟨areaIndex (3,5,8),true,(42431/200000)⟩, ⟨areaIndex (3,4,8),true,(33793/250000)⟩,
   ⟨areaIndex (1,3,6),true,(16753/40000)⟩, ⟨areaIndex (1,8,9),true,(6113/20000)⟩, ⟨areaIndex (1,7,8),true,(170039/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[16, 207, 11, 53, 30, 215, 4],⟨areaIndex (3,4,8),true,(68517/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,6, false⟩,[127, 4, 28, 222, 125, 25, 236],⟨areaIndex (0,6,7),false,(49147/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[128, 5, 29, 223, 221, 214],⟨areaIndex (3,7,9),true,(47789/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[28, 9, 45, 220, 219, 211, 83],⟨areaIndex (7,8,9),true,(30649/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[187, 212, 1, 8, 87, 221, 4],⟨areaIndex (2,7,8),true,(140331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[187, 85, 2, 8, 37, 83, 234],⟨areaIndex (1,2,7),true,(129711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[188, 211, 87, 13, 54, 253, 50],⟨areaIndex (0,1,8),true,(39841/200000)⟩⟩, .regular ⟨.polynomial 52,[68, 242, 29],⟨areaIndex (0,2,5),true,(292293/500000)⟩⟩,
   .regular ⟨.polynomial 53,[247, 51, 7],⟨areaIndex (0,3,4),true,(194129/500000)⟩⟩, .regular ⟨.polynomial 54,[68, 244, 30],⟨areaIndex (0,3,5),true,(150971/200000)⟩⟩,
   .regular ⟨.polynomial 55,[247, 245, 30],⟨areaIndex (0,4,5),true,(89263/200000)⟩⟩, .regular ⟨.polynomial 56,[246, 13, 12],⟨areaIndex (0,5,8),true,(98401/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(98401/250000)⟩, ⟨areaIndex (0,4,5),true,(89263/200000)⟩, ⟨areaIndex (0,3,5),true,(150971/200000)⟩,
   ⟨areaIndex (0,3,4),true,(194129/500000)⟩, ⟨areaIndex (0,2,5),true,(292293/500000)⟩, ⟨areaIndex (0,1,8),true,(39841/200000)⟩,
   ⟨areaIndex (1,2,7),true,(129711/500000)⟩, ⟨areaIndex (2,7,8),true,(140331/1000000)⟩, ⟨areaIndex (7,8,9),true,(30649/250000)⟩,
   ⟨areaIndex (3,7,9),true,(47789/500000)⟩, ⟨areaIndex (0,6,7),false,(49147/200000)⟩, ⟨areaIndex (3,4,8),true,(68517/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 91,[247, 70, 30],⟨areaIndex (0,5,9),true,(153799/250000)⟩⟩, .regular ⟨.polynomial 1,[7, 239, 234],⟨areaIndex (1,2,3),true,(222711/500000)⟩⟩,
   .regular ⟨.polynomial 57,[26, 239, 231],⟨areaIndex (1,2,4),true,(459581/1000000)⟩⟩, .regular ⟨.polynomial 58,[64, 240, 14],⟨areaIndex (1,3,4),true,(422421/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[242, 56, 13],⟨areaIndex (1,3,9),true,(57753/125000)⟩⟩, .regular ⟨.polynomial 60,[238, 68, 21],⟨areaIndex (2,3,4),true,(341137/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[239, 13, 229],⟨areaIndex (2,3,8),true,(326331/1000000)⟩⟩, .regular ⟨.polynomial 62,[61, 14, 226],⟨areaIndex (2,5,7),true,(93309/250000)⟩⟩,
   .regular ⟨.polynomial 63,[231, 17, 16],⟨areaIndex (3,8,9),true,(155587/500000)⟩⟩, .regular ⟨.polynomial 64,[228, 226, 17],⟨areaIndex (5,7,9),true,(77149/250000)⟩⟩,
   .regular ⟨.polynomial 92,[70, 11, 269, 13, 218],⟨areaIndex (0,1,4),true,(141601/500000)⟩⟩, .regular ⟨.polynomial 11,[271, 250, 270, 9, 54],⟨areaIndex (0,1,3),true,(79409/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(79409/250000)⟩, ⟨areaIndex (0,1,4),true,(141601/500000)⟩, ⟨areaIndex (5,7,9),true,(77149/250000)⟩,
   ⟨areaIndex (3,8,9),true,(155587/500000)⟩, ⟨areaIndex (2,5,7),true,(93309/250000)⟩, ⟨areaIndex (2,3,8),true,(326331/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(341137/1000000)⟩, ⟨areaIndex (1,3,9),true,(57753/125000)⟩, ⟨areaIndex (1,3,4),true,(422421/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(459581/1000000)⟩, ⟨areaIndex (1,2,3),true,(222711/500000)⟩, ⟨areaIndex (0,5,9),true,(153799/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 11,[272, 251, 271, 10, 227],⟨areaIndex (1,2,5),true,(454177/1000000)⟩⟩, .regular ⟨.polynomial 93,[273, 8, 1, 254, 51],⟨areaIndex (0,1,9),true,(22489/200000)⟩⟩,
   .regular ⟨.polynomial 94,[273, 9, 0, 253, 229],⟨areaIndex (1,5,9),true,(501793/1000000)⟩⟩, .regular ⟨.polynomial 65,[275, 103, 19, 256, 58],⟨areaIndex (0,2,9),true,(109513/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 247, 257, 250, 54],⟨areaIndex (2,5,9),true,(44683/250000)⟩⟩, .regular ⟨.polynomial 66,[5, 251, 19, 15, 217],⟨areaIndex (0,2,3),true,(591901/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[6, 242, 20, 13, 218],⟨areaIndex (0,3,9),true,(287661/500000)⟩⟩, .regular ⟨.polynomial 67,[15, 252, 257, 13, 57],⟨areaIndex (3,4,7),true,(110123/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[279, 74, 20, 7, 229],⟨areaIndex (1,5,8),true,(11241/40000)⟩⟩, .regular ⟨.polynomial 14,[280, 248, 22, 260, 229],⟨areaIndex (1,4,5),true,(117187/250000)⟩⟩,
   .regular ⟨.polynomial 15,[24, 258, 269, 261, 235],⟨areaIndex (3,5,6),true,(474381/1000000)⟩⟩, .regular ⟨.polynomial 16,[24, 259, 270, 1, 236],⟨areaIndex (4,5,6),true,(53559/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(53559/200000)⟩, ⟨areaIndex (3,5,6),true,(474381/1000000)⟩, ⟨areaIndex (1,4,5),true,(117187/250000)⟩,
   ⟨areaIndex (1,5,8),true,(11241/40000)⟩, ⟨areaIndex (3,4,7),true,(110123/1000000)⟩, ⟨areaIndex (0,3,9),true,(287661/500000)⟩,
   ⟨areaIndex (0,2,3),true,(591901/1000000)⟩, ⟨areaIndex (2,5,9),true,(44683/250000)⟩, ⟨areaIndex (0,2,9),true,(109513/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(501793/1000000)⟩, ⟨areaIndex (0,1,9),true,(22489/200000)⟩, ⟨areaIndex (1,2,5),true,(454177/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 71,[271, 3, 24, 260, 237],⟨areaIndex (5,6,8),true,(24679/125000)⟩⟩, .regular ⟨.polynomial 17,[272, 10, 24, 261, 238],⟨areaIndex (5,6,9),true,(32689/100000)⟩⟩,
   .regular ⟨.polynomial 96,[30, 253, 27, 260, 234],⟨areaIndex (2,4,5),true,(459951/1000000)⟩⟩, .regular ⟨.polynomial 97,[28, 251, 26, 254, 235],⟨areaIndex (4,5,9),true,(208493/500000)⟩⟩,
   .regular ⟨.polynomial 19,[30, 247, 28, 43, 57],⟨areaIndex (3,5,8),true,(2157/10000)⟩⟩, .regular ⟨.polynomial 98,[100, 265, 276, 50, 152],⟨areaIndex (0,1,6),true,(24051/250000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 250, 278, 258, 47],⟨areaIndex (2,4,9),true,(129547/1000000)⟩⟩, .regular ⟨.polynomial 99,[270, 15, 255, 291, 26, 35, 242],⟨areaIndex (1,5,9),true,(8228/15625)⟩⟩,
   .regular ⟨.polynomial 100,[252, 14, 260, 35, 1, 94, 239],⟨areaIndex (2,4,7),true,(142341/1000000)⟩⟩, .regular ⟨.polynomial 101,[31, 34, 267, 22, 20, 36, 233],⟨areaIndex (0,2,4),true,(301951/500000)⟩⟩,
   .regular ⟨.polynomial 102,[251, 0, 46, 35, 17, 89, 239],⟨areaIndex (2,5,8),true,(38039/250000)⟩⟩, .regular ⟨.polynomial 27,[33, 282, 269, 5, 22, 106, 235],⟨areaIndex (0,2,6),true,(204473/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(204473/1000000)⟩, ⟨areaIndex (2,5,8),true,(38039/250000)⟩, ⟨areaIndex (0,2,4),true,(301951/500000)⟩,
   ⟨areaIndex (2,4,7),true,(142341/1000000)⟩, ⟨areaIndex (1,5,9),true,(8228/15625)⟩, ⟨areaIndex (2,4,9),true,(129547/1000000)⟩,
   ⟨areaIndex (0,1,6),true,(24051/250000)⟩, ⟨areaIndex (3,5,8),true,(2157/10000)⟩, ⟨areaIndex (4,5,9),true,(208493/500000)⟩,
   ⟨areaIndex (2,4,5),true,(459951/1000000)⟩, ⟨areaIndex (5,6,9),true,(32689/100000)⟩, ⟨areaIndex (5,6,8),true,(24679/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 28,[32, 283, 263, 6, 275, 285, 72],⟨areaIndex (1,4,5),true,(94501/200000)⟩⟩, .regular ⟨.polynomial 28,[33, 284, 264, 7, 276, 286, 236],⟨areaIndex (0,3,6),true,(38601/200000)⟩⟩,
   .regular ⟨.polynomial 74,[262, 8, 6, 0, 33, 285, 238],⟨areaIndex (0,6,9),true,(213641/1000000)⟩⟩, .regular ⟨.polynomial 103,[65, 53, 258, 288, 92, 286, 49],⟨areaIndex (4,5,8),true,(156821/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[264, 45, 8, 291, 35, 40, 240],⟨areaIndex (0,8,9),true,(74609/200000)⟩⟩, .regular ⟨.polynomial 105,[42, 63, 13, 46, 40, 278, 246],⟨areaIndex (1,5,8),true,(314419/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[30, 34, 44, 48, 301, 275, 242],⟨areaIndex (0,2,7),true,(171993/500000)⟩⟩, .regular ⟨.polynomial 81,[303, 58, 47, 281, 302, 276, 86],⟨areaIndex (0,3,7),true,(31779/200000)⟩⟩,
   .regular ⟨.polynomial 31,[304, 15, 31, 295, 303, 37, 253],⟨areaIndex (1,3,8),true,(9893/50000)⟩⟩, .regular ⟨.polynomial 106,[269, 274, 28, 56, 276, 5, 183],⟨areaIndex (4,8,9),true,(114243/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[306, 23, 44, 293, 28, 282, 242],⟨areaIndex (0,1,3),true,(331703/1000000)⟩⟩, .regular ⟨.polynomial 32,[307, 24, 45, 294, 29, 283, 262],⟨areaIndex (2,5,6),true,(62349/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(62349/200000)⟩, ⟨areaIndex (0,1,3),true,(331703/1000000)⟩, ⟨areaIndex (4,8,9),true,(114243/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(9893/50000)⟩, ⟨areaIndex (0,3,7),true,(31779/200000)⟩, ⟨areaIndex (0,2,7),true,(171993/500000)⟩,
   ⟨areaIndex (1,5,8),true,(314419/1000000)⟩, ⟨areaIndex (0,8,9),true,(74609/200000)⟩, ⟨areaIndex (4,5,8),true,(156821/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(213641/1000000)⟩, ⟨areaIndex (0,3,6),true,(38601/200000)⟩, ⟨areaIndex (1,4,5),true,(94501/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 82,[308, 24, 45, 295, 14, 284, 244],⟨areaIndex (0,1,4),true,(292113/1000000)⟩⟩, .regular ⟨.polynomial 83,[309, 80, 55, 296, 6, 285, 245],⟨areaIndex (0,1,7),true,(13379/62500)⟩⟩,
   .regular ⟨.polynomial 33,[310, 24, 291, 297, 34, 286, 246],⟨areaIndex (0,1,9),true,(116163/1000000)⟩⟩, .regular ⟨.polynomial 107,[46, 298, 32, 287, 0, 28, 266],⟨areaIndex (5,6,9),true,(67223/200000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 271, 289, 298, 57, 78, 80],⟨areaIndex (0,4,8),true,(167771/1000000)⟩⟩, .regular ⟨.polynomial 37,[51, 43, 292, 281, 40, 62, 191],⟨areaIndex (1,7,9),true,(288217/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[270, 7, 52],⟨areaIndex (0,2,3),true,(624021/1000000)⟩⟩, .regular ⟨.polynomial 108,[271, 8, 266],⟨areaIndex (1,2,3),false,(318497/500000)⟩⟩,
   .regular ⟨.polynomial 109,[272, 7, 266],⟨areaIndex (1,2,4),false,(358031/500000)⟩⟩, .regular ⟨.polynomial 110,[27, 304, 293],⟨areaIndex (0,1,5),true,(70551/250000)⟩⟩,
   .regular ⟨.polynomial 39,[271, 8, 304],⟨areaIndex (1,5,7),true,(590281/1000000)⟩⟩, .regular ⟨.polynomial 40,[23, 306, 11],⟨areaIndex (0,2,5),true,(304609/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(304609/500000)⟩, ⟨areaIndex (1,5,7),true,(590281/1000000)⟩, ⟨areaIndex (0,1,5),true,(70551/250000)⟩,
   ⟨areaIndex (1,2,4),false,(358031/500000)⟩, ⟨areaIndex (1,2,3),false,(318497/500000)⟩, ⟨areaIndex (0,2,3),true,(624021/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(288217/1000000)⟩, ⟨areaIndex (0,4,8),true,(167771/1000000)⟩, ⟨areaIndex (5,6,9),true,(67223/200000)⟩,
   ⟨areaIndex (0,1,9),true,(116163/1000000)⟩, ⟨areaIndex (0,1,7),true,(13379/62500)⟩, ⟨areaIndex (0,1,4),true,(292113/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 41,[22, 307, 37],⟨areaIndex (0,3,5),true,(380193/500000)⟩⟩, .regular ⟨.polynomial 42,[310, 308, 37],⟨areaIndex (0,4,5),true,(90759/200000)⟩⟩,
   .regular ⟨.polynomial 111,[9, 21, 16],⟨areaIndex (0,4,9),true,(655059/1000000)⟩⟩, .regular ⟨.polynomial 43,[310, 77, 38],⟨areaIndex (0,5,8),true,(79333/200000)⟩⟩,
   .regular ⟨.polynomial 87,[311, 25, 12],⟨areaIndex (0,5,9),true,(160689/250000)⟩⟩, .regular ⟨.polynomial 88,[100, 301, 261],⟨areaIndex (1,2,5),false,(160763/250000)⟩⟩,
   .regular ⟨.polynomial 89,[21, 303, 77],⟨areaIndex (1,3,4),true,(213947/500000)⟩⟩, .regular ⟨.polynomial 112,[306, 62, 261],⟨areaIndex (1,5,9),true,(528329/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[306, 14, 77],⟨areaIndex (1,3,9),true,(95359/200000)⟩⟩, .regular ⟨.polynomial 45,[302, 36, 49],⟨areaIndex (2,3,4),true,(43183/125000)⟩⟩,
   .regular ⟨.polynomial 47,[35, 77, 289],⟨areaIndex (2,5,7),true,(385487/1000000)⟩⟩, .regular ⟨.polynomial 51,[1],⟨areaIndex (2,4,5),false,(81817/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(81817/125000)⟩, ⟨areaIndex (2,5,7),true,(385487/1000000)⟩, ⟨areaIndex (2,3,4),true,(43183/125000)⟩,
   ⟨areaIndex (1,3,9),true,(95359/200000)⟩, ⟨areaIndex (1,5,9),true,(528329/1000000)⟩, ⟨areaIndex (1,3,4),true,(213947/500000)⟩,
   ⟨areaIndex (1,2,5),false,(160763/250000)⟩, ⟨areaIndex (0,5,9),true,(160689/250000)⟩, ⟨areaIndex (0,5,8),true,(79333/200000)⟩,
   ⟨areaIndex (0,4,9),true,(655059/1000000)⟩, ⟨areaIndex (0,4,5),true,(90759/200000)⟩, ⟨areaIndex (0,3,5),true,(380193/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[285, 308, 319, 42, 25, 280],⟨areaIndex (0,3,6),false,(53573/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, true⟩,[286, 309, 320, 43, 289, 7],⟨areaIndex (1,2,6),false,(77869/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,5, false⟩,[287, 310, 321, 44, 13, 313],⟨areaIndex (3,5,6),true,(119/250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, false⟩,[288, 311, 322, 45, 13, 38],⟨areaIndex (4,5,6),true,(67771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,5,7, true⟩,[289, 312, 323, 46, 322, 17],⟨areaIndex (5,6,7),true,(46981/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,5,8, true⟩,[290, 313, 324, 47, 13, 35],⟨areaIndex (5,6,8),true,(2081/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,5,9, true⟩,[291, 314, 325, 48, 13, 10],⟨areaIndex (5,6,9),true,(342721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[290, 312, 35, 36, 288, 287],⟨areaIndex (0,5,7),false,(47451/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,9, true⟩,[291, 313, 36, 37, 64, 287],⟨areaIndex (0,7,9),false,(517311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[292, 314, 37, 38, 23, 15, 281],⟨areaIndex (1,5,7),false,(776899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[293, 315, 38, 39, 21, 316],⟨areaIndex (3,5,7),true,(239657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[294, 316, 39, 40, 21, 56, 310],⟨areaIndex (4,5,7),true,(20563/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(20563/100000)⟩, ⟨areaIndex (3,5,7),true,(239657/1000000)⟩, ⟨areaIndex (1,5,7),false,(776899/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(517311/1000000)⟩, ⟨areaIndex (0,5,7),false,(47451/62500)⟩, ⟨areaIndex (5,6,9),true,(342721/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(2081/10000)⟩, ⟨areaIndex (5,6,7),true,(46981/125000)⟩, ⟨areaIndex (4,5,6),true,(67771/250000)⟩,
   ⟨areaIndex (3,5,6),true,(119/250)⟩, ⟨areaIndex (1,2,6),false,(77869/250000)⟩, ⟨areaIndex (0,3,6),false,(53573/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 6,0,1, false⟩,[292, 9, 331, 46, 37, 26],⟨areaIndex (0,1,6),true,(96947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,7, false⟩,[293, 56, 21, 336, 41, 331],⟨areaIndex (0,7,8),true,(144963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[294, 57, 22, 337, 346, 84, 73],⟨areaIndex (1,2,8),true,(145011/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[295, 58, 23, 338, 37, 325, 28],⟨areaIndex (1,7,8),true,(87613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[296, 59, 24, 339, 37, 19, 20],⟨areaIndex (1,8,9),true,(161137/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,3, false⟩,[295, 13, 336, 338, 42, 22, 328],⟨areaIndex (1,3,6),true,(21579/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[10, 309, 4, 26, 29, 7],⟨areaIndex (3,5,8),true,(54589/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,5, false⟩,[11, 310, 5, 27, 29, 7],⟨areaIndex (4,5,8),true,(81511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[36, 325, 330, 98, 25, 22],⟨areaIndex (3,4,7),true,(28227/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[37, 326, 331, 99, 332, 327],⟨areaIndex (3,5,7),true,(241073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,6, true⟩,[37, 323, 331, 7, 9, 58, 343],⟨areaIndex (0,6,8),true,(10799/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[13, 314, 7, 53, 336, 78, 323],⟨areaIndex (2,8,9),true,(7021/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(7021/62500)⟩, ⟨areaIndex (0,6,8),true,(10799/100000)⟩, ⟨areaIndex (3,5,7),true,(241073/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(28227/250000)⟩, ⟨areaIndex (4,5,8),true,(81511/500000)⟩, ⟨areaIndex (3,5,8),true,(54589/250000)⟩,
   ⟨areaIndex (1,3,6),true,(21579/50000)⟩, ⟨areaIndex (1,8,9),true,(161137/500000)⟩, ⟨areaIndex (1,7,8),true,(87613/500000)⟩,
   ⟨areaIndex (1,2,8),true,(145011/500000)⟩, ⟨areaIndex (0,7,8),true,(144963/1000000)⟩, ⟨areaIndex (0,1,6),true,(96947/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[14, 315, 8, 54, 29, 323, 3],⟨areaIndex (3,4,8),true,(70573/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[235, 3, 26, 330, 328, 321],⟨areaIndex (3,7,9),true,(47939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[26, 6, 63, 327, 326, 318, 88],⟨areaIndex (7,8,9),true,(123633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[294, 319, 1, 6, 92, 328, 3],⟨areaIndex (2,7,8),true,(142107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[294, 90, 2, 6, 45, 40, 84],⟨areaIndex (0,2,7),true,(367931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[295, 91, 3, 7, 99, 88, 342],⟨areaIndex (1,2,7),true,(272273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[296, 319, 93, 11, 55, 44, 51],⟨areaIndex (0,1,8),true,(8233/40000)⟩⟩, .regular ⟨.polynomial 0,[18, 350, 339],⟨areaIndex (0,1,5),true,(282947/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[355, 51, 7],⟨areaIndex (0,3,4),true,(401917/1000000)⟩⟩, .regular ⟨.polynomial 54,[67, 352, 30],⟨areaIndex (0,3,5),true,(152401/200000)⟩⟩,
   .regular ⟨.polynomial 55,[355, 353, 30],⟨areaIndex (0,4,5),true,(114271/250000)⟩⟩, .regular ⟨.polynomial 56,[354, 12, 29],⟨areaIndex (0,5,8),true,(40909/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(40909/100000)⟩, ⟨areaIndex (0,4,5),true,(114271/250000)⟩, ⟨areaIndex (0,3,5),true,(152401/200000)⟩,
   ⟨areaIndex (0,3,4),true,(401917/1000000)⟩, ⟨areaIndex (0,1,5),true,(282947/1000000)⟩, ⟨areaIndex (0,1,8),true,(8233/40000)⟩,
   ⟨areaIndex (1,2,7),true,(272273/1000000)⟩, ⟨areaIndex (0,2,7),true,(367931/1000000)⟩, ⟨areaIndex (2,7,8),true,(142107/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(123633/1000000)⟩, ⟨areaIndex (3,7,9),true,(47939/500000)⟩, ⟨areaIndex (3,4,8),true,(70573/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 91,[355, 69, 29],⟨areaIndex (0,5,9),true,(324681/500000)⟩⟩, .regular ⟨.polynomial 1,[7, 347, 342],⟨areaIndex (1,2,3),true,(458273/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[23, 347, 339],⟨areaIndex (1,2,4),true,(238011/500000)⟩⟩, .regular ⟨.polynomial 58,[66, 348, 14],⟨areaIndex (1,3,4),true,(216003/500000)⟩⟩,
   .regular ⟨.polynomial 59,[350, 58, 14],⟨areaIndex (1,3,9),true,(95419/200000)⟩⟩, .regular ⟨.polynomial 60,[346, 80, 20],⟨areaIndex (2,3,4),true,(348249/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[347, 14, 337],⟨areaIndex (2,3,8),true,(328107/1000000)⟩⟩, .regular ⟨.polynomial 63,[338, 17, 16],⟨areaIndex (3,8,9),true,(312511/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[335, 333, 17],⟨areaIndex (5,7,9),true,(309633/1000000)⟩⟩, .regular ⟨.polynomial 92,[70, 10, 13, 12, 325],⟨areaIndex (0,1,4),true,(301513/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[378, 357, 14, 8, 333],⟨areaIndex (1,2,5),true,(233069/500000)⟩⟩, .regular ⟨.polynomial 93,[379, 6, 72, 360, 63],⟨areaIndex (0,1,9),true,(118083/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(118083/1000000)⟩, ⟨areaIndex (1,2,5),true,(233069/500000)⟩, ⟨areaIndex (0,1,4),true,(301513/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(309633/1000000)⟩, ⟨areaIndex (3,8,9),true,(312511/1000000)⟩, ⟨areaIndex (2,3,8),true,(328107/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(348249/1000000)⟩, ⟨areaIndex (1,3,9),true,(95419/200000)⟩, ⟨areaIndex (1,3,4),true,(216003/500000)⟩,
   ⟨areaIndex (1,2,4),true,(238011/500000)⟩, ⟨areaIndex (1,2,3),true,(458273/1000000)⟩, ⟨areaIndex (0,5,9),true,(324681/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 65,[380, 103, 60, 361, 54],⟨areaIndex (0,2,9),true,(22791/200000)⟩⟩, .regular ⟨.polynomial 95,[74, 345, 15, 8, 321],⟨areaIndex (0,3,9),true,(75017/125000)⟩⟩,
   .regular ⟨.polynomial 67,[10, 355, 360, 8, 66],⟨areaIndex (3,4,7),true,(22783/200000)⟩⟩, .regular ⟨.polynomial 14,[19, 350, 16, 362, 331],⟨areaIndex (1,4,5),true,(119941/250000)⟩⟩,
   .regular ⟨.polynomial 15,[18, 360, 371, 363, 337],⟨areaIndex (3,5,6),true,(238237/500000)⟩⟩, .regular ⟨.polynomial 16,[18, 361, 372, 1, 338],⟨areaIndex (4,5,6),true,(274171/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[373, 84, 18, 362, 339],⟨areaIndex (5,6,8),true,(211737/1000000)⟩⟩, .regular ⟨.polynomial 17,[374, 59, 18, 363, 340],⟨areaIndex (5,6,9),true,(172327/500000)⟩⟩,
   .regular ⟨.polynomial 96,[68, 355, 21, 362, 336],⟨areaIndex (2,4,5),true,(472161/1000000)⟩⟩, .regular ⟨.polynomial 97,[22, 353, 20, 356, 337],⟨areaIndex (4,5,9),true,(42909/100000)⟩⟩,
   .regular ⟨.polynomial 19,[24, 349, 22, 36, 50],⟨areaIndex (3,5,8),true,(223239/1000000)⟩⟩, .regular ⟨.polynomial 113,[24, 350, 23, 47, 51],⟨areaIndex (4,5,8),true,(16679/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(16679/100000)⟩, ⟨areaIndex (3,5,8),true,(223239/1000000)⟩, ⟨areaIndex (4,5,9),true,(42909/100000)⟩,
   ⟨areaIndex (2,4,5),true,(472161/1000000)⟩, ⟨areaIndex (5,6,9),true,(172327/500000)⟩, ⟨areaIndex (5,6,8),true,(211737/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(274171/1000000)⟩, ⟨areaIndex (3,5,6),true,(238237/500000)⟩, ⟨areaIndex (1,4,5),true,(119941/250000)⟩,
   ⟨areaIndex (3,4,7),true,(22783/200000)⟩, ⟨areaIndex (0,3,9),true,(75017/125000)⟩, ⟨areaIndex (0,2,9),true,(22791/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 98,[94, 368, 379, 42, 255],⟨areaIndex (0,1,6),true,(49517/500000)⟩⟩, .regular ⟨.polynomial 24,[12, 353, 70, 361, 52],⟨areaIndex (2,4,9),true,(553/4000)⟩⟩,
   .regular ⟨.polynomial 114,[13, 17, 25, 362, 53],⟨areaIndex (2,5,9),true,(92473/500000)⟩⟩, .regular ⟨.polynomial 99,[374, 14, 359, 395, 22, 75, 346],⟨areaIndex (1,5,9),true,(556521/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[356, 81, 364, 31, 2, 92, 343],⟨areaIndex (2,4,7),true,(37653/250000)⟩⟩, .regular ⟨.polynomial 101,[27, 30, 371, 19, 18, 32, 337],⟨areaIndex (0,2,4),true,(640347/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[355, 0, 42, 31, 3, 85, 343],⟨areaIndex (2,5,8),true,(80639/500000)⟩⟩, .regular ⟨.polynomial 27,[29, 386, 373, 6, 20, 101, 339],⟨areaIndex (0,2,6),true,(212599/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[28, 387, 367, 7, 379, 389, 67],⟨areaIndex (1,4,5),true,(485077/1000000)⟩⟩, .regular ⟨.polynomial 28,[29, 388, 368, 8, 380, 390, 340],⟨areaIndex (0,3,6),true,(12171/62500)⟩⟩,
   .regular ⟨.polynomial 74,[366, 9, 6, 0, 29, 389, 342],⟨areaIndex (0,6,9),true,(13991/62500)⟩⟩, .regular ⟨.polynomial 115,[33, 35, 377, 40, 24, 394, 343],⟨areaIndex (0,2,8),true,(198319/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(198319/500000)⟩, ⟨areaIndex (0,6,9),true,(13991/62500)⟩, ⟨areaIndex (0,3,6),true,(12171/62500)⟩,
   ⟨areaIndex (1,4,5),true,(485077/1000000)⟩, ⟨areaIndex (0,2,6),true,(212599/1000000)⟩, ⟨areaIndex (2,5,8),true,(80639/500000)⟩,
   ⟨areaIndex (0,2,4),true,(640347/1000000)⟩, ⟨areaIndex (2,4,7),true,(37653/250000)⟩, ⟨areaIndex (1,5,9),true,(556521/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(92473/500000)⟩, ⟨areaIndex (2,4,9),true,(553/4000)⟩, ⟨areaIndex (0,1,6),true,(49517/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 104,[368, 41, 8, 395, 31, 36, 344],⟨areaIndex (0,8,9),true,(78793/200000)⟩⟩, .regular ⟨.polynomial 105,[38, 56, 15, 42, 36, 382, 350],⟨areaIndex (1,5,8),true,(336373/1000000)⟩⟩,
   .regular ⟨.polynomial 116,[380, 26, 40, 387, 86, 33, 357],⟨areaIndex (1,5,9),true,(8702/15625)⟩⟩, .regular ⟨.polynomial 81,[407, 53, 87, 385, 43, 380, 81],⟨areaIndex (0,3,7),true,(40973/250000)⟩⟩,
   .regular ⟨.polynomial 31,[408, 17, 29, 399, 44, 33, 357],⟨areaIndex (1,3,8),true,(20251/100000)⟩⟩, .regular ⟨.polynomial 106,[373, 378, 14, 52, 380, 17, 287],⟨areaIndex (4,8,9),true,(58521/500000)⟩⟩,
   .regular ⟨.polynomial 32,[410, 25, 40, 397, 95, 386, 346],⟨areaIndex (0,1,3),true,(34203/100000)⟩⟩, .regular ⟨.polynomial 32,[411, 26, 41, 398, 96, 387, 366],⟨areaIndex (2,5,6),true,(6429/20000)⟩⟩,
   .regular ⟨.polynomial 82,[412, 26, 41, 399, 14, 388, 348],⟨areaIndex (0,1,4),true,(305117/1000000)⟩⟩, .regular ⟨.polynomial 83,[413, 76, 51, 400, 52, 389, 349],⟨areaIndex (0,1,7),true,(44589/200000)⟩⟩,
   .regular ⟨.polynomial 33,[414, 26, 395, 401, 33, 390, 350],⟨areaIndex (0,1,9),true,(30259/250000)⟩⟩, .regular ⟨.polynomial 107,[42, 402, 33, 391, 0, 30, 370],⟨areaIndex (5,6,9),true,(87507/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(87507/250000)⟩, ⟨areaIndex (0,1,9),true,(30259/250000)⟩, ⟨areaIndex (0,1,7),true,(44589/200000)⟩,
   ⟨areaIndex (0,1,4),true,(305117/1000000)⟩, ⟨areaIndex (2,5,6),true,(6429/20000)⟩, ⟨areaIndex (0,1,3),true,(34203/100000)⟩,
   ⟨areaIndex (4,8,9),true,(58521/500000)⟩, ⟨areaIndex (1,3,8),true,(20251/100000)⟩, ⟨areaIndex (0,3,7),true,(40973/250000)⟩,
   ⟨areaIndex (1,5,9),true,(8702/15625)⟩, ⟨areaIndex (1,5,8),true,(336373/1000000)⟩, ⟨areaIndex (0,8,9),true,(78793/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 35,[3, 375, 393, 402, 53, 72, 74],⟨areaIndex (0,4,8),true,(87039/500000)⟩⟩, .regular ⟨.polynomial 37,[47, 40, 396, 385, 38, 59, 295],⟨areaIndex (1,7,9),true,(4602/15625)⟩⟩,
   .regular ⟨.polynomial 108,[374, 7, 48],⟨areaIndex (0,2,3),true,(647199/1000000)⟩⟩, .regular ⟨.polynomial 108,[375, 8, 370],⟨areaIndex (1,2,3),false,(626667/1000000)⟩⟩,
   .regular ⟨.polynomial 109,[376, 7, 370],⟨areaIndex (1,2,4),false,(351529/500000)⟩⟩, .regular ⟨.polynomial 110,[28, 408, 397],⟨areaIndex (0,1,5),true,(142517/500000)⟩⟩,
   .regular ⟨.polynomial 117,[18, 5, 391],⟨areaIndex (0,2,4),true,(165929/250000)⟩⟩, .regular ⟨.polynomial 40,[23, 410, 11],⟨areaIndex (0,2,5),true,(627049/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[415, 7, 67],⟨areaIndex (0,3,4),true,(12757/31250)⟩⟩, .regular ⟨.polynomial 41,[23, 412, 40],⟨areaIndex (0,3,5),true,(76421/100000)⟩⟩,
   .regular ⟨.polynomial 42,[415, 413, 40],⟨areaIndex (0,4,5),true,(460171/1000000)⟩⟩, .regular ⟨.polynomial 111,[10, 22, 17],⟨areaIndex (0,4,9),true,(137017/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(137017/200000)⟩, ⟨areaIndex (0,4,5),true,(460171/1000000)⟩, ⟨areaIndex (0,3,5),true,(76421/100000)⟩,
   ⟨areaIndex (0,3,4),true,(12757/31250)⟩, ⟨areaIndex (0,2,5),true,(627049/1000000)⟩, ⟨areaIndex (0,2,4),true,(165929/250000)⟩,
   ⟨areaIndex (0,1,5),true,(142517/500000)⟩, ⟨areaIndex (1,2,4),false,(351529/500000)⟩, ⟨areaIndex (1,2,3),false,(626667/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(647199/1000000)⟩, ⟨areaIndex (1,7,9),true,(4602/15625)⟩, ⟨areaIndex (0,4,8),true,(87039/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 43,[415, 73, 41],⟨areaIndex (0,5,8),true,(412727/1000000)⟩⟩, .regular ⟨.polynomial 87,[416, 26, 13],⟨areaIndex (0,5,9),true,(166721/250000)⟩⟩,
   .regular ⟨.polynomial 88,[96, 406, 366],⟨areaIndex (1,2,5),false,(321157/500000)⟩⟩, .regular ⟨.polynomial 89,[22, 408, 74],⟨areaIndex (1,3,4),true,(27291/62500)⟩⟩,
   .regular ⟨.polynomial 90,[410, 14, 74],⟨areaIndex (1,3,9),true,(241703/500000)⟩⟩, .regular ⟨.polynomial 118,[27, 85, 392],⟨areaIndex (1,5,7),true,(604599/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[407, 37, 51],⟨areaIndex (2,3,4),true,(357527/1000000)⟩⟩, .regular ⟨.polynomial 47,[36, 75, 394],⟨areaIndex (2,5,7),true,(79277/200000)⟩⟩,
   .regular ⟨.polynomial 51,[1],⟨areaIndex (2,4,5),false,(642473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[390, 413, 424, 44, 26, 385],⟨areaIndex (0,3,6),false,(132421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,1,2, true⟩,[391, 414, 425, 45, 394, 7],⟨areaIndex (1,2,6),false,(31117/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,5, false⟩,[392, 415, 426, 46, 13, 418],⟨areaIndex (3,5,6),true,(477119/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(477119/1000000)⟩, ⟨areaIndex (1,2,6),false,(31117/100000)⟩, ⟨areaIndex (0,3,6),false,(132421/500000)⟩,
   ⟨areaIndex (2,4,5),false,(642473/1000000)⟩, ⟨areaIndex (2,5,7),true,(79277/200000)⟩, ⟨areaIndex (2,3,4),true,(357527/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(604599/1000000)⟩, ⟨areaIndex (1,3,9),true,(241703/500000)⟩, ⟨areaIndex (1,3,4),true,(27291/62500)⟩,
   ⟨areaIndex (1,2,5),false,(321157/500000)⟩, ⟨areaIndex (0,5,9),true,(166721/250000)⟩, ⟨areaIndex (0,5,8),true,(412727/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,4,5, false⟩,[393, 416, 427, 47, 13, 39],⟨areaIndex (4,5,6),true,(276629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,5,8, true⟩,[394, 417, 428, 48, 12, 35],⟨areaIndex (5,6,8),true,(109613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,5,9, true⟩,[395, 418, 429, 49, 12, 35],⟨areaIndex (5,6,9),true,(44769/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[394, 416, 35, 82, 392, 391],⟨areaIndex (0,5,7),false,(189643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,9, true⟩,[395, 417, 36, 83, 63, 391],⟨areaIndex (0,7,9),false,(127743/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[396, 418, 37, 84, 23, 14, 385],⟨areaIndex (1,5,7),false,(387153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[397, 419, 38, 85, 22, 324],⟨areaIndex (2,5,7),false,(549817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[398, 420, 39, 86, 22, 12],⟨areaIndex (3,4,7),true,(118393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[399, 421, 40, 87, 22, 422],⟨areaIndex (3,5,7),true,(30613/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[400, 422, 41, 88, 22, 60, 416],⟨areaIndex (4,5,7),true,(211059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,0,1, false⟩,[398, 10, 437, 48, 39, 28],⟨areaIndex (0,1,6),true,(99219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,7, false⟩,[399, 60, 22, 442, 43, 437],⟨areaIndex (0,7,8),true,(75103/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(75103/500000)⟩, ⟨areaIndex (0,1,6),true,(99219/1000000)⟩, ⟨areaIndex (4,5,7),true,(211059/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(30613/125000)⟩, ⟨areaIndex (3,4,7),true,(118393/1000000)⟩, ⟨areaIndex (2,5,7),false,(549817/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(387153/500000)⟩, ⟨areaIndex (0,7,9),false,(127743/250000)⟩, ⟨areaIndex (0,5,7),false,(189643/250000)⟩,
   ⟨areaIndex (5,6,9),true,(44769/125000)⟩, ⟨areaIndex (5,6,8),true,(109613/500000)⟩, ⟨areaIndex (4,5,6),true,(276629/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[400, 61, 23, 443, 452, 82, 73],⟨areaIndex (1,2,8),true,(60749/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[401, 62, 24, 444, 39, 431, 19],⟨areaIndex (1,7,8),true,(180029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[402, 63, 25, 445, 39, 21, 47],⟨areaIndex (1,8,9),true,(337051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,3, false⟩,[401, 14, 442, 444, 44, 23, 434],⟨areaIndex (1,3,6),true,(440023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[12, 415, 4, 27, 31, 423, 8],⟨areaIndex (3,4,8),true,(72731/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[13, 416, 5, 28, 31, 8],⟨areaIndex (3,5,8),true,(226939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,5, false⟩,[14, 417, 6, 29, 31, 8],⟨areaIndex (4,5,8),true,(137/800)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[39, 432, 437, 97, 96, 55, 450],⟨areaIndex (0,7,8),true,(38701/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[40, 433, 438, 98, 439, 434],⟨areaIndex (3,5,7),true,(122523/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,6, true⟩,[40, 430, 438, 8, 10, 61, 450],⟨areaIndex (0,6,8),true,(109643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[16, 421, 8, 56, 443, 67, 430],⟨areaIndex (2,8,9),true,(114377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[341, 2, 27, 436, 434, 427],⟨areaIndex (3,7,9),true,(19257/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(19257/200000)⟩, ⟨areaIndex (2,8,9),true,(114377/1000000)⟩, ⟨areaIndex (0,6,8),true,(109643/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(122523/500000)⟩, ⟨areaIndex (0,7,8),true,(38701/250000)⟩, ⟨areaIndex (4,5,8),true,(137/800)⟩,
   ⟨areaIndex (3,5,8),true,(226939/1000000)⟩, ⟨areaIndex (3,4,8),true,(72731/500000)⟩, ⟨areaIndex (1,3,6),true,(440023/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(337051/1000000)⟩, ⟨areaIndex (1,7,8),true,(180029/1000000)⟩, ⟨areaIndex (1,2,8),true,(60749/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[27, 5, 65, 433, 432, 424, 87],⟨areaIndex (7,8,9),true,(62179/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[400, 425, 1, 17, 90, 434, 2],⟨areaIndex (2,7,8),true,(71581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[400, 89, 2, 5, 47, 42, 85],⟨areaIndex (0,2,7),true,(4777/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[401, 90, 3, 6, 97, 88, 448],⟨areaIndex (1,2,7),true,(279329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[402, 425, 92, 10, 57, 46, 53],⟨areaIndex (0,1,8),true,(210811/1000000)⟩⟩, .regular ⟨.polynomial 0,[18, 456, 445],⟨areaIndex (0,1,5),true,(285219/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[461, 53, 13],⟨areaIndex (0,3,4),true,(20627/50000)⟩⟩, .regular ⟨.polynomial 54,[69, 458, 31],⟨areaIndex (0,3,5),true,(152971/200000)⟩⟩,
   .regular ⟨.polynomial 55,[461, 459, 31],⟨areaIndex (0,4,5),true,(462629/1000000)⟩⟩, .regular ⟨.polynomial 56,[460, 11, 31],⟨areaIndex (0,5,8),true,(421869/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[461, 71, 31],⟨areaIndex (0,5,9),true,(10547/15625)⟩⟩, .regular ⟨.polynomial 1,[7, 453, 448],⟨areaIndex (1,2,3),true,(465329/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(465329/1000000)⟩, ⟨areaIndex (0,5,9),true,(10547/15625)⟩, ⟨areaIndex (0,5,8),true,(421869/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(462629/1000000)⟩, ⟨areaIndex (0,3,5),true,(152971/200000)⟩, ⟨areaIndex (0,3,4),true,(20627/50000)⟩,
   ⟨areaIndex (0,1,5),true,(285219/1000000)⟩, ⟨areaIndex (0,1,8),true,(210811/1000000)⟩, ⟨areaIndex (1,2,7),true,(279329/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(4777/12500)⟩, ⟨areaIndex (2,7,8),true,(71581/500000)⟩, ⟨areaIndex (7,8,9),true,(62179/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 57,[23, 453, 445],⟨areaIndex (1,2,4),true,(97949/200000)⟩⟩, .regular ⟨.polynomial 58,[68, 454, 20],⟨areaIndex (1,3,4),true,(110243/250000)⟩⟩,
   .regular ⟨.polynomial 59,[456, 60, 14],⟨areaIndex (1,3,9),true,(483813/1000000)⟩⟩, .regular ⟨.polynomial 119,[73, 25, 438],⟨areaIndex (1,5,7),true,(304701/500000)⟩⟩,
   .regular ⟨.polynomial 60,[453, 83, 32],⟨areaIndex (2,3,4),true,(72401/200000)⟩⟩, .regular ⟨.polynomial 61,[454, 15, 444],⟨areaIndex (2,3,8),true,(164581/500000)⟩⟩,
   .regular ⟨.polynomial 63,[445, 18, 17],⟨areaIndex (3,8,9),true,(313643/1000000)⟩⟩, .regular ⟨.polynomial 64,[442, 440, 18],⟨areaIndex (5,7,9),true,(155179/500000)⟩⟩,
   .regular ⟨.polynomial 6,[484, 9, 14, 103, 433],⟨areaIndex (0,1,9),true,(15367/125000)⟩⟩, .regular ⟨.polynomial 11,[485, 464, 15, 9, 440],⟨areaIndex (1,2,5),true,(47291/100000)⟩⟩,
   .regular ⟨.polynomial 65,[486, 91, 62, 467, 55],⟨areaIndex (0,2,9),true,(117567/1000000)⟩⟩, .regular ⟨.polynomial 120,[16, 460, 79, 6, 438],⟨areaIndex (3,4,7),true,(23957/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(23957/200000)⟩, ⟨areaIndex (0,2,9),true,(117567/1000000)⟩, ⟨areaIndex (1,2,5),true,(47291/100000)⟩,
   ⟨areaIndex (0,1,9),true,(15367/125000)⟩, ⟨areaIndex (5,7,9),true,(155179/500000)⟩, ⟨areaIndex (3,8,9),true,(313643/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(164581/500000)⟩, ⟨areaIndex (2,3,4),true,(72401/200000)⟩, ⟨areaIndex (1,5,7),true,(304701/500000)⟩,
   ⟨areaIndex (1,3,9),true,(483813/1000000)⟩, ⟨areaIndex (1,3,4),true,(110243/250000)⟩, ⟨areaIndex (1,2,4),true,(97949/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 14,[18, 455, 15, 467, 436],⟨areaIndex (1,4,5),true,(485461/1000000)⟩⟩, .regular ⟨.polynomial 15,[17, 465, 476, 468, 442],⟨areaIndex (3,5,6),true,(119327/250000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 466, 477, 1, 443],⟨areaIndex (4,5,6),true,(277461/1000000)⟩⟩, .regular ⟨.polynomial 121,[478, 11, 477, 467, 444],⟨areaIndex (5,6,7),true,(95361/250000)⟩⟩,
   .regular ⟨.polynomial 71,[479, 86, 18, 468, 445],⟨areaIndex (5,6,8),true,(221901/1000000)⟩⟩, .regular ⟨.polynomial 17,[480, 86, 18, 469, 446],⟨areaIndex (5,6,9),true,(360529/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[70, 461, 21, 468, 442],⟨areaIndex (2,4,5),true,(478993/1000000)⟩⟩, .regular ⟨.polynomial 97,[22, 459, 20, 462, 443],⟨areaIndex (4,5,9),true,(436173/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[24, 455, 22, 35, 52],⟨areaIndex (3,5,8),true,(230049/1000000)⟩⟩, .regular ⟨.polynomial 98,[95, 473, 484, 41, 360],⟨areaIndex (0,1,6),true,(100647/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 458, 70, 466, 53],⟨areaIndex (2,4,9),true,(146087/1000000)⟩⟩, .regular ⟨.polynomial 114,[12, 15, 24, 467, 54],⟨areaIndex (2,5,9),true,(24283/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(24283/125000)⟩, ⟨areaIndex (2,4,9),true,(146087/1000000)⟩, ⟨areaIndex (0,1,6),true,(100647/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(230049/1000000)⟩, ⟨areaIndex (4,5,9),true,(436173/1000000)⟩, ⟨areaIndex (2,4,5),true,(478993/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(360529/1000000)⟩, ⟨areaIndex (5,6,8),true,(221901/1000000)⟩, ⟨areaIndex (5,6,7),true,(95361/250000)⟩,
   ⟨areaIndex (4,5,6),true,(277461/1000000)⟩, ⟨areaIndex (3,5,6),true,(119327/250000)⟩, ⟨areaIndex (1,4,5),true,(485461/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 99,[479, 13, 464, 500, 21, 76, 451],⟨areaIndex (1,5,9),true,(35997/62500)⟩⟩, .regular ⟨.polynomial 100,[461, 82, 469, 30, 2, 93, 448],⟨areaIndex (2,4,7),true,(7859/50000)⟩⟩,
   .regular ⟨.polynomial 102,[459, 79, 39, 29, 2, 85, 447],⟨areaIndex (2,5,8),true,(168697/1000000)⟩⟩, .regular ⟨.polynomial 27,[27, 490, 477, 5, 17, 101, 443],⟨areaIndex (0,2,6),true,(216691/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[26, 491, 471, 6, 483, 493, 66],⟨areaIndex (1,4,5),true,(494329/1000000)⟩⟩, .regular ⟨.polynomial 28,[27, 492, 472, 7, 484, 494, 444],⟨areaIndex (0,3,6),true,(19621/100000)⟩⟩,
   .regular ⟨.polynomial 74,[470, 8, 5, 0, 27, 493, 446],⟨areaIndex (0,6,9),true,(230301/1000000)⟩⟩, .regular ⟨.polynomial 75,[26, 494, 474, 3, 481, 496, 70],⟨areaIndex (0,3,6),true,(49353/250000)⟩⟩,
   .regular ⟨.polynomial 115,[32, 34, 482, 39, 22, 499, 448],⟨areaIndex (0,2,8),true,(410159/1000000)⟩⟩, .regular ⟨.polynomial 104,[473, 40, 8, 500, 30, 35, 449],⟨areaIndex (0,8,9),true,(102079/250000)⟩⟩,
   .regular ⟨.polynomial 105,[37, 55, 14, 41, 35, 487, 455],⟨areaIndex (1,5,8),true,(35301/100000)⟩⟩, .regular ⟨.polynomial 116,[485, 26, 39, 492, 87, 32, 462],⟨areaIndex (1,5,9),true,(7219/12500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(7219/12500)⟩, ⟨areaIndex (1,5,8),true,(35301/100000)⟩, ⟨areaIndex (0,8,9),true,(102079/250000)⟩,
   ⟨areaIndex (0,2,8),true,(410159/1000000)⟩, ⟨areaIndex (0,3,6),true,(49353/250000)⟩, ⟨areaIndex (0,6,9),true,(230301/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(19621/100000)⟩, ⟨areaIndex (1,4,5),true,(494329/1000000)⟩, ⟨areaIndex (0,2,6),true,(216691/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(168697/1000000)⟩, ⟨areaIndex (2,4,7),true,(7859/50000)⟩, ⟨areaIndex (1,5,9),true,(35997/62500)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 81,[512, 51, 88, 490, 42, 485, 81],⟨areaIndex (0,3,7),true,(83783/500000)⟩⟩, .regular ⟨.polynomial 31,[513, 16, 27, 504, 43, 31, 462],⟨areaIndex (1,3,8),true,(20549/100000)⟩⟩,
   .regular ⟨.polynomial 32,[514, 24, 38, 501, 95, 490, 450],⟨areaIndex (0,1,3),true,(348847/1000000)⟩⟩, .regular ⟨.polynomial 32,[515, 25, 39, 502, 96, 491, 470],⟨areaIndex (2,5,6),true,(327857/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[516, 25, 39, 503, 93, 492, 452],⟨areaIndex (0,1,4),true,(156989/500000)⟩⟩, .regular ⟨.polynomial 83,[517, 25, 49, 504, 50, 493, 453],⟨areaIndex (0,1,7),true,(57211/250000)⟩⟩,
   .regular ⟨.polynomial 33,[518, 24, 499, 505, 31, 494, 454],⟨areaIndex (0,1,9),true,(1958/15625)⟩⟩, .regular ⟨.polynomial 35,[2, 478, 496, 505, 50, 69, 73],⟨areaIndex (0,4,8),true,(5579/31250)⟩⟩,
   .regular ⟨.polynomial 122,[489, 36, 57, 70, 21, 479, 73],⟨areaIndex (4,8,9),true,(15139/125000)⟩⟩, .regular ⟨.polynomial 37,[45, 37, 500, 489, 35, 57, 399],⟨areaIndex (1,7,9),true,(298237/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[478, 7, 46],⟨areaIndex (0,2,3),true,(41317/62500)⟩⟩, .regular ⟨.polynomial 108,[479, 8, 474],⟨areaIndex (1,2,3),false,(12397/20000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(12397/20000)⟩, ⟨areaIndex (0,2,3),true,(41317/62500)⟩, ⟨areaIndex (1,7,9),true,(298237/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(15139/125000)⟩, ⟨areaIndex (0,4,8),true,(5579/31250)⟩, ⟨areaIndex (0,1,9),true,(1958/15625)⟩,
   ⟨areaIndex (0,1,7),true,(57211/250000)⟩, ⟨areaIndex (0,1,4),true,(156989/500000)⟩, ⟨areaIndex (2,5,6),true,(327857/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(348847/1000000)⟩, ⟨areaIndex (1,3,8),true,(20549/100000)⟩, ⟨areaIndex (0,3,7),true,(83783/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 123,[7, 476, 469],⟨areaIndex (1,4,9),false,(386909/500000)⟩⟩, .regular ⟨.polynomial 110,[27, 512, 501],⟨areaIndex (0,1,5),true,(286647/1000000)⟩⟩,
   .regular ⟨.polynomial 124,[477, 13, 499],⟨areaIndex (0,2,7),false,(138757/250000)⟩⟩, .regular ⟨.polynomial 117,[18, 7, 496],⟨areaIndex (0,2,4),true,(681687/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[24, 515, 12],⟨areaIndex (0,2,5),true,(159387/250000)⟩⟩, .regular ⟨.polynomial 86,[520, 9, 72],⟨areaIndex (0,3,4),true,(41699/100000)⟩⟩,
   .regular ⟨.polynomial 41,[22, 517, 40],⟨areaIndex (0,3,5),true,(19193/25000)⟩⟩, .regular ⟨.polynomial 42,[520, 518, 40],⟨areaIndex (0,4,5),true,(463461/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[12, 22, 11],⟨areaIndex (0,4,9),true,(176989/250000)⟩⟩, .regular ⟨.polynomial 43,[520, 71, 40],⟨areaIndex (0,5,8),true,(13267/31250)⟩⟩,
   .regular ⟨.polynomial 87,[521, 27, 40],⟨areaIndex (0,5,9),true,(68383/100000)⟩⟩, .regular ⟨.polynomial 88,[96, 511, 471],⟨areaIndex (1,2,5),false,(80251/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,2,5),false,(80251/125000)⟩, ⟨areaIndex (0,5,9),true,(68383/100000)⟩, ⟨areaIndex (0,5,8),true,(13267/31250)⟩,
   ⟨areaIndex (0,4,9),true,(176989/250000)⟩, ⟨areaIndex (0,4,5),true,(463461/1000000)⟩, ⟨areaIndex (0,3,5),true,(19193/25000)⟩,
   ⟨areaIndex (0,3,4),true,(41699/100000)⟩, ⟨areaIndex (0,2,5),true,(159387/250000)⟩, ⟨areaIndex (0,2,4),true,(681687/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(138757/250000)⟩, ⟨areaIndex (0,1,5),true,(286647/1000000)⟩, ⟨areaIndex (1,4,9),false,(386909/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 90,[514, 14, 72],⟨areaIndex (1,3,9),true,(243761/500000)⟩⟩, .regular ⟨.polynomial 118,[26, 83, 496],⟨areaIndex (1,5,7),true,(626039/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[511, 36, 50],⟨areaIndex (2,3,4),true,(73993/200000)⟩⟩, .regular ⟨.polynomial 47,[36, 73, 498],⟨areaIndex (2,5,7),true,(404859/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[1],⟨areaIndex (2,4,5),false,(126007/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[494, 517, 528, 43, 26, 489],⟨areaIndex (0,3,6),false,(262847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,5, false⟩,[495, 518, 529, 44, 11, 521],⟨areaIndex (3,5,6),true,(239073/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, false⟩,[496, 519, 530, 45, 11, 38],⟨areaIndex (4,5,6),true,(2803/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,5,8, true⟩,[497, 520, 531, 46, 10, 33],⟨areaIndex (5,6,8),true,(227553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,5,9, true⟩,[498, 521, 532, 47, 10, 33],⟨areaIndex (5,6,9),true,(369137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[497, 519, 33, 79, 495, 494],⟨areaIndex (0,5,7),false,(758099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,9, true⟩,[498, 520, 34, 80, 60, 494],⟨areaIndex (0,7,9),false,(253103/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(253103/500000)⟩, ⟨areaIndex (0,5,7),false,(758099/1000000)⟩, ⟨areaIndex (5,6,9),true,(369137/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(227553/1000000)⟩, ⟨areaIndex (4,5,6),true,(2803/10000)⟩, ⟨areaIndex (3,5,6),true,(239073/500000)⟩,
   ⟨areaIndex (0,3,6),false,(262847/1000000)⟩, ⟨areaIndex (2,4,5),false,(126007/200000)⟩, ⟨areaIndex (2,5,7),true,(404859/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(73993/200000)⟩, ⟨areaIndex (1,5,7),true,(626039/1000000)⟩, ⟨areaIndex (1,3,9),true,(243761/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[499, 521, 35, 81, 22, 12, 488],⟨areaIndex (1,5,7),false,(48281/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[500, 522, 36, 82, 20, 427],⟨areaIndex (2,5,7),false,(272267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[501, 523, 37, 83, 20, 11],⟨areaIndex (3,4,7),true,(61779/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[502, 524, 38, 84, 20, 525],⟨areaIndex (3,5,7),true,(6221/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[503, 525, 39, 85, 20, 57, 519],⟨areaIndex (4,5,7),true,(107273/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,0,1, false⟩,[501, 10, 540, 45, 38, 27],⟨areaIndex (0,1,6),true,(6323/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[502, 57, 20, 545, 36, 532, 16],⟨areaIndex (1,7,8),true,(92421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[503, 58, 21, 546, 36, 18, 43],⟨areaIndex (1,8,9),true,(1087/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[9, 515, 96, 22, 26, 523, 5],⟨areaIndex (3,4,8),true,(74929/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[10, 516, 97, 23, 26, 5],⟨areaIndex (3,5,8),true,(233533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,5, false⟩,[11, 517, 98, 24, 26, 5],⟨areaIndex (4,5,8),true,(177003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[35, 532, 537, 91, 90, 50, 550],⟨areaIndex (0,7,8),true,(158261/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(158261/1000000)⟩, ⟨areaIndex (4,5,8),true,(177003/1000000)⟩, ⟨areaIndex (3,5,8),true,(233533/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(74929/500000)⟩, ⟨areaIndex (1,8,9),true,(1087/3125)⟩, ⟨areaIndex (1,7,8),true,(92421/500000)⟩,
   ⟨areaIndex (0,1,6),true,(6323/62500)⟩, ⟨areaIndex (4,5,7),true,(107273/500000)⟩, ⟨areaIndex (3,5,7),true,(6221/25000)⟩,
   ⟨areaIndex (3,4,7),true,(61779/500000)⟩, ⟨areaIndex (2,5,7),false,(272267/500000)⟩, ⟨areaIndex (1,5,7),false,(48281/62500)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[35, 39, 4, 537, 6, 549, 53],⟨areaIndex (0,6,8),true,(110779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[12, 520, 6, 50, 542, 61, 529],⟨areaIndex (2,8,9),true,(11723/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[440, 10, 22, 535, 533, 526],⟨areaIndex (3,7,9),true,(48337/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[22, 4, 60, 532, 531, 523, 79],⟨areaIndex (7,8,9),true,(31271/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[499, 524, 1, 13, 82, 533, 2],⟨areaIndex (2,7,8),true,(28863/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[499, 81, 2, 13, 42, 36, 78],⟨areaIndex (0,2,7),true,(391319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[500, 82, 3, 14, 90, 80, 547],⟨areaIndex (1,2,7),true,(141699/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[501, 524, 84, 9, 52, 41, 48],⟨areaIndex (0,1,8),true,(214571/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 555, 544],⟨areaIndex (0,1,5),true,(4487/15625)⟩⟩, .regular ⟨.polynomial 53,[560, 49, 12],⟨areaIndex (0,3,4),true,(210693/500000)⟩⟩,
   .regular ⟨.polynomial 54,[62, 557, 27],⟨areaIndex (0,3,5),true,(384279/500000)⟩⟩, .regular ⟨.polynomial 55,[560, 558, 27],⟨areaIndex (0,4,5),true,(4663/10000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(4663/10000)⟩, ⟨areaIndex (0,3,5),true,(384279/500000)⟩, ⟨areaIndex (0,3,4),true,(210693/500000)⟩,
   ⟨areaIndex (0,1,5),true,(4487/15625)⟩, ⟨areaIndex (0,1,8),true,(214571/1000000)⟩, ⟨areaIndex (1,2,7),true,(141699/500000)⟩,
   ⟨areaIndex (0,2,7),true,(391319/1000000)⟩, ⟨areaIndex (2,7,8),true,(28863/200000)⟩, ⟨areaIndex (7,8,9),true,(31271/250000)⟩,
   ⟨areaIndex (3,7,9),true,(48337/500000)⟩, ⟨areaIndex (2,8,9),true,(11723/100000)⟩, ⟨areaIndex (0,6,8),true,(110779/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 125,[25, 12, 531],⟨areaIndex (0,5,8),false,(253419/500000)⟩⟩, .regular ⟨.polynomial 56,[560, 12, 28],⟨areaIndex (0,5,8),true,(107833/250000)⟩⟩,
   .regular ⟨.polynomial 91,[561, 67, 28],⟨areaIndex (0,5,9),true,(346219/500000)⟩⟩, .regular ⟨.polynomial 1,[8, 553, 548],⟨areaIndex (1,2,3),true,(234699/500000)⟩⟩,
   .regular ⟨.polynomial 58,[62, 553, 19],⟨areaIndex (1,3,4),true,(112087/250000)⟩⟩, .regular ⟨.polynomial 59,[555, 55, 14],⟨areaIndex (1,3,9),true,(487911/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[67, 23, 537],⟨areaIndex (1,5,7),true,(157713/250000)⟩⟩, .regular ⟨.polynomial 60,[552, 77, 28],⟨areaIndex (2,3,4),true,(186869/500000)⟩⟩,
   .regular ⟨.polynomial 61,[553, 15, 543],⟨areaIndex (2,3,8),true,(66063/200000)⟩⟩, .regular ⟨.polynomial 62,[78, 16, 540],⟨areaIndex (2,5,7),true,(101503/250000)⟩⟩,
   .regular ⟨.polynomial 64,[541, 539, 18],⟨areaIndex (5,7,9),true,(77771/250000)⟩⟩, .regular ⟨.polynomial 6,[583, 8, 14, 96, 532],⟨areaIndex (0,1,9),true,(126653/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(126653/1000000)⟩, ⟨areaIndex (5,7,9),true,(77771/250000)⟩, ⟨areaIndex (2,5,7),true,(101503/250000)⟩,
   ⟨areaIndex (2,3,8),true,(66063/200000)⟩, ⟨areaIndex (2,3,4),true,(186869/500000)⟩, ⟨areaIndex (1,5,7),true,(157713/250000)⟩,
   ⟨areaIndex (1,3,9),true,(487911/1000000)⟩, ⟨areaIndex (1,3,4),true,(112087/250000)⟩, ⟨areaIndex (1,2,3),true,(234699/500000)⟩,
   ⟨areaIndex (0,5,9),true,(346219/500000)⟩, ⟨areaIndex (0,5,8),true,(107833/250000)⟩, ⟨areaIndex (0,5,8),false,(253419/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 92,[69, 12, 15, 14, 532],⟨areaIndex (0,1,4),true,(20147/62500)⟩⟩, .regular ⟨.polynomial 9,[16, 24, 17, 572, 12],⟨areaIndex (0,1,6),true,(102137/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[586, 565, 17, 10, 541],⟨areaIndex (1,2,5),true,(59689/125000)⟩⟩, .regular ⟨.polynomial 65,[587, 87, 58, 568, 51],⟨areaIndex (0,2,9),true,(60247/500000)⟩⟩,
   .regular ⟨.polynomial 120,[18, 561, 75, 8, 539],⟨areaIndex (3,4,7),true,(24967/200000)⟩⟩, .regular ⟨.polynomial 126,[18, 562, 76, 563, 540],⟨areaIndex (3,5,7),true,(31117/125000)⟩⟩,
   .regular ⟨.polynomial 127,[563, 554, 561, 0, 468],⟨areaIndex (3,7,9),true,(24171/250000)⟩⟩, .regular ⟨.polynomial 15,[20, 567, 578, 570, 544],⟨areaIndex (3,5,6),true,(59799/125000)⟩⟩,
   .regular ⟨.polynomial 16,[20, 568, 579, 87, 545],⟨areaIndex (4,5,6),true,(281131/1000000)⟩⟩, .regular ⟨.polynomial 121,[580, 14, 579, 569, 546],⟨areaIndex (5,6,7),true,(193861/500000)⟩⟩,
   .regular ⟨.polynomial 71,[581, 83, 20, 570, 547],⟨areaIndex (5,6,8),true,(11477/50000)⟩⟩, .regular ⟨.polynomial 17,[582, 83, 20, 571, 548],⟨areaIndex (5,6,9),true,(371657/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(371657/1000000)⟩, ⟨areaIndex (5,6,8),true,(11477/50000)⟩, ⟨areaIndex (5,6,7),true,(193861/500000)⟩,
   ⟨areaIndex (4,5,6),true,(281131/1000000)⟩, ⟨areaIndex (3,5,6),true,(59799/125000)⟩, ⟨areaIndex (3,7,9),true,(24171/250000)⟩,
   ⟨areaIndex (3,5,7),true,(31117/125000)⟩, ⟨areaIndex (3,4,7),true,(24967/200000)⟩, ⟨areaIndex (0,2,9),true,(60247/500000)⟩,
   ⟨areaIndex (1,2,5),true,(59689/125000)⟩, ⟨areaIndex (0,1,6),true,(102137/1000000)⟩, ⟨areaIndex (0,1,4),true,(20147/62500)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 97,[24, 560, 21, 563, 544],⟨areaIndex (4,5,9),true,(44091/100000)⟩⟩, .regular ⟨.polynomial 19,[26, 556, 23, 7, 50],⟨areaIndex (3,5,8),true,(117959/500000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 558, 65, 566, 50],⟨areaIndex (2,4,9),true,(76101/500000)⟩⟩, .regular ⟨.polynomial 114,[11, 16, 24, 567, 51],⟨areaIndex (2,5,9),true,(100631/500000)⟩⟩,
   .regular ⟨.polynomial 99,[579, 12, 564, 600, 22, 71, 551],⟨areaIndex (1,5,9),true,(147123/250000)⟩⟩, .regular ⟨.polynomial 100,[561, 78, 569, 31, 2, 88, 548],⟨areaIndex (2,4,7),true,(32379/200000)⟩⟩,
   .regular ⟨.polynomial 102,[559, 74, 40, 30, 2, 82, 547],⟨areaIndex (2,5,8),true,(174987/1000000)⟩⟩, .regular ⟨.polynomial 27,[27, 590, 577, 17, 16, 95, 543],⟨areaIndex (0,2,6),true,(220453/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[27, 591, 571, 18, 583, 593, 62],⟨areaIndex (1,4,5),true,(250609/500000)⟩⟩, .regular ⟨.polynomial 28,[28, 592, 572, 19, 584, 594, 544],⟨areaIndex (0,3,6),true,(98723/500000)⟩⟩,
   .regular ⟨.polynomial 74,[570, 20, 5, 0, 28, 593, 546],⟨areaIndex (0,6,9),true,(117477/500000)⟩⟩, .regular ⟨.polynomial 75,[27, 594, 574, 3, 581, 596, 65],⟨areaIndex (2,4,5),true,(97603/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(97603/200000)⟩, ⟨areaIndex (0,6,9),true,(117477/500000)⟩, ⟨areaIndex (0,3,6),true,(98723/500000)⟩,
   ⟨areaIndex (1,4,5),true,(250609/500000)⟩, ⟨areaIndex (0,2,6),true,(220453/1000000)⟩, ⟨areaIndex (2,5,8),true,(174987/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(32379/200000)⟩, ⟨areaIndex (1,5,9),true,(147123/250000)⟩, ⟨areaIndex (2,5,9),true,(100631/500000)⟩,
   ⟨areaIndex (2,4,9),true,(76101/500000)⟩, ⟨areaIndex (3,5,8),true,(117959/500000)⟩, ⟨areaIndex (4,5,9),true,(44091/100000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 75,[28, 595, 575, 4, 582, 597, 67],⟨areaIndex (0,3,6),true,(203597/1000000)⟩⟩, .regular ⟨.polynomial 115,[33, 35, 583, 41, 22, 600, 549],⟨areaIndex (0,2,8),true,(2099/5000)⟩⟩,
   .regular ⟨.polynomial 104,[574, 42, 9, 601, 32, 36, 550],⟨areaIndex (0,8,9),true,(418547/1000000)⟩⟩, .regular ⟨.polynomial 128,[29, 97, 570, 35, 8, 589, 551],⟨areaIndex (2,7,8),true,(144901/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[40, 56, 15, 44, 37, 589, 557],⟨areaIndex (1,5,8),true,(364993/1000000)⟩⟩, .regular ⟨.polynomial 116,[587, 29, 42, 594, 84, 35, 564],⟨areaIndex (1,5,9),true,(73869/125000)⟩⟩,
   .regular ⟨.polynomial 81,[614, 24, 85, 592, 45, 587, 78],⟨areaIndex (0,3,7),true,(42503/250000)⟩⟩, .regular ⟨.polynomial 31,[615, 17, 28, 606, 46, 34, 564],⟨areaIndex (1,3,8),true,(104001/500000)⟩⟩,
   .regular ⟨.polynomial 32,[616, 24, 40, 603, 93, 592, 552],⟨areaIndex (0,1,3),true,(176511/500000)⟩⟩, .regular ⟨.polynomial 32,[617, 25, 41, 604, 94, 593, 572],⟨areaIndex (2,5,6),true,(331781/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[618, 24, 51, 605, 52, 594, 554],⟨areaIndex (0,1,7),true,(58281/250000)⟩⟩, .regular ⟨.polynomial 33,[619, 23, 600, 606, 31, 595, 555],⟨areaIndex (0,1,9),true,(32099/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(32099/250000)⟩, ⟨areaIndex (0,1,7),true,(58281/250000)⟩, ⟨areaIndex (2,5,6),true,(331781/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(176511/500000)⟩, ⟨areaIndex (1,3,8),true,(104001/500000)⟩, ⟨areaIndex (0,3,7),true,(42503/250000)⟩,
   ⟨areaIndex (1,5,9),true,(73869/125000)⟩, ⟨areaIndex (1,5,8),true,(364993/1000000)⟩, ⟨areaIndex (2,7,8),true,(144901/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(418547/1000000)⟩, ⟨areaIndex (0,2,8),true,(2099/5000)⟩, ⟨areaIndex (0,3,6),true,(203597/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 35,[35, 579, 597, 606, 52, 67, 71],⟨areaIndex (0,4,8),true,(3639/20000)⟩⟩, .regular ⟨.polynomial 122,[590, 38, 59, 68, 22, 580, 71],⟨areaIndex (4,8,9),true,(1958/15625)⟩⟩,
   .regular ⟨.polynomial 129,[99, 581, 595, 48, 7, 19, 95],⟨areaIndex (3,5,8),true,(118321/500000)⟩⟩, .regular ⟨.polynomial 130,[100, 40, 52, 591, 94, 32, 501],⟨areaIndex (0,7,9),true,(373501/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[48, 41, 603, 592, 37, 33, 502],⟨areaIndex (1,7,9),true,(9397/31250)⟩⟩, .regular ⟨.polynomial 108,[581, 8, 49],⟨areaIndex (0,2,3),true,(167329/250000)⟩⟩,
   .regular ⟨.polynomial 108,[582, 9, 577],⟨areaIndex (1,2,3),false,(24627/40000)⟩⟩, .regular ⟨.polynomial 38,[583, 58, 576],⟨areaIndex (1,2,5),false,(640951/1000000)⟩⟩,
   .regular ⟨.polynomial 123,[43, 580, 573],⟨areaIndex (1,4,9),false,(191361/250000)⟩⟩, .regular ⟨.polynomial 110,[43, 616, 605],⟨areaIndex (0,1,5),true,(288137/1000000)⟩⟩,
   .regular ⟨.polynomial 124,[581, 15, 603],⟨areaIndex (0,2,7),false,(276291/500000)⟩⟩, .regular ⟨.polynomial 117,[21, 10, 600],⟨areaIndex (0,2,4),true,(2779/4000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(2779/4000)⟩, ⟨areaIndex (0,2,7),false,(276291/500000)⟩, ⟨areaIndex (0,1,5),true,(288137/1000000)⟩,
   ⟨areaIndex (1,4,9),false,(191361/250000)⟩, ⟨areaIndex (1,2,5),false,(640951/1000000)⟩, ⟨areaIndex (1,2,3),false,(24627/40000)⟩,
   ⟨areaIndex (0,2,3),true,(167329/250000)⟩, ⟨areaIndex (1,7,9),true,(9397/31250)⟩, ⟨areaIndex (0,7,9),true,(373501/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(118321/500000)⟩, ⟨areaIndex (4,8,9),true,(1958/15625)⟩, ⟨areaIndex (0,4,8),true,(3639/20000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 40,[28, 619, 14],⟨areaIndex (0,2,5),true,(322617/500000)⟩⟩, .regular ⟨.polynomial 86,[624, 12, 76],⟨areaIndex (0,3,4),true,(53101/125000)⟩⟩,
   .regular ⟨.polynomial 41,[25, 621, 42],⟨areaIndex (0,3,5),true,(774989/1000000)⟩⟩, .regular ⟨.polynomial 42,[624, 622, 42],⟨areaIndex (0,4,5),true,(467131/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[15, 25, 14],⟨areaIndex (0,4,9),true,(725809/1000000)⟩⟩, .regular ⟨.polynomial 43,[624, 76, 42],⟨areaIndex (0,5,8),true,(433319/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[625, 31, 42],⟨areaIndex (0,5,9),true,(699611/1000000)⟩⟩, .regular ⟨.polynomial 90,[617, 14, 48],⟨areaIndex (1,3,9),true,(122597/250000)⟩⟩,
   .regular ⟨.polynomial 118,[27, 85, 599],⟨areaIndex (1,5,7),true,(128567/200000)⟩⟩, .regular ⟨.polynomial 45,[614, 39, 52],⟨areaIndex (2,3,4),true,(37973/100000)⟩⟩,
   .regular ⟨.polynomial 46,[615, 30, 605],⟨areaIndex (2,3,8),true,(330901/1000000)⟩⟩, .regular ⟨.polynomial 47,[40, 31, 602],⟨areaIndex (2,5,7),true,(51611/125000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(51611/125000)⟩, ⟨areaIndex (2,3,8),true,(330901/1000000)⟩, ⟨areaIndex (2,3,4),true,(37973/100000)⟩,
   ⟨areaIndex (1,5,7),true,(128567/200000)⟩, ⟨areaIndex (1,3,9),true,(122597/250000)⟩, ⟨areaIndex (0,5,9),true,(699611/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(433319/1000000)⟩, ⟨areaIndex (0,4,9),true,(725809/1000000)⟩, ⟨areaIndex (0,4,5),true,(467131/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(774989/1000000)⟩, ⟨areaIndex (0,3,4),true,(53101/125000)⟩, ⟨areaIndex (0,2,5),true,(322617/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 131,[607, 53, 80],⟨areaIndex (3,8,9),true,(19673/62500)⟩⟩, .regular ⟨.polynomial 51,[3],⟨areaIndex (2,4,5),false,(62027/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[599, 622, 633, 60, 29, 594],⟨areaIndex (0,3,6),false,(130813/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,5, false⟩,[600, 623, 634, 61, 12, 626],⟨areaIndex (3,5,6),true,(240137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, false⟩,[601, 624, 635, 62, 12, 43],⟨areaIndex (4,5,6),true,(28339/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,5,8, true⟩,[602, 625, 636, 63, 11, 36],⟨areaIndex (5,6,8),true,(58407/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,5,9, true⟩,[603, 626, 637, 64, 11, 36],⟨areaIndex (5,6,9),true,(377687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,7,9, true⟩,[604, 627, 638, 65, 27, 26, 68],⟨areaIndex (6,7,9),true,(10167/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[603, 625, 37, 86, 601, 600],⟨areaIndex (0,5,7),false,(94723/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,9, true⟩,[604, 626, 38, 87, 65, 600],⟨areaIndex (0,7,9),false,(251453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[605, 627, 39, 88, 24, 26, 594],⟨areaIndex (1,5,7),false,(96383/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[606, 628, 40, 89, 22, 533],⟨areaIndex (2,5,7),false,(540937/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(540937/1000000)⟩, ⟨areaIndex (1,5,7),false,(96383/125000)⟩, ⟨areaIndex (0,7,9),false,(251453/500000)⟩,
   ⟨areaIndex (0,5,7),false,(94723/125000)⟩, ⟨areaIndex (6,7,9),true,(10167/31250)⟩, ⟨areaIndex (5,6,9),true,(377687/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(58407/250000)⟩, ⟨areaIndex (4,5,6),true,(28339/100000)⟩, ⟨areaIndex (3,5,6),true,(240137/500000)⟩,
   ⟨areaIndex (0,3,6),false,(130813/500000)⟩, ⟨areaIndex (2,4,5),false,(62027/100000)⟩, ⟨areaIndex (3,8,9),true,(19673/62500)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[607, 629, 41, 90, 22, 14],⟨areaIndex (3,4,7),true,(25519/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[608, 630, 42, 91, 22, 631],⟨areaIndex (3,5,7),true,(31503/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[609, 631, 43, 92, 22, 50, 625],⟨areaIndex (4,5,7),true,(109001/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,0,1, false⟩,[607, 11, 646, 50, 42, 29],⟨areaIndex (0,1,6),true,(103969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[608, 12, 647, 51, 660, 84, 73],⟨areaIndex (1,2,6),true,(27717/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[609, 38, 23, 652, 42, 639, 20],⟨areaIndex (1,7,8),true,(94393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[610, 39, 24, 653, 42, 22, 48],⟨areaIndex (1,8,9),true,(177761/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,3,7, true⟩,[609, 14, 650, 652, 48, 6, 5],⟨areaIndex (3,6,7),true,(83887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[11, 623, 104, 26, 30, 631, 7],⟨areaIndex (3,4,8),true,(153503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[12, 624, 105, 27, 30, 7],⟨areaIndex (3,5,8),true,(29903/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,5, false⟩,[13, 625, 106, 28, 30, 7],⟨areaIndex (4,5,8),true,(181987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[40, 640, 645, 100, 99, 57, 658],⟨areaIndex (0,7,8),true,(20091/125000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(20091/125000)⟩, ⟨areaIndex (4,5,8),true,(181987/1000000)⟩, ⟨areaIndex (3,5,8),true,(29903/125000)⟩,
   ⟨areaIndex (3,4,8),true,(153503/1000000)⟩, ⟨areaIndex (3,6,7),true,(83887/500000)⟩, ⟨areaIndex (1,8,9),true,(177761/500000)⟩,
   ⟨areaIndex (1,7,8),true,(94393/500000)⟩, ⟨areaIndex (1,2,6),true,(27717/125000)⟩, ⟨areaIndex (0,1,6),true,(103969/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(109001/500000)⟩, ⟨areaIndex (3,5,7),true,(31503/125000)⟩, ⟨areaIndex (3,4,7),true,(25519/200000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[39, 46, 5, 645, 8, 657, 61],⟨areaIndex (0,6,8),true,(56021/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[14, 628, 7, 56, 650, 69, 637],⟨areaIndex (2,8,9),true,(59753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[548, 12, 26, 643, 641, 634],⟨areaIndex (3,7,9),true,(97001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[25, 4, 68, 640, 639, 631, 88],⟨areaIndex (7,8,9),true,(62849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[607, 632, 1, 15, 29, 641, 2],⟨areaIndex (2,7,8),true,(72723/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[607, 630, 28, 7, 56, 43, 53],⟨areaIndex (0,1,8),true,(217381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[607, 22, 3, 10, 98, 13, 655],⟨areaIndex (1,2,7),true,(143307/500000)⟩⟩, .regular ⟨.polynomial 0,[15, 662, 651],⟨areaIndex (0,1,5),true,(289969/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[667, 55, 11],⟨areaIndex (0,3,4),true,(428453/1000000)⟩⟩, .regular ⟨.polynomial 54,[68, 664, 29],⟨areaIndex (0,3,5),true,(776871/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[667, 665, 29],⟨areaIndex (0,4,5),true,(46939/100000)⟩⟩, .regular ⟨.polynomial 125,[26, 11, 638],⟨areaIndex (0,5,8),false,(63007/125000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(63007/125000)⟩, ⟨areaIndex (0,4,5),true,(46939/100000)⟩, ⟨areaIndex (0,3,5),true,(776871/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(428453/1000000)⟩, ⟨areaIndex (0,1,5),true,(289969/1000000)⟩, ⟨areaIndex (1,2,7),true,(143307/500000)⟩,
   ⟨areaIndex (0,1,8),true,(217381/1000000)⟩, ⟨areaIndex (2,7,8),true,(72723/500000)⟩, ⟨areaIndex (7,8,9),true,(62849/500000)⟩,
   ⟨areaIndex (3,7,9),true,(97001/1000000)⟩, ⟨areaIndex (2,8,9),true,(59753/500000)⟩, ⟨areaIndex (0,6,8),true,(56021/500000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 56,[667, 11, 30],⟨areaIndex (0,5,8),true,(43867/100000)⟩⟩, .regular ⟨.polynomial 91,[668, 74, 30],⟨areaIndex (0,5,9),true,(705641/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 660, 655],⟨areaIndex (1,2,3),true,(236307/500000)⟩⟩, .regular ⟨.polynomial 58,[67, 660, 18],⟨areaIndex (1,3,4),true,(90901/200000)⟩⟩,
   .regular ⟨.polynomial 59,[662, 59, 13],⟨areaIndex (1,3,9),true,(98141/200000)⟩⟩, .regular ⟨.polynomial 119,[72, 23, 644],⟨areaIndex (1,5,7),true,(646779/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[659, 84, 29],⟨areaIndex (2,3,4),true,(38249/100000)⟩⟩, .regular ⟨.polynomial 61,[660, 14, 650],⟨areaIndex (2,3,8),true,(165723/500000)⟩⟩,
   .regular ⟨.polynomial 62,[85, 15, 647],⟨areaIndex (2,5,7),true,(413433/1000000)⟩⟩, .regular ⟨.polynomial 132,[32, 18, 649],⟨areaIndex (3,4,9),true,(79399/250000)⟩⟩,
   .regular ⟨.polynomial 64,[649, 647, 18],⟨areaIndex (5,7,9),true,(155849/500000)⟩⟩, .regular ⟨.polynomial 6,[691, 9, 15, 103, 640],⟨areaIndex (0,1,9),true,(129757/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(129757/1000000)⟩, ⟨areaIndex (5,7,9),true,(155849/500000)⟩, ⟨areaIndex (3,4,9),true,(79399/250000)⟩,
   ⟨areaIndex (2,5,7),true,(413433/1000000)⟩, ⟨areaIndex (2,3,8),true,(165723/500000)⟩, ⟨areaIndex (2,3,4),true,(38249/100000)⟩,
   ⟨areaIndex (1,5,7),true,(646779/1000000)⟩, ⟨areaIndex (1,3,9),true,(98141/200000)⟩, ⟨areaIndex (1,3,4),true,(90901/200000)⟩,
   ⟨areaIndex (1,2,3),true,(236307/500000)⟩, ⟨areaIndex (0,5,9),true,(705641/1000000)⟩, ⟨areaIndex (0,5,8),true,(43867/100000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 92,[75, 13, 16, 15, 640],⟨areaIndex (0,1,4),true,(164737/500000)⟩⟩, .regular ⟨.polynomial 9,[17, 24, 19, 680, 13],⟨areaIndex (0,1,6),true,(52281/500000)⟩⟩,
   .regular ⟨.polynomial 11,[694, 673, 18, 11, 649],⟨areaIndex (1,2,5),true,(96499/200000)⟩⟩, .regular ⟨.polynomial 65,[695, 95, 62, 676, 67],⟨areaIndex (0,2,9),true,(122823/1000000)⟩⟩,
   .regular ⟨.polynomial 120,[19, 669, 81, 9, 647],⟨areaIndex (3,4,7),true,(64293/500000)⟩⟩, .regular ⟨.polynomial 126,[19, 670, 82, 671, 648],⟨areaIndex (3,5,7),true,(126119/500000)⟩⟩,
   .regular ⟨.polynomial 127,[671, 662, 669, 0, 576],⟨areaIndex (3,7,9),true,(97023/1000000)⟩⟩, .regular ⟨.polynomial 15,[21, 675, 686, 678, 652],⟨areaIndex (3,5,6),true,(60103/125000)⟩⟩,
   .regular ⟨.polynomial 16,[21, 676, 687, 95, 653],⟨areaIndex (4,5,6),true,(284051/1000000)⟩⟩, .regular ⟨.polynomial 121,[688, 15, 687, 677, 654],⟨areaIndex (5,6,7),true,(392383/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[689, 89, 21, 678, 655],⟨areaIndex (5,6,8),true,(117597/500000)⟩⟩, .regular ⟨.polynomial 17,[690, 89, 21, 679, 656],⟨areaIndex (5,6,9),true,(379451/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(379451/1000000)⟩, ⟨areaIndex (5,6,8),true,(117597/500000)⟩, ⟨areaIndex (5,6,7),true,(392383/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(284051/1000000)⟩, ⟨areaIndex (3,5,6),true,(60103/125000)⟩, ⟨areaIndex (3,7,9),true,(97023/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(126119/500000)⟩, ⟨areaIndex (3,4,7),true,(64293/500000)⟩, ⟨areaIndex (0,2,9),true,(122823/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(96499/200000)⟩, ⟨areaIndex (0,1,6),true,(52281/500000)⟩, ⟨areaIndex (0,1,4),true,(164737/500000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 19,[26, 663, 23, 6, 51],⟨areaIndex (3,5,8),true,(241359/1000000)⟩⟩, .regular ⟨.polynomial 24,[9, 665, 68, 673, 51],⟨areaIndex (2,4,9),true,(156933/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[10, 15, 24, 674, 52],⟨areaIndex (2,5,9),true,(41323/200000)⟩⟩, .regular ⟨.polynomial 99,[686, 11, 671, 707, 22, 74, 658],⟨areaIndex (1,5,9),true,(597773/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[668, 82, 676, 31, 2, 93, 655],⟨areaIndex (2,4,7),true,(10327/62500)⟩⟩, .regular ⟨.polynomial 102,[666, 77, 39, 30, 2, 88, 654],⟨areaIndex (2,5,8),true,(89941/500000)⟩⟩,
   .regular ⟨.polynomial 27,[27, 697, 684, 16, 15, 101, 650],⟨areaIndex (0,2,6),true,(22669/100000)⟩⟩, .regular ⟨.polynomial 28,[27, 698, 678, 17, 690, 700, 64],⟨areaIndex (1,4,5),true,(31663/62500)⟩⟩,
   .regular ⟨.polynomial 74,[676, 18, 4, 103, 27, 699, 652],⟨areaIndex (0,6,9),true,(121243/500000)⟩⟩, .regular ⟨.polynomial 75,[26, 700, 680, 2, 687, 702, 66],⟨areaIndex (2,4,5),true,(495621/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[27, 701, 681, 3, 688, 703, 68],⟨areaIndex (0,3,6),true,(209049/1000000)⟩⟩, .regular ⟨.polynomial 133,[682, 2, 679, 704, 25, 702, 68],⟨areaIndex (4,5,9),true,(445787/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(445787/1000000)⟩, ⟨areaIndex (0,3,6),true,(209049/1000000)⟩, ⟨areaIndex (2,4,5),true,(495621/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(121243/500000)⟩, ⟨areaIndex (1,4,5),true,(31663/62500)⟩, ⟨areaIndex (0,2,6),true,(22669/100000)⟩,
   ⟨areaIndex (2,5,8),true,(89941/500000)⟩, ⟨areaIndex (2,4,7),true,(10327/62500)⟩, ⟨areaIndex (1,5,9),true,(597773/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(41323/200000)⟩, ⟨areaIndex (2,4,9),true,(156933/1000000)⟩, ⟨areaIndex (3,5,8),true,(241359/1000000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 115,[33, 35, 690, 42, 21, 707, 656],⟨areaIndex (0,2,8),true,(85481/200000)⟩⟩, .regular ⟨.polynomial 104,[681, 43, 9, 708, 32, 36, 657],⟨areaIndex (0,8,9),true,(53281/125000)⟩⟩,
   .regular ⟨.polynomial 128,[29, 102, 677, 35, 8, 696, 658],⟨areaIndex (2,7,8),true,(74127/500000)⟩⟩, .regular ⟨.polynomial 105,[40, 56, 3, 45, 37, 696, 664],⟨areaIndex (1,5,8),true,(4679/12500)⟩⟩,
   .regular ⟨.polynomial 116,[694, 28, 42, 701, 87, 35, 671],⟨areaIndex (1,5,9),true,(18803/31250)⟩⟩, .regular ⟨.polynomial 80,[104, 32, 43, 46, 45, 694, 661],⟨areaIndex (0,2,7),true,(199917/500000)⟩⟩,
   .regular ⟨.polynomial 81,[722, 24, 89, 700, 46, 695, 94],⟨areaIndex (0,3,7),true,(86147/500000)⟩⟩, .regular ⟨.polynomial 31,[723, 18, 28, 714, 47, 35, 672],⟨areaIndex (1,3,8),true,(21087/100000)⟩⟩,
   .regular ⟨.polynomial 32,[724, 24, 41, 711, 98, 700, 660],⟨areaIndex (0,1,3),true,(35607/100000)⟩⟩, .regular ⟨.polynomial 32,[725, 25, 42, 712, 99, 701, 680],⟨areaIndex (2,5,6),true,(167323/500000)⟩⟩,
   .regular ⟨.polynomial 83,[726, 24, 51, 713, 4, 702, 662],⟨areaIndex (0,1,7),true,(236721/1000000)⟩⟩, .regular ⟨.polynomial 33,[727, 23, 708, 714, 31, 703, 663],⟨areaIndex (0,1,9),true,(130617/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(130617/1000000)⟩, ⟨areaIndex (0,1,7),true,(236721/1000000)⟩, ⟨areaIndex (2,5,6),true,(167323/500000)⟩,
   ⟨areaIndex (0,1,3),true,(35607/100000)⟩, ⟨areaIndex (1,3,8),true,(21087/100000)⟩, ⟨areaIndex (0,3,7),true,(86147/500000)⟩,
   ⟨areaIndex (0,2,7),true,(199917/500000)⟩, ⟨areaIndex (1,5,9),true,(18803/31250)⟩, ⟨areaIndex (1,5,8),true,(4679/12500)⟩,
   ⟨areaIndex (2,7,8),true,(74127/500000)⟩, ⟨areaIndex (0,8,9),true,(53281/125000)⟩, ⟨areaIndex (0,2,8),true,(85481/200000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 35,[35, 687, 705, 714, 54, 69, 73],⟨areaIndex (0,4,8),true,(184903/1000000)⟩⟩, .regular ⟨.polynomial 122,[698, 38, 59, 70, 23, 688, 73],⟨areaIndex (4,8,9),true,(12873/100000)⟩⟩,
   .regular ⟨.polynomial 129,[104, 689, 703, 49, 7, 20, 99],⟨areaIndex (3,5,8),true,(242561/1000000)⟩⟩, .regular ⟨.polynomial 85,[54, 690, 698, 63, 52, 694, 679],⟨areaIndex (4,7,8),true,(111869/1000000)⟩⟩,
   .regular ⟨.polynomial 130,[106, 41, 54, 700, 99, 33, 610],⟨areaIndex (0,7,9),true,(189347/500000)⟩⟩, .regular ⟨.polynomial 37,[50, 42, 712, 701, 38, 34, 611],⟨areaIndex (1,7,9),true,(151419/500000)⟩⟩,
   .regular ⟨.polynomial 108,[690, 9, 51],⟨areaIndex (0,2,3),true,(33779/50000)⟩⟩, .regular ⟨.polynomial 108,[691, 10, 686],⟨areaIndex (1,2,3),false,(612627/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[692, 60, 685],⟨areaIndex (1,2,5),false,(12763/20000)⟩⟩, .regular ⟨.polynomial 123,[44, 689, 682],⟨areaIndex (1,4,9),false,(379161/500000)⟩⟩,
   .regular ⟨.polynomial 110,[44, 725, 714],⟨areaIndex (0,1,5),true,(145281/500000)⟩⟩, .regular ⟨.polynomial 124,[690, 16, 712],⟨areaIndex (0,2,7),false,(5503/10000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(5503/10000)⟩, ⟨areaIndex (0,1,5),true,(145281/500000)⟩, ⟨areaIndex (1,4,9),false,(379161/500000)⟩,
   ⟨areaIndex (1,2,5),false,(12763/20000)⟩, ⟨areaIndex (1,2,3),false,(612627/1000000)⟩, ⟨areaIndex (0,2,3),true,(33779/50000)⟩,
   ⟨areaIndex (1,7,9),true,(151419/500000)⟩, ⟨areaIndex (0,7,9),true,(189347/500000)⟩, ⟨areaIndex (4,7,8),true,(111869/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(242561/1000000)⟩, ⟨areaIndex (4,8,9),true,(12873/100000)⟩, ⟨areaIndex (0,4,8),true,(184903/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 40,[29, 727, 14],⟨areaIndex (0,2,5),true,(10224/15625)⟩⟩, .regular ⟨.polynomial 86,[732, 12, 76],⟨areaIndex (0,3,4),true,(215703/500000)⟩⟩,
   .regular ⟨.polynomial 41,[27, 729, 42],⟨areaIndex (0,3,5),true,(782873/1000000)⟩⟩, .regular ⟨.polynomial 42,[732, 730, 42],⟨areaIndex (0,4,5),true,(470051/1000000)⟩⟩,
   .regular ⟨.polynomial 134,[15, 76, 12],⟨areaIndex (0,4,7),true,(183/400)⟩⟩, .regular ⟨.polynomial 111,[16, 27, 15],⟨areaIndex (0,4,9),true,(739881/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[733, 77, 43],⟨areaIndex (0,5,8),true,(110059/250000)⟩⟩, .regular ⟨.polynomial 87,[734, 34, 43],⟨areaIndex (0,5,9),true,(714937/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[24, 725, 83],⟨areaIndex (1,3,4),true,(457373/1000000)⟩⟩, .regular ⟨.polynomial 90,[727, 15, 50],⟨areaIndex (1,3,9),true,(492861/1000000)⟩⟩,
   .regular ⟨.polynomial 135,[727, 88, 18],⟨areaIndex (1,4,7),true,(78731/200000)⟩⟩, .regular ⟨.polynomial 118,[31, 89, 710],⟨areaIndex (1,5,7),true,(328053/500000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(328053/500000)⟩, ⟨areaIndex (1,4,7),true,(78731/200000)⟩, ⟨areaIndex (1,3,9),true,(492861/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(457373/1000000)⟩, ⟨areaIndex (0,5,9),true,(714937/1000000)⟩, ⟨areaIndex (0,5,8),true,(110059/250000)⟩,
   ⟨areaIndex (0,4,9),true,(739881/1000000)⟩, ⟨areaIndex (0,4,7),true,(183/400)⟩, ⟨areaIndex (0,4,5),true,(470051/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(782873/1000000)⟩, ⟨areaIndex (0,3,4),true,(215703/500000)⟩, ⟨areaIndex (0,2,5),true,(10224/15625)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 45,[725, 43, 55],⟨areaIndex (2,3,4),true,(193409/500000)⟩⟩, .regular ⟨.polynomial 46,[726, 34, 716],⟨areaIndex (2,3,8),true,(167127/500000)⟩⟩,
   .regular ⟨.polynomial 47,[44, 35, 713],⟨areaIndex (2,5,7),true,(26321/62500)⟩⟩, .regular ⟨.polynomial 131,[718, 56, 83],⟨areaIndex (3,8,9),true,(315721/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[3],⟨areaIndex (2,4,5),false,(306591/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[710, 733, 744, 63, 32, 705],⟨areaIndex (0,3,6),false,(130367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,4, false⟩,[711, 734, 745, 64, 16, 9, 725],⟨areaIndex (3,4,6),true,(29867/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,5, false⟩,[712, 735, 746, 65, 16, 738],⟨areaIndex (3,5,6),true,(482581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, false⟩,[713, 736, 747, 66, 16, 48],⟨areaIndex (4,5,6),true,(142911/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,7, true⟩,[714, 737, 748, 67, 16, 10, 102],⟨areaIndex (4,6,7),true,(339497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,5,8, true⟩,[715, 738, 749, 68, 15, 42],⟨areaIndex (5,6,8),true,(119191/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,5,9, true⟩,[716, 739, 750, 69, 15, 42],⟨areaIndex (5,6,9),true,(96329/250000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(96329/250000)⟩, ⟨areaIndex (5,6,8),true,(119191/500000)⟩, ⟨areaIndex (4,6,7),true,(339497/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(142911/500000)⟩, ⟨areaIndex (3,5,6),true,(482581/1000000)⟩, ⟨areaIndex (3,4,6),true,(29867/100000)⟩,
   ⟨areaIndex (0,3,6),false,(130367/500000)⟩, ⟨areaIndex (2,4,5),false,(306591/500000)⟩, ⟨areaIndex (3,8,9),true,(315721/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(26321/62500)⟩, ⟨areaIndex (2,3,8),true,(167127/500000)⟩, ⟨areaIndex (2,3,4),true,(193409/500000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,7,9, true⟩,[717, 740, 751, 70, 31, 30, 73],⟨areaIndex (6,7,9),true,(20497/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[716, 738, 42, 43, 714, 713],⟨areaIndex (0,5,7),false,(75749/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,9, true⟩,[717, 739, 43, 44, 70, 713],⟨areaIndex (0,7,9),false,(499897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[718, 740, 44, 45, 28, 30, 707],⟨areaIndex (1,5,7),false,(769221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[719, 741, 45, 46, 27, 646],⟨areaIndex (2,5,7),false,(268681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[720, 742, 46, 47, 27, 16],⟨areaIndex (3,4,7),true,(130907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[721, 743, 47, 48, 27, 744],⟨areaIndex (3,5,7),true,(255119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[722, 744, 48, 49, 27, 57, 738],⟨areaIndex (4,5,7),true,(221047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,0,1, false⟩,[720, 12, 759, 57, 47, 33],⟨areaIndex (0,1,6),true,(26663/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,0,2, false⟩,[721, 13, 760, 58, 38, 32],⟨areaIndex (0,2,6),true,(226833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[722, 14, 761, 59, 774, 91, 79],⟨areaIndex (1,2,6),true,(112821/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[723, 44, 28, 766, 48, 753, 23],⟨areaIndex (1,7,8),true,(96061/500000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(96061/500000)⟩, ⟨areaIndex (1,2,6),true,(112821/500000)⟩, ⟨areaIndex (0,2,6),true,(226833/1000000)⟩,
   ⟨areaIndex (0,1,6),true,(26663/250000)⟩, ⟨areaIndex (4,5,7),true,(221047/1000000)⟩, ⟨areaIndex (3,5,7),true,(255119/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(130907/1000000)⟩, ⟨areaIndex (2,5,7),false,(268681/500000)⟩, ⟨areaIndex (1,5,7),false,(769221/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(499897/1000000)⟩, ⟨areaIndex (0,5,7),false,(75749/100000)⟩, ⟨areaIndex (6,7,9),true,(20497/62500)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[724, 45, 29, 767, 48, 26, 55],⟨areaIndex (1,8,9),true,(72323/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,3,7, true⟩,[723, 16, 764, 766, 54, 7, 6],⟨areaIndex (3,6,7),true,(85363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[12, 737, 110, 31, 36, 745, 8],⟨areaIndex (3,4,8),true,(78289/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[13, 738, 111, 32, 36, 8],⟨areaIndex (3,5,8),true,(48877/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,5, false⟩,[14, 739, 112, 33, 36, 8],⟨areaIndex (4,5,8),true,(186177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[45, 754, 759, 106, 107, 64, 772],⟨areaIndex (0,7,8),true,(81323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[44, 52, 5, 759, 9, 771, 69],⟨areaIndex (0,6,8),true,(2273/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[15, 742, 7, 63, 764, 76, 751],⟨areaIndex (2,8,9),true,(3793/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,6, false⟩,[662, 13, 29, 757, 660, 26, 771],⟨areaIndex (0,6,7),false,(4779/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,9, true⟩,[663, 14, 30, 758, 756, 749],⟨areaIndex (3,7,9),true,(48659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[29, 5, 76, 755, 754, 746, 95],⟨areaIndex (7,8,9),true,(126169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[721, 744, 31, 7, 62, 48, 59],⟨areaIndex (0,1,8),true,(219969/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(219969/1000000)⟩, ⟨areaIndex (7,8,9),true,(126169/1000000)⟩, ⟨areaIndex (3,7,9),true,(48659/500000)⟩,
   ⟨areaIndex (0,6,7),false,(4779/20000)⟩, ⟨areaIndex (2,8,9),true,(3793/31250)⟩, ⟨areaIndex (0,6,8),true,(2273/20000)⟩,
   ⟨areaIndex (0,7,8),true,(81323/500000)⟩, ⟨areaIndex (4,5,8),true,(186177/1000000)⟩, ⟨areaIndex (3,5,8),true,(48877/200000)⟩,
   ⟨areaIndex (3,4,8),true,(78289/500000)⟩, ⟨areaIndex (3,6,7),true,(85363/500000)⟩, ⟨areaIndex (1,8,9),true,(72323/200000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[721, 23, 2, 10, 105, 13, 769],⟨areaIndex (1,2,7),true,(290139/1000000)⟩⟩, .regular ⟨.polynomial 0,[16, 776, 765],⟨areaIndex (0,1,5),true,(73163/250000)⟩⟩,
   .regular ⟨.polynomial 52,[16, 777, 64],⟨areaIndex (0,2,5),true,(654479/1000000)⟩⟩, .regular ⟨.polynomial 53,[782, 62, 12],⟨areaIndex (0,3,4),true,(434481/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[77, 779, 32],⟨areaIndex (0,3,5),true,(78463/100000)⟩⟩, .regular ⟨.polynomial 55,[782, 780, 32],⟨areaIndex (0,4,5),true,(235911/500000)⟩⟩,
   .regular ⟨.polynomial 125,[47, 12, 753],⟨areaIndex (0,5,7),true,(347941/500000)⟩⟩, .regular ⟨.polynomial 56,[782, 12, 32],⟨areaIndex (0,5,8),true,(55629/125000)⟩⟩,
   .regular ⟨.polynomial 91,[783, 83, 32],⟨areaIndex (0,5,9),true,(360401/500000)⟩⟩, .regular ⟨.polynomial 1,[8, 775, 770],⟨areaIndex (1,2,3),true,(476139/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[74, 775, 19],⟨areaIndex (1,3,4),true,(14389/31250)⟩⟩, .regular ⟨.polynomial 59,[777, 65, 13],⟨areaIndex (1,3,9),true,(123289/250000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(123289/250000)⟩, ⟨areaIndex (1,3,4),true,(14389/31250)⟩, ⟨areaIndex (1,2,3),true,(476139/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(360401/500000)⟩, ⟨areaIndex (0,5,8),true,(55629/125000)⟩, ⟨areaIndex (0,5,7),true,(347941/500000)⟩,
   ⟨areaIndex (0,4,5),true,(235911/500000)⟩, ⟨areaIndex (0,3,5),true,(78463/100000)⟩, ⟨areaIndex (0,3,4),true,(434481/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(654479/1000000)⟩, ⟨areaIndex (0,1,5),true,(73163/250000)⟩, ⟨areaIndex (1,2,7),true,(290139/1000000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.polynomial 119,[80, 24, 759],⟨areaIndex (1,5,7),true,(329721/500000)⟩⟩, .regular ⟨.polynomial 60,[774, 92, 31],⟨areaIndex (2,3,4),true,(389139/1000000)⟩⟩,
   .regular ⟨.polynomial 132,[32, 16, 762],⟨areaIndex (3,4,9),true,(12849/40000)⟩⟩, .regular ⟨.polynomial 64,[762, 760, 16],⟨areaIndex (5,7,9),true,(312169/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[804, 7, 14, 108, 753],⟨areaIndex (0,1,9),true,(132873/1000000)⟩⟩, .regular ⟨.polynomial 92,[80, 11, 15, 13, 753],⟨areaIndex (0,1,4),true,(167697/500000)⟩⟩,
   .regular ⟨.polynomial 136,[81, 793, 16, 91, 754],⟨areaIndex (0,1,6),true,(107149/1000000)⟩⟩, .regular ⟨.polynomial 11,[807, 786, 17, 9, 762],⟨areaIndex (1,2,5),true,(243797/500000)⟩⟩,
   .regular ⟨.polynomial 65,[808, 101, 17, 789, 71],⟨areaIndex (0,2,9),true,(12549/100000)⟩⟩, .regular ⟨.polynomial 120,[17, 782, 86, 7, 760],⟨areaIndex (3,4,7),true,(32937/250000)⟩⟩,
   .regular ⟨.polynomial 126,[17, 783, 87, 784, 761],⟨areaIndex (3,5,7),true,(6383/25000)⟩⟩, .regular ⟨.polynomial 15,[18, 787, 798, 790, 764],⟨areaIndex (3,5,6),true,(96619/200000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(96619/200000)⟩, ⟨areaIndex (3,5,7),true,(6383/25000)⟩, ⟨areaIndex (3,4,7),true,(32937/250000)⟩,
   ⟨areaIndex (0,2,9),true,(12549/100000)⟩, ⟨areaIndex (1,2,5),true,(243797/500000)⟩, ⟨areaIndex (0,1,6),true,(107149/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(167697/500000)⟩, ⟨areaIndex (0,1,9),true,(132873/1000000)⟩, ⟨areaIndex (5,7,9),true,(312169/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(12849/40000)⟩, ⟨areaIndex (2,3,4),true,(389139/1000000)⟩, ⟨areaIndex (1,5,7),true,(329721/500000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 121,[799, 11, 17, 788, 765],⟨areaIndex (5,6,7),true,(396639/1000000)⟩⟩, .regular ⟨.polynomial 71,[800, 93, 17, 789, 766],⟨areaIndex (5,6,8),true,(47957/200000)⟩⟩,
   .regular ⟨.polynomial 17,[801, 93, 17, 790, 767],⟨areaIndex (5,6,9),true,(387033/1000000)⟩⟩, .regular ⟨.polynomial 19,[22, 774, 19, 4, 49],⟨areaIndex (3,5,8),true,(123167/500000)⟩⟩,
   .regular ⟨.polynomial 137,[805, 3, 803, 54, 31],⟨areaIndex (4,5,6),true,(143253/500000)⟩⟩, .regular ⟨.polynomial 138,[790, 13, 785, 6, 48],⟨areaIndex (3,7,9),true,(49107/500000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 778, 72, 786, 51],⟨areaIndex (2,4,9),true,(5031/31250)⟩⟩, .regular ⟨.polynomial 114,[10, 15, 22, 787, 52],⟨areaIndex (2,5,9),true,(212461/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[799, 11, 784, 820, 20, 29, 771],⟨areaIndex (1,5,9),true,(121627/200000)⟩⟩, .regular ⟨.polynomial 100,[781, 86, 789, 29, 2, 98, 768],⟨areaIndex (2,4,7),true,(33611/200000)⟩⟩,
   .regular ⟨.polynomial 101,[24, 28, 796, 16, 14, 30, 762],⟨areaIndex (0,2,4),true,(141469/200000)⟩⟩, .regular ⟨.polynomial 102,[780, 0, 39, 29, 3, 94, 768],⟨areaIndex (2,5,8),true,(46117/250000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(46117/250000)⟩, ⟨areaIndex (0,2,4),true,(141469/200000)⟩, ⟨areaIndex (2,4,7),true,(33611/200000)⟩,
   ⟨areaIndex (1,5,9),true,(121627/200000)⟩, ⟨areaIndex (2,5,9),true,(212461/1000000)⟩, ⟨areaIndex (2,4,9),true,(5031/31250)⟩,
   ⟨areaIndex (3,7,9),true,(49107/500000)⟩, ⟨areaIndex (4,5,6),true,(143253/500000)⟩, ⟨areaIndex (3,5,8),true,(123167/500000)⟩,
   ⟨areaIndex (5,6,9),true,(387033/1000000)⟩, ⟨areaIndex (5,6,8),true,(47957/200000)⟩, ⟨areaIndex (5,6,7),true,(396639/1000000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.polynomial 27,[26, 811, 798, 17, 16, 109, 764],⟨areaIndex (0,2,6),true,(232811/1000000)⟩⟩, .regular ⟨.polynomial 28,[26, 812, 792, 18, 804, 814, 67],⟨areaIndex (1,4,5),true,(63923/125000)⟩⟩,
   .regular ⟨.polynomial 74,[790, 19, 5, 111, 26, 813, 766],⟨areaIndex (0,6,9),true,(50003/200000)⟩⟩, .regular ⟨.polynomial 75,[25, 814, 794, 2, 801, 816, 69],⟨areaIndex (2,4,5),true,(501871/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[26, 815, 795, 3, 802, 817, 71],⟨areaIndex (0,3,6),true,(213403/1000000)⟩⟩, .regular ⟨.polynomial 133,[796, 2, 793, 818, 26, 816, 71],⟨areaIndex (4,5,9),true,(112823/250000)⟩⟩,
   .regular ⟨.polynomial 115,[32, 34, 804, 42, 22, 821, 770],⟨areaIndex (0,2,8),true,(434563/1000000)⟩⟩, .regular ⟨.polynomial 104,[795, 43, 10, 822, 31, 35, 771],⟨areaIndex (0,8,9),true,(86659/200000)⟩⟩,
   .regular ⟨.polynomial 128,[77, 108, 791, 34, 8, 810, 772],⟨areaIndex (2,7,8),true,(151857/1000000)⟩⟩, .regular ⟨.polynomial 105,[39, 56, 3, 45, 36, 810, 778],⟨areaIndex (1,5,8),true,(191429/500000)⟩⟩,
   .regular ⟨.polynomial 116,[808, 29, 41, 815, 43, 34, 785],⟨areaIndex (1,5,9),true,(61311/100000)⟩⟩, .regular ⟨.polynomial 80,[110, 80, 42, 46, 45, 808, 775],⟨areaIndex (0,2,7),true,(51147/125000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(51147/125000)⟩, ⟨areaIndex (1,5,9),true,(61311/100000)⟩, ⟨areaIndex (1,5,8),true,(191429/500000)⟩,
   ⟨areaIndex (2,7,8),true,(151857/1000000)⟩, ⟨areaIndex (0,8,9),true,(86659/200000)⟩, ⟨areaIndex (0,2,8),true,(434563/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(112823/250000)⟩, ⟨areaIndex (0,3,6),true,(213403/1000000)⟩, ⟨areaIndex (2,4,5),true,(501871/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(50003/200000)⟩, ⟨areaIndex (1,4,5),true,(63923/125000)⟩, ⟨areaIndex (0,2,6),true,(232811/1000000)⟩] ++ state62

theorem steps63_checked : replay facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 81,[836, 25, 45, 814, 46, 809, 99],⟨areaIndex (0,3,7),true,(175237/1000000)⟩⟩, .regular ⟨.polynomial 31,[837, 21, 29, 828, 47, 83, 786],⟨areaIndex (1,3,8),true,(107143/500000)⟩⟩,
   .regular ⟨.polynomial 139,[113, 21, 817, 827, 48, 79, 786],⟨areaIndex (1,4,6),true,(306779/1000000)⟩⟩, .regular ⟨.polynomial 32,[839, 27, 41, 826, 104, 815, 775],⟨areaIndex (0,1,3),true,(89679/250000)⟩⟩,
   .regular ⟨.polynomial 32,[840, 28, 42, 827, 105, 816, 795],⟨areaIndex (2,5,6),true,(337133/1000000)⟩⟩, .regular ⟨.polynomial 83,[841, 28, 52, 828, 5, 817, 777],⟨areaIndex (0,1,7),true,(120239/500000)⟩⟩,
   .regular ⟨.polynomial 35,[36, 801, 819, 47, 54, 70, 74],⟨areaIndex (0,4,8),true,(93947/500000)⟩⟩, .regular ⟨.polynomial 122,[812, 39, 59, 71, 24, 802, 74],⟨areaIndex (4,8,9),true,(131817/1000000)⟩⟩,
   .regular ⟨.polynomial 129,[109, 803, 817, 48, 7, 20, 104],⟨areaIndex (3,5,8),true,(248123/1000000)⟩⟩, .regular ⟨.polynomial 85,[53, 804, 812, 63, 51, 808, 793],⟨areaIndex (4,7,8),true,(56483/500000)⟩⟩,
   .regular ⟨.polynomial 130,[111, 42, 53, 814, 55, 28, 724],⟨areaIndex (0,7,9),true,(191921/500000)⟩⟩, .regular ⟨.polynomial 37,[49, 43, 826, 815, 39, 29, 725],⟨areaIndex (1,7,9),true,(305483/1000000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(305483/1000000)⟩, ⟨areaIndex (0,7,9),true,(191921/500000)⟩, ⟨areaIndex (4,7,8),true,(56483/500000)⟩,
   ⟨areaIndex (3,5,8),true,(248123/1000000)⟩, ⟨areaIndex (4,8,9),true,(131817/1000000)⟩, ⟨areaIndex (0,4,8),true,(93947/500000)⟩,
   ⟨areaIndex (0,1,7),true,(120239/500000)⟩, ⟨areaIndex (2,5,6),true,(337133/1000000)⟩, ⟨areaIndex (0,1,3),true,(89679/250000)⟩,
   ⟨areaIndex (1,4,6),true,(306779/1000000)⟩, ⟨areaIndex (1,3,8),true,(107143/500000)⟩, ⟨areaIndex (0,3,7),true,(175237/1000000)⟩] ++ state63

theorem steps64_checked : replay facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.polynomial 108,[804, 8, 50],⟨areaIndex (0,2,3),true,(681751/1000000)⟩⟩, .regular ⟨.polynomial 108,[805, 9, 800],⟨areaIndex (1,2,3),false,(609981/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[806, 60, 799],⟨areaIndex (1,2,5),false,(635467/1000000)⟩⟩, .regular ⟨.polynomial 140,[11, 803, 798],⟨areaIndex (1,3,9),false,(78551/125000)⟩⟩,
   .regular ⟨.polynomial 123,[46, 804, 797],⟨areaIndex (1,4,9),false,(376201/500000)⟩⟩, .regular ⟨.polynomial 110,[46, 840, 829],⟨areaIndex (0,1,5),true,(293149/1000000)⟩⟩,
   .regular ⟨.polynomial 124,[805, 17, 827],⟨areaIndex (0,2,7),false,(547357/1000000)⟩⟩, .regular ⟨.polynomial 40,[30, 842, 14],⟨areaIndex (0,2,5),true,(20717/31250)⟩⟩,
   .regular ⟨.polynomial 86,[847, 13, 77],⟨areaIndex (0,3,4),true,(13671/31250)⟩⟩, .regular ⟨.polynomial 41,[28, 844, 45],⟨areaIndex (0,3,5),true,(394749/500000)⟩⟩,
   .regular ⟨.polynomial 42,[847, 845, 41],⟨areaIndex (0,4,5),true,(236253/500000)⟩⟩, .regular ⟨.polynomial 111,[16, 27, 15],⟨areaIndex (0,4,9),true,(376503/500000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(376503/500000)⟩, ⟨areaIndex (0,4,5),true,(236253/500000)⟩, ⟨areaIndex (0,3,5),true,(394749/500000)⟩,
   ⟨areaIndex (0,3,4),true,(13671/31250)⟩, ⟨areaIndex (0,2,5),true,(20717/31250)⟩, ⟨areaIndex (0,2,7),false,(547357/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(293149/1000000)⟩, ⟨areaIndex (1,4,9),false,(376201/500000)⟩, ⟨areaIndex (1,3,9),false,(78551/125000)⟩,
   ⟨areaIndex (1,2,5),false,(635467/1000000)⟩, ⟨areaIndex (1,2,3),false,(609981/1000000)⟩, ⟨areaIndex (0,2,3),true,(681751/1000000)⟩] ++ state64

theorem steps65_checked : replay facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step :=
  [.regular ⟨.polynomial 43,[847, 77, 46],⟨areaIndex (0,5,8),true,(89287/200000)⟩⟩, .regular ⟨.polynomial 87,[848, 34, 46],⟨areaIndex (0,5,9),true,(11407/15625)⟩⟩,
   .regular ⟨.polynomial 141,[1, 80, 821],⟨areaIndex (0,5,7),true,(702081/1000000)⟩⟩, .regular ⟨.polynomial 89,[25, 840, 84],⟨areaIndex (1,3,4),true,(57983/125000)⟩⟩,
   .regular ⟨.polynomial 90,[842, 16, 46],⟨areaIndex (1,3,9),true,(496697/1000000)⟩⟩, .regular ⟨.polynomial 142,[842, 88, 21],⟨areaIndex (1,4,9),true,(9163/15625)⟩⟩,
   .regular ⟨.polynomial 118,[32, 90, 825],⟨areaIndex (1,5,7),true,(33399/50000)⟩⟩, .regular ⟨.polynomial 45,[840, 45, 57],⟨areaIndex (2,3,4),true,(392803/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[841, 35, 831],⟨areaIndex (2,3,8),true,(337857/1000000)⟩⟩, .regular ⟨.polynomial 47,[45, 36, 828],⟨areaIndex (2,5,7),true,(17173/40000)⟩⟩,
   .regular ⟨.polynomial 131,[833, 52, 83],⟨areaIndex (3,8,9),true,(317383/1000000)⟩⟩, .regular ⟨.polynomial 51,[3],⟨areaIndex (2,4,5),false,(607197/1000000)⟩⟩]

def state66 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(607197/1000000)⟩, ⟨areaIndex (3,8,9),true,(317383/1000000)⟩, ⟨areaIndex (2,5,7),true,(17173/40000)⟩,
   ⟨areaIndex (2,3,8),true,(337857/1000000)⟩, ⟨areaIndex (2,3,4),true,(392803/1000000)⟩, ⟨areaIndex (1,5,7),true,(33399/50000)⟩,
   ⟨areaIndex (1,4,9),true,(9163/15625)⟩, ⟨areaIndex (1,3,9),true,(496697/1000000)⟩, ⟨areaIndex (1,3,4),true,(57983/125000)⟩,
   ⟨areaIndex (0,5,7),true,(702081/1000000)⟩, ⟨areaIndex (0,5,9),true,(11407/15625)⟩, ⟨areaIndex (0,5,8),true,(89287/200000)⟩] ++ state65

theorem steps66_checked : replay facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[825, 848, 859, 65, 32, 820],⟨areaIndex (0,3,6),false,(259959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,4, false⟩,[826, 849, 860, 66, 16, 9, 840],⟨areaIndex (3,4,6),true,(60469/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,5, false⟩,[827, 850, 861, 67, 16, 853],⟨areaIndex (3,5,6),true,(12113/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, false⟩,[828, 851, 862, 68, 16, 49],⟨areaIndex (4,5,6),true,(143969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,9, true⟩,[829, 852, 863, 69, 16, 10, 46],⟨areaIndex (4,6,9),true,(289569/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,5,8, true⟩,[830, 853, 864, 70, 16, 43],⟨areaIndex (5,6,8),true,(48539/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,5,9, true⟩,[831, 854, 865, 71, 16, 43],⟨areaIndex (5,6,9),true,(393079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,7,9, true⟩,[832, 855, 866, 72, 32, 31, 75],⟨areaIndex (6,7,9),true,(330669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[831, 853, 43, 44, 829, 828],⟨areaIndex (0,5,7),false,(94639/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,9, true⟩,[832, 854, 44, 45, 72, 828],⟨areaIndex (0,7,9),false,(124017/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[833, 855, 45, 46, 28, 31, 822],⟨areaIndex (1,5,7),false,(383541/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[834, 856, 46, 47, 27, 761],⟨areaIndex (2,5,7),false,(533107/1000000)⟩⟩]

def state67 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(533107/1000000)⟩, ⟨areaIndex (1,5,7),false,(383541/500000)⟩, ⟨areaIndex (0,7,9),false,(124017/250000)⟩,
   ⟨areaIndex (0,5,7),false,(94639/125000)⟩, ⟨areaIndex (6,7,9),true,(330669/1000000)⟩, ⟨areaIndex (5,6,9),true,(393079/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(48539/200000)⟩, ⟨areaIndex (4,6,9),true,(289569/500000)⟩, ⟨areaIndex (4,5,6),true,(143969/500000)⟩,
   ⟨areaIndex (3,5,6),true,(12113/25000)⟩, ⟨areaIndex (3,4,6),true,(60469/200000)⟩, ⟨areaIndex (0,3,6),false,(259959/1000000)⟩] ++ state66

theorem steps67_checked : replay facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[835, 857, 47, 48, 27, 16],⟨areaIndex (3,4,7),true,(3357/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[836, 858, 48, 49, 27, 859],⟨areaIndex (3,5,7),true,(64677/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[837, 859, 49, 50, 27, 58, 853],⟨areaIndex (4,5,7),true,(224123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,0,1, false⟩,[835, 12, 874, 58, 47, 33],⟨areaIndex (0,1,6),true,(108997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[836, 13, 875, 59, 888, 90, 80],⟨areaIndex (1,2,6),true,(114589/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,7, false⟩,[837, 44, 28, 880, 52, 26],⟨areaIndex (0,7,8),true,(163093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[838, 45, 29, 881, 890, 92, 82],⟨areaIndex (1,2,8),true,(329067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[839, 46, 30, 882, 49, 869, 24],⟨areaIndex (1,7,8),true,(39069/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[840, 47, 31, 883, 87, 27, 57],⟨areaIndex (1,8,9),true,(5753/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,3,7, true⟩,[839, 17, 880, 882, 56, 8, 7],⟨areaIndex (3,6,7),true,(174071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,0,5, false⟩,[13, 853, 4, 33, 13],⟨areaIndex (0,5,8),false,(501019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[14, 854, 5, 34, 38, 862, 10],⟨areaIndex (3,4,8),true,(79827/500000)⟩⟩]

def state68 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(79827/500000)⟩, ⟨areaIndex (0,5,8),false,(501019/1000000)⟩, ⟨areaIndex (3,6,7),true,(174071/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(5753/15625)⟩, ⟨areaIndex (1,7,8),true,(39069/200000)⟩, ⟨areaIndex (1,2,8),true,(329067/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(163093/1000000)⟩, ⟨areaIndex (1,2,6),true,(114589/500000)⟩, ⟨areaIndex (0,1,6),true,(108997/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(224123/1000000)⟩, ⟨areaIndex (3,5,7),true,(64677/250000)⟩, ⟨areaIndex (3,4,7),true,(3357/25000)⟩] ++ state67

theorem steps68_checked : replay facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[15, 855, 6, 35, 38, 10],⟨areaIndex (3,5,8),true,(124763/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,4,5, false⟩,[16, 856, 7, 36, 38, 10],⟨areaIndex (4,5,8),true,(38039/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,2,5, true⟩,[3, 20, 115, 885, 847, 74],⟨areaIndex (2,5,6),false,(52639/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[49, 872, 877, 110, 111, 68, 890],⟨areaIndex (0,7,8),true,(82217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[48, 82, 52, 878, 61, 26, 23],⟨areaIndex (4,6,7),true,(344001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[48, 57, 8, 878, 13, 890, 74],⟨areaIndex (0,6,8),true,(11521/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[19, 861, 10, 68, 883, 82, 870],⟨areaIndex (2,8,9),true,(123421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,6, false⟩,[781, 17, 33, 876, 779, 30, 890],⟨areaIndex (0,6,7),false,(238281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[32, 6, 80, 873, 872, 864, 100],⟨areaIndex (7,8,9),true,(15821/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[839, 862, 34, 8, 65, 51, 100],⟨areaIndex (0,1,8),true,(111367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[839, 26, 88, 12, 108, 17, 887],⟨areaIndex (1,2,7),true,(7349/25000)⟩⟩, .regular ⟨.polynomial 0,[19, 894, 883],⟨areaIndex (0,1,5),true,(294997/1000000)⟩⟩]

def state69 : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(294997/1000000)⟩, ⟨areaIndex (1,2,7),true,(7349/25000)⟩, ⟨areaIndex (0,1,8),true,(111367/500000)⟩,
   ⟨areaIndex (7,8,9),true,(15821/125000)⟩, ⟨areaIndex (0,6,7),false,(238281/1000000)⟩, ⟨areaIndex (2,8,9),true,(123421/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(11521/100000)⟩, ⟨areaIndex (4,6,7),true,(344001/1000000)⟩, ⟨areaIndex (0,7,8),true,(82217/500000)⟩,
   ⟨areaIndex (2,5,6),false,(52639/125000)⟩, ⟨areaIndex (4,5,8),true,(38039/200000)⟩, ⟨areaIndex (3,5,8),true,(124763/500000)⟩] ++ state68

theorem steps69_checked : replay facts clauses state68 steps69 = some state69 := by decide +kernel

def steps70 : List Step :=
  [.regular ⟨.polynomial 53,[899, 65, 12],⟨areaIndex (0,3,4),true,(110137/250000)⟩⟩, .regular ⟨.polynomial 54,[80, 896, 34],⟨areaIndex (0,3,5),true,(790923/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[899, 897, 34],⟨areaIndex (0,4,5),true,(236969/500000)⟩⟩, .regular ⟨.polynomial 125,[50, 11, 870],⟨areaIndex (0,5,7),true,(703869/1000000)⟩⟩,
   .regular ⟨.polynomial 125,[31, 12, 871],⟨areaIndex (0,5,8),false,(249839/500000)⟩⟩, .regular ⟨.polynomial 56,[900, 11, 35],⟨areaIndex (0,5,8),true,(90181/200000)⟩⟩,
   .regular ⟨.polynomial 91,[901, 87, 35],⟨areaIndex (0,5,9),true,(368047/500000)⟩⟩, .regular ⟨.polynomial 1,[8, 893, 888],⟨areaIndex (1,2,3),true,(11999/25000)⟩⟩,
   .regular ⟨.polynomial 58,[78, 893, 20],⟨areaIndex (1,3,4),true,(23347/50000)⟩⟩, .regular ⟨.polynomial 143,[894, 25, 71],⟨areaIndex (1,4,7),true,(401311/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[84, 26, 877],⟨areaIndex (1,5,7),true,(671203/1000000)⟩⟩, .regular ⟨.polynomial 60,[892, 97, 34],⟨areaIndex (2,3,4),true,(79067/200000)⟩⟩]

def state70 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(79067/200000)⟩, ⟨areaIndex (1,5,7),true,(671203/1000000)⟩, ⟨areaIndex (1,4,7),true,(401311/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(23347/50000)⟩, ⟨areaIndex (1,2,3),true,(11999/25000)⟩, ⟨areaIndex (0,5,9),true,(368047/500000)⟩,
   ⟨areaIndex (0,5,8),true,(90181/200000)⟩, ⟨areaIndex (0,5,8),false,(249839/500000)⟩, ⟨areaIndex (0,5,7),true,(703869/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(236969/500000)⟩, ⟨areaIndex (0,3,5),true,(790923/1000000)⟩, ⟨areaIndex (0,3,4),true,(110137/250000)⟩] ++ state69

theorem steps70_checked : replay facts clauses state69 steps70 = some state70 := by decide +kernel

def steps71 : List Step :=
  [.regular ⟨.polynomial 132,[35, 102, 880],⟨areaIndex (3,4,9),true,(162747/500000)⟩⟩, .regular ⟨.polynomial 64,[880, 878, 16],⟨areaIndex (5,7,9),true,(39071/125000)⟩⟩,
   .regular ⟨.polynomial 6,[922, 7, 14, 113, 871],⟨areaIndex (0,1,9),true,(27219/200000)⟩⟩, .regular ⟨.polynomial 92,[83, 12, 15, 14, 871],⟨areaIndex (0,1,4),true,(340867/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 22, 18, 911, 11],⟨areaIndex (0,1,6),true,(3421/31250)⟩⟩, .regular ⟨.polynomial 11,[925, 904, 17, 9, 880],⟨areaIndex (1,2,5),true,(49257/100000)⟩⟩,
   .regular ⟨.polynomial 65,[926, 106, 70, 907, 75],⟨areaIndex (0,2,9),true,(64057/500000)⟩⟩, .regular ⟨.polynomial 120,[18, 900, 90, 7, 878],⟨areaIndex (3,4,7),true,(5407/40000)⟩⟩,
   .regular ⟨.polynomial 126,[18, 901, 91, 902, 879],⟨areaIndex (3,5,7),true,(25887/100000)⟩⟩, .regular ⟨.polynomial 15,[19, 905, 916, 908, 882],⟨areaIndex (3,5,6),true,(484937/1000000)⟩⟩,
   .regular ⟨.polynomial 121,[917, 11, 18, 906, 883],⟨areaIndex (5,6,7),true,(402419/1000000)⟩⟩, .regular ⟨.polynomial 71,[918, 97, 17, 907, 884],⟨areaIndex (5,6,8),true,(244003/1000000)⟩⟩]

def state71 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(244003/1000000)⟩, ⟨areaIndex (5,6,7),true,(402419/1000000)⟩, ⟨areaIndex (3,5,6),true,(484937/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(25887/100000)⟩, ⟨areaIndex (3,4,7),true,(5407/40000)⟩, ⟨areaIndex (0,2,9),true,(64057/500000)⟩,
   ⟨areaIndex (1,2,5),true,(49257/100000)⟩, ⟨areaIndex (0,1,6),true,(3421/31250)⟩, ⟨areaIndex (0,1,4),true,(340867/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(27219/200000)⟩, ⟨areaIndex (5,7,9),true,(39071/125000)⟩, ⟨areaIndex (3,4,9),true,(162747/500000)⟩] ++ state70

theorem steps71_checked : replay facts clauses state70 steps71 = some state71 := by decide +kernel

def steps72 : List Step :=
  [.regular ⟨.polynomial 17,[919, 97, 17, 908, 885],⟨areaIndex (5,6,9),true,(12339/31250)⟩⟩, .regular ⟨.polynomial 19,[23, 892, 19, 4, 52],⟨areaIndex (3,5,8),true,(10053/40000)⟩⟩,
   .regular ⟨.polynomial 113,[23, 893, 20, 47, 53],⟨areaIndex (4,5,8),true,(95847/500000)⟩⟩, .regular ⟨.polynomial 137,[924, 4, 922, 34, 31],⟨areaIndex (4,5,6),true,(72831/250000)⟩⟩,
   .regular ⟨.polynomial 138,[909, 14, 904, 7, 52],⟨areaIndex (3,7,9),true,(49843/500000)⟩⟩, .regular ⟨.polynomial 24,[10, 897, 77, 905, 55],⟨areaIndex (2,4,9),true,(165187/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[11, 16, 23, 906, 56],⟨areaIndex (2,5,9),true,(109361/500000)⟩⟩, .regular ⟨.polynomial 99,[918, 12, 903, 939, 74, 83, 890],⟨areaIndex (1,5,9),true,(309459/500000)⟩⟩,
   .regular ⟨.polynomial 100,[900, 91, 908, 31, 2, 103, 887],⟨areaIndex (2,4,7),true,(171067/1000000)⟩⟩, .regular ⟨.polynomial 101,[25, 30, 915, 17, 15, 32, 881],⟨areaIndex (0,2,4),true,(359871/500000)⟩⟩,
   .regular ⟨.polynomial 102,[899, 0, 39, 31, 3, 99, 887],⟨areaIndex (2,5,8),true,(18923/100000)⟩⟩, .regular ⟨.polynomial 27,[27, 930, 917, 18, 17, 114, 883],⟨areaIndex (0,2,6),true,(29779/125000)⟩⟩]

def state72 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(29779/125000)⟩, ⟨areaIndex (2,5,8),true,(18923/100000)⟩, ⟨areaIndex (0,2,4),true,(359871/500000)⟩,
   ⟨areaIndex (2,4,7),true,(171067/1000000)⟩, ⟨areaIndex (1,5,9),true,(309459/500000)⟩, ⟨areaIndex (2,5,9),true,(109361/500000)⟩,
   ⟨areaIndex (2,4,9),true,(165187/1000000)⟩, ⟨areaIndex (3,7,9),true,(49843/500000)⟩, ⟨areaIndex (4,5,6),true,(72831/250000)⟩,
   ⟨areaIndex (4,5,8),true,(95847/500000)⟩, ⟨areaIndex (3,5,8),true,(10053/40000)⟩, ⟨areaIndex (5,6,9),true,(12339/31250)⟩] ++ state71

theorem steps72_checked : replay facts clauses state71 steps72 = some state72 := by decide +kernel

def steps73 : List Step :=
  [.regular ⟨.polynomial 74,[908, 19, 4, 115, 79, 931, 884],⟨areaIndex (0,6,9),true,(256979/1000000)⟩⟩, .regular ⟨.polynomial 144,[58, 20, 26, 934, 27, 932, 41],⟨areaIndex (1,4,5),true,(130391/250000)⟩⟩,
   .regular ⟨.polynomial 75,[26, 933, 913, 2, 920, 935, 73],⟨areaIndex (2,4,5),true,(507523/1000000)⟩⟩, .regular ⟨.polynomial 75,[27, 934, 914, 3, 921, 936, 75],⟨areaIndex (0,3,6),true,(108643/500000)⟩⟩,
   .regular ⟨.polynomial 133,[915, 3, 912, 937, 27, 935, 75],⟨areaIndex (4,5,9),true,(28541/62500)⟩⟩, .regular ⟨.polynomial 115,[33, 35, 923, 43, 23, 940, 889],⟨areaIndex (0,2,8),true,(441793/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[914, 44, 10, 941, 85, 36, 890],⟨areaIndex (0,8,9),true,(44079/100000)⟩⟩, .regular ⟨.polynomial 145,[4, 111, 40, 35, 95, 34, 891],⟨areaIndex (0,2,4),true,(22713/31250)⟩⟩,
   .regular ⟨.polynomial 128,[82, 114, 911, 36, 9, 930, 892],⟨areaIndex (2,7,8),true,(155891/1000000)⟩⟩, .regular ⟨.polynomial 105,[42, 60, 4, 47, 38, 930, 898],⟨areaIndex (1,5,8),true,(195831/500000)⟩⟩,
   .regular ⟨.polynomial 116,[928, 31, 44, 935, 98, 89, 905],⟨areaIndex (1,5,9),true,(24997/40000)⟩⟩, .regular ⟨.polynomial 80,[115, 85, 45, 48, 47, 928, 895],⟨areaIndex (0,2,7),true,(52299/125000)⟩⟩]

def state73 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(52299/125000)⟩, ⟨areaIndex (1,5,9),true,(24997/40000)⟩, ⟨areaIndex (1,5,8),true,(195831/500000)⟩,
   ⟨areaIndex (2,7,8),true,(155891/1000000)⟩, ⟨areaIndex (0,2,4),true,(22713/31250)⟩, ⟨areaIndex (0,8,9),true,(44079/100000)⟩,
   ⟨areaIndex (0,2,8),true,(441793/1000000)⟩, ⟨areaIndex (4,5,9),true,(28541/62500)⟩, ⟨areaIndex (0,3,6),true,(108643/500000)⟩,
   ⟨areaIndex (2,4,5),true,(507523/1000000)⟩, ⟨areaIndex (1,4,5),true,(130391/250000)⟩, ⟨areaIndex (0,6,9),true,(256979/1000000)⟩] ++ state72

theorem steps73_checked : replay facts clauses state72 steps73 = some state73 := by decide +kernel

def steps74 : List Step :=
  [.regular ⟨.polynomial 81,[956, 27, 100, 934, 48, 929, 105],⟨areaIndex (0,3,7),true,(178079/1000000)⟩⟩, .regular ⟨.polynomial 31,[957, 23, 31, 948, 49, 88, 906],⟨areaIndex (1,3,8),true,(43573/200000)⟩⟩,
   .regular ⟨.polynomial 139,[118, 22, 937, 947, 50, 84, 906],⟨areaIndex (1,4,6),true,(19477/62500)⟩⟩, .regular ⟨.polynomial 32,[959, 29, 43, 946, 110, 935, 60],⟨areaIndex (0,1,3),true,(90913/250000)⟩⟩,
   .regular ⟨.polynomial 32,[960, 30, 44, 947, 111, 936, 915],⟨areaIndex (2,5,6),true,(339573/1000000)⟩⟩, .regular ⟨.polynomial 83,[961, 30, 54, 948, 5, 937, 62],⟨areaIndex (0,1,7),true,(24619/100000)⟩⟩,
   .regular ⟨.polynomial 146,[962, 30, 71, 949, 12, 938, 63],⟨areaIndex (0,1,8),true,(112063/500000)⟩⟩, .regular ⟨.polynomial 35,[39, 922, 940, 51, 0, 76, 80],⟨areaIndex (0,4,8),true,(96073/500000)⟩⟩,
   .regular ⟨.polynomial 122,[933, 42, 61, 77, 26, 923, 80],⟨areaIndex (4,8,9),true,(135231/1000000)⟩⟩, .regular ⟨.polynomial 129,[116, 924, 938, 51, 8, 22, 110],⟨areaIndex (3,5,8),true,(254011/1000000)⟩⟩,
   .regular ⟨.polynomial 147,[14, 923, 28, 52, 39, 31, 911],⟨areaIndex (2,5,8),true,(37871/200000)⟩⟩, .regular ⟨.polynomial 130,[118, 45, 57, 935, 111, 30, 845],⟨areaIndex (0,7,9),true,(388903/1000000)⟩⟩]

def state74 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(388903/1000000)⟩, ⟨areaIndex (2,5,8),true,(37871/200000)⟩, ⟨areaIndex (3,5,8),true,(254011/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(135231/1000000)⟩, ⟨areaIndex (0,4,8),true,(96073/500000)⟩, ⟨areaIndex (0,1,8),true,(112063/500000)⟩,
   ⟨areaIndex (0,1,7),true,(24619/100000)⟩, ⟨areaIndex (2,5,6),true,(339573/1000000)⟩, ⟨areaIndex (0,1,3),true,(90913/250000)⟩,
   ⟨areaIndex (1,4,6),true,(19477/62500)⟩, ⟨areaIndex (1,3,8),true,(43573/200000)⟩, ⟨areaIndex (0,3,7),true,(178079/1000000)⟩] ++ state73

theorem steps74_checked : replay facts clauses state73 steps74 = some state74 := by decide +kernel

def steps75 : List Step :=
  [.regular ⟨.polynomial 37,[52, 46, 947, 936, 42, 31, 846],⟨areaIndex (1,7,9),true,(308347/1000000)⟩⟩, .regular ⟨.polynomial 108,[925, 9, 53],⟨areaIndex (0,2,3),true,(172627/250000)⟩⟩,
   .regular ⟨.polynomial 108,[926, 10, 921],⟨areaIndex (1,2,3),false,(121009/200000)⟩⟩, .regular ⟨.polynomial 38,[927, 63, 920],⟨areaIndex (1,2,5),false,(316561/500000)⟩⟩,
   .regular ⟨.polynomial 140,[12, 924, 919],⟨areaIndex (1,3,9),false,(38967/62500)⟩⟩, .regular ⟨.polynomial 123,[49, 925, 918],⟨areaIndex (1,4,9),false,(746929/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[49, 961, 950],⟨areaIndex (0,1,5),true,(18467/62500)⟩⟩, .regular ⟨.polynomial 124,[926, 18, 948],⟨areaIndex (0,2,7),false,(108903/200000)⟩⟩,
   .regular ⟨.polynomial 40,[32, 963, 15],⟨areaIndex (0,2,5),true,(134161/200000)⟩⟩, .regular ⟨.polynomial 86,[968, 13, 81],⟨areaIndex (0,3,4),true,(278/625)⟩⟩,
   .regular ⟨.polynomial 148,[969, 64, 12],⟨areaIndex (0,3,5),true,(199479/250000)⟩⟩, .regular ⟨.polynomial 42,[968, 966, 43],⟨areaIndex (0,4,5),true,(119331/250000)⟩⟩]

def state75 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(119331/250000)⟩, ⟨areaIndex (0,3,5),true,(199479/250000)⟩, ⟨areaIndex (0,3,4),true,(278/625)⟩,
   ⟨areaIndex (0,2,5),true,(134161/200000)⟩, ⟨areaIndex (0,2,7),false,(108903/200000)⟩, ⟨areaIndex (0,1,5),true,(18467/62500)⟩,
   ⟨areaIndex (1,4,9),false,(746929/1000000)⟩, ⟨areaIndex (1,3,9),false,(38967/62500)⟩, ⟨areaIndex (1,2,5),false,(316561/500000)⟩,
   ⟨areaIndex (1,2,3),false,(121009/200000)⟩, ⟨areaIndex (0,2,3),true,(172627/250000)⟩, ⟨areaIndex (1,7,9),true,(308347/1000000)⟩] ++ state74

theorem steps75_checked : replay facts clauses state74 steps75 = some state75 := by decide +kernel

def steps76 : List Step :=
  [.regular ⟨.polynomial 111,[16, 29, 15],⟨areaIndex (0,4,9),true,(768167/1000000)⟩⟩, .regular ⟨.polynomial 43,[968, 79, 49],⟨areaIndex (0,5,8),true,(452213/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[969, 37, 49],⟨areaIndex (0,5,9),true,(744827/1000000)⟩⟩, .regular ⟨.polynomial 141,[1, 83, 942],⟨areaIndex (0,5,7),true,(709647/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[26, 961, 88],⟨areaIndex (1,3,4),true,(470519/1000000)⟩⟩, .regular ⟨.polynomial 90,[963, 16, 48],⟨areaIndex (1,3,9),true,(501033/1000000)⟩⟩,
   .regular ⟨.polynomial 142,[963, 93, 21],⟨areaIndex (1,4,9),true,(596423/1000000)⟩⟩, .regular ⟨.polynomial 118,[33, 95, 946],⟨areaIndex (1,5,7),true,(680007/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[961, 47, 60],⟨areaIndex (2,3,4),true,(199621/500000)⟩⟩, .regular ⟨.polynomial 47,[22, 36, 948],⟨areaIndex (2,5,7),true,(219123/500000)⟩⟩,
   .regular ⟨.polynomial 131,[953, 53, 85],⟨areaIndex (3,8,9),true,(159627/500000)⟩⟩, .regular ⟨.polynomial 51,[2],⟨areaIndex (2,4,5),false,(300379/500000)⟩⟩]

def state76 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(300379/500000)⟩, ⟨areaIndex (3,8,9),true,(159627/500000)⟩, ⟨areaIndex (2,5,7),true,(219123/500000)⟩,
   ⟨areaIndex (2,3,4),true,(199621/500000)⟩, ⟨areaIndex (1,5,7),true,(680007/1000000)⟩, ⟨areaIndex (1,4,9),true,(596423/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(501033/1000000)⟩, ⟨areaIndex (1,3,4),true,(470519/1000000)⟩, ⟨areaIndex (0,5,7),true,(709647/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(744827/1000000)⟩, ⟨areaIndex (0,5,8),true,(452213/1000000)⟩, ⟨areaIndex (0,4,9),true,(768167/1000000)⟩] ++ state75

theorem steps76_checked : replay facts clauses state75 steps76 = some state76 := by decide +kernel

def steps77 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,5), 6,0,3, true⟩,[945, 968, 979, 67, 32, 940],⟨areaIndex (0,3,6),false,(51703/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,2,5, false⟩,[946, 969, 980, 68, 16, 67],⟨areaIndex (2,5,6),true,(68093/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,3,4, false⟩,[947, 970, 981, 69, 16, 9, 961],⟨areaIndex (3,4,6),true,(306437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,3,5, false⟩,[948, 971, 982, 70, 16, 974],⟨areaIndex (3,5,6),true,(486983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,4,5, false⟩,[949, 972, 983, 71, 16, 50],⟨areaIndex (4,5,6),true,(292327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,4,9, true⟩,[950, 973, 984, 72, 16, 10, 48],⟨areaIndex (4,6,9),true,(588723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,5,8, true⟩,[951, 974, 985, 73, 16, 44],⟨areaIndex (5,6,8),true,(123481/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,5), 6,5,9, true⟩,[952, 975, 986, 74, 16, 44],⟨areaIndex (5,6,9),true,(200431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,5), 6,7,9, true⟩,[953, 976, 987, 75, 32, 31, 78],⟨areaIndex (6,7,9),true,(5209/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,5, false⟩,[952, 974, 44, 45, 950, 949],⟨areaIndex (0,5,7),false,(378373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,9, true⟩,[953, 975, 45, 46, 75, 949],⟨areaIndex (0,7,9),false,(246171/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[954, 976, 46, 47, 28, 31, 943],⟨areaIndex (1,5,7),false,(47817/62500)⟩⟩]

def state77 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(47817/62500)⟩, ⟨areaIndex (0,7,9),false,(246171/500000)⟩, ⟨areaIndex (0,5,7),false,(378373/500000)⟩,
   ⟨areaIndex (6,7,9),true,(5209/15625)⟩, ⟨areaIndex (5,6,9),true,(200431/500000)⟩, ⟨areaIndex (5,6,8),true,(123481/500000)⟩,
   ⟨areaIndex (4,6,9),true,(588723/1000000)⟩, ⟨areaIndex (4,5,6),true,(292327/1000000)⟩, ⟨areaIndex (3,5,6),true,(486983/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(306437/1000000)⟩, ⟨areaIndex (2,5,6),true,(68093/200000)⟩, ⟨areaIndex (0,3,6),false,(51703/200000)⟩] ++ state76

theorem steps77_checked : replay facts clauses state76 steps77 = some state77 := by decide +kernel

def steps78 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[955, 977, 47, 48, 27, 882],⟨areaIndex (2,5,7),false,(10581/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[956, 978, 48, 49, 27, 16],⟨areaIndex (3,4,7),true,(137891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[957, 979, 49, 50, 27, 980],⟨areaIndex (3,5,7),true,(262403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[958, 980, 50, 51, 27, 60, 974],⟨areaIndex (4,5,7),true,(227331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,0,1, false⟩,[956, 12, 995, 60, 48, 33],⟨areaIndex (0,1,6),true,(22277/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 6,0,2, false⟩,[957, 13, 996, 61, 39, 32],⟨areaIndex (0,2,6),true,(238601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 6,1,2, false⟩,[958, 14, 997, 62, 1010, 94, 84],⟨areaIndex (1,2,6),true,(232551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,7, false⟩,[959, 45, 29, 1002, 54, 27],⟨areaIndex (0,7,8),true,(20813/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[960, 46, 30, 1003, 1012, 96, 86],⟨areaIndex (1,2,8),true,(41759/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[961, 47, 31, 1004, 51, 991, 25],⟨areaIndex (1,7,8),true,(199251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[962, 48, 32, 1005, 91, 28, 59],⟨areaIndex (1,8,9),true,(93821/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,5, true⟩,[963, 49, 33, 1006, 963],⟨areaIndex (3,5,8),false,(66961/200000)⟩⟩]

def state78 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(66961/200000)⟩, ⟨areaIndex (1,8,9),true,(93821/250000)⟩, ⟨areaIndex (1,7,8),true,(199251/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(41759/125000)⟩, ⟨areaIndex (0,7,8),true,(20813/125000)⟩, ⟨areaIndex (1,2,6),true,(232551/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(238601/1000000)⟩, ⟨areaIndex (0,1,6),true,(22277/200000)⟩, ⟨areaIndex (4,5,7),true,(227331/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(262403/1000000)⟩, ⟨areaIndex (3,4,7),true,(137891/1000000)⟩, ⟨areaIndex (2,5,7),false,(10581/20000)⟩] ++ state77

theorem steps78_checked : replay facts clauses state77 steps78 = some state78 := by decide +kernel

def steps79 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,3,7, true⟩,[962, 19, 1003, 1005, 59, 10, 9],⟨areaIndex (3,6,7),true,(177619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,0,5, false⟩,[15, 976, 5, 35, 15],⟨areaIndex (0,5,8),false,(248621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[16, 977, 6, 36, 40, 985, 12],⟨areaIndex (3,4,8),true,(8153/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,5, false⟩,[17, 978, 7, 37, 40, 12],⟨areaIndex (3,5,8),true,(50973/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,4,5, false⟩,[18, 979, 8, 38, 40, 12],⟨areaIndex (4,5,8),true,(48627/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,2,5, true⟩,[3, 22, 119, 1008, 970, 54],⟨areaIndex (2,5,6),false,(207539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[51, 995, 1000, 115, 59, 72, 1013],⟨areaIndex (0,7,8),true,(166767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[50, 86, 54, 1001, 64, 28, 25],⟨areaIndex (4,6,7),true,(174687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,6, true⟩,[50, 59, 9, 1001, 15, 1013, 79],⟨areaIndex (0,6,8),true,(23349/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[21, 984, 11, 71, 1006, 86, 993],⟨areaIndex (2,8,9),true,(62871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,6, false⟩,[904, 19, 36, 999, 902, 33, 1013],⟨areaIndex (0,6,7),false,(237247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[35, 6, 60, 996, 995, 987, 105],⟨areaIndex (7,8,9),true,(12699/100000)⟩⟩]

def state79 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(12699/100000)⟩, ⟨areaIndex (0,6,7),false,(237247/1000000)⟩, ⟨areaIndex (2,8,9),true,(62871/500000)⟩,
   ⟨areaIndex (0,6,8),true,(23349/200000)⟩, ⟨areaIndex (4,6,7),true,(174687/500000)⟩, ⟨areaIndex (0,7,8),true,(166767/1000000)⟩,
   ⟨areaIndex (2,5,6),false,(207539/500000)⟩, ⟨areaIndex (4,5,8),true,(48627/250000)⟩, ⟨areaIndex (3,5,8),true,(50973/200000)⟩,
   ⟨areaIndex (3,4,8),true,(8153/50000)⟩, ⟨areaIndex (0,5,8),false,(248621/500000)⟩, ⟨areaIndex (3,6,7),true,(177619/1000000)⟩] ++ state78

theorem steps79_checked : replay facts clauses state78 steps79 = some state79 := by decide +kernel

def steps80 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[962, 985, 37, 8, 68, 53, 105],⟨areaIndex (0,1,8),true,(56543/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[962, 28, 92, 12, 113, 18, 1010],⟨areaIndex (1,2,7),true,(149023/500000)⟩⟩,
   .regular ⟨.polynomial 0,[21, 1017, 1006],⟨areaIndex (0,1,5),true,(59477/200000)⟩⟩, .regular ⟨.polynomial 52,[21, 1018, 37],⟨areaIndex (0,2,5),true,(336033/500000)⟩⟩,
   .regular ⟨.polynomial 53,[1023, 68, 13],⟨areaIndex (0,3,4),true,(224103/500000)⟩⟩, .regular ⟨.polynomial 149,[1024, 51, 13],⟨areaIndex (0,3,5),true,(400039/500000)⟩⟩,
   .regular ⟨.polynomial 55,[1023, 1021, 37],⟨areaIndex (0,4,5),true,(478327/1000000)⟩⟩, .regular ⟨.polynomial 125,[53, 12, 994],⟨areaIndex (0,5,7),true,(35599/50000)⟩⟩,
   .regular ⟨.polynomial 125,[34, 13, 995],⟨areaIndex (0,5,8),false,(496979/1000000)⟩⟩, .regular ⟨.polynomial 56,[1024, 12, 38],⟨areaIndex (0,5,8),true,(456707/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[1025, 93, 38],⟨areaIndex (0,5,9),true,(750841/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 1017, 1012],⟨areaIndex (1,2,3),true,(242023/500000)⟩⟩]

def state80 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(242023/500000)⟩, ⟨areaIndex (0,5,9),true,(750841/1000000)⟩, ⟨areaIndex (0,5,8),true,(456707/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(496979/1000000)⟩, ⟨areaIndex (0,5,7),true,(35599/50000)⟩, ⟨areaIndex (0,4,5),true,(478327/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(400039/500000)⟩, ⟨areaIndex (0,3,4),true,(224103/500000)⟩, ⟨areaIndex (0,2,5),true,(336033/500000)⟩,
   ⟨areaIndex (0,1,5),true,(59477/200000)⟩, ⟨areaIndex (1,2,7),true,(149023/500000)⟩, ⟨areaIndex (0,1,8),true,(56543/250000)⟩] ++ state79

theorem steps80_checked : replay facts clauses state79 steps80 = some state80 := by decide +kernel

def steps81 : List Step :=
  [.regular ⟨.polynomial 57,[27, 1017, 1009],⟨areaIndex (1,2,4),true,(65009/125000)⟩⟩, .regular ⟨.polynomial 58,[83, 1018, 22],⟨areaIndex (1,3,4),true,(18957/40000)⟩⟩,
   .regular ⟨.polynomial 119,[88, 28, 1001],⟨areaIndex (1,5,7),true,(683913/1000000)⟩⟩, .regular ⟨.polynomial 60,[1016, 102, 37],⟨areaIndex (2,3,4),true,(200979/500000)⟩⟩,
   .regular ⟨.polynomial 150,[1017, 54, 37],⟨areaIndex (2,3,5),true,(793649/1000000)⟩⟩, .regular ⟨.polynomial 132,[39, 108, 1005],⟨areaIndex (3,4,9),true,(330577/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[1005, 1003, 18],⟨areaIndex (5,7,9),true,(31299/100000)⟩⟩, .regular ⟨.polynomial 92,[87, 12, 16, 14, 995],⟨areaIndex (0,1,4),true,(174561/500000)⟩⟩,
   .regular ⟨.polynomial 9,[17, 23, 19, 1035, 11],⟨areaIndex (0,1,6),true,(56091/500000)⟩⟩, .regular ⟨.polynomial 11,[1049, 1028, 18, 9, 1004],⟨areaIndex (1,2,5),true,(248903/500000)⟩⟩,
   .regular ⟨.polynomial 65,[1050, 111, 18, 1031, 78],⟨areaIndex (0,2,9),true,(4089/31250)⟩⟩, .regular ⟨.polynomial 120,[18, 1024, 94, 7, 1002],⟨areaIndex (3,4,7),true,(17359/125000)⟩⟩]

def state81 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(17359/125000)⟩, ⟨areaIndex (0,2,9),true,(4089/31250)⟩, ⟨areaIndex (1,2,5),true,(248903/500000)⟩,
   ⟨areaIndex (0,1,6),true,(56091/500000)⟩, ⟨areaIndex (0,1,4),true,(174561/500000)⟩, ⟨areaIndex (5,7,9),true,(31299/100000)⟩,
   ⟨areaIndex (3,4,9),true,(330577/1000000)⟩, ⟨areaIndex (2,3,5),true,(793649/1000000)⟩, ⟨areaIndex (2,3,4),true,(200979/500000)⟩,
   ⟨areaIndex (1,5,7),true,(683913/1000000)⟩, ⟨areaIndex (1,3,4),true,(18957/40000)⟩, ⟨areaIndex (1,2,4),true,(65009/125000)⟩] ++ state80

theorem steps81_checked : replay facts clauses state80 steps81 = some state81 := by decide +kernel

def steps82 : List Step :=
  [.regular ⟨.polynomial 15,[18, 1028, 1039, 1031, 1005],⟨areaIndex (3,5,6),true,(7619/15625)⟩⟩, .regular ⟨.polynomial 121,[1040, 10, 17, 1029, 1006],⟨areaIndex (5,6,7),true,(6383/15625)⟩⟩,
   .regular ⟨.polynomial 71,[1041, 100, 16, 1030, 1007],⟨areaIndex (5,6,8),true,(248277/1000000)⟩⟩, .regular ⟨.polynomial 113,[20, 1014, 17, 47, 53],⟨areaIndex (4,5,8),true,(195981/1000000)⟩⟩,
   .regular ⟨.polynomial 137,[1045, 2, 1043, 32, 29],⟨areaIndex (4,5,6),true,(4642/15625)⟩⟩, .regular ⟨.polynomial 151,[100, 67, 21, 1030, 81],⟨areaIndex (3,5,7),true,(132463/500000)⟩⟩,
   .regular ⟨.polynomial 138,[1031, 11, 1026, 0, 53],⟨areaIndex (3,7,9),true,(101589/1000000)⟩⟩, .regular ⟨.polynomial 24,[8, 1019, 78, 1027, 56],⟨areaIndex (2,4,9),true,(169817/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[1039, 9, 1024, 1060, 74, 28, 1011],⟨areaIndex (1,5,9),true,(12619/20000)⟩⟩, .regular ⟨.polynomial 152,[1025, 13, 0, 28, 75, 26, 1006],⟨areaIndex (1,3,5),true,(869009/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 1049, 17, 13, 12, 114, 1002],⟨areaIndex (0,2,6),true,(12241/50000)⟩⟩, .regular ⟨.polynomial 74,[1027, 14, 2, 115, 77, 1050, 1003],⟨areaIndex (0,6,9),true,(264359/1000000)⟩⟩]

def state82 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(264359/1000000)⟩, ⟨areaIndex (0,2,6),true,(12241/50000)⟩, ⟨areaIndex (1,3,5),true,(869009/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(12619/20000)⟩, ⟨areaIndex (2,4,9),true,(169817/1000000)⟩, ⟨areaIndex (3,7,9),true,(101589/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(132463/500000)⟩, ⟨areaIndex (4,5,6),true,(4642/15625)⟩, ⟨areaIndex (4,5,8),true,(195981/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(248277/1000000)⟩, ⟨areaIndex (5,6,7),true,(6383/15625)⟩, ⟨areaIndex (3,5,6),true,(7619/15625)⟩] ++ state81

theorem steps82_checked : replay facts clauses state81 steps82 = some state82 := by decide +kernel

def steps83 : List Step :=
  [.regular ⟨.polynomial 75,[20, 1051, 1031, 1, 19, 1053, 71],⟨areaIndex (2,4,5),true,(518189/1000000)⟩⟩, .regular ⟨.polynomial 133,[1032, 1, 1029, 1054, 19, 1052, 72],⟨areaIndex (4,5,9),true,(46369/100000)⟩⟩,
   .regular ⟨.polynomial 115,[26, 28, 21, 37, 16, 1057, 1006],⟨areaIndex (0,2,8),true,(45167/100000)⟩⟩, .regular ⟨.polynomial 104,[1031, 38, 6, 1058, 81, 29, 1007],⟨areaIndex (0,8,9),true,(449247/1000000)⟩⟩,
   .regular ⟨.polynomial 145,[3, 108, 33, 28, 36, 26, 1008],⟨areaIndex (0,2,4),true,(746423/1000000)⟩⟩, .regular ⟨.polynomial 105,[34, 54, 3, 40, 30, 1046, 1014],⟨areaIndex (1,5,8),true,(402503/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[110, 80, 36, 40, 39, 1043, 1010],⟨areaIndex (0,2,7),true,(430061/1000000)⟩⟩, .regular ⟨.polynomial 81,[1071, 13, 39, 1049, 40, 1044, 99],⟨areaIndex (0,3,7),true,(181319/1000000)⟩⟩,
   .regular ⟨.polynomial 153,[7, 0, 37, 1045, 40, 20, 1022],⟨areaIndex (3,5,7),true,(16941/62500)⟩⟩, .regular ⟨.polynomial 32,[1073, 20, 33, 1060, 103, 1049, 51],⟨areaIndex (0,1,3),true,(5819/15625)⟩⟩,
   .regular ⟨.polynomial 82,[1074, 17, 33, 1061, 5, 1050, 52],⟨areaIndex (0,1,4),true,(350327/1000000)⟩⟩, .regular ⟨.polynomial 82,[1075, 18, 34, 1062, 6, 1051, 1029],⟨areaIndex (2,5,6),true,(172459/500000)⟩⟩]

def state83 : List Endpoint :=
  [⟨areaIndex (2,5,6),true,(172459/500000)⟩, ⟨areaIndex (0,1,4),true,(350327/1000000)⟩, ⟨areaIndex (0,1,3),true,(5819/15625)⟩,
   ⟨areaIndex (3,5,7),true,(16941/62500)⟩, ⟨areaIndex (0,3,7),true,(181319/1000000)⟩, ⟨areaIndex (0,2,7),true,(430061/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(402503/1000000)⟩, ⟨areaIndex (0,2,4),true,(746423/1000000)⟩, ⟨areaIndex (0,8,9),true,(449247/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(45167/100000)⟩, ⟨areaIndex (4,5,9),true,(46369/100000)⟩, ⟨areaIndex (2,4,5),true,(518189/1000000)⟩] ++ state82

theorem steps83_checked : replay facts clauses state82 steps83 = some state83 := by decide +kernel

def steps84 : List Step :=
  [.regular ⟨.polynomial 146,[1076, 21, 63, 1063, 9, 1052, 54],⟨areaIndex (0,1,8),true,(57919/250000)⟩⟩, .regular ⟨.polynomial 154,[1077, 4, 37, 41, 3, 87, 73],⟨areaIndex (0,2,3),true,(69673/100000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 1037, 1055, 42, 1, 70, 74],⟨areaIndex (0,4,8),true,(19797/100000)⟩⟩, .regular ⟨.polynomial 122,[1048, 32, 53, 71, 19, 1038, 74],⟨areaIndex (4,8,9),true,(69451/500000)⟩⟩,
   .regular ⟨.polynomial 147,[11, 1037, 20, 42, 29, 24, 1025],⟨areaIndex (2,5,8),true,(24519/125000)⟩⟩, .regular ⟨.polynomial 155,[41, 1040, 1054, 11, 1059, 0, 65],⟨areaIndex (1,2,7),true,(60149/200000)⟩⟩,
   .regular ⟨.polynomial 130,[4, 35, 48, 1050, 50, 23, 960],⟨areaIndex (0,7,9),true,(397741/1000000)⟩⟩, .regular ⟨.polynomial 37,[43, 36, 21, 1051, 33, 24, 961],⟨areaIndex (1,7,9),true,(311897/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[35, 1071, 1060],⟨areaIndex (0,1,5),true,(149091/500000)⟩⟩, .regular ⟨.polynomial 124,[14, 13, 1058],⟨areaIndex (0,2,3),true,(35219/50000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 1073, 10],⟨areaIndex (0,2,5),true,(341369/500000)⟩⟩, .regular ⟨.polynomial 86,[1078, 8, 68],⟨areaIndex (0,3,4),true,(45403/100000)⟩⟩]

def state84 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(45403/100000)⟩, ⟨areaIndex (0,2,5),true,(341369/500000)⟩, ⟨areaIndex (0,2,3),true,(35219/50000)⟩,
   ⟨areaIndex (0,1,5),true,(149091/500000)⟩, ⟨areaIndex (1,7,9),true,(311897/1000000)⟩, ⟨areaIndex (0,7,9),true,(397741/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(60149/200000)⟩, ⟨areaIndex (2,5,8),true,(24519/125000)⟩, ⟨areaIndex (4,8,9),true,(69451/500000)⟩,
   ⟨areaIndex (0,4,8),true,(19797/100000)⟩, ⟨areaIndex (0,2,3),true,(69673/100000)⟩, ⟨areaIndex (0,1,8),true,(57919/250000)⟩] ++ state83

theorem steps84_checked : replay facts clauses state83 steps84 = some state84 := by decide +kernel

def steps85 : List Step :=
  [.regular ⟨.polynomial 156,[16, 5, 29],⟨areaIndex (0,3,9),true,(680649/1000000)⟩⟩, .regular ⟨.polynomial 42,[1078, 1076, 32],⟨areaIndex (0,4,5),true,(30193/62500)⟩⟩,
   .regular ⟨.polynomial 111,[11, 22, 10],⟨areaIndex (0,4,9),true,(786119/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 1069, 1064],⟨areaIndex (1,2,3),true,(97349/200000)⟩⟩,
   .regular ⟨.polynomial 90,[1070, 8, 33],⟨areaIndex (1,3,9),true,(253243/500000)⟩⟩]

def state85 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(253243/500000)⟩, ⟨areaIndex (1,2,3),true,(97349/200000)⟩, ⟨areaIndex (0,4,9),true,(786119/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(30193/62500)⟩, ⟨areaIndex (0,3,9),true,(680649/1000000)⟩] ++ state84

theorem steps85_checked : replay facts clauses state84 steps85 = some state85 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(5819/15625)⟩, ⟨areaIndex (0,1,4),true,(350327/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(149091/500000)⟩, ⟨areaIndex (0,2,3),true,(35219/50000)⟩, ⟨areaIndex (0,2,4),true,(746423/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(341369/500000)⟩, ⟨areaIndex (0,3,4),true,(45403/100000)⟩, ⟨areaIndex (0,3,9),true,(680649/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(30193/62500)⟩, ⟨areaIndex (0,4,9),true,(786119/1000000)⟩, ⟨areaIndex (1,2,3),true,(97349/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(253243/500000)⟩]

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
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hb64 := replay_sound hs hx hr hb63 steps63_checked
  have hb65 := replay_sound hs hx hr hb64 steps64_checked
  have hb66 := replay_sound hs hx hr hb65 steps65_checked
  have hb67 := replay_sound hs hx hr hb66 steps66_checked
  have hb68 := replay_sound hs hx hr hb67 steps67_checked
  have hb69 := replay_sound hs hx hr hb68 steps68_checked
  have hb70 := replay_sound hs hx hr hb69 steps69_checked
  have hb71 := replay_sound hs hx hr hb70 steps70_checked
  have hb72 := replay_sound hs hx hr hb71 steps71_checked
  have hb73 := replay_sound hs hx hr hb72 steps72_checked
  have hb74 := replay_sound hs hx hr hb73 steps73_checked
  have hb75 := replay_sound hs hx hr hb74 steps74_checked
  have hb76 := replay_sound hs hx hr hb75 steps75_checked
  have hb77 := replay_sound hs hx hr hb76 steps76_checked
  have hb78 := replay_sound hs hx hr hb77 steps77_checked
  have hb79 := replay_sound hs hx hr hb78 steps78_checked
  have hb80 := replay_sound hs hx hr hb79 steps79_checked
  have hb81 := replay_sound hs hx hr hb80 steps80_checked
  have hb82 := replay_sound hs hx hr hb81 steps81_checked
  have hb83 := replay_sound hs hx hr hb82 steps82_checked
  have hb84 := replay_sound hs hx hr hb83 steps83_checked
  have hb85 := replay_sound hs hx hr hb84 steps84_checked
  have hb86 := replay_sound hs hx hr hb85 steps85_checked
  have hsub : exported.all (state85.contains) = true := by decide +kernel
  intro e he
  exact hb86 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhlppStage0
