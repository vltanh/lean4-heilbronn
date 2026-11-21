module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmpmpppmpHp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmphpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(661487/1000000)), ((21139/200000),(589857/1000000)), ((135501/250000),(881577/1000000)), ((108857/250000),(907/1000)), ((123409/250000),(104143/125000)), ((614811/1000000),(1)), ((21133/200000),(682909/1000000)), ((119863/1000000),(774649/1000000)), ((298393/500000),(180553/200000)), ((117053/500000),(49383/62500)), ((21133/200000),(645551/1000000)), ((272379/1000000),(852991/1000000)), ((824321/1000000),(1)), ((119863/1000000),(496937/1000000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (1,3,6) true,
   Bracket.fact (0,4,6) true, Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false,
   Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,7,9) false, Bracket.fact (0,6,7) false,
   Bracket.fact (0,6,8) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,8) true, Bracket.fact (1,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(24923498641/31250000000)⟩, ⟨areaIndex (2,5,9),false,(181834460437/250000000000)⟩, ⟨areaIndex (2,4,9),false,(30126990551/62500000000)⟩,
   ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩, ⟨areaIndex (2,3,4),false,(31366611/62500000)⟩, ⟨areaIndex (1,4,9),false,(847805227917/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(104143/125000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(181346156563/250000000000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(91660107591/125000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(2861501209/5000000000)⟩, ⟨areaIndex (0,2,4),false,(875771675321/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(877925614001/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(806304561641/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(123409/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(31875574799/62500000000)⟩,
   ⟨areaIndex (0,2,3),true,(14545024613/50000000000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (24923498641/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (181834460437/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (30126990551/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237398407/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (31366611/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (847805227917/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (104143/125000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (181346156563/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (91660107591/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (2861501209/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (875771675321/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (877925614001/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (806304561641/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (123409/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (31875574799/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14545024613/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,4,5,6⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 0 2 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 3 0 5 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 4 0 1 3 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 9 1 3 5 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 5 1 2 4 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 4 9 0 3 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 7 0 2 4 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,1,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,5,6)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,4,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,3,5,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (4,5,7,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((1),[(0,5,7),(1,5,7)]), ((53103/62500),[(0,5,7)]), ((53103/62500),[(0,1,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 5) (b := 7) (c := 1) (d := 0) (sg := false) (ps := [6, 8]) (i := 1) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((-1),[(0,5,8),(0,1,5)]), ((1023/1000),[(0,5,8)]), ((-1023/1000),[(1,5,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 8) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-1),[(0,5,7),(0,1,5)]), ((20164/15625),[(0,5,7)]), ((-20164/15625),[(1,5,7)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 7) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 7) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 7) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,1,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,2,3) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,2,5) 6

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,3,5) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,3,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,3,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,4,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,5,7) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (2,5,9) 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,7,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 7 8 2 3 4 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,1,5,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,2,5,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (4,7,8,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨5,0,1,7,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 1 3 0 5 7 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (0,5,7) 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 60, 23],⟨areaIndex (0,7,9),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 60, 23],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[74, 60, 72, 68, 16],⟨areaIndex (0,1,9),true,(25831/250000)⟩⟩, .regular ⟨.polynomial 3,[71, 60, 70, 64, 14],⟨areaIndex (0,2,6),true,(100067/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 59, 67, 60, 16],⟨areaIndex (0,7,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 5,[77, 47, 72, 57, 20],⟨areaIndex (1,2,5),true,(103071/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[78, 43, 74, 56, 19],⟨areaIndex (1,2,4),true,(25643/200000)⟩⟩, .regular ⟨.polynomial 7,[1, 47, 57, 49, 8],⟨areaIndex (1,2,3),true,(25479/250000)⟩⟩,
   .regular ⟨.polynomial 8,[73, 56, 72, 57, 25],⟨areaIndex (3,5,7),true,(160093/1000000)⟩⟩, .regular ⟨.polynomial 9,[65, 28, 64, 29, 18],⟨areaIndex (5,7,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 10,[70, 30, 66, 33, 9],⟨areaIndex (4,5,7),true,(178079/1000000)⟩⟩, .regular ⟨.polynomial 11,[74, 30, 66, 38, 9],⟨areaIndex (3,5,8),true,(17021/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(17021/100000)⟩, ⟨areaIndex (4,5,7),true,(178079/1000000)⟩, ⟨areaIndex (5,7,8),true,(25703/250000)⟩,
   ⟨areaIndex (3,5,7),true,(160093/1000000)⟩, ⟨areaIndex (1,2,3),true,(25479/250000)⟩, ⟨areaIndex (1,2,4),true,(25643/200000)⟩,
   ⟨areaIndex (1,2,5),true,(103071/1000000)⟩, ⟨areaIndex (0,7,8),true,(25703/250000)⟩, ⟨areaIndex (0,2,6),true,(100067/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(25831/250000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,7,9),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[9, 49, 70, 62, 17],⟨areaIndex (0,2,9),true,(11013/100000)⟩⟩, .regular ⟨.polynomial 13,[80, 61, 48, 84, 69, 5, 20],⟨areaIndex (0,2,7),true,(141/800)⟩⟩,
   .regular ⟨.polynomial 14,[70, 54, 34, 83, 68, 55, 17],⟨areaIndex (0,7,9),true,(6577/40000)⟩⟩, .regular ⟨.polynomial 15,[86, 53, 63, 83, 79, 8, 19],⟨areaIndex (0,1,7),true,(169969/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 66, 60, 56, 63, 49, 23],⟨areaIndex (2,8,9),true,(20667/200000)⟩⟩, .regular ⟨.polynomial 17,[10, 8, 55, 66, 68, 49, 20],⟨areaIndex (1,4,7),true,(24673/250000)⟩⟩,
   .regular ⟨.polynomial 18,[83, 41, 74, 48, 82, 43, 28],⟨areaIndex (3,5,7),true,(11009/62500)⟩⟩, .regular ⟨.polynomial 19,[87, 39, 56, 75, 6, 8, 29],⟨areaIndex (2,5,7),true,(37021/125000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 84, 68],⟨areaIndex (0,1,3),true,(355969/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 85, 62],⟨areaIndex (0,2,3),true,(1449/4000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 79, 58],⟨areaIndex (0,2,5),true,(286067/1000000)⟩⟩, .regular ⟨.polynomial 23,[87, 8, 51],⟨areaIndex (0,3,9),true,(14017/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(14017/40000)⟩, ⟨areaIndex (0,2,5),true,(286067/1000000)⟩, ⟨areaIndex (0,2,3),true,(1449/4000)⟩,
   ⟨areaIndex (0,1,3),true,(355969/1000000)⟩, ⟨areaIndex (2,5,7),true,(37021/125000)⟩, ⟨areaIndex (3,5,7),true,(11009/62500)⟩,
   ⟨areaIndex (1,4,7),true,(24673/250000)⟩, ⟨areaIndex (2,8,9),true,(20667/200000)⟩, ⟨areaIndex (0,1,7),true,(169969/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(6577/40000)⟩, ⟨areaIndex (0,2,7),true,(141/800)⟩, ⟨areaIndex (0,2,9),true,(11013/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[83, 19, 48],⟨areaIndex (0,4,7),true,(72203/250000)⟩⟩, .regular ⟨.polynomial 25,[0, 35, 48],⟨areaIndex (0,7,9),false,(19933/40000)⟩⟩,
   .regular ⟨.polynomial 26,[33, 74, 7],⟨areaIndex (1,5,7),false,(721027/1000000)⟩⟩, .regular ⟨.polynomial 27,[61, 10, 46],⟨areaIndex (2,5,9),true,(57867/200000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 56, 48],⟨areaIndex (3,5,9),true,(11317/31250)⟩⟩, .regular ⟨.polynomial 29,[18, 52, 49],⟨areaIndex (4,5,9),true,(364079/1000000)⟩⟩,
   .support 30 ⟨areaIndex (0,5,7), areaIndex (1,5,7), areaIndex (0,1,5), (53103/62500)⟩ [86, 3] ⟨areaIndex (0,1,5),true,(52529/500000)⟩, .support 31 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [86, 47] ⟨areaIndex (1,5,8),true,(34353/250000)⟩,
   .regular ⟨.polynomial 32,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 33,[76],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, false⟩,[46, 22, 89, 97, 13, 3],⟨areaIndex (0,1,8),true,(123941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, false⟩,[47, 23, 90, 98, 13, 12],⟨areaIndex (0,2,8),true,(145059/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(145059/1000000)⟩, ⟨areaIndex (0,1,8),true,(123941/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,5,8),true,(34353/250000)⟩, ⟨areaIndex (0,1,5),true,(52529/500000)⟩,
   ⟨areaIndex (4,5,9),true,(364079/1000000)⟩, ⟨areaIndex (3,5,9),true,(11317/31250)⟩, ⟨areaIndex (2,5,9),true,(57867/200000)⟩,
   ⟨areaIndex (1,5,7),false,(721027/1000000)⟩, ⟨areaIndex (0,7,9),false,(19933/40000)⟩, ⟨areaIndex (0,4,7),true,(72203/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[48, 24, 91, 99, 12, 90],⟨areaIndex (0,8,9),true,(36883/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,4,9, false⟩,[49, 25, 92, 100, 47, 67, 37],⟨areaIndex (4,8,9),false,(56293/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,0,2, false⟩,[49, 64, 95, 99, 106, 15],⟨areaIndex (0,2,6),true,(25241/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[49, 62, 24, 14, 111, 32, 89],⟨areaIndex (1,2,7),true,(49789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[50, 62, 3, 99, 112, 33, 90],⟨areaIndex (1,2,8),true,(50189/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[50, 60, 4, 96, 106, 12],⟨areaIndex (3,5,8),true,(18813/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,5, false⟩,[51, 61, 5, 97, 104, 12],⟨areaIndex (4,5,8),true,(36223/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[51, 74, 25, 91, 93, 83, 80],⟨areaIndex (2,7,9),true,(58423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[51, 2, 12, 91, 94, 84, 16],⟨areaIndex (2,8,9),true,(148321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[51, 2, 13, 90, 5, 83, 25],⟨areaIndex (2,7,8),true,(58411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[50, 77, 84, 87, 5, 93, 91],⟨areaIndex (1,7,8),true,(64417/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 28, 27, 88, 119, 26, 16],⟨areaIndex (0,1,7),true,(36021/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(36021/200000)⟩, ⟨areaIndex (1,7,8),true,(64417/500000)⟩, ⟨areaIndex (2,7,8),true,(58411/500000)⟩,
   ⟨areaIndex (2,8,9),true,(148321/1000000)⟩, ⟨areaIndex (2,7,9),true,(58423/500000)⟩, ⟨areaIndex (4,5,8),true,(36223/250000)⟩,
   ⟨areaIndex (3,5,8),true,(18813/100000)⟩, ⟨areaIndex (1,2,8),true,(50189/500000)⟩, ⟨areaIndex (1,2,7),true,(49789/500000)⟩,
   ⟨areaIndex (0,2,6),true,(25241/250000)⟩, ⟨areaIndex (4,8,9),false,(56293/100000)⟩, ⟨areaIndex (0,8,9),true,(36883/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[50, 71, 4, 86, 14, 49],⟨areaIndex (2,5,7),false,(292737/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[11, 67, 72, 73, 117, 13, 36],⟨areaIndex (0,2,7),true,(181963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[12, 68, 73, 74, 43, 9, 100],⟨areaIndex (1,2,7),true,(25009/250000)⟩⟩, .support 34 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (20164/15625)⟩ [107, 67] ⟨areaIndex (1,5,7),true,(41481/100000)⟩,
   .regular ⟨.polynomial 35,[47, 70],⟨areaIndex (0,4,9),true,(351331/500000)⟩⟩, .regular ⟨.polynomial 36,[82, 43],⟨areaIndex (1,3,5),true,(351331/500000)⟩⟩,
   .regular ⟨.polynomial 37,[83, 44],⟨areaIndex (2,3,5),true,(351331/500000)⟩⟩, .regular ⟨.polynomial 38,[7, 119, 103],⟨areaIndex (0,1,3),true,(73221/200000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 115, 101],⟨areaIndex (0,1,4),true,(309941/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 121, 98],⟨areaIndex (0,2,3),true,(367963/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[19, 115, 94],⟨areaIndex (0,2,5),true,(71741/250000)⟩⟩, .regular ⟨.polynomial 42,[66, 107, 7],⟨areaIndex (3,5,7),false,(482361/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(482361/1000000)⟩, ⟨areaIndex (0,2,5),true,(71741/250000)⟩, ⟨areaIndex (0,2,3),true,(367963/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(309941/1000000)⟩, ⟨areaIndex (0,1,3),true,(73221/200000)⟩, ⟨areaIndex (2,3,5),true,(351331/500000)⟩,
   ⟨areaIndex (1,3,5),true,(351331/500000)⟩, ⟨areaIndex (0,4,9),true,(351331/500000)⟩, ⟨areaIndex (1,5,7),true,(41481/100000)⟩,
   ⟨areaIndex (1,2,7),true,(25009/250000)⟩, ⟨areaIndex (0,2,7),true,(181963/1000000)⟩, ⟨areaIndex (2,5,7),false,(292737/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 43,[108, 13, 89],⟨areaIndex (1,3,8),true,(157417/500000)⟩⟩, .regular ⟨.polynomial 44,[102, 15, 90],⟨areaIndex (2,3,8),true,(151411/500000)⟩⟩,
   .regular ⟨.polynomial 45,[100, 18, 85],⟨areaIndex (2,4,9),true,(151423/500000)⟩⟩, .regular ⟨.polynomial 46,[97, 17, 53],⟨areaIndex (2,5,7),true,(156317/500000)⟩⟩,
   .regular ⟨.polynomial 47,[98, 19, 83],⟨areaIndex (2,5,9),true,(334321/1000000)⟩⟩, .regular ⟨.polynomial 2,[137, 12, 8, 52, 79],⟨areaIndex (0,1,9),true,(14199/125000)⟩⟩,
   .regular ⟨.polynomial 5,[138, 11, 7, 58, 81],⟨areaIndex (1,2,5),true,(53873/500000)⟩⟩, .regular ⟨.polynomial 6,[139, 4, 135, 117, 80],⟨areaIndex (1,2,4),true,(13209/100000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 108, 118, 13, 69],⟨areaIndex (1,2,3),true,(103621/1000000)⟩⟩, .regular ⟨.polynomial 48,[78, 20, 10, 89, 125],⟨areaIndex (2,5,9),false,(704049/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[134, 18, 126, 118, 10],⟨areaIndex (0,1,7),true,(10689/50000)⟩⟩, .regular ⟨.polynomial 10,[46, 91, 127, 94, 45],⟨areaIndex (4,5,7),true,(183417/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(183417/1000000)⟩, ⟨areaIndex (0,1,7),true,(10689/50000)⟩, ⟨areaIndex (2,5,9),false,(704049/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(103621/1000000)⟩, ⟨areaIndex (1,2,4),true,(13209/100000)⟩, ⟨areaIndex (1,2,5),true,(53873/500000)⟩,
   ⟨areaIndex (0,1,9),true,(14199/125000)⟩, ⟨areaIndex (2,5,9),true,(334321/1000000)⟩, ⟨areaIndex (2,5,7),true,(156317/500000)⟩,
   ⟨areaIndex (2,4,9),true,(151423/500000)⟩, ⟨areaIndex (2,3,8),true,(151411/500000)⟩, ⟨areaIndex (1,3,8),true,(157417/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[6, 9, 19, 122, 77],⟨areaIndex (0,2,9),true,(58827/500000)⟩⟩, .regular ⟨.polynomial 13,[14, 121, 9, 17, 129, 4, 80],⟨areaIndex (0,2,7),true,(53793/250000)⟩⟩,
   .regular ⟨.polynomial 14,[130, 114, 94, 16, 128, 115, 41],⟨areaIndex (0,7,9),true,(180049/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 56, 113, 21, 24, 107, 42],⟨areaIndex (1,4,7),true,(107957/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[141, 99, 132, 106, 140, 46, 86],⟨areaIndex (3,5,7),true,(92567/500000)⟩⟩, .regular ⟨.polynomial 19,[145, 97, 14, 133, 4, 5, 87],⟨areaIndex (2,5,7),true,(317207/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[121, 68, 110, 32, 117, 107, 45],⟨areaIndex (4,7,8),true,(94219/1000000)⟩⟩, .regular ⟨.polynomial 20,[8, 143, 127],⟨areaIndex (0,1,3),true,(19989/50000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 136, 53],⟨areaIndex (0,1,5),true,(186753/1000000)⟩⟩, .regular ⟨.polynomial 51,[97, 137, 54],⟨areaIndex (0,1,7),false,(273091/500000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 138, 33],⟨areaIndex (0,2,5),true,(161849/500000)⟩⟩, .regular ⟨.polynomial 23,[147, 8, 111],⟨areaIndex (0,3,9),true,(366049/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(366049/1000000)⟩, ⟨areaIndex (0,2,5),true,(161849/500000)⟩, ⟨areaIndex (0,1,7),false,(273091/500000)⟩,
   ⟨areaIndex (0,1,5),true,(186753/1000000)⟩, ⟨areaIndex (0,1,3),true,(19989/50000)⟩, ⟨areaIndex (4,7,8),true,(94219/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(317207/1000000)⟩, ⟨areaIndex (3,5,7),true,(92567/500000)⟩, ⟨areaIndex (1,4,7),true,(107957/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(180049/1000000)⟩, ⟨areaIndex (0,2,7),true,(53793/250000)⟩, ⟨areaIndex (0,2,9),true,(58827/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[143, 79, 5],⟨areaIndex (0,4,7),true,(290031/1000000)⟩⟩, .regular ⟨.polynomial 25,[0, 95, 108],⟨areaIndex (0,7,9),false,(248553/500000)⟩⟩,
   .regular ⟨.polynomial 26,[93, 134, 9],⟨areaIndex (1,5,7),false,(712037/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 115, 107],⟨areaIndex (3,5,9),true,(185567/500000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 111, 108],⟨areaIndex (4,5,9),true,(369417/1000000)⟩⟩, .regular ⟨.polynomial 53,[10, 112, 107],⟨areaIndex (4,8,9),true,(280219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[102, 48, 145, 153, 6, 144],⟨areaIndex (0,8,9),true,(189367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[101, 114, 16, 6, 163, 23, 141],⟨areaIndex (1,2,7),true,(25249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[102, 2, 1, 151, 164, 24, 142],⟨areaIndex (1,2,8),true,(10141/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[102, 112, 2, 148, 158, 5],⟨areaIndex (3,5,8),true,(190979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,5, false⟩,[103, 113, 3, 149, 156, 5],⟨areaIndex (4,5,8),true,(18323/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[103, 126, 19, 143, 145, 135, 32],⟨areaIndex (2,7,9),true,(119903/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(119903/1000000)⟩, ⟨areaIndex (4,5,8),true,(18323/125000)⟩, ⟨areaIndex (3,5,8),true,(190979/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(10141/100000)⟩, ⟨areaIndex (1,2,7),true,(25249/250000)⟩, ⟨areaIndex (0,8,9),true,(189367/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(280219/1000000)⟩, ⟨areaIndex (4,5,9),true,(369417/1000000)⟩, ⟨areaIndex (3,5,9),true,(185567/500000)⟩,
   ⟨areaIndex (1,5,7),false,(712037/1000000)⟩, ⟨areaIndex (0,7,9),false,(248553/500000)⟩, ⟨areaIndex (0,4,7),true,(290031/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[103, 2, 64, 35, 146, 136, 31],⟨areaIndex (2,8,9),true,(16973/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[103, 2, 65, 142, 5, 135, 19],⟨areaIndex (2,7,8),true,(59717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[102, 129, 136, 139, 5, 37, 143],⟨areaIndex (1,7,8),true,(67833/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[66, 5, 133, 37, 171, 19, 18],⟨areaIndex (0,1,8),true,(155757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[102, 123, 4, 138, 66, 30],⟨areaIndex (2,5,7),false,(4629/8000)⟩⟩, .regular ⟨.polynomial 39,[1, 160, 146],⟨areaIndex (0,1,4),true,(341757/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[150, 3, 131],⟨areaIndex (1,3,8),true,(160833/500000)⟩⟩, .regular ⟨.polynomial 45,[141, 7, 126],⟨areaIndex (2,4,9),true,(305903/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[138, 7, 123],⟨areaIndex (2,5,9),true,(35573/100000)⟩⟩, .regular ⟨.polynomial 2,[177, 52, 3, 32, 119],⟨areaIndex (0,1,9),true,(120529/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[178, 51, 23, 37, 121],⟨areaIndex (1,2,5),true,(112639/1000000)⟩⟩, .regular ⟨.polynomial 6,[179, 3, 175, 157, 120],⟨areaIndex (1,2,4),true,(132587/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(132587/1000000)⟩, ⟨areaIndex (1,2,5),true,(112639/1000000)⟩, ⟨areaIndex (0,1,9),true,(120529/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(35573/100000)⟩, ⟨areaIndex (2,4,9),true,(305903/1000000)⟩, ⟨areaIndex (1,3,8),true,(160833/500000)⟩,
   ⟨areaIndex (0,1,4),true,(341757/1000000)⟩, ⟨areaIndex (2,5,7),false,(4629/8000)⟩, ⟨areaIndex (0,1,8),true,(155757/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(67833/500000)⟩, ⟨areaIndex (2,7,8),true,(59717/500000)⟩, ⟨areaIndex (2,8,9),true,(16973/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 7,[1, 148, 158, 53, 38],⟨areaIndex (1,2,3),true,(21539/200000)⟩⟩, .regular ⟨.polynomial 54,[0, 21, 55, 149, 76],⟨areaIndex (1,3,9),true,(23223/200000)⟩⟩,
   .regular ⟨.polynomial 55,[119, 23, 29, 130, 166],⟨areaIndex (1,5,9),false,(438993/500000)⟩⟩, .regular ⟨.polynomial 48,[120, 10, 28, 131, 167],⟨areaIndex (2,5,9),false,(17261/25000)⟩⟩,
   .regular ⟨.polynomial 49,[176, 60, 168, 160, 30],⟨areaIndex (3,5,7),true,(118/625)⟩⟩, .regular ⟨.polynomial 10,[28, 133, 169, 136, 27],⟨areaIndex (4,5,7),true,(36819/200000)⟩⟩,
   .regular ⟨.polynomial 56,[8, 9, 168, 164, 3],⟨areaIndex (0,2,9),true,(24469/200000)⟩⟩, .regular ⟨.polynomial 13,[32, 163, 37, 35, 171, 6, 122],⟨areaIndex (0,2,7),true,(58489/250000)⟩⟩,
   .regular ⟨.polynomial 57,[172, 6, 136, 36, 170, 164, 123],⟨areaIndex (0,7,9),true,(36823/200000)⟩⟩, .regular ⟨.polynomial 17,[9, 4, 155, 63, 25, 149, 84],⟨areaIndex (1,4,7),true,(55001/500000)⟩⟩,
   .regular ⟨.polynomial 19,[186, 138, 14, 174, 3, 4, 128],⟨areaIndex (2,5,7),true,(320689/1000000)⟩⟩, .regular ⟨.polynomial 50,[162, 109, 151, 21, 158, 148, 86],⟨areaIndex (4,7,8),true,(94487/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(94487/1000000)⟩, ⟨areaIndex (2,5,7),true,(320689/1000000)⟩, ⟨areaIndex (1,4,7),true,(55001/500000)⟩,
   ⟨areaIndex (0,7,9),true,(36823/200000)⟩, ⟨areaIndex (0,2,7),true,(58489/250000)⟩, ⟨areaIndex (0,2,9),true,(24469/200000)⟩,
   ⟨areaIndex (4,5,7),true,(36819/200000)⟩, ⟨areaIndex (3,5,7),true,(118/625)⟩, ⟨areaIndex (2,5,9),false,(17261/25000)⟩,
   ⟨areaIndex (1,5,9),false,(438993/500000)⟩, ⟨areaIndex (1,3,9),true,(23223/200000)⟩, ⟨areaIndex (1,2,3),true,(21539/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 51,[136, 176, 33],⟨areaIndex (0,1,7),false,(67149/125000)⟩⟩, .regular ⟨.polynomial 21,[5, 185, 162],⟨areaIndex (0,2,3),true,(104989/250000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 178, 21],⟨areaIndex (0,2,5),true,(349331/1000000)⟩⟩, .regular ⟨.polynomial 23,[187, 6, 151],⟨areaIndex (0,3,9),true,(74023/200000)⟩⟩,
   .regular ⟨.polynomial 24,[183, 119, 4],⟨areaIndex (0,4,7),true,(290299/1000000)⟩⟩, .regular ⟨.polynomial 25,[0, 135, 148],⟨areaIndex (0,7,9),false,(248419/500000)⟩⟩,
   .regular ⟨.polynomial 26,[133, 174, 13],⟨areaIndex (1,5,7),false,(708371/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 155, 147],⟨areaIndex (3,5,9),true,(937/2500)⟩⟩,
   .regular ⟨.polynomial 29,[14, 151, 148],⟨areaIndex (4,5,9),true,(74019/200000)⟩⟩, .regular ⟨.polynomial 53,[9, 152, 147],⟨areaIndex (4,8,9),true,(280487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[142, 36, 185, 193, 6, 184],⟨areaIndex (0,8,9),true,(2979/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[141, 154, 14, 6, 203, 23, 181],⟨areaIndex (1,2,7),true,(101281/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(101281/1000000)⟩, ⟨areaIndex (0,8,9),true,(2979/15625)⟩, ⟨areaIndex (4,8,9),true,(280487/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(74019/200000)⟩, ⟨areaIndex (3,5,9),true,(937/2500)⟩, ⟨areaIndex (1,5,7),false,(708371/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(248419/500000)⟩, ⟨areaIndex (0,4,7),true,(290299/1000000)⟩, ⟨areaIndex (0,3,9),true,(74023/200000)⟩,
   ⟨areaIndex (0,2,5),true,(349331/1000000)⟩, ⟨areaIndex (0,2,3),true,(104989/250000)⟩, ⟨areaIndex (0,1,7),false,(67149/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[142, 2, 1, 191, 204, 24, 182],⟨areaIndex (1,2,8),true,(4063/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[142, 152, 2, 188, 198, 5],⟨areaIndex (3,5,8),true,(192141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,5, false⟩,[143, 153, 3, 189, 196, 5],⟨areaIndex (4,5,8),true,(146799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[143, 166, 17, 183, 185, 175, 31],⟨areaIndex (2,7,9),true,(24059/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[143, 2, 104, 33, 186, 176, 31],⟨areaIndex (2,8,9),true,(3567/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[143, 2, 105, 182, 5, 175, 18],⟨areaIndex (2,7,8),true,(59937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[142, 169, 176, 179, 5, 35, 183],⟨areaIndex (1,7,8),true,(68481/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[141, 162, 3, 177, 105, 27],⟨areaIndex (2,5,7),false,(72/125)⟩⟩,
   .regular ⟨.polynomial 43,[188, 1, 169],⟨areaIndex (1,3,8),true,(161481/500000)⟩⟩, .regular ⟨.polynomial 45,[179, 5, 164],⟨areaIndex (2,4,9),true,(61259/200000)⟩⟩,
   .regular ⟨.polynomial 47,[176, 5, 161],⟨areaIndex (2,5,9),true,(7287/20000)⟩⟩, .regular ⟨.polynomial 5,[215, 88, 20, 34, 158],⟨areaIndex (1,2,5),true,(58643/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(58643/500000)⟩, ⟨areaIndex (2,5,9),true,(7287/20000)⟩, ⟨areaIndex (2,4,9),true,(61259/200000)⟩,
   ⟨areaIndex (1,3,8),true,(161481/500000)⟩, ⟨areaIndex (2,5,7),false,(72/125)⟩, ⟨areaIndex (1,7,8),true,(68481/500000)⟩,
   ⟨areaIndex (2,7,8),true,(59937/500000)⟩, ⟨areaIndex (2,8,9),true,(3567/20000)⟩, ⟨areaIndex (2,7,9),true,(24059/200000)⟩,
   ⟨areaIndex (4,5,8),true,(146799/1000000)⟩, ⟨areaIndex (3,5,8),true,(192141/1000000)⟩, ⟨areaIndex (1,2,8),true,(4063/40000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 6,[216, 2, 212, 194, 157],⟨areaIndex (1,2,4),true,(132651/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 185, 195, 90, 33],⟨areaIndex (1,2,3),true,(27611/250000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 166, 202, 3, 155],⟨areaIndex (2,5,7),true,(324207/1000000)⟩⟩, .regular ⟨.polynomial 48,[156, 7, 24, 167, 203],⟨areaIndex (2,5,9),false,(170919/250000)⟩⟩,
   .regular ⟨.polynomial 49,[212, 96, 204, 196, 27],⟨areaIndex (3,5,7),true,(191959/1000000)⟩⟩, .regular ⟨.polynomial 10,[24, 169, 205, 172, 23],⟨areaIndex (4,5,7),true,(46061/250000)⟩⟩,
   .regular ⟨.polynomial 13,[27, 198, 3, 70, 206, 4, 157],⟨areaIndex (0,2,7),true,(241117/1000000)⟩⟩, .regular ⟨.polynomial 14,[207, 191, 171, 29, 205, 192, 118],⟨areaIndex (0,7,9),true,(9269/50000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 3, 190, 98, 20, 184, 119],⟨areaIndex (1,4,7),true,(110507/1000000)⟩⟩, .regular ⟨.polynomial 50,[196, 143, 185, 15, 192, 182, 120],⟨areaIndex (4,7,8),true,(23633/250000)⟩⟩,
   .regular ⟨.polynomial 51,[170, 210, 27],⟨areaIndex (0,1,7),false,(266763/500000)⟩⟩, .regular ⟨.polynomial 21,[4, 219, 196],⟨areaIndex (0,2,3),true,(427117/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(427117/1000000)⟩, ⟨areaIndex (0,1,7),false,(266763/500000)⟩, ⟨areaIndex (4,7,8),true,(23633/250000)⟩,
   ⟨areaIndex (1,4,7),true,(110507/1000000)⟩, ⟨areaIndex (0,7,9),true,(9269/50000)⟩, ⟨areaIndex (0,2,7),true,(241117/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(46061/250000)⟩, ⟨areaIndex (3,5,7),true,(191959/1000000)⟩, ⟨areaIndex (2,5,9),false,(170919/250000)⟩,
   ⟨areaIndex (2,5,7),true,(324207/1000000)⟩, ⟨areaIndex (1,2,3),true,(27611/250000)⟩, ⟨areaIndex (1,2,4),true,(132651/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 52,[5, 212, 16],⟨areaIndex (0,2,5),true,(359117/1000000)⟩⟩, .regular ⟨.polynomial 23,[221, 5, 185],⟨areaIndex (0,3,9),true,(18569/50000)⟩⟩,
   .regular ⟨.polynomial 24,[217, 153, 4],⟨areaIndex (0,4,7),true,(36293/125000)⟩⟩, .regular ⟨.polynomial 25,[0, 169, 182],⟨areaIndex (0,7,9),false,(496793/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[167, 208, 11],⟨areaIndex (1,5,7),false,(176303/250000)⟩⟩, .regular ⟨.polynomial 28,[12, 189, 181],⟨areaIndex (3,5,9),true,(377959/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 185, 182],⟨areaIndex (4,5,9),true,(92561/250000)⟩⟩, .regular ⟨.polynomial 53,[9, 186, 181],⟨areaIndex (4,8,9),true,(70133/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[176, 30, 219, 227, 6, 218],⟨areaIndex (0,8,9),true,(191057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[175, 188, 13, 6, 237, 20, 215],⟨areaIndex (1,2,7),true,(101351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[176, 2, 1, 225, 238, 21, 216],⟨areaIndex (1,2,8),true,(101607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[176, 186, 2, 222, 232, 5],⟨areaIndex (3,5,8),true,(193143/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(193143/1000000)⟩, ⟨areaIndex (1,2,8),true,(101607/1000000)⟩, ⟨areaIndex (1,2,7),true,(101351/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(191057/1000000)⟩, ⟨areaIndex (4,8,9),true,(70133/250000)⟩, ⟨areaIndex (4,5,9),true,(92561/250000)⟩,
   ⟨areaIndex (3,5,9),true,(377959/1000000)⟩, ⟨areaIndex (1,5,7),false,(176303/250000)⟩, ⟨areaIndex (0,7,9),false,(496793/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(36293/125000)⟩, ⟨areaIndex (0,3,9),true,(18569/50000)⟩, ⟨areaIndex (0,2,5),true,(359117/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,4,5, false⟩,[177, 187, 3, 223, 230, 5],⟨areaIndex (4,5,8),true,(73423/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[177, 200, 16, 217, 219, 209, 27],⟨areaIndex (2,7,9),true,(60173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[177, 2, 138, 29, 220, 210, 27],⟨areaIndex (2,8,9),true,(36301/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[177, 2, 139, 216, 5, 209, 24],⟨areaIndex (2,7,8),true,(3007/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[176, 203, 210, 213, 5, 31, 217],⟨areaIndex (1,7,8),true,(17151/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[175, 196, 3, 211, 139, 25],⟨areaIndex (2,5,7),false,(114939/200000)⟩⟩,
   .regular ⟨.polynomial 43,[222, 1, 203],⟨areaIndex (1,3,8),true,(40401/125000)⟩⟩, .regular ⟨.polynomial 45,[213, 5, 198],⟨areaIndex (2,4,9),true,(153173/500000)⟩⟩,
   .regular ⟨.polynomial 47,[210, 5, 195],⟨areaIndex (2,5,9),true,(73501/200000)⟩⟩, .regular ⟨.polynomial 5,[249, 122, 20, 31, 192],⟨areaIndex (1,2,5),true,(119611/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[250, 2, 246, 228, 191],⟨areaIndex (1,2,4),true,(132659/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 219, 229, 124, 31],⟨areaIndex (1,2,3),true,(111853/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(111853/1000000)⟩, ⟨areaIndex (1,2,4),true,(132659/1000000)⟩, ⟨areaIndex (1,2,5),true,(119611/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(73501/200000)⟩, ⟨areaIndex (2,4,9),true,(153173/500000)⟩, ⟨areaIndex (1,3,8),true,(40401/125000)⟩,
   ⟨areaIndex (2,5,7),false,(114939/200000)⟩, ⟨areaIndex (1,7,8),true,(17151/125000)⟩, ⟨areaIndex (2,7,8),true,(3007/25000)⟩,
   ⟨areaIndex (2,8,9),true,(36301/200000)⟩, ⟨areaIndex (2,7,9),true,(60173/500000)⟩, ⟨areaIndex (4,5,8),true,(73423/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 48,[23, 200, 236, 3, 189],⟨areaIndex (2,5,7),true,(20483/62500)⟩⟩, .regular ⟨.polynomial 48,[190, 7, 24, 201, 237],⟨areaIndex (2,5,9),false,(68071/100000)⟩⟩,
   .regular ⟨.polynomial 49,[246, 130, 238, 230, 27],⟨areaIndex (3,5,7),true,(96639/500000)⟩⟩, .regular ⟨.polynomial 10,[24, 203, 239, 206, 23],⟨areaIndex (4,5,7),true,(184269/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[27, 232, 3, 104, 240, 4, 191],⟨areaIndex (0,2,7),true,(48889/200000)⟩⟩, .regular ⟨.polynomial 14,[241, 225, 205, 29, 239, 226, 152],⟨areaIndex (0,7,9),true,(93057/500000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 3, 224, 132, 20, 218, 153],⟨areaIndex (1,4,7),true,(110709/1000000)⟩⟩, .regular ⟨.polynomial 50,[230, 177, 219, 15, 226, 216, 154],⟨areaIndex (4,7,8),true,(47287/500000)⟩⟩,
   .regular ⟨.polynomial 51,[117, 244, 27],⟨areaIndex (0,1,5),true,(25321/125000)⟩⟩, .regular ⟨.polynomial 51,[205, 245, 28],⟨areaIndex (0,1,7),false,(530367/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 254, 231],⟨areaIndex (0,2,3),true,(86089/200000)⟩⟩, .regular ⟨.polynomial 52,[6, 247, 17],⟨areaIndex (0,2,5),true,(291/800)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(291/800)⟩, ⟨areaIndex (0,2,3),true,(86089/200000)⟩, ⟨areaIndex (0,1,7),false,(530367/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(25321/125000)⟩, ⟨areaIndex (4,7,8),true,(47287/500000)⟩, ⟨areaIndex (1,4,7),true,(110709/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93057/500000)⟩, ⟨areaIndex (0,2,7),true,(48889/200000)⟩, ⟨areaIndex (4,5,7),true,(184269/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(96639/500000)⟩, ⟨areaIndex (2,5,9),false,(68071/100000)⟩, ⟨areaIndex (2,5,7),true,(20483/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 23,[256, 6, 220],⟨areaIndex (0,3,9),true,(186057/500000)⟩⟩, .regular ⟨.polynomial 24,[252, 188, 5],⟨areaIndex (0,4,7),true,(145193/500000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 204, 217],⟨areaIndex (0,7,9),false,(496751/1000000)⟩⟩, .regular ⟨.polynomial 26,[202, 243, 12],⟨areaIndex (1,5,7),false,(703893/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 224, 216],⟨areaIndex (3,5,9),true,(189639/500000)⟩⟩, .regular ⟨.polynomial 29,[13, 220, 217],⟨areaIndex (4,5,9),true,(370269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[210, 30, 253, 261, 5, 252],⟨areaIndex (0,8,9),true,(19129/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[211, 31, 254, 262, 271, 19, 21],⟨areaIndex (1,2,8),true,(25447/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[210, 223, 14, 6, 272, 21, 250],⟨areaIndex (1,2,7),true,(50693/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[210, 220, 2, 256, 266, 4],⟨areaIndex (3,5,8),true,(193561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,5, false⟩,[211, 221, 3, 257, 264, 4],⟨areaIndex (4,5,8),true,(73427/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[211, 234, 16, 251, 253, 243, 27],⟨areaIndex (2,7,9),true,(3761/31250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(3761/31250)⟩, ⟨areaIndex (4,5,8),true,(73427/500000)⟩, ⟨areaIndex (3,5,8),true,(193561/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(50693/500000)⟩, ⟨areaIndex (1,2,8),true,(25447/250000)⟩, ⟨areaIndex (0,8,9),true,(19129/100000)⟩,
   ⟨areaIndex (4,5,9),true,(370269/1000000)⟩, ⟨areaIndex (3,5,9),true,(189639/500000)⟩, ⟨areaIndex (1,5,7),false,(703893/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(496751/1000000)⟩, ⟨areaIndex (0,4,7),true,(145193/500000)⟩, ⟨areaIndex (0,3,9),true,(186057/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[211, 2, 172, 29, 254, 244, 27],⟨areaIndex (2,8,9),true,(91301/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[211, 2, 173, 250, 4, 243, 24],⟨areaIndex (2,7,8),true,(120679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[210, 237, 244, 247, 6, 31, 251],⟨areaIndex (1,7,8),true,(137287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[174, 24, 26, 248, 279, 127, 18],⟨areaIndex (0,1,7),true,(53771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[210, 231, 4, 246, 174, 26],⟨areaIndex (2,5,7),false,(287061/500000)⟩⟩, .regular ⟨.polynomial 38,[1, 273, 257],⟨areaIndex (0,1,3),true,(100271/250000)⟩⟩,
   .regular ⟨.polynomial 43,[258, 3, 239],⟨areaIndex (1,3,8),true,(323287/1000000)⟩⟩, .regular ⟨.polynomial 45,[249, 7, 234],⟨areaIndex (2,4,9),true,(19147/62500)⟩⟩,
   .regular ⟨.polynomial 47,[246, 7, 231],⟨areaIndex (2,5,9),true,(184301/500000)⟩⟩, .regular ⟨.polynomial 5,[285, 158, 21, 33, 228],⟨areaIndex (1,2,5),true,(120777/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[286, 2, 282, 264, 227],⟨areaIndex (1,2,4),true,(6633/50000)⟩⟩, .regular ⟨.polynomial 7,[1, 255, 265, 160, 33],⟨areaIndex (1,2,3),true,(112499/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(112499/1000000)⟩, ⟨areaIndex (1,2,4),true,(6633/50000)⟩, ⟨areaIndex (1,2,5),true,(120777/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(184301/500000)⟩, ⟨areaIndex (2,4,9),true,(19147/62500)⟩, ⟨areaIndex (1,3,8),true,(323287/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(100271/250000)⟩, ⟨areaIndex (2,5,7),false,(287061/500000)⟩, ⟨areaIndex (0,1,7),true,(53771/250000)⟩,
   ⟨areaIndex (1,7,8),true,(137287/1000000)⟩, ⟨areaIndex (2,7,8),true,(120679/1000000)⟩, ⟨areaIndex (2,8,9),true,(91301/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 48,[24, 236, 272, 3, 225],⟨areaIndex (2,5,7),true,(329083/1000000)⟩⟩, .regular ⟨.polynomial 48,[226, 8, 25, 237, 273],⟨areaIndex (2,5,9),false,(679363/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[282, 166, 274, 266, 28],⟨areaIndex (3,5,7),true,(19443/100000)⟩⟩, .regular ⟨.polynomial 10,[25, 239, 275, 242, 24],⟨areaIndex (4,5,7),true,(184293/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[28, 268, 3, 10, 276, 4, 227],⟨areaIndex (0,2,7),true,(123157/500000)⟩⟩, .regular ⟨.polynomial 14,[277, 261, 241, 30, 275, 262, 188],⟨areaIndex (0,7,9),true,(37291/200000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 3, 260, 168, 21, 254, 189],⟨areaIndex (1,4,7),true,(110881/1000000)⟩⟩, .regular ⟨.polynomial 50,[266, 213, 255, 17, 262, 252, 190],⟨areaIndex (4,7,8),true,(18923/200000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 280, 28],⟨areaIndex (0,1,5),true,(205191/1000000)⟩⟩, .regular ⟨.polynomial 51,[241, 281, 29],⟨areaIndex (0,1,7),false,(66131/125000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 290, 267],⟨areaIndex (0,2,3),true,(216157/500000)⟩⟩, .regular ⟨.polynomial 52,[6, 283, 18],⟨areaIndex (0,2,5),true,(22887/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(22887/62500)⟩, ⟨areaIndex (0,2,3),true,(216157/500000)⟩, ⟨areaIndex (0,1,7),false,(66131/125000)⟩,
   ⟨areaIndex (0,1,5),true,(205191/1000000)⟩, ⟨areaIndex (4,7,8),true,(18923/200000)⟩, ⟨areaIndex (1,4,7),true,(110881/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(37291/200000)⟩, ⟨areaIndex (0,2,7),true,(123157/500000)⟩, ⟨areaIndex (4,5,7),true,(184293/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(19443/100000)⟩, ⟨areaIndex (2,5,9),false,(679363/1000000)⟩, ⟨areaIndex (2,5,7),true,(329083/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 23,[292, 6, 256],⟨areaIndex (0,3,9),true,(74491/200000)⟩⟩, .regular ⟨.polynomial 24,[288, 224, 5],⟨areaIndex (0,4,7),true,(290427/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 240, 253],⟨areaIndex (0,7,9),false,(49671/100000)⟩⟩, .regular ⟨.polynomial 26,[238, 279, 12],⟨areaIndex (1,5,7),false,(702741/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 260, 252],⟨areaIndex (3,5,9),true,(38043/100000)⟩⟩, .regular ⟨.polynomial 29,[13, 256, 253],⟨areaIndex (4,5,9),true,(370293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[246, 32, 289, 297, 5, 288],⟨areaIndex (0,8,9),true,(95699/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[247, 33, 290, 298, 307, 19, 21],⟨areaIndex (1,2,8),true,(25529/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[246, 259, 14, 6, 308, 21, 286],⟨areaIndex (1,2,7),true,(101401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[246, 256, 2, 292, 302, 4],⟨areaIndex (3,5,8),true,(96963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,5, false⟩,[247, 257, 3, 293, 300, 4],⟨areaIndex (4,5,8),true,(73431/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[247, 270, 16, 287, 289, 279, 27],⟨areaIndex (2,7,9),true,(120353/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(120353/1000000)⟩, ⟨areaIndex (4,5,8),true,(73431/500000)⟩, ⟨areaIndex (3,5,8),true,(96963/500000)⟩,
   ⟨areaIndex (1,2,7),true,(101401/1000000)⟩, ⟨areaIndex (1,2,8),true,(25529/250000)⟩, ⟨areaIndex (0,8,9),true,(95699/500000)⟩,
   ⟨areaIndex (4,5,9),true,(370293/1000000)⟩, ⟨areaIndex (3,5,9),true,(38043/100000)⟩, ⟨areaIndex (1,5,7),false,(702741/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(49671/100000)⟩, ⟨areaIndex (0,4,7),true,(290427/1000000)⟩, ⟨areaIndex (0,3,9),true,(74491/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[247, 2, 208, 29, 290, 280, 27],⟨areaIndex (2,8,9),true,(182983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[247, 2, 209, 286, 4, 279, 24],⟨areaIndex (2,7,8),true,(120833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[246, 273, 280, 283, 6, 31, 287],⟨areaIndex (1,7,8),true,(137363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[210, 24, 26, 284, 315, 33, 18],⟨areaIndex (0,1,7),true,(54071/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[246, 267, 4, 282, 210, 26],⟨areaIndex (2,5,7),false,(286931/500000)⟩⟩, .regular ⟨.polynomial 38,[1, 309, 293],⟨areaIndex (0,1,3),true,(100571/250000)⟩⟩,
   .regular ⟨.polynomial 43,[294, 3, 275],⟨areaIndex (1,3,8),true,(323363/1000000)⟩⟩, .regular ⟨.polynomial 45,[285, 7, 270],⟨areaIndex (2,4,9),true,(306353/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[282, 7, 267],⟨areaIndex (2,5,9),true,(368983/1000000)⟩⟩, .regular ⟨.polynomial 5,[321, 194, 21, 33, 264],⟨areaIndex (1,2,5),true,(60679/500000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 290, 300, 195, 32],⟨areaIndex (1,2,3),true,(56401/500000)⟩⟩, .regular ⟨.polynomial 48,[23, 271, 307, 2, 260],⟨areaIndex (2,5,7),true,(329641/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(329641/1000000)⟩, ⟨areaIndex (1,2,3),true,(56401/500000)⟩, ⟨areaIndex (1,2,5),true,(60679/500000)⟩,
   ⟨areaIndex (2,5,9),true,(368983/1000000)⟩, ⟨areaIndex (2,4,9),true,(306353/1000000)⟩, ⟨areaIndex (1,3,8),true,(323363/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(100571/250000)⟩, ⟨areaIndex (2,5,7),false,(286931/500000)⟩, ⟨areaIndex (0,1,7),true,(54071/250000)⟩,
   ⟨areaIndex (1,7,8),true,(137363/1000000)⟩, ⟨areaIndex (2,7,8),true,(120833/1000000)⟩, ⟨areaIndex (2,8,9),true,(182983/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 48,[261, 7, 24, 272, 308],⟨areaIndex (2,5,9),false,(339353/500000)⟩⟩, .regular ⟨.polynomial 49,[317, 201, 309, 301, 27],⟨areaIndex (3,5,7),true,(97457/500000)⟩⟩,
   .regular ⟨.polynomial 10,[24, 274, 310, 277, 23],⟨areaIndex (4,5,7),true,(46079/250000)⟩⟩, .regular ⟨.polynomial 13,[27, 303, 3, 9, 311, 4, 262],⟨areaIndex (0,2,7),true,(247381/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[312, 296, 276, 29, 310, 297, 223],⟨areaIndex (0,7,9),true,(186647/1000000)⟩⟩, .regular ⟨.polynomial 50,[300, 247, 289, 15, 296, 286, 224],⟨areaIndex (4,7,8),true,(9463/100000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 314, 26],⟨areaIndex (0,1,5),true,(207543/1000000)⟩⟩, .regular ⟨.polynomial 51,[275, 315, 27],⟨areaIndex (0,1,7),false,(65987/125000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 316, 15],⟨areaIndex (0,2,5),true,(367519/1000000)⟩⟩, .regular ⟨.polynomial 23,[325, 4, 289],⟨areaIndex (0,3,9),true,(372647/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[321, 257, 4],⟨areaIndex (0,4,7),true,(145221/500000)⟩⟩, .regular ⟨.polynomial 25,[0, 273, 286],⟨areaIndex (0,7,9),false,(99339/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(99339/200000)⟩, ⟨areaIndex (0,4,7),true,(145221/500000)⟩, ⟨areaIndex (0,3,9),true,(372647/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(367519/1000000)⟩, ⟨areaIndex (0,1,7),false,(65987/125000)⟩, ⟨areaIndex (0,1,5),true,(207543/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(9463/100000)⟩, ⟨areaIndex (0,7,9),true,(186647/1000000)⟩, ⟨areaIndex (0,2,7),true,(247381/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(46079/250000)⟩, ⟨areaIndex (3,5,7),true,(97457/500000)⟩, ⟨areaIndex (2,5,9),false,(339353/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 26,[312, 212, 10],⟨areaIndex (1,3,5),true,(175681/250000)⟩⟩, .regular ⟨.polynomial 26,[272, 313, 11],⟨areaIndex (1,5,7),false,(702257/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 294, 286],⟨areaIndex (3,5,9),true,(190457/500000)⟩⟩, .regular ⟨.polynomial 29,[12, 290, 287],⟨areaIndex (4,5,9),true,(92579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[280, 30, 323, 331, 6, 322],⟨areaIndex (0,8,9),true,(191459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[281, 31, 324, 332, 341, 18, 19],⟨areaIndex (1,2,8),true,(102273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[280, 293, 13, 7, 342, 55, 320],⟨areaIndex (1,2,7),true,(10141/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[280, 290, 2, 326, 336, 4],⟨areaIndex (3,5,8),true,(1213/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,5, false⟩,[281, 291, 3, 327, 334, 4],⟨areaIndex (4,5,8),true,(146869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[280, 1, 241, 26, 323, 313, 24],⟨areaIndex (2,8,9),true,(22891/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[280, 1, 242, 319, 3, 312, 22],⟨areaIndex (2,7,8),true,(120897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[279, 306, 313, 316, 5, 28, 320],⟨areaIndex (1,7,8),true,(68703/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(68703/500000)⟩, ⟨areaIndex (2,7,8),true,(120897/1000000)⟩, ⟨areaIndex (2,8,9),true,(22891/125000)⟩,
   ⟨areaIndex (4,5,8),true,(146869/1000000)⟩, ⟨areaIndex (3,5,8),true,(1213/6250)⟩, ⟨areaIndex (1,2,7),true,(10141/100000)⟩,
   ⟨areaIndex (1,2,8),true,(102273/1000000)⟩, ⟨areaIndex (0,8,9),true,(191459/1000000)⟩, ⟨areaIndex (4,5,9),true,(92579/250000)⟩,
   ⟨areaIndex (3,5,9),true,(190457/500000)⟩, ⟨areaIndex (1,5,7),false,(702257/1000000)⟩, ⟨areaIndex (1,3,5),true,(175681/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[243, 22, 24, 317, 348, 30, 17],⟨areaIndex (0,1,7),true,(217151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[279, 300, 37, 315, 243, 24],⟨areaIndex (2,5,7),false,(71717/125000)⟩⟩,
   .regular ⟨.polynomial 38,[1, 342, 326],⟨areaIndex (0,1,3),true,(403151/1000000)⟩⟩, .regular ⟨.polynomial 43,[327, 3, 308],⟨areaIndex (1,3,8),true,(161703/500000)⟩⟩,
   .regular ⟨.polynomial 47,[314, 6, 299],⟨areaIndex (2,5,9),true,(46141/125000)⟩⟩, .regular ⟨.polynomial 5,[353, 226, 20, 30, 296],⟨areaIndex (1,2,5),true,(24331/200000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 322, 332, 227, 29],⟨areaIndex (1,2,3),true,(14119/125000)⟩⟩, .regular ⟨.polynomial 54,[0, 16, 18, 323, 250],⟨areaIndex (1,3,9),true,(11949/100000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 304, 340, 3, 293],⟨areaIndex (2,5,7),true,(41237/125000)⟩⟩, .regular ⟨.polynomial 48,[294, 7, 24, 305, 341],⟨areaIndex (2,5,9),false,(21199/31250)⟩⟩,
   .regular ⟨.polynomial 49,[350, 234, 342, 334, 26],⟨areaIndex (3,5,7),true,(9767/50000)⟩⟩, .regular ⟨.polynomial 10,[24, 307, 343, 310, 23],⟨areaIndex (4,5,7),true,(46081/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(46081/250000)⟩, ⟨areaIndex (3,5,7),true,(9767/50000)⟩, ⟨areaIndex (2,5,9),false,(21199/31250)⟩,
   ⟨areaIndex (2,5,7),true,(41237/125000)⟩, ⟨areaIndex (1,3,9),true,(11949/100000)⟩, ⟨areaIndex (1,2,3),true,(14119/125000)⟩,
   ⟨areaIndex (1,2,5),true,(24331/200000)⟩, ⟨areaIndex (2,5,9),true,(46141/125000)⟩, ⟨areaIndex (1,3,8),true,(161703/500000)⟩,
   ⟨areaIndex (0,1,3),true,(403151/1000000)⟩, ⟨areaIndex (2,5,7),false,(71717/125000)⟩, ⟨areaIndex (0,1,7),true,(217151/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 13,[27, 336, 3, 9, 344, 5, 295],⟨areaIndex (0,2,7),true,(248003/1000000)⟩⟩, .regular ⟨.polynomial 57,[345, 5, 309, 10, 343, 337, 296],⟨areaIndex (0,7,9),true,(186797/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[333, 280, 322, 15, 329, 319, 257],⟨areaIndex (4,7,8),true,(94637/1000000)⟩⟩, .regular ⟨.polynomial 51,[14, 347, 25],⟨areaIndex (0,1,5),true,(104447/500000)⟩⟩,
   .regular ⟨.polynomial 51,[308, 348, 26],⟨areaIndex (0,1,7),false,(131853/250000)⟩⟩, .regular ⟨.polynomial 52,[4, 349, 15],⟨areaIndex (0,2,5),true,(368267/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[358, 4, 322],⟨areaIndex (0,3,9),true,(372797/1000000)⟩⟩, .regular ⟨.polynomial 24,[354, 290, 4],⟨areaIndex (0,4,7),true,(290449/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 306, 319],⟨areaIndex (0,7,9),false,(31043/62500)⟩⟩, .regular ⟨.polynomial 26,[345, 245, 10],⟨areaIndex (1,3,5),true,(14063/20000)⟩⟩,
   .regular ⟨.polynomial 26,[305, 346, 11],⟨areaIndex (1,5,7),false,(701831/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 327, 319],⟨areaIndex (3,5,9),true,(19067/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(19067/50000)⟩, ⟨areaIndex (1,5,7),false,(701831/1000000)⟩, ⟨areaIndex (1,3,5),true,(14063/20000)⟩,
   ⟨areaIndex (0,7,9),false,(31043/62500)⟩, ⟨areaIndex (0,4,7),true,(290449/1000000)⟩, ⟨areaIndex (0,3,9),true,(372797/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(368267/1000000)⟩, ⟨areaIndex (0,1,7),false,(131853/250000)⟩, ⟨areaIndex (0,1,5),true,(104447/500000)⟩,
   ⟨areaIndex (4,7,8),true,(94637/1000000)⟩, ⟨areaIndex (0,7,9),true,(186797/1000000)⟩, ⟨areaIndex (0,2,7),true,(248003/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 29,[12, 323, 320],⟨areaIndex (4,5,9),true,(92581/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[313, 29, 356, 364, 6, 355],⟨areaIndex (0,8,9),true,(95753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[314, 30, 357, 365, 374, 19, 20],⟨areaIndex (1,2,8),true,(6397/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[313, 326, 13, 7, 375, 88, 353],⟨areaIndex (1,2,7),true,(101417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[313, 323, 2, 359, 369, 4],⟨areaIndex (3,5,8),true,(38843/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,5, false⟩,[314, 324, 3, 360, 367, 4],⟨areaIndex (4,5,8),true,(146871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[313, 1, 274, 26, 356, 346, 25],⟨areaIndex (2,8,9),true,(183187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[313, 1, 275, 352, 3, 345, 22],⟨areaIndex (2,7,8),true,(120927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[312, 339, 346, 349, 5, 28, 353],⟨areaIndex (1,7,8),true,(137429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[276, 22, 24, 350, 381, 30, 17],⟨areaIndex (0,1,7),true,(54423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[312, 333, 70, 348, 276, 24],⟨areaIndex (2,5,7),false,(57367/100000)⟩⟩, .regular ⟨.polynomial 38,[1, 375, 359],⟨areaIndex (0,1,3),true,(100923/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(100923/250000)⟩, ⟨areaIndex (2,5,7),false,(57367/100000)⟩, ⟨areaIndex (0,1,7),true,(54423/250000)⟩,
   ⟨areaIndex (1,7,8),true,(137429/1000000)⟩, ⟨areaIndex (2,7,8),true,(120927/1000000)⟩, ⟨areaIndex (2,8,9),true,(183187/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(146871/1000000)⟩, ⟨areaIndex (3,5,8),true,(38843/200000)⟩, ⟨areaIndex (1,2,7),true,(101417/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(6397/62500)⟩, ⟨areaIndex (0,8,9),true,(95753/500000)⟩, ⟨areaIndex (4,5,9),true,(92581/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 43,[360, 3, 341],⟨areaIndex (1,3,8),true,(323429/1000000)⟩⟩, .regular ⟨.polynomial 47,[347, 6, 332],⟨areaIndex (2,5,9),true,(369187/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[386, 259, 20, 31, 329],⟨areaIndex (1,2,5),true,(60907/500000)⟩⟩, .regular ⟨.polynomial 7,[0, 355, 365, 260, 29],⟨areaIndex (1,2,3),true,(11303/100000)⟩⟩,
   .regular ⟨.polynomial 54,[0, 16, 18, 356, 283],⟨areaIndex (1,3,9),true,(5981/50000)⟩⟩, .regular ⟨.polynomial 48,[23, 337, 373, 3, 326],⟨areaIndex (2,5,7),true,(165011/500000)⟩⟩,
   .regular ⟨.polynomial 48,[327, 7, 24, 338, 374],⟨areaIndex (2,5,9),false,(84773/125000)⟩⟩, .regular ⟨.polynomial 49,[383, 267, 375, 367, 26],⟨areaIndex (3,5,7),true,(195519/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[24, 340, 376, 343, 23],⟨areaIndex (4,5,7),true,(23041/125000)⟩⟩, .regular ⟨.polynomial 13,[27, 369, 3, 9, 377, 5, 328],⟨areaIndex (0,2,7),true,(6209/25000)⟩⟩,
   .regular ⟨.polynomial 57,[378, 5, 342, 10, 376, 370, 329],⟨areaIndex (0,7,9),true,(186939/1000000)⟩⟩, .regular ⟨.polynomial 50,[366, 313, 355, 15, 362, 352, 290],⟨areaIndex (4,7,8),true,(1183/12500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(1183/12500)⟩, ⟨areaIndex (0,7,9),true,(186939/1000000)⟩, ⟨areaIndex (0,2,7),true,(6209/25000)⟩,
   ⟨areaIndex (4,5,7),true,(23041/125000)⟩, ⟨areaIndex (3,5,7),true,(195519/1000000)⟩, ⟨areaIndex (2,5,9),false,(84773/125000)⟩,
   ⟨areaIndex (2,5,7),true,(165011/500000)⟩, ⟨areaIndex (1,3,9),true,(5981/50000)⟩, ⟨areaIndex (1,2,3),true,(11303/100000)⟩,
   ⟨areaIndex (1,2,5),true,(60907/500000)⟩, ⟨areaIndex (2,5,9),true,(369187/1000000)⟩, ⟨areaIndex (1,3,8),true,(323429/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 51,[14, 380, 25],⟨areaIndex (0,1,5),true,(209861/1000000)⟩⟩, .regular ⟨.polynomial 51,[341, 381, 26],⟨areaIndex (0,1,7),false,(263493/500000)⟩⟩,
   .regular ⟨.polynomial 52,[4, 382, 15],⟨areaIndex (0,2,5),true,(36869/100000)⟩⟩, .regular ⟨.polynomial 23,[391, 4, 355],⟨areaIndex (0,3,9),true,(372939/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[387, 323, 4],⟨areaIndex (0,4,7),true,(72613/250000)⟩⟩, .regular ⟨.polynomial 25,[0, 339, 352],⟨areaIndex (0,7,9),false,(99337/200000)⟩⟩,
   .regular ⟨.polynomial 26,[378, 278, 10],⟨areaIndex (1,3,5),true,(703329/1000000)⟩⟩, .regular ⟨.polynomial 26,[338, 379, 11],⟨areaIndex (1,5,7),false,(175413/250000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 360, 352],⟨areaIndex (3,5,9),true,(381519/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 356, 353],⟨areaIndex (4,5,9),true,(46291/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[346, 29, 389, 397, 6, 388],⟨areaIndex (0,8,9),true,(191551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[345, 358, 12, 6, 407, 120, 385],⟨areaIndex (1,2,7),true,(101423/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(101423/1000000)⟩, ⟨areaIndex (0,8,9),true,(191551/1000000)⟩, ⟨areaIndex (4,5,9),true,(46291/125000)⟩,
   ⟨areaIndex (3,5,9),true,(381519/1000000)⟩, ⟨areaIndex (1,5,7),false,(175413/250000)⟩, ⟨areaIndex (1,3,5),true,(703329/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(99337/200000)⟩, ⟨areaIndex (0,4,7),true,(72613/250000)⟩, ⟨areaIndex (0,3,9),true,(372939/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(36869/100000)⟩, ⟨areaIndex (0,1,7),false,(263493/500000)⟩, ⟨areaIndex (0,1,5),true,(209861/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[345, 355, 1, 391, 401, 3],⟨areaIndex (3,5,8),true,(194271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,5, false⟩,[346, 356, 2, 392, 399, 3],⟨areaIndex (4,5,8),true,(146873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,0,5, false⟩,[345, 18, 286, 386, 354, 350],⟨areaIndex (0,5,7),false,(726193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[346, 2, 307, 26, 389, 379, 25],⟨areaIndex (2,8,9),true,(183213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[346, 2, 308, 385, 4, 378, 22],⟨areaIndex (2,7,8),true,(60471/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[308, 21, 23, 382, 413, 29, 16],⟨areaIndex (0,1,7),true,(218031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[344, 365, 102, 380, 308, 23],⟨areaIndex (2,5,7),false,(114727/200000)⟩⟩, .regular ⟨.polynomial 38,[1, 407, 391],⟨areaIndex (0,1,3),true,(404031/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[5, 339, 334],⟨areaIndex (0,5,8),false,(520569/1000000)⟩⟩, .regular ⟨.polynomial 44,[386, 4, 374],⟨areaIndex (2,3,8),true,(153471/500000)⟩⟩,
   .regular ⟨.polynomial 47,[380, 6, 365],⟨areaIndex (2,5,9),true,(369213/1000000)⟩⟩, .regular ⟨.polynomial 5,[419, 292, 20, 31, 362],⟨areaIndex (1,2,5),true,(121901/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(121901/1000000)⟩, ⟨areaIndex (2,5,9),true,(369213/1000000)⟩, ⟨areaIndex (2,3,8),true,(153471/500000)⟩,
   ⟨areaIndex (0,5,8),false,(520569/1000000)⟩, ⟨areaIndex (0,1,3),true,(404031/1000000)⟩, ⟨areaIndex (2,5,7),false,(114727/200000)⟩,
   ⟨areaIndex (0,1,7),true,(218031/1000000)⟩, ⟨areaIndex (2,7,8),true,(60471/500000)⟩, ⟨areaIndex (2,8,9),true,(183213/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(726193/1000000)⟩, ⟨areaIndex (4,5,8),true,(146873/1000000)⟩, ⟨areaIndex (3,5,8),true,(194271/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 7,[0, 388, 398, 293, 29],⟨areaIndex (1,2,3),true,(113073/1000000)⟩⟩, .regular ⟨.polynomial 54,[0, 16, 18, 389, 316],⟨areaIndex (1,3,9),true,(119679/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 370, 406, 3, 359],⟨areaIndex (2,5,7),true,(330087/1000000)⟩⟩, .regular ⟨.polynomial 48,[360, 8, 24, 371, 407],⟨areaIndex (2,5,9),false,(678083/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[416, 300, 408, 400, 26],⟨areaIndex (3,5,7),true,(195677/1000000)⟩⟩, .regular ⟨.polynomial 10,[24, 373, 409, 376, 23],⟨areaIndex (4,5,7),true,(18433/100000)⟩⟩,
   .regular ⟨.polynomial 13,[27, 402, 3, 10, 410, 5, 361],⟨areaIndex (0,2,7),true,(248569/1000000)⟩⟩, .regular ⟨.polynomial 57,[411, 5, 375, 11, 409, 403, 362],⟨areaIndex (0,7,9),true,(46753/250000)⟩⟩,
   .regular ⟨.polynomial 50,[399, 346, 388, 15, 395, 385, 323],⟨areaIndex (4,7,8),true,(47321/500000)⟩⟩, .regular ⟨.polynomial 51,[15, 413, 25],⟨areaIndex (0,1,5),true,(210379/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 422, 399],⟨areaIndex (0,2,3),true,(434569/1000000)⟩⟩, .regular ⟨.polynomial 52,[4, 415, 16],⟨areaIndex (0,2,5),true,(184467/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(184467/500000)⟩, ⟨areaIndex (0,2,3),true,(434569/1000000)⟩, ⟨areaIndex (0,1,5),true,(210379/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(47321/500000)⟩, ⟨areaIndex (0,7,9),true,(46753/250000)⟩, ⟨areaIndex (0,2,7),true,(248569/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(18433/100000)⟩, ⟨areaIndex (3,5,7),true,(195677/1000000)⟩, ⟨areaIndex (2,5,9),false,(678083/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(330087/1000000)⟩, ⟨areaIndex (1,3,9),true,(119679/1000000)⟩, ⟨areaIndex (1,2,3),true,(113073/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 23,[424, 4, 388],⟨areaIndex (0,3,9),true,(93253/250000)⟩⟩, .regular ⟨.polynomial 28,[8, 389, 381],⟨areaIndex (3,5,9),true,(381677/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 385, 380],⟨areaIndex (4,8,9),true,(140321/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[375, 26, 418, 426, 2, 417],⟨areaIndex (0,8,9),true,(7663/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[375, 390, 421, 425, 436, 149, 16],⟨areaIndex (1,2,6),true,(20339/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,2,3, false⟩,[20, 386, 418, 422, 6, 310, 19],⟨areaIndex (2,3,6),true,(200219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,8,5), 6,3,7, true⟩,[21, 387, 419, 423, 430, 13, 395],⟨areaIndex (3,6,7),true,(111343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,3,9, true⟩,[22, 388, 420, 424, 6, 5, 394],⟨areaIndex (3,6,9),true,(157069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,5, false⟩,[377, 387, 4, 423, 433, 6],⟨areaIndex (3,5,8),true,(194321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[371, 392, 129, 407, 335, 17],⟨areaIndex (2,5,7),false,(114723/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(114723/200000)⟩, ⟨areaIndex (3,5,8),true,(194321/1000000)⟩, ⟨areaIndex (3,6,9),true,(157069/500000)⟩,
   ⟨areaIndex (3,6,7),true,(111343/1000000)⟩, ⟨areaIndex (2,3,6),true,(200219/500000)⟩, ⟨areaIndex (1,2,6),true,(20339/200000)⟩,
   ⟨areaIndex (0,8,9),true,(7663/40000)⟩, ⟨areaIndex (4,8,9),true,(140321/500000)⟩, ⟨areaIndex (3,5,9),true,(381677/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(93253/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(404031/1000000)⟩, ⟨areaIndex (0,1,5),true,(210379/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(184467/500000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93253/250000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(351331/500000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,7,8),true,(25703/250000)⟩,
   ⟨areaIndex (0,7,9),true,(46753/250000)⟩, ⟨areaIndex (0,8,9),true,(7663/40000)⟩, ⟨areaIndex (1,2,6),true,(20339/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (2,3,6),true,(200219/500000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(153471/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,4,9),true,(306353/1000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),false,(114723/200000)⟩, ⟨areaIndex (2,7,9),true,(120353/1000000)⟩, ⟨areaIndex (3,5,7),true,(195677/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(194321/1000000)⟩, ⟨areaIndex (3,6,7),true,(111343/1000000)⟩, ⟨areaIndex (3,6,9),true,(157069/500000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,7),true,(18433/100000)⟩, ⟨areaIndex (4,5,8),true,(146873/1000000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(140321/500000)⟩, ⟨areaIndex (5,7,8),true,(25703/250000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmphpStage0
