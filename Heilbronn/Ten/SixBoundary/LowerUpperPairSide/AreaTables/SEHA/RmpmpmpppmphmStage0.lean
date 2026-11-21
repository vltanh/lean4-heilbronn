module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmpmpppmpHm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmphmStage0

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
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (1,3,6) false,
   Bracket.fact (0,4,6) false, Bracket.fact (0,3,6) false, Bracket.fact (1,4,6) false,
   Bracket.fact (1,5,6) false, Bracket.fact (3,5,6) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,6,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,7,9) false,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) true, Bracket.fact (1,6,8) true,
   Bracket.fact (3,6,7) false, Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false,
   Bracket.fact (0,6,7) true, Bracket.fact (6,7,8) true, Bracket.fact (6,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(103728996717/250000000000)⟩, ⟨areaIndex (2,5,9),false,(181834460437/250000000000)⟩, ⟨areaIndex (2,4,9),false,(30126990551/62500000000)⟩,
   ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩, ⟨areaIndex (2,3,4),false,(31366611/62500000)⟩, ⟨areaIndex (1,5,9),false,(189365751243/200000000000)⟩,
   ⟨areaIndex (1,4,9),false,(847805227917/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(104143/125000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(181346156563/250000000000)⟩, ⟨areaIndex (1,2,9),false,(192782236717/500000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,6),false,(601053478533/1000000000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,6),false,(682424360173/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,6),false,(709287037317/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(36218137783/50000000000)⟩,
   ⟨areaIndex (0,2,4),false,(875771675321/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(877925614001/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(806304561641/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,8),true,(279/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,6),true,(347/500)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(123409/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(344205394151/1000000000000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(279/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(31875574799/62500000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (103728996717/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (189365751243/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (192782236717/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,6) false false
      [((1),[5, 6]), ((-1),[0, 6])] (601053478533/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,6) false false
      [((-1),[4, 7]), ((1),[0, 4]), ((1),[6]), ((-1),[0, 6])] (682424360173/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,6) false false
      [((-1),[7]), ((1),[0]), ((1),[3, 6]), ((-1),[0, 6])] (709287037317/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (36218137783/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (806304561641/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,6) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (344205394151/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (31875574799/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,2,3) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,2,5) 6

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,6,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,5,6,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨6,1,2,3,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 3 1 2 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 2 5 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 6 0 2 4 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 8 0 2 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 4 0 1 3 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 4 0 3 6 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 4 1 3 7 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 7 1 4 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,1,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,6,7)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,2,3,6)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,2,4,6)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,2,5,6)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,3,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,5,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,3,4,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,5,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,5,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (4,5,7,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def terms38 : SignedPoly := [((-1),[(4,8,9),(2,4,9)]), ((-105741/100000),[(4,8,9)]), ((105741/100000),[(2,4,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 4 8 1 2 9 6 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((1),[(1,2,7),(1,2,9)]), ((-1023/1000),[(1,2,7)]), ((-1023/1000),[(1,7,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-1),[(4,8,9),(2,4,9)]), ((-20164/15625),[(4,8,9)]), ((20164/15625),[(2,4,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 8)
        (c := 1) (d := 2) (e := 9) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,4,8) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 8) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,8) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 8) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation43 : Relation := .fan (0,3,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,3,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,2,7) 6

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,2,8) 6

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,3,8) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,4,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (2,3,4) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,4,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (2,5,7) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (2,5,9) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (3,6,8) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (4,5,9) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨3,1,2,8,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 0 8 1 3 5 6

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 1 6 2 4 5 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 2 6 1 4 5 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 7 8 2 3 4 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,3,4,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (4,7,8,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (3,5,9) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 1 7 2 3 5 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (1,4,7,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 5 9 1 2 4 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (2,3,7,8)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (2,3,8) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (4,5,6) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[22, 75, 52],⟨areaIndex (0,2,7),false,(345963/500000)⟩⟩, .regular ⟨.polynomial 1,[16, 73, 30],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[15, 66, 61],⟨areaIndex (2,3,6),false,(127/250)⟩⟩, .regular ⟨.polynomial 3,[14, 67, 50],⟨areaIndex (1,5,6),false,(294941/500000)⟩⟩,
   .regular ⟨.polynomial 4,[90, 75, 88, 83, 25],⟨areaIndex (0,1,9),true,(25831/250000)⟩⟩, .regular ⟨.polynomial 5,[55, 48, 53, 52, 6],⟨areaIndex (2,4,6),true,(98791/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[83, 42, 81, 45, 24],⟨areaIndex (3,5,7),true,(127577/1000000)⟩⟩, .regular ⟨.polynomial 7,[74, 0, 65, 60, 15],⟨areaIndex (2,3,7),true,(10113/100000)⟩⟩,
   .regular ⟨.polynomial 8,[75, 45, 68, 59, 11],⟨areaIndex (1,3,9),true,(7497/50000)⟩⟩, .regular ⟨.polynomial 9,[75, 38, 64, 57, 15],⟨areaIndex (2,4,8),true,(122419/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 40, 59, 41, 12],⟨areaIndex (4,5,7),true,(149067/1000000)⟩⟩, .regular ⟨.polynomial 11,[76, 49, 71, 57, 14],⟨areaIndex (1,5,8),true,(23823/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(23823/250000)⟩, ⟨areaIndex (4,5,7),true,(149067/1000000)⟩, ⟨areaIndex (2,4,8),true,(122419/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(7497/50000)⟩, ⟨areaIndex (2,3,7),true,(10113/100000)⟩, ⟨areaIndex (3,5,7),true,(127577/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(98791/1000000)⟩, ⟨areaIndex (0,1,9),true,(25831/250000)⟩, ⟨areaIndex (1,5,6),false,(294941/500000)⟩,
   ⟨areaIndex (2,3,6),false,(127/250)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩, ⟨areaIndex (0,2,7),false,(345963/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65, 37, 58, 49, 13],⟨areaIndex (3,5,8),true,(124411/1000000)⟩⟩, .regular ⟨.polynomial 13,[63, 38, 59, 44, 14],⟨areaIndex (4,5,8),true,(98791/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[78, 53, 73, 61, 11],⟨areaIndex (1,5,6),true,(36019/250000)⟩⟩, .regular ⟨.polynomial 14,[79, 54, 74, 62, 11],⟨areaIndex (2,3,6),true,(124077/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[90, 45, 88, 48, 14],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 16,[12, 65, 88, 78, 23],⟨areaIndex (0,2,9),true,(11013/100000)⟩⟩,
   .regular ⟨.polynomial 17,[84, 93, 67, 103, 81, 96, 40],⟨areaIndex (1,4,7),true,(73887/500000)⟩⟩, .regular ⟨.polynomial 18,[65, 10, 44, 86, 64, 76, 27],⟨areaIndex (2,8,9),true,(118901/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[100, 74, 69, 102, 93, 84, 19],⟨areaIndex (1,4,6),true,(29637/250000)⟩⟩, .regular ⟨.polynomial 20,[69, 102, 92, 83, 3, 76, 42],⟨areaIndex (1,8,9),true,(131207/500000)⟩⟩,
   .regular ⟨.polynomial 21,[107, 71, 80, 102, 97, 88, 26],⟨areaIndex (0,1,7),true,(197911/1000000)⟩⟩, .regular ⟨.polynomial 22,[99, 72, 59, 103, 98, 17, 27],⟨areaIndex (0,6,7),true,(41129/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(41129/250000)⟩, ⟨areaIndex (0,1,7),true,(197911/1000000)⟩, ⟨areaIndex (1,8,9),true,(131207/500000)⟩,
   ⟨areaIndex (1,4,6),true,(29637/250000)⟩, ⟨areaIndex (2,8,9),true,(118901/1000000)⟩, ⟨areaIndex (1,4,7),true,(73887/500000)⟩,
   ⟨areaIndex (0,2,9),true,(11013/100000)⟩, ⟨areaIndex (3,4,8),true,(51063/500000)⟩, ⟨areaIndex (2,3,6),true,(124077/1000000)⟩,
   ⟨areaIndex (1,5,6),true,(36019/250000)⟩, ⟨areaIndex (4,5,8),true,(98791/1000000)⟩, ⟨areaIndex (3,5,8),true,(124411/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[82, 14, 58, 90, 81, 73, 28],⟨areaIndex (1,7,8),true,(126087/1000000)⟩⟩, .regular ⟨.polynomial 24,[80, 67, 54, 88, 3, 74, 31],⟨areaIndex (2,7,8),true,(130801/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 101, 84],⟨areaIndex (0,1,3),true,(383911/1000000)⟩⟩, .regular ⟨.polynomial 26,[101, 99, 10],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 27,[102, 97, 15],⟨areaIndex (0,3,5),true,(310411/1000000)⟩⟩, .regular ⟨.polynomial 28,[104, 5, 65],⟨areaIndex (0,3,6),true,(87629/250000)⟩⟩,
   .regular ⟨.polynomial 29,[94, 89, 14],⟨areaIndex (1,2,3),true,(310077/1000000)⟩⟩, .regular ⟨.polynomial 30,[95, 10, 25],⟨areaIndex (1,2,4),true,(310339/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[96, 17, 79],⟨areaIndex (1,2,5),true,(82519/250000)⟩⟩, .regular ⟨.polynomial 32,[91, 8, 67],⟨areaIndex (1,3,8),true,(312087/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 9, 61],⟨areaIndex (1,5,7),true,(314379/1000000)⟩⟩, .regular ⟨.polynomial 34,[27, 84, 75],⟨areaIndex (2,3,4),true,(28713/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(28713/100000)⟩, ⟨areaIndex (1,5,7),true,(314379/1000000)⟩, ⟨areaIndex (1,3,8),true,(312087/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(82519/250000)⟩, ⟨areaIndex (1,2,4),true,(310339/1000000)⟩, ⟨areaIndex (1,2,3),true,(310077/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(87629/250000)⟩, ⟨areaIndex (0,3,5),true,(310411/1000000)⟩, ⟨areaIndex (0,3,4),true,(144063/500000)⟩,
   ⟨areaIndex (0,1,3),true,(383911/1000000)⟩, ⟨areaIndex (2,7,8),true,(130801/1000000)⟩, ⟨areaIndex (1,7,8),true,(126087/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[82, 10, 63],⟨areaIndex (2,5,7),true,(316801/1000000)⟩⟩, .regular ⟨.polynomial 36,[83, 17, 62],⟨areaIndex (2,5,9),true,(304901/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[27, 68, 64],⟨areaIndex (4,5,9),true,(335067/1000000)⟩⟩, .support 38 ⟨areaIndex (4,8,9), areaIndex (2,4,9), areaIndex (2,4,8), (105741/100000)⟩ [68, 41] ⟨areaIndex (2,4,8),true,(75907/500000)⟩,
   .support 39 ⟨areaIndex (1,2,7), areaIndex (1,2,9), areaIndex (1,7,9), (1023/1000)⟩ [103, 50] ⟨areaIndex (1,7,9),true,(86923/500000)⟩, .regular ⟨.polynomial 40,[82],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 41,[6],⟨areaIndex (2,4,5),false,(71287/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[66, 101, 118, 20, 126, 51],⟨areaIndex (1,5,7),false,(75103/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[64, 27, 116, 118, 61, 44],⟨areaIndex (3,8,9),false,(638289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,0,5, false⟩,[63, 81, 21, 120, 64, 59],⟨areaIndex (0,5,7),false,(728143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[64, 82, 22, 121, 17, 85],⟨areaIndex (3,5,7),true,(26339/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,6, false⟩,[1, 74, 115, 116, 129, 32, 101],⟨areaIndex (1,6,8),true,(99523/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,6,8),true,(99523/1000000)⟩, ⟨areaIndex (3,5,7),true,(26339/200000)⟩, ⟨areaIndex (0,5,7),false,(728143/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(638289/1000000)⟩, ⟨areaIndex (1,5,7),false,(75103/100000)⟩, ⟨areaIndex (2,4,5),false,(71287/100000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,7,9),true,(86923/500000)⟩, ⟨areaIndex (2,4,8),true,(75907/500000)⟩,
   ⟨areaIndex (4,5,9),true,(335067/1000000)⟩, ⟨areaIndex (2,5,9),true,(304901/1000000)⟩, ⟨areaIndex (2,5,7),true,(316801/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[2, 75, 116, 117, 20, 89, 88],⟨areaIndex (3,4,8),true,(117921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,3,4, true⟩,[62, 33, 108, 113, 58, 53],⟨areaIndex (3,4,6),false,(598227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,3,5, true⟩,[63, 34, 109, 114, 58, 8],⟨areaIndex (3,5,6),false,(846337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[64, 35, 110, 115, 106, 11, 2],⟨areaIndex (4,6,8),true,(5211/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[63, 99, 37, 116, 33, 101, 41],⟨areaIndex (4,6,7),true,(21257/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[62, 93, 34, 111, 114, 104, 101],⟨areaIndex (2,7,9),true,(58423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[62, 7, 19, 112, 23, 107],⟨areaIndex (2,3,7),true,(106423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[63, 42, 43, 21, 116, 106, 17],⟨areaIndex (2,8,9),true,(39947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[63, 42, 44, 111, 119, 105, 19],⟨areaIndex (2,7,8),true,(140037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[61, 97, 106, 2, 24, 117, 113],⟨areaIndex (1,5,7),true,(40051/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[62, 98, 107, 3, 120, 24, 113],⟨areaIndex (1,7,8),true,(84033/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[63, 99, 108, 4, 103, 94, 7],⟨areaIndex (6,7,8),true,(64923/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(64923/500000)⟩, ⟨areaIndex (1,7,8),true,(84033/500000)⟩, ⟨areaIndex (1,5,7),true,(40051/100000)⟩,
   ⟨areaIndex (2,7,8),true,(140037/1000000)⟩, ⟨areaIndex (2,8,9),true,(39947/250000)⟩, ⟨areaIndex (2,3,7),true,(106423/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(58423/500000)⟩, ⟨areaIndex (4,6,7),true,(21257/200000)⟩, ⟨areaIndex (4,6,8),true,(5211/50000)⟩,
   ⟨areaIndex (3,5,6),false,(846337/1000000)⟩, ⟨areaIndex (3,4,6),false,(598227/1000000)⟩, ⟨areaIndex (3,4,8),true,(117921/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,1,2, true⟩,[62, 90, 6, 109, 72, 70],⟨areaIndex (1,2,7),false,(137721/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[63, 91, 7, 110, 18, 62],⟨areaIndex (2,5,7),false,(36469/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[64, 92, 8, 111, 112, 23],⟨areaIndex (4,5,7),true,(39971/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[1, 90, 6, 109, 74, 2],⟨areaIndex (1,2,8),false,(15409/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 91, 7, 110, 28, 105, 104],⟨areaIndex (3,4,8),true,(6197/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[3, 92, 8, 111, 118, 18],⟨areaIndex (3,5,8),true,(329/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[67, 91, 10, 112, 24, 117],⟨areaIndex (2,3,8),false,(132633/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[17, 14, 103, 107, 118, 115, 110],⟨areaIndex (2,7,9),true,(24383/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,1, false⟩,[17, 96, 103, 2, 41, 151, 150],⟨areaIndex (0,1,8),true,(62483/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[18, 97, 104, 3, 120, 31, 112],⟨areaIndex (2,8,9),true,(81427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,6, true⟩,[25, 94, 103, 104, 54, 114, 113],⟨areaIndex (2,6,7),true,(97527/1000000)⟩⟩, .support 42 ⟨areaIndex (4,8,9), areaIndex (2,4,9), areaIndex (2,4,8), (20164/15625)⟩ [100, 73] ⟨areaIndex (2,4,8),true,(87393/500000)⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(87393/500000)⟩, ⟨areaIndex (2,6,7),true,(97527/1000000)⟩, ⟨areaIndex (2,8,9),true,(81427/500000)⟩,
   ⟨areaIndex (0,1,8),true,(62483/500000)⟩, ⟨areaIndex (2,7,9),true,(24383/200000)⟩, ⟨areaIndex (2,3,8),false,(132633/200000)⟩,
   ⟨areaIndex (3,5,8),true,(329/2500)⟩, ⟨areaIndex (3,4,8),true,(6197/50000)⟩, ⟨areaIndex (1,2,8),false,(15409/25000)⟩,
   ⟨areaIndex (4,5,7),true,(39971/250000)⟩, ⟨areaIndex (2,5,7),false,(36469/62500)⟩, ⟨areaIndex (1,2,7),false,(137721/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[146, 144, 7],⟨areaIndex (0,3,4),true,(15497/50000)⟩⟩, .regular ⟨.polynomial 44,[147, 142, 7],⟨areaIndex (0,3,5),true,(397/1250)⟩⟩,
   .regular ⟨.polynomial 45,[138, 128, 3],⟨areaIndex (1,2,7),true,(283527/1000000)⟩⟩, .regular ⟨.polynomial 46,[139, 27, 119],⟨areaIndex (1,2,8),true,(285523/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[134, 17, 110],⟨areaIndex (1,3,8),true,(177033/500000)⟩⟩, .regular ⟨.polynomial 48,[58, 36, 107],⟨areaIndex (1,4,9),true,(20731/50000)⟩⟩,
   .regular ⟨.polynomial 49,[23, 127, 118],⟨areaIndex (2,3,4),true,(292423/1000000)⟩⟩, .regular ⟨.polynomial 50,[128, 11, 109],⟨areaIndex (2,4,9),true,(61583/200000)⟩⟩,
   .regular ⟨.polynomial 51,[126, 23, 107],⟨areaIndex (2,5,7),true,(326037/1000000)⟩⟩, .regular ⟨.polynomial 52,[127, 11, 106],⟨areaIndex (2,5,9),true,(174427/500000)⟩⟩,
   .regular ⟨.polynomial 53,[118, 116, 22],⟨areaIndex (3,6,8),true,(157923/500000)⟩⟩, .regular ⟨.polynomial 54,[20, 113, 109],⟨areaIndex (4,5,9),true,(86471/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(86471/250000)⟩, ⟨areaIndex (3,6,8),true,(157923/500000)⟩, ⟨areaIndex (2,5,9),true,(174427/500000)⟩,
   ⟨areaIndex (2,5,7),true,(326037/1000000)⟩, ⟨areaIndex (2,4,9),true,(61583/200000)⟩, ⟨areaIndex (2,3,4),true,(292423/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(20731/50000)⟩, ⟨areaIndex (1,3,8),true,(177033/500000)⟩, ⟨areaIndex (1,2,8),true,(285523/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(283527/1000000)⟩, ⟨areaIndex (0,3,5),true,(397/1250)⟩, ⟨areaIndex (0,3,4),true,(15497/50000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 5,[134, 127, 4, 131, 85],⟨areaIndex (2,4,6),true,(102489/1000000)⟩⟩, .regular ⟨.polynomial 6,[11, 121, 160, 124, 103],⟨areaIndex (3,5,7),true,(66319/500000)⟩⟩,
   .regular ⟨.polynomial 7,[55, 0, 144, 139, 94],⟨areaIndex (2,3,7),true,(106719/1000000)⟩⟩, .regular ⟨.polynomial 55,[56, 119, 10, 138, 20],⟨areaIndex (1,3,9),true,(36021/200000)⟩⟩,
   .regular ⟨.polynomial 10,[138, 118, 137, 4, 90],⟨areaIndex (4,5,7),true,(161971/1000000)⟩⟩, .regular ⟨.polynomial 11,[56, 23, 149, 135, 47],⟨areaIndex (1,5,8),true,(119051/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[143, 117, 136, 4, 28],⟨areaIndex (3,5,8),true,(131751/1000000)⟩⟩, .regular ⟨.polynomial 13,[141, 116, 137, 7, 92],⟨areaIndex (4,5,8),true,(6709/62500)⟩⟩,
   .regular ⟨.polynomial 17,[60, 167, 141, 65, 17, 19, 114],⟨areaIndex (1,4,7),true,(86819/500000)⟩⟩, .regular ⟨.polynomial 57,[132, 24, 78, 167, 152, 162, 101],⟨areaIndex (0,6,8),true,(54927/500000)⟩⟩,
   .regular ⟨.polynomial 18,[140, 6, 119, 63, 12, 17, 102],⟨areaIndex (2,8,9),true,(170783/1000000)⟩⟩, .regular ⟨.polynomial 58,[145, 149, 6, 159, 144, 80, 33],⟨areaIndex (1,4,6),true,(25491/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,6),true,(25491/200000)⟩, ⟨areaIndex (2,8,9),true,(170783/1000000)⟩, ⟨areaIndex (0,6,8),true,(54927/500000)⟩,
   ⟨areaIndex (1,4,7),true,(86819/500000)⟩, ⟨areaIndex (4,5,8),true,(6709/62500)⟩, ⟨areaIndex (3,5,8),true,(131751/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(119051/1000000)⟩, ⟨areaIndex (4,5,7),true,(161971/1000000)⟩, ⟨areaIndex (1,3,9),true,(36021/200000)⟩,
   ⟨areaIndex (2,3,7),true,(106719/1000000)⟩, ⟨areaIndex (3,5,7),true,(66319/500000)⟩, ⟨areaIndex (2,4,6),true,(102489/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[69, 145, 154, 176, 171, 64, 100],⟨areaIndex (0,1,7),true,(223159/1000000)⟩⟩, .regular ⟨.polynomial 22,[67, 146, 133, 177, 172, 12, 101],⟨areaIndex (0,6,7),true,(89227/500000)⟩⟩,
   .regular ⟨.polynomial 59,[154, 141, 14, 162, 20, 145, 103],⟨areaIndex (2,4,6),true,(108507/1000000)⟩⟩, .regular ⟨.polynomial 60,[20, 126, 140, 42, 149, 133, 57],⟨areaIndex (4,7,8),true,(47479/500000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 175, 158],⟨areaIndex (0,1,3),true,(409159/1000000)⟩⟩, .regular ⟨.polynomial 27,[175, 170, 10],⟨areaIndex (0,3,5),true,(317751/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[177, 4, 138],⟨areaIndex (0,3,6),true,(182227/500000)⟩⟩, .regular ⟨.polynomial 30,[167, 7, 4],⟨areaIndex (1,2,4),true,(164481/500000)⟩⟩,
   .regular ⟨.polynomial 61,[162, 11, 144],⟨areaIndex (1,3,4),true,(179819/500000)⟩⟩, .regular ⟨.polynomial 34,[18, 154, 145],⟨areaIndex (2,3,4),true,(292719/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[152, 11, 131],⟨areaIndex (2,5,9),true,(356783/1000000)⟩⟩, .regular ⟨.polynomial 37,[18, 137, 133],⟨areaIndex (4,5,9),true,(347971/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(347971/1000000)⟩, ⟨areaIndex (2,5,9),true,(356783/1000000)⟩, ⟨areaIndex (2,3,4),true,(292719/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(179819/500000)⟩, ⟨areaIndex (1,2,4),true,(164481/500000)⟩, ⟨areaIndex (0,3,6),true,(182227/500000)⟩,
   ⟨areaIndex (0,3,5),true,(317751/1000000)⟩, ⟨areaIndex (0,1,3),true,(409159/1000000)⟩, ⟨areaIndex (4,7,8),true,(47479/500000)⟩,
   ⟨areaIndex (2,4,6),true,(108507/1000000)⟩, ⟨areaIndex (0,6,7),true,(89227/500000)⟩, ⟨areaIndex (0,1,7),true,(223159/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 62,[8, 138, 132],⟨areaIndex (4,8,9),true,(140479/500000)⟩⟩, .support 39 ⟨areaIndex (1,2,7), areaIndex (1,2,9), areaIndex (1,7,9), (1023/1000)⟩ [34, 119] ⟨areaIndex (1,7,9),true,(88333/500000)⟩,
   .regular ⟨.polynomial 41,[4],⟨areaIndex (2,4,5),false,(707281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,3), 7,3,5, false⟩,[129, 147, 13, 186, 9, 150],⟨areaIndex (3,5,7),true,(66329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,4), 8,1,3, true⟩,[128, 60, 18, 184, 135, 121, 171],⟨areaIndex (1,3,8),false,(670723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[126, 97, 172, 177, 168, 41, 48],⟨areaIndex (4,6,8),true,(21621/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[125, 161, 99, 178, 21, 163, 25],⟨areaIndex (4,6,7),true,(27733/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,3,8, true⟩,[51, 159, 67, 179, 2, 48],⟨areaIndex (3,6,8),false,(568301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[124, 4, 58, 174, 85, 169],⟨areaIndex (2,3,7),true,(4269/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[124, 25, 27, 172, 42, 166, 36],⟨areaIndex (2,7,8),true,(3589/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[74, 145, 59, 28, 13, 159, 158],⟨areaIndex (3,4,8),true,(126017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[123, 159, 168, 2, 86, 179, 175],⟨areaIndex (1,5,7),true,(200259/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(200259/500000)⟩, ⟨areaIndex (3,4,8),true,(126017/1000000)⟩, ⟨areaIndex (2,7,8),true,(3589/25000)⟩,
   ⟨areaIndex (2,3,7),true,(4269/40000)⟩, ⟨areaIndex (3,6,8),false,(568301/1000000)⟩, ⟨areaIndex (4,6,7),true,(27733/250000)⟩,
   ⟨areaIndex (4,6,8),true,(21621/200000)⟩, ⟨areaIndex (1,3,8),false,(670723/1000000)⟩, ⟨areaIndex (3,5,7),true,(66329/500000)⟩,
   ⟨areaIndex (2,4,5),false,(707281/1000000)⟩, ⟨areaIndex (1,7,9),true,(88333/500000)⟩, ⟨areaIndex (4,8,9),true,(140479/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[124, 160, 169, 3, 44, 43, 175],⟨areaIndex (1,7,8),true,(177053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[125, 161, 170, 4, 165, 38, 7],⟨areaIndex (6,7,8),true,(137507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[124, 152, 54, 171, 11, 123],⟨areaIndex (2,5,7),false,(290969/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[125, 153, 55, 172, 173, 15],⟨areaIndex (4,5,7),true,(81187/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[1, 151, 6, 170, 135, 63],⟨areaIndex (1,2,8),false,(615931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 152, 7, 171, 178, 13],⟨areaIndex (3,5,8),true,(33027/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[76, 11, 162, 166, 177, 46, 169],⟨areaIndex (2,7,9),true,(12641/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,1, false⟩,[76, 155, 44, 1, 26, 210, 209],⟨areaIndex (0,1,8),true,(127741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[77, 156, 45, 2, 179, 21, 171],⟨areaIndex (2,8,9),true,(191441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[13, 7, 163, 165, 168, 3],⟨areaIndex (3,5,7),true,(135189/1000000)⟩⟩,
   .support 42 ⟨areaIndex (4,8,9), areaIndex (2,4,9), areaIndex (2,4,8), (20164/15625)⟩ [21, 132] ⟨areaIndex (2,4,8),true,(176013/1000000)⟩, .regular ⟨.polynomial 43,[205, 203, 12],⟨areaIndex (0,3,4),true,(312017/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(312017/1000000)⟩, ⟨areaIndex (2,4,8),true,(176013/1000000)⟩, ⟨areaIndex (3,5,7),true,(135189/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(191441/1000000)⟩, ⟨areaIndex (0,1,8),true,(127741/1000000)⟩, ⟨areaIndex (2,7,9),true,(12641/100000)⟩,
   ⟨areaIndex (3,5,8),true,(33027/250000)⟩, ⟨areaIndex (1,2,8),false,(615931/1000000)⟩, ⟨areaIndex (4,5,7),true,(81187/500000)⟩,
   ⟨areaIndex (2,5,7),false,(290969/500000)⟩, ⟨areaIndex (6,7,8),true,(137507/1000000)⟩, ⟨areaIndex (1,7,8),true,(177053/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 47,[190, 11, 166],⟨areaIndex (1,3,8),true,(363053/1000000)⟩⟩, .regular ⟨.polynomial 48,[40, 23, 163],⟨areaIndex (1,4,9),true,(55413/125000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 183, 174],⟨areaIndex (2,3,4),true,(11709/40000)⟩⟩, .regular ⟨.polynomial 50,[184, 8, 165],⟨areaIndex (2,4,9),true,(31241/100000)⟩⟩,
   .regular ⟨.polynomial 51,[182, 18, 163],⟨areaIndex (2,5,7),true,(8239/25000)⟩⟩, .regular ⟨.polynomial 52,[183, 8, 162],⟨areaIndex (2,5,9),true,(377441/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[8, 171, 164],⟨areaIndex (3,5,9),true,(321189/1000000)⟩⟩, .regular ⟨.polynomial 53,[175, 173, 17],⟨areaIndex (3,6,8),true,(323507/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[16, 170, 166],⟨areaIndex (4,5,9),true,(174187/500000)⟩⟩, .regular ⟨.polynomial 7,[110, 11, 199, 194, 149],⟨areaIndex (2,3,7),true,(107517/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[192, 172, 191, 1, 144],⟨areaIndex (4,5,7),true,(162451/1000000)⟩⟩, .regular ⟨.polynomial 11,[110, 17, 203, 189, 101],⟨areaIndex (1,5,8),true,(29809/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(29809/250000)⟩, ⟨areaIndex (4,5,7),true,(162451/1000000)⟩, ⟨areaIndex (2,3,7),true,(107517/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(174187/500000)⟩, ⟨areaIndex (3,6,8),true,(323507/1000000)⟩, ⟨areaIndex (3,5,9),true,(321189/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(377441/1000000)⟩, ⟨areaIndex (2,5,7),true,(8239/25000)⟩, ⟨areaIndex (2,4,9),true,(31241/100000)⟩,
   ⟨areaIndex (2,3,4),true,(11709/40000)⟩, ⟨areaIndex (1,4,9),true,(55413/125000)⟩, ⟨areaIndex (1,3,8),true,(363053/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 13,[194, 169, 190, 3, 145],⟨areaIndex (4,5,8),true,(53831/500000)⟩⟩, .regular ⟨.polynomial 17,[41, 220, 194, 44, 70, 13, 167],⟨areaIndex (1,4,7),true,(44739/250000)⟩⟩,
   .regular ⟨.polynomial 57,[185, 18, 131, 220, 205, 215, 154],⟨areaIndex (0,6,8),true,(111799/1000000)⟩⟩, .regular ⟨.polynomial 58,[197, 201, 4, 211, 196, 132, 24],⟨areaIndex (1,4,6),true,(63937/500000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 73, 10, 206, 199, 28, 106],⟨areaIndex (1,7,9),true,(180171/1000000)⟩⟩, .regular ⟨.polynomial 21,[48, 198, 207, 229, 224, 45, 153],⟨areaIndex (0,1,7),true,(231289/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[47, 199, 186, 230, 225, 51, 154],⟨areaIndex (0,6,7),true,(22769/125000)⟩⟩, .regular ⟨.polynomial 59,[207, 194, 10, 215, 17, 198, 156],⟨areaIndex (2,4,6),true,(111569/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[17, 179, 193, 34, 202, 186, 110],⟨areaIndex (4,7,8),true,(1907/20000)⟩⟩, .regular ⟨.polynomial 25,[3, 228, 211],⟨areaIndex (0,1,3),true,(417289/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[229, 3, 190],⟨areaIndex (0,3,6),true,(46019/125000)⟩⟩, .regular ⟨.polynomial 30,[219, 7, 3],⟨areaIndex (1,2,4),true,(332443/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(332443/1000000)⟩, ⟨areaIndex (0,3,6),true,(46019/125000)⟩, ⟨areaIndex (0,1,3),true,(417289/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(1907/20000)⟩, ⟨areaIndex (2,4,6),true,(111569/1000000)⟩, ⟨areaIndex (0,6,7),true,(22769/125000)⟩,
   ⟨areaIndex (0,1,7),true,(231289/1000000)⟩, ⟨areaIndex (1,7,9),true,(180171/1000000)⟩, ⟨areaIndex (1,4,6),true,(63937/500000)⟩,
   ⟨areaIndex (0,6,8),true,(111799/1000000)⟩, ⟨areaIndex (1,4,7),true,(44739/250000)⟩, ⟨areaIndex (4,5,8),true,(53831/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 61,[214, 10, 196],⟨areaIndex (1,3,4),true,(91239/250000)⟩⟩, .regular ⟨.polynomial 65,[11, 8, 187],⟨areaIndex (1,4,9),true,(452127/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 207, 198],⟨areaIndex (2,3,4),true,(293517/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 189, 185],⟨areaIndex (4,5,9),true,(348451/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 190, 184],⟨areaIndex (4,8,9),true,(5627/20000)⟩⟩, .regular ⟨.polynomial 41,[2],⟨areaIndex (2,4,5),false,(706483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,4), 8,1,3, true⟩,[178, 48, 15, 234, 185, 171, 221],⟨areaIndex (1,3,8),false,(167623/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[176, 147, 222, 227, 218, 32, 44],⟨areaIndex (4,6,8),true,(27137/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[175, 211, 149, 228, 18, 213, 21],⟨areaIndex (4,6,7),true,(111627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 6,3,8, true⟩,[40, 209, 117, 229, 2, 98],⟨areaIndex (3,6,8),false,(56807/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[173, 21, 22, 221, 91, 215, 29],⟨areaIndex (2,7,8),true,(72013/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[123, 194, 46, 23, 10, 208, 207],⟨areaIndex (3,4,8),true,(31669/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(31669/250000)⟩, ⟨areaIndex (2,7,8),true,(72013/500000)⟩, ⟨areaIndex (3,6,8),false,(56807/100000)⟩,
   ⟨areaIndex (4,6,7),true,(111627/1000000)⟩, ⟨areaIndex (4,6,8),true,(27137/250000)⟩, ⟨areaIndex (1,3,8),false,(167623/250000)⟩,
   ⟨areaIndex (2,4,5),false,(706483/1000000)⟩, ⟨areaIndex (4,8,9),true,(5627/20000)⟩, ⟨areaIndex (4,5,9),true,(348451/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(293517/1000000)⟩, ⟨areaIndex (1,4,9),true,(452127/1000000)⟩, ⟨areaIndex (1,3,4),true,(91239/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[172, 208, 217, 26, 135, 228, 224],⟨areaIndex (1,5,7),true,(400541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[173, 209, 218, 27, 93, 36, 224],⟨areaIndex (1,7,8),true,(178719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[174, 210, 219, 28, 214, 30, 6],⟨areaIndex (6,7,8),true,(27809/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[173, 201, 44, 220, 9, 172],⟨areaIndex (2,5,7),false,(290771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[174, 202, 45, 221, 222, 12],⟨areaIndex (4,5,7),true,(81233/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[1, 200, 6, 219, 184, 112],⟨areaIndex (1,2,8),false,(307911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 201, 7, 220, 227, 44],⟨areaIndex (3,5,8),true,(132603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[125, 10, 211, 215, 226, 39, 218],⟨areaIndex (2,7,9),true,(127109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,0,1, false⟩,[125, 204, 36, 1, 22, 259, 258],⟨areaIndex (0,1,8),true,(64317/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[126, 205, 37, 2, 228, 39, 220],⟨areaIndex (2,8,9),true,(8069/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[12, 7, 212, 214, 217, 3],⟨areaIndex (3,5,7),true,(5413/40000)⟩⟩, .support 42 ⟨areaIndex (4,8,9), areaIndex (2,4,9), areaIndex (2,4,8), (20164/15625)⟩ [18, 181] ⟨areaIndex (2,4,8),true,(88129/500000)⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(88129/500000)⟩, ⟨areaIndex (3,5,7),true,(5413/40000)⟩, ⟨areaIndex (2,8,9),true,(8069/40000)⟩,
   ⟨areaIndex (0,1,8),true,(64317/500000)⟩, ⟨areaIndex (2,7,9),true,(127109/1000000)⟩, ⟨areaIndex (3,5,8),true,(132603/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(307911/500000)⟩, ⟨areaIndex (4,5,7),true,(81233/500000)⟩, ⟨areaIndex (2,5,7),false,(290771/500000)⟩,
   ⟨areaIndex (6,7,8),true,(27809/200000)⟩, ⟨areaIndex (1,7,8),true,(178719/1000000)⟩, ⟨areaIndex (1,5,7),true,(400541/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 43,[254, 252, 12],⟨areaIndex (0,3,4),true,(78169/250000)⟩⟩, .regular ⟨.polynomial 47,[239, 11, 215],⟨areaIndex (1,3,8),true,(364719/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[231, 6, 212],⟨areaIndex (2,4,9),true,(313109/1000000)⟩⟩, .regular ⟨.polynomial 51,[229, 16, 210],⟨areaIndex (2,5,7),true,(165013/500000)⟩⟩,
   .regular ⟨.polynomial 52,[230, 6, 209],⟨areaIndex (2,5,9),true,(15509/40000)⟩⟩, .regular ⟨.polynomial 63,[6, 218, 211],⟨areaIndex (3,5,9),true,(12853/40000)⟩⟩,
   .regular ⟨.polynomial 53,[222, 220, 15],⟨areaIndex (3,6,8),true,(65009/200000)⟩⟩, .regular ⟨.polynomial 54,[14, 217, 213],⟨areaIndex (4,5,9),true,(174233/500000)⟩⟩,
   .regular ⟨.polynomial 7,[157, 9, 246, 241, 196],⟨areaIndex (2,3,7),true,(2689/25000)⟩⟩, .regular ⟨.polynomial 10,[239, 219, 238, 1, 191],⟨areaIndex (4,5,7),true,(162469/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[157, 15, 250, 236, 148],⟨areaIndex (1,5,8),true,(14927/125000)⟩⟩, .regular ⟨.polynomial 13,[241, 216, 237, 3, 192],⟨areaIndex (4,5,8),true,(53837/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(53837/500000)⟩, ⟨areaIndex (1,5,8),true,(14927/125000)⟩, ⟨areaIndex (4,5,7),true,(162469/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(2689/25000)⟩, ⟨areaIndex (4,5,9),true,(174233/500000)⟩, ⟨areaIndex (3,6,8),true,(65009/200000)⟩,
   ⟨areaIndex (3,5,9),true,(12853/40000)⟩, ⟨areaIndex (2,5,9),true,(15509/40000)⟩, ⟨areaIndex (2,5,7),true,(165013/500000)⟩,
   ⟨areaIndex (2,4,9),true,(313109/1000000)⟩, ⟨areaIndex (1,3,8),true,(364719/1000000)⟩, ⟨areaIndex (0,3,4),true,(78169/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 17,[36, 267, 241, 38, 117, 11, 214],⟨areaIndex (1,4,7),true,(180399/1000000)⟩⟩, .regular ⟨.polynomial 57,[232, 16, 178, 267, 252, 262, 201],⟨areaIndex (0,6,8),true,(4497/40000)⟩⟩,
   .regular ⟨.polynomial 58,[244, 248, 4, 258, 243, 179, 22],⟨areaIndex (1,4,6),true,(31991/250000)⟩⟩, .regular ⟨.polynomial 64,[9, 120, 10, 253, 246, 26, 153],⟨areaIndex (1,7,9),true,(181271/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[42, 245, 254, 276, 271, 40, 200],⟨areaIndex (0,1,7),true,(1459/6250)⟩⟩, .regular ⟨.polynomial 22,[42, 246, 233, 277, 272, 45, 201],⟨areaIndex (0,6,7),true,(36681/200000)⟩⟩,
   .regular ⟨.polynomial 59,[254, 241, 10, 262, 40, 245, 203],⟨areaIndex (2,4,6),true,(22489/200000)⟩⟩, .regular ⟨.polynomial 25,[2, 274, 257],⟨areaIndex (0,1,3),true,(5243/12500)⟩⟩,
   .regular ⟨.polynomial 28,[275, 2, 236],⟨areaIndex (0,3,6),true,(73881/200000)⟩⟩, .regular ⟨.polynomial 30,[265, 6, 2],⟨areaIndex (1,2,4),true,(333409/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[260, 9, 242],⟨areaIndex (1,3,4),true,(366399/1000000)⟩⟩, .regular ⟨.polynomial 65,[10, 7, 233],⟨areaIndex (1,4,9),true,(45467/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(45467/100000)⟩, ⟨areaIndex (1,3,4),true,(366399/1000000)⟩, ⟨areaIndex (1,2,4),true,(333409/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(73881/200000)⟩, ⟨areaIndex (0,1,3),true,(5243/12500)⟩, ⟨areaIndex (2,4,6),true,(22489/200000)⟩,
   ⟨areaIndex (0,6,7),true,(36681/200000)⟩, ⟨areaIndex (0,1,7),true,(1459/6250)⟩, ⟨areaIndex (1,7,9),true,(181271/1000000)⟩,
   ⟨areaIndex (1,4,6),true,(31991/250000)⟩, ⟨areaIndex (0,6,8),true,(4497/40000)⟩, ⟨areaIndex (1,4,7),true,(180399/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 34,[15, 253, 244],⟨areaIndex (2,3,4),true,(7339/25000)⟩⟩, .regular ⟨.polynomial 37,[15, 235, 231],⟨areaIndex (4,5,9),true,(348469/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[1],⟨areaIndex (2,4,5),false,(17661/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,4), 8,1,3, true⟩,[223, 43, 13, 279, 230, 216, 266],⟨areaIndex (1,3,8),false,(335209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[221, 192, 267, 272, 263, 28, 40],⟨areaIndex (4,6,8),true,(108669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[220, 256, 194, 273, 16, 258, 19],⟨areaIndex (4,6,7),true,(55901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,3,8, true⟩,[36, 254, 162, 274, 2, 143],⟨areaIndex (3,6,8),false,(568001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[218, 19, 20, 266, 136, 260, 27],⟨areaIndex (2,7,8),true,(144081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[168, 239, 42, 21, 9, 253, 252],⟨areaIndex (3,4,8),true,(63427/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[217, 253, 262, 24, 180, 273, 269],⟨areaIndex (1,5,7),true,(200271/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[218, 254, 263, 25, 138, 32, 269],⟨areaIndex (1,7,8),true,(179027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[219, 255, 264, 26, 259, 28, 6],⟨areaIndex (6,7,8),true,(69679/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(69679/500000)⟩, ⟨areaIndex (1,7,8),true,(179027/1000000)⟩, ⟨areaIndex (1,5,7),true,(200271/500000)⟩,
   ⟨areaIndex (3,4,8),true,(63427/500000)⟩, ⟨areaIndex (2,7,8),true,(144081/1000000)⟩, ⟨areaIndex (3,6,8),false,(568001/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(55901/500000)⟩, ⟨areaIndex (4,6,8),true,(108669/1000000)⟩, ⟨areaIndex (1,3,8),false,(335209/500000)⟩,
   ⟨areaIndex (2,4,5),false,(17661/25000)⟩, ⟨areaIndex (4,5,9),true,(348469/1000000)⟩, ⟨areaIndex (2,3,4),true,(7339/25000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[218, 246, 40, 265, 9, 217],⟨areaIndex (2,5,7),false,(1163/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, false⟩,[219, 247, 41, 266, 267, 11],⟨areaIndex (4,5,7),true,(16247/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[1, 245, 6, 264, 229, 157],⟨areaIndex (1,2,8),false,(615811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 246, 7, 265, 272, 40],⟨areaIndex (3,5,8),true,(66317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[170, 10, 256, 260, 271, 37, 263],⟨areaIndex (2,7,9),true,(63609/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,1, false⟩,[170, 249, 34, 1, 21, 304, 303],⟨areaIndex (0,1,8),true,(12887/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[171, 250, 35, 2, 273, 37, 265],⟨areaIndex (2,8,9),true,(12887/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[12, 7, 257, 259, 262, 3],⟨areaIndex (3,5,7),true,(67673/500000)⟩⟩,
   .regular ⟨.polynomial 43,[298, 296, 11],⟨areaIndex (0,3,4),true,(156427/500000)⟩⟩, .regular ⟨.polynomial 47,[283, 10, 259],⟨areaIndex (1,3,8),true,(365027/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[275, 5, 256],⟨areaIndex (2,4,9),true,(156609/500000)⟩⟩, .regular ⟨.polynomial 51,[273, 15, 254],⟨areaIndex (2,5,7),true,(330081/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(330081/1000000)⟩, ⟨areaIndex (2,4,9),true,(156609/500000)⟩, ⟨areaIndex (1,3,8),true,(365027/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(156427/500000)⟩, ⟨areaIndex (3,5,7),true,(67673/500000)⟩, ⟨areaIndex (2,8,9),true,(12887/62500)⟩,
   ⟨areaIndex (0,1,8),true,(12887/100000)⟩, ⟨areaIndex (2,7,9),true,(63609/500000)⟩, ⟨areaIndex (3,5,8),true,(66317/500000)⟩,
   ⟨areaIndex (1,2,8),false,(615811/1000000)⟩, ⟨areaIndex (4,5,7),true,(16247/100000)⟩, ⟨areaIndex (2,5,7),false,(1163/2000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 52,[274, 5, 253],⟨areaIndex (2,5,9),true,(6128/15625)⟩⟩, .regular ⟨.polynomial 63,[5, 262, 255],⟨areaIndex (3,5,9),true,(160673/500000)⟩⟩,
   .regular ⟨.polynomial 53,[266, 264, 14],⟨areaIndex (3,6,8),true,(162679/500000)⟩⟩, .regular ⟨.polynomial 54,[13, 261, 257],⟨areaIndex (4,5,9),true,(34847/100000)⟩⟩,
   .regular ⟨.polynomial 7,[201, 8, 290, 285, 240],⟨areaIndex (2,3,7),true,(107567/1000000)⟩⟩, .regular ⟨.polynomial 11,[200, 13, 293, 279, 191],⟨areaIndex (1,5,8),true,(29857/250000)⟩⟩,
   .regular ⟨.polynomial 56,[287, 261, 280, 10, 17],⟨areaIndex (3,5,8),true,(66319/500000)⟩⟩, .regular ⟨.polynomial 17,[33, 310, 284, 35, 160, 10, 257],⟨areaIndex (1,4,7),true,(90393/500000)⟩⟩,
   .regular ⟨.polynomial 57,[275, 14, 221, 310, 295, 305, 244],⟨areaIndex (0,6,8),true,(11259/100000)⟩⟩, .regular ⟨.polynomial 58,[287, 291, 19, 301, 286, 222, 20],⟨areaIndex (1,4,6),true,(63987/500000)⟩⟩,
   .regular ⟨.polynomial 64,[8, 163, 9, 296, 289, 24, 196],⟨areaIndex (1,7,9),true,(36347/200000)⟩⟩, .regular ⟨.polynomial 21,[39, 288, 297, 319, 314, 37, 243],⟨areaIndex (0,1,7),true,(117009/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(117009/500000)⟩, ⟨areaIndex (1,7,9),true,(36347/200000)⟩, ⟨areaIndex (1,4,6),true,(63987/500000)⟩,
   ⟨areaIndex (0,6,8),true,(11259/100000)⟩, ⟨areaIndex (1,4,7),true,(90393/500000)⟩, ⟨areaIndex (3,5,8),true,(66319/500000)⟩,
   ⟨areaIndex (1,5,8),true,(29857/250000)⟩, ⟨areaIndex (2,3,7),true,(107567/1000000)⟩, ⟨areaIndex (4,5,9),true,(34847/100000)⟩,
   ⟨areaIndex (3,6,8),true,(162679/500000)⟩, ⟨areaIndex (3,5,9),true,(160673/500000)⟩, ⟨areaIndex (2,5,9),true,(6128/15625)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[39, 289, 276, 320, 315, 41, 244],⟨areaIndex (0,6,7),true,(183799/1000000)⟩⟩, .regular ⟨.polynomial 59,[297, 284, 9, 305, 37, 288, 246],⟨areaIndex (2,4,6),true,(22539/200000)⟩⟩,
   .regular ⟨.polynomial 66,[40, 267, 297, 13, 166, 10, 247],⟨areaIndex (2,4,8),true,(88177/500000)⟩⟩, .regular ⟨.polynomial 25,[3, 318, 301],⟨areaIndex (0,1,3),true,(210009/500000)⟩⟩,
   .regular ⟨.polynomial 28,[319, 3, 280],⟨areaIndex (0,3,6),true,(369799/1000000)⟩⟩, .regular ⟨.polynomial 30,[309, 7, 3],⟨areaIndex (1,2,4),true,(333669/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[304, 10, 286],⟨areaIndex (1,3,4),true,(183393/500000)⟩⟩, .regular ⟨.polynomial 65,[11, 8, 277],⟨areaIndex (1,4,9),true,(455521/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 297, 288],⟨areaIndex (2,3,4),true,(293567/1000000)⟩⟩, .regular ⟨.polynomial 67,[16, 37, 283],⟨areaIndex (2,3,8),true,(43081/125000)⟩⟩,
   .regular ⟨.polynomial 41,[1],⟨areaIndex (2,4,5),false,(706433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,6,4), 8,1,3, true⟩,[267, 42, 14, 323, 274, 260, 310],⟨areaIndex (1,3,8),false,(335199/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(335199/500000)⟩, ⟨areaIndex (2,4,5),false,(706433/1000000)⟩, ⟨areaIndex (2,3,8),true,(43081/125000)⟩,
   ⟨areaIndex (2,3,4),true,(293567/1000000)⟩, ⟨areaIndex (1,4,9),true,(455521/1000000)⟩, ⟨areaIndex (1,3,4),true,(183393/500000)⟩,
   ⟨areaIndex (1,2,4),true,(333669/1000000)⟩, ⟨areaIndex (0,3,6),true,(369799/1000000)⟩, ⟨areaIndex (0,1,3),true,(210009/500000)⟩,
   ⟨areaIndex (2,4,8),true,(88177/500000)⟩, ⟨areaIndex (2,4,6),true,(22539/200000)⟩, ⟨areaIndex (0,6,7),true,(183799/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[265, 236, 311, 316, 307, 9, 39],⟨areaIndex (4,6,8),true,(54353/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[264, 300, 238, 317, 17, 302, 35],⟨areaIndex (4,6,7),true,(111849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 6,3,8, true⟩,[35, 298, 206, 318, 2, 187],⟨areaIndex (3,6,8),false,(283993/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[262, 63, 21, 310, 180, 304, 27],⟨areaIndex (2,7,8),true,(144087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[212, 283, 41, 22, 9, 297, 296],⟨areaIndex (3,4,8),true,(63451/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[261, 297, 306, 24, 181, 31, 312],⟨areaIndex (1,7,8),true,(35817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[262, 298, 307, 25, 302, 27, 5],⟨areaIndex (6,7,8),true,(4357/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[217, 24, 305, 9, 226, 319],⟨areaIndex (1,5,8),true,(119429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[262, 290, 39, 309, 9, 261],⟨areaIndex (2,5,7),false,(581493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,2, true⟩,[0, 288, 5, 307, 272, 200],⟨areaIndex (1,2,8),false,(615809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 289, 6, 308, 315, 38],⟨areaIndex (3,5,8),true,(132639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[213, 9, 299, 303, 314, 36, 306],⟨areaIndex (2,7,9),true,(63617/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(63617/500000)⟩, ⟨areaIndex (3,5,8),true,(132639/1000000)⟩, ⟨areaIndex (1,2,8),false,(615809/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(581493/1000000)⟩, ⟨areaIndex (1,5,8),true,(119429/1000000)⟩, ⟨areaIndex (6,7,8),true,(4357/31250)⟩,
   ⟨areaIndex (1,7,8),true,(35817/200000)⟩, ⟨areaIndex (3,4,8),true,(63451/500000)⟩, ⟨areaIndex (2,7,8),true,(144087/1000000)⟩,
   ⟨areaIndex (3,6,8),false,(283993/500000)⟩, ⟨areaIndex (4,6,7),true,(111849/1000000)⟩, ⟨areaIndex (4,6,8),true,(54353/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,6), 8,0,1, false⟩,[213, 292, 33, 1, 20, 347, 346],⟨areaIndex (0,1,8),true,(64467/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[214, 293, 34, 2, 316, 36, 308],⟨areaIndex (2,8,9),true,(104009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[11, 7, 300, 302, 305, 3],⟨areaIndex (3,5,7),true,(2707/20000)⟩⟩, .regular ⟨.polynomial 43,[341, 339, 10],⟨areaIndex (0,3,4),true,(156451/500000)⟩⟩,
   .regular ⟨.polynomial 44,[342, 337, 5],⟨areaIndex (0,3,5),true,(318639/1000000)⟩⟩, .regular ⟨.polynomial 47,[327, 11, 303],⟨areaIndex (1,3,8),true,(73017/200000)⟩⟩,
   .regular ⟨.polynomial 50,[319, 6, 300],⟨areaIndex (2,4,9),true,(156617/500000)⟩⟩, .regular ⟨.polynomial 51,[317, 15, 298],⟨areaIndex (2,5,7),true,(330087/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[318, 6, 297],⟨areaIndex (2,5,9),true,(197009/500000)⟩⟩, .regular ⟨.polynomial 63,[6, 306, 299],⟨areaIndex (3,5,9),true,(6427/20000)⟩⟩,
   .regular ⟨.polynomial 53,[310, 308, 15],⟨areaIndex (3,6,8),true,(20339/62500)⟩⟩, .regular ⟨.polynomial 7,[244, 8, 333, 328, 283],⟨areaIndex (2,3,7),true,(6723/62500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(6723/62500)⟩, ⟨areaIndex (3,6,8),true,(20339/62500)⟩, ⟨areaIndex (3,5,9),true,(6427/20000)⟩,
   ⟨areaIndex (2,5,9),true,(197009/500000)⟩, ⟨areaIndex (2,5,7),true,(330087/1000000)⟩, ⟨areaIndex (2,4,9),true,(156617/500000)⟩,
   ⟨areaIndex (1,3,8),true,(73017/200000)⟩, ⟨areaIndex (0,3,5),true,(318639/1000000)⟩, ⟨areaIndex (0,3,4),true,(156451/500000)⟩,
   ⟨areaIndex (3,5,7),true,(2707/20000)⟩, ⟨areaIndex (2,8,9),true,(104009/500000)⟩, ⟨areaIndex (0,1,8),true,(64467/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 68,[359, 329, 7, 243, 284],⟨areaIndex (0,2,5),true,(171401/1000000)⟩⟩, .regular ⟨.polynomial 56,[330, 304, 323, 10, 16],⟨areaIndex (3,5,8),true,(829/6250)⟩⟩,
   .regular ⟨.polynomial 17,[32, 353, 327, 34, 203, 10, 300],⟨areaIndex (1,4,7),true,(180891/1000000)⟩⟩, .regular ⟨.polynomial 57,[318, 14, 264, 353, 338, 348, 287],⟨areaIndex (0,6,8),true,(22527/200000)⟩⟩,
   .regular ⟨.polynomial 58,[330, 334, 62, 344, 329, 265, 19],⟨areaIndex (1,4,6),true,(5119/40000)⟩⟩, .regular ⟨.polynomial 64,[7, 206, 8, 339, 332, 67, 239],⟨areaIndex (1,7,9),true,(45481/250000)⟩⟩,
   .regular ⟨.polynomial 21,[38, 331, 340, 362, 357, 36, 286],⟨areaIndex (0,1,7),true,(234173/1000000)⟩⟩, .regular ⟨.polynomial 22,[38, 332, 319, 363, 358, 41, 287],⟨areaIndex (0,6,7),true,(183919/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[340, 327, 52, 348, 36, 331, 289],⟨areaIndex (2,4,6),true,(56389/500000)⟩⟩, .regular ⟨.polynomial 66,[39, 310, 340, 12, 209, 53, 290],⟨areaIndex (2,4,8),true,(88279/500000)⟩⟩,
   .regular ⟨.polynomial 60,[37, 313, 327, 30, 336, 320, 244],⟨areaIndex (4,7,8),true,(9549/100000)⟩⟩, .regular ⟨.polynomial 25,[4, 362, 345],⟨areaIndex (0,1,3),true,(420173/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(420173/1000000)⟩, ⟨areaIndex (4,7,8),true,(9549/100000)⟩, ⟨areaIndex (2,4,8),true,(88279/500000)⟩,
   ⟨areaIndex (2,4,6),true,(56389/500000)⟩, ⟨areaIndex (0,6,7),true,(183919/1000000)⟩, ⟨areaIndex (0,1,7),true,(234173/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(45481/250000)⟩, ⟨areaIndex (1,4,6),true,(5119/40000)⟩, ⟨areaIndex (0,6,8),true,(22527/200000)⟩,
   ⟨areaIndex (1,4,7),true,(180891/1000000)⟩, ⟨areaIndex (3,5,8),true,(829/6250)⟩, ⟨areaIndex (0,2,5),true,(171401/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[363, 4, 324],⟨areaIndex (0,3,6),true,(369919/1000000)⟩⟩, .regular ⟨.polynomial 30,[353, 8, 4],⟨areaIndex (1,2,4),true,(333753/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[348, 11, 330],⟨areaIndex (1,3,4),true,(366891/1000000)⟩⟩, .regular ⟨.polynomial 65,[12, 9, 321],⟨areaIndex (1,4,9),true,(91163/200000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 341, 332],⟨areaIndex (2,3,4),true,(4587/15625)⟩⟩, .regular ⟨.polynomial 67,[17, 37, 327],⟨areaIndex (2,3,8),true,(68931/200000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 324, 318],⟨areaIndex (4,8,9),true,(28149/100000)⟩⟩, .regular ⟨.polynomial 41,[2],⟨areaIndex (2,4,5),false,(11038/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,6,4), 8,1,3, true⟩,[312, 43, 16, 368, 319, 305, 355],⟨areaIndex (1,3,8),false,(670393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[310, 281, 356, 361, 352, 11, 40],⟨areaIndex (4,6,8),true,(5437/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,4,7, true⟩,[309, 345, 283, 362, 19, 347, 80],⟨areaIndex (4,6,7),true,(111861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,7), 6,0,5, true⟩,[238, 228, 353, 363, 382, 22, 369],⟨areaIndex (0,5,6),true,(34409/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(34409/250000)⟩, ⟨areaIndex (4,6,7),true,(111861/1000000)⟩, ⟨areaIndex (4,6,8),true,(5437/50000)⟩,
   ⟨areaIndex (1,3,8),false,(670393/1000000)⟩, ⟨areaIndex (2,4,5),false,(11038/15625)⟩, ⟨areaIndex (4,8,9),true,(28149/100000)⟩,
   ⟨areaIndex (2,3,8),true,(68931/200000)⟩, ⟨areaIndex (2,3,4),true,(4587/15625)⟩, ⟨areaIndex (1,4,9),true,(91163/200000)⟩,
   ⟨areaIndex (1,3,4),true,(366891/1000000)⟩, ⟨areaIndex (1,2,4),true,(333753/1000000)⟩, ⟨areaIndex (0,3,6),true,(369919/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 6,3,8, true⟩,[38, 344, 252, 364, 3, 233],⟨areaIndex (3,6,8),false,(283991/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[308, 109, 41, 356, 226, 350, 29],⟨areaIndex (2,7,8),true,(18011/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[258, 329, 44, 42, 11, 343, 342],⟨areaIndex (3,4,8),true,(25383/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[307, 343, 352, 27, 227, 33, 358],⟨areaIndex (1,7,8),true,(35819/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[308, 344, 353, 28, 348, 29, 6],⟨areaIndex (6,7,8),true,(139443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[263, 27, 351, 11, 272, 365],⟨areaIndex (1,5,8),true,(11943/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, false⟩,[308, 336, 42, 355, 10, 307],⟨areaIndex (2,5,7),false,(145373/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,6), 7,2,9, false⟩,[257, 8, 343, 347, 358, 36, 350],⟨areaIndex (2,7,9),true,(127237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[257, 336, 33, 30, 359, 35, 351],⟨areaIndex (2,8,9),true,(26093/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,6), 7,3,5, false⟩,[8, 4, 343, 345, 348, 31],⟨areaIndex (3,5,7),true,(16919/125000)⟩⟩,
   .regular ⟨.polynomial 43,[384, 382, 7],⟨areaIndex (0,3,4),true,(62583/200000)⟩⟩, .regular ⟨.polynomial 47,[369, 7, 345],⟨areaIndex (1,3,8),true,(73019/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(73019/200000)⟩, ⟨areaIndex (0,3,4),true,(62583/200000)⟩, ⟨areaIndex (3,5,7),true,(16919/125000)⟩,
   ⟨areaIndex (2,8,9),true,(26093/125000)⟩, ⟨areaIndex (2,7,9),true,(127237/1000000)⟩, ⟨areaIndex (2,5,7),false,(145373/250000)⟩,
   ⟨areaIndex (1,5,8),true,(11943/100000)⟩, ⟨areaIndex (6,7,8),true,(139443/1000000)⟩, ⟨areaIndex (1,7,8),true,(35819/200000)⟩,
   ⟨areaIndex (3,4,8),true,(25383/200000)⟩, ⟨areaIndex (2,7,8),true,(18011/125000)⟩, ⟨areaIndex (3,6,8),false,(283991/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 69,[36, 10, 346],⟨areaIndex (2,3,8),true,(21541/62500)⟩⟩, .regular ⟨.polynomial 50,[362, 5, 343],⟨areaIndex (2,4,9),true,(313237/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[360, 5, 339],⟨areaIndex (2,5,9),true,(49343/125000)⟩⟩, .regular ⟨.polynomial 63,[5, 348, 341],⟨areaIndex (3,5,9),true,(40169/125000)⟩⟩,
   .regular ⟨.polynomial 53,[352, 350, 11],⟨areaIndex (3,6,8),true,(325443/1000000)⟩⟩, .regular ⟨.polynomial 56,[370, 344, 363, 7, 10],⟨areaIndex (3,5,8),true,(132641/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[28, 393, 367, 30, 243, 7, 340],⟨areaIndex (1,4,7),true,(4523/25000)⟩⟩, .regular ⟨.polynomial 64,[3, 244, 4, 377, 370, 105, 277],⟨areaIndex (1,7,9),true,(181999/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[32, 369, 378, 400, 395, 30, 324],⟨areaIndex (0,1,7),true,(234217/1000000)⟩⟩, .regular ⟨.polynomial 22,[32, 370, 357, 401, 396, 36, 325],⟨areaIndex (0,6,7),true,(45989/250000)⟩⟩,
   .regular ⟨.polynomial 59,[378, 365, 90, 386, 30, 369, 327],⟨areaIndex (2,4,6),true,(112807/1000000)⟩⟩, .regular ⟨.polynomial 66,[33, 348, 378, 8, 247, 91, 328],⟨areaIndex (2,4,8),true,(88319/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(88319/500000)⟩, ⟨areaIndex (2,4,6),true,(112807/1000000)⟩, ⟨areaIndex (0,6,7),true,(45989/250000)⟩,
   ⟨areaIndex (0,1,7),true,(234217/1000000)⟩, ⟨areaIndex (1,7,9),true,(181999/1000000)⟩, ⟨areaIndex (1,4,7),true,(4523/25000)⟩,
   ⟨areaIndex (3,5,8),true,(132641/1000000)⟩, ⟨areaIndex (3,6,8),true,(325443/1000000)⟩, ⟨areaIndex (3,5,9),true,(40169/125000)⟩,
   ⟨areaIndex (2,5,9),true,(49343/125000)⟩, ⟨areaIndex (2,4,9),true,(313237/1000000)⟩, ⟨areaIndex (2,3,8),true,(21541/62500)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 25,[3, 399, 382],⟨areaIndex (0,1,3),true,(420217/1000000)⟩⟩, .regular ⟨.polynomial 28,[400, 3, 361],⟨areaIndex (0,3,6),true,(92489/250000)⟩⟩,
   .regular ⟨.polynomial 30,[390, 45, 3],⟨areaIndex (1,2,4),true,(166891/500000)⟩⟩, .regular ⟨.polynomial 61,[385, 8, 367],⟨areaIndex (1,3,4),true,(9173/25000)⟩⟩,
   .regular ⟨.polynomial 65,[9, 8, 358],⟨areaIndex (1,4,9),true,(455919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[342, 313, 388, 393, 384, 5, 26],⟨areaIndex (4,6,8),true,(6797/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[286, 357, 26, 24, 2, 371, 370],⟨areaIndex (3,4,8),true,(126919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[335, 371, 380, 55, 255, 19, 386],⟨areaIndex (1,7,8),true,(179097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,6,8, true⟩,[336, 372, 381, 56, 376, 15, 2],⟨areaIndex (6,7,8),true,(139449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[282, 361, 16, 15, 384, 18, 376],⟨areaIndex (2,8,9),true,(209029/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[408, 406, 3],⟨areaIndex (0,3,4),true,(312919/1000000)⟩⟩, .regular ⟨.polynomial 52,[381, 1, 360],⟨areaIndex (2,5,9),true,(395029/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(395029/1000000)⟩, ⟨areaIndex (0,3,4),true,(312919/1000000)⟩, ⟨areaIndex (2,8,9),true,(209029/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(139449/1000000)⟩, ⟨areaIndex (1,7,8),true,(179097/1000000)⟩, ⟨areaIndex (3,4,8),true,(126919/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(6797/62500)⟩, ⟨areaIndex (1,4,9),true,(455919/1000000)⟩, ⟨areaIndex (1,3,4),true,(9173/25000)⟩,
   ⟨areaIndex (1,2,4),true,(166891/500000)⟩, ⟨areaIndex (0,3,6),true,(92489/250000)⟩, ⟨areaIndex (0,1,3),true,(420217/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 53,[372, 370, 3],⟨areaIndex (3,6,8),true,(325449/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 412, 386, 12, 262, 2, 359],⟨areaIndex (1,4,7),true,(180929/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[22, 263, 2, 396, 389, 124, 296],⟨areaIndex (1,7,9),true,(45507/250000)⟩⟩, .regular ⟨.polynomial 22,[13, 388, 375, 419, 414, 16, 343],⟨areaIndex (0,6,7),true,(183969/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[396, 383, 108, 404, 11, 387, 345],⟨areaIndex (2,4,6),true,(112817/1000000)⟩⟩, .regular ⟨.polynomial 28,[416, 1, 377],⟨areaIndex (0,3,6),true,(369969/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[406, 61, 1],⟨areaIndex (1,2,4),true,(10431/31250)⟩⟩, .regular ⟨.polynomial 61,[401, 5, 383],⟨areaIndex (1,3,4),true,(366929/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[6, 5, 374],⟨areaIndex (1,4,9),true,(455957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[301, 372, 13, 39, 1, 386, 385],⟨areaIndex (3,4,8),true,(3173/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,2,9, false⟩,[295, 374, 9, 28, 397, 10, 389],⟨areaIndex (2,8,9),true,(209141/1000000)⟩⟩, .regular ⟨.polynomial 52,[393, 0, 372],⟨areaIndex (2,5,9),true,(395141/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(395141/1000000)⟩, ⟨areaIndex (2,8,9),true,(209141/1000000)⟩, ⟨areaIndex (3,4,8),true,(3173/25000)⟩,
   ⟨areaIndex (1,4,9),true,(455957/1000000)⟩, ⟨areaIndex (1,3,4),true,(366929/1000000)⟩, ⟨areaIndex (1,2,4),true,(10431/31250)⟩,
   ⟨areaIndex (0,3,6),true,(369969/1000000)⟩, ⟨areaIndex (2,4,6),true,(112817/1000000)⟩, ⟨areaIndex (0,6,7),true,(183969/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(45507/250000)⟩, ⟨areaIndex (1,4,7),true,(180929/1000000)⟩, ⟨areaIndex (3,6,8),true,(325449/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 22,[6, 397, 384, 428, 423, 7, 352],⟨areaIndex (0,6,7),true,(183973/1000000)⟩⟩, .regular ⟨.polynomial 59,[405, 392, 117, 413, 4, 396, 354],⟨areaIndex (2,4,6),true,(112821/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[7, 375, 405, 2, 274, 118, 355],⟨areaIndex (2,4,8),true,(176681/1000000)⟩⟩, .regular ⟨.polynomial 28,[426, 2, 387],⟨areaIndex (0,3,6),true,(369973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 6,4,8, false⟩,[365, 336, 411, 416, 407, 1, 6],⟨areaIndex (4,6,8),true,(108759/1000000)⟩⟩, .regular ⟨.polynomial 70,[161, 0, 381],⟨areaIndex (4,5,6),true,(309433/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 403, 390, 434, 429, 4, 358],⟨areaIndex (0,6,7),true,(91987/500000)⟩⟩, .regular ⟨.polynomial 28,[430, 0, 391],⟨areaIndex (0,3,6),true,(184987/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(184987/500000)⟩, ⟨areaIndex (0,6,7),true,(91987/500000)⟩, ⟨areaIndex (4,5,6),true,(309433/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(108759/1000000)⟩, ⟨areaIndex (0,3,6),true,(369973/1000000)⟩, ⟨areaIndex (2,4,8),true,(176681/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(112821/1000000)⟩, ⟨areaIndex (0,6,7),true,(183973/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(184987/500000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(34409/250000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(310077/1000000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(283527/1000000)⟩, ⟨areaIndex (1,2,8),true,(285523/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(21541/62500)⟩, ⟨areaIndex (2,4,5),false,(11038/15625)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(313237/1000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,5,6),true,(347/500)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(309433/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(28149/100000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpppmphmStage0
