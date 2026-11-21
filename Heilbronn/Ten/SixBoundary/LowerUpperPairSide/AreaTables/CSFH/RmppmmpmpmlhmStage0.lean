module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLHm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((123269/1000000),(99643/250000)), ((4243/40000),(201211/500000)), ((582843/1000000),(860139/1000000)), ((606319/1000000),(907/1000)), ((1165687/2000000),(180283/250000)), ((724697/1000000),(1)), ((4243/40000),(307283/500000)), ((123331/1000000),(587453/1000000)), ((675843/1000000),(84393/100000)), ((3931/15625),(279883/500000)), ((242567/1000000),(750337/2000000)), ((334967/500000),(871037/1000000)), ((435319/500000),(1)), ((123331/1000000),(33343/62500))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,2,6) false, Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (6,7,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,3,6) false, Bracket.fact (0,6,7) true, Bracket.fact (5,6,7) true,
   Bracket.fact (0,6,9) true, Bracket.fact (5,6,9) true, Bracket.fact (0,6,8) true,
   Bracket.fact (5,6,8) true, Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(834313876669/2000000000000)⟩, ⟨areaIndex (2,3,4),false,(834313393681/2000000000000)⟩, ⟨areaIndex (1,5,9),false,(2376286849/2500000000)⟩,
   ⟨areaIndex (1,5,8),false,(14459549991/40000000000)⟩, ⟨areaIndex (1,3,5),false,(39605401/40000000)⟩, ⟨areaIndex (0,5,9),false,(876731/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(158059694873/250000000000)⟩, ⟨areaIndex (0,2,5),false,(754110525609/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(208972687873/250000000000)⟩,
   ⟨areaIndex (0,1,9),false,(56608145819/125000000000)⟩, ⟨areaIndex (0,1,8),false,(138865975969/400000000000)⟩, ⟨areaIndex (0,1,7),false,(100308719957/250000000000)⟩,
   ⟨areaIndex (0,1,3),false,(75396826577/125000000000)⟩, ⟨areaIndex (0,1,2),false,(4696074947/15625000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(207674834967/1000000000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(1165686724697/2000000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(95015284379/500000000000)⟩, ⟨areaIndex (1,6,9),true,(93/1000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(903175403289/2000000000000)⟩, ⟨areaIndex (1,3,8),true,(7096058929/20000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(169264772121/250000000000)⟩,
   ⟨areaIndex (1,3,4),true,(30850803/100000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(1763274387/8000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(277760554629/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(6709925743/62500000000)⟩,
   ⟨areaIndex (0,2,7),true,(4466937027/31250000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(1165686123269/2000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(8096226223/20000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (834313876669/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (834313393681/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (2376286849/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (14459549991/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (39605401/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (876731/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (158059694873/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (754110525609/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (208972687873/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (56608145819/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (138865975969/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (100308719957/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (75396826577/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (4696074947/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (207674834967/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (1165686724697/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,7,8) true true
      [((-1),[8, 11]), ((1),[1, 11]), ((1),[9, 10]), ((-1),[1, 9])] (95015284379/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (903175403289/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (7096058929/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (169264772121/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (30850803/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (1763274387/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (277760554629/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (6709925743/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (4466937027/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1165686123269/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (8096226223/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,2) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,3) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,1,7) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (1,5,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (1,8,9) 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨0,1,2,4,6⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨0,1,2,6,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨0,1,5,6,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨1,0,2,3,6⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨1,0,2,6,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨1,0,2,6,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨2,0,1,4,6⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨2,0,1,7,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨2,3,4,6,7⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨6,0,1,2,3⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨6,0,1,2,7⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨7,0,1,4,6⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨7,1,2,3,6⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨7,1,2,6,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨7,2,3,4,6⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨7,2,3,6,9⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 0 6 1 2 3 5

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 0 6 1 3 4 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 0 6 2 3 4 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 6 0 2 7 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 2 4 0 5 7 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 2 4 3 7 8 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 3 6 0 1 2 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 5 7 0 1 2 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 6 7 0 1 2 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,1,2,6)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,1,2,7)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,1,3,6)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,1,6,7)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,2,3,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,2,4,7)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,2,3,6)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,2,5,7)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (2,3,4,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (3,5,7,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (3,5,8,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def terms51 : SignedPoly := [((1),[(0,1,2),(0,1,7)]), ((-1023/1000),[(0,1,2)]), ((1023/1000),[(1,2,7)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 7) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms52 : SignedPoly := [((1),[(0,1,7),(0,1,2)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,2,7)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 2) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms53 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation54 : Relation := .plucker ⟨0,1,2,6,7⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 56, 52],⟨areaIndex (1,2,6),false,(114549/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 57, 38],⟨areaIndex (0,3,6),false,(16687/40000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 58, 35],⟨areaIndex (0,6,7),false,(43047/200000)⟩⟩, .regular ⟨.polynomial 3,[49, 47, 20],⟨areaIndex (0,5,9),true,(406409/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 34, 21],⟨areaIndex (1,5,7),false,(152903/200000)⟩⟩, .regular ⟨.polynomial 5,[36, 35, 19],⟨areaIndex (1,8,9),true,(37603/100000)⟩⟩,
   .regular ⟨.polynomial 6,[64, 55, 63, 59, 13],⟨areaIndex (0,1,4),true,(1751/10000)⟩⟩, .regular ⟨.polynomial 7,[0, 59, 63, 60, 20],⟨areaIndex (0,4,6),true,(234533/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 58, 63, 60, 21],⟨areaIndex (0,6,9),true,(1868/15625)⟩⟩, .regular ⟨.polynomial 9,[66, 0, 65, 5, 18],⟨areaIndex (0,5,6),true,(10801/100000)⟩⟩,
   .regular ⟨.polynomial 10,[68, 47, 66, 53, 9],⟨areaIndex (0,1,3),true,(113257/250000)⟩⟩, .regular ⟨.polynomial 11,[69, 44, 67, 52, 10],⟨areaIndex (0,1,7),true,(302019/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(302019/1000000)⟩, ⟨areaIndex (0,1,3),true,(113257/250000)⟩, ⟨areaIndex (0,5,6),true,(10801/100000)⟩,
   ⟨areaIndex (0,6,9),true,(1868/15625)⟩, ⟨areaIndex (0,4,6),true,(234533/1000000)⟩, ⟨areaIndex (0,1,4),true,(1751/10000)⟩,
   ⟨areaIndex (1,8,9),true,(37603/100000)⟩, ⟨areaIndex (1,5,7),false,(152903/200000)⟩, ⟨areaIndex (0,5,9),true,(406409/1000000)⟩,
   ⟨areaIndex (0,6,7),false,(43047/200000)⟩, ⟨areaIndex (0,3,6),false,(16687/40000)⟩, ⟨areaIndex (1,2,6),false,(114549/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[23, 11, 70, 45, 68],⟨areaIndex (1,2,7),false,(43041/200000)⟩⟩, .regular ⟨.polynomial 12,[71, 45, 69, 53, 12],⟨areaIndex (0,1,9),true,(302019/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[23, 13, 70, 54, 72],⟨areaIndex (1,6,9),false,(154933/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 49, 72, 54, 19],⟨areaIndex (0,1,4),true,(235597/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 52, 4, 55, 28],⟨areaIndex (1,4,7),true,(477/2500)⟩⟩, .regular ⟨.polynomial 15,[75, 46, 70, 60, 25],⟨areaIndex (1,2,4),true,(143831/500000)⟩⟩,
   .regular ⟨.polynomial 16,[71, 60, 70, 0, 31],⟨areaIndex (2,4,6),true,(269363/1000000)⟩⟩, .regular ⟨.polynomial 17,[77, 41, 70, 59, 6],⟨areaIndex (0,2,9),true,(9117/50000)⟩⟩,
   .regular ⟨.polynomial 18,[74, 44, 73, 46, 21],⟨areaIndex (0,2,7),true,(44037/200000)⟩⟩, .regular ⟨.polynomial 19,[64, 45, 3, 47, 22],⟨areaIndex (1,2,7),true,(12633/100000)⟩⟩,
   .regular ⟨.polynomial 20,[50, 46, 48, 47, 23],⟨areaIndex (2,5,7),true,(17791/62500)⟩⟩, .regular ⟨.polynomial 21,[50, 47, 49, 4, 24],⟨areaIndex (2,6,7),true,(489/4000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(489/4000)⟩, ⟨areaIndex (2,5,7),true,(17791/62500)⟩, ⟨areaIndex (1,2,7),true,(12633/100000)⟩,
   ⟨areaIndex (0,2,7),true,(44037/200000)⟩, ⟨areaIndex (0,2,9),true,(9117/50000)⟩, ⟨areaIndex (2,4,6),true,(269363/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(143831/500000)⟩, ⟨areaIndex (1,4,7),true,(477/2500)⟩, ⟨areaIndex (0,1,4),true,(235597/1000000)⟩,
   ⟨areaIndex (1,6,9),false,(154933/1000000)⟩, ⟨areaIndex (0,1,9),true,(302019/1000000)⟩, ⟨areaIndex (1,2,7),false,(43041/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[80, 51, 76, 61, 23],⟨areaIndex (0,3,6),true,(302019/1000000)⟩⟩, .regular ⟨.polynomial 22,[23, 24, 77, 62, 81],⟨areaIndex (2,3,6),false,(420839/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[82, 2, 78, 59, 25],⟨areaIndex (0,6,7),true,(174757/1000000)⟩⟩, .regular ⟨.polynomial 23,[83, 3, 79, 60, 24],⟨areaIndex (1,2,6),true,(46503/500000)⟩⟩,
   .regular ⟨.polynomial 23,[25, 27, 80, 61, 84],⟨areaIndex (2,6,7),false,(43027/250000)⟩⟩, .regular ⟨.polynomial 24,[17, 55, 8, 65, 16],⟨areaIndex (0,3,7),true,(56417/250000)⟩⟩,
   .regular ⟨.polynomial 25,[78, 63, 3, 13, 41],⟨areaIndex (4,6,7),true,(147483/1000000)⟩⟩, .regular ⟨.polynomial 26,[67, 7, 64, 57, 18],⟨areaIndex (3,6,7),true,(93019/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 47, 65, 54, 3],⟨areaIndex (1,7,9),true,(29629/250000)⟩⟩, .regular ⟨.polynomial 28,[59, 2, 57, 1, 4],⟨areaIndex (3,4,7),true,(129957/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[60, 49, 56, 2, 5],⟨areaIndex (3,7,9),true,(25129/250000)⟩⟩, .regular ⟨.polynomial 30,[70, 51, 29, 55, 38],⟨areaIndex (3,8,9),true,(9401/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(9401/50000)⟩, ⟨areaIndex (3,7,9),true,(25129/250000)⟩, ⟨areaIndex (3,4,7),true,(129957/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(29629/250000)⟩, ⟨areaIndex (3,6,7),true,(93019/1000000)⟩, ⟨areaIndex (4,6,7),true,(147483/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(56417/250000)⟩, ⟨areaIndex (2,6,7),false,(43027/250000)⟩, ⟨areaIndex (1,2,6),true,(46503/500000)⟩,
   ⟨areaIndex (0,6,7),true,(174757/1000000)⟩, ⟨areaIndex (2,3,6),false,(420839/1000000)⟩, ⟨areaIndex (0,3,6),true,(302019/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 31,[79, 26, 64, 92, 74, 88, 34],⟨areaIndex (1,2,5),true,(188941/500000)⟩⟩, .regular ⟨.polynomial 32,[76, 10, 3, 93, 73, 29, 35],⟨areaIndex (1,4,7),true,(21049/100000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 90, 62, 13, 64, 30, 35],⟨areaIndex (2,3,4),true,(287989/1000000)⟩⟩, .regular ⟨.polynomial 34,[61, 95, 83, 11, 19, 72, 24],⟨areaIndex (0,2,7),true,(221103/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[57, 93, 84, 65, 36, 64, 40],⟨areaIndex (0,5,7),true,(350479/1000000)⟩⟩, .regular ⟨.polynomial 36,[55, 2, 5, 65, 6, 64, 41],⟨areaIndex (3,7,8),true,(488/3125)⟩⟩,
   .regular ⟨.polynomial 37,[51, 16, 82, 17, 22, 79, 100],⟨areaIndex (3,6,9),false,(260821/500000)⟩⟩, .regular ⟨.polynomial 38,[101, 60, 83, 2, 29, 20, 38],⟨areaIndex (0,2,9),true,(7561/40000)⟩⟩,
   .regular ⟨.polynomial 39,[53, 15, 84, 17, 0, 77, 102],⟨areaIndex (6,7,9),false,(158101/1000000)⟩⟩, .regular ⟨.polynomial 40,[101, 97, 17],⟨areaIndex (0,1,2),true,(139503/500000)⟩⟩,
   .regular ⟨.polynomial 40,[59, 98, 18],⟨areaIndex (0,1,6),false,(114543/1000000)⟩⟩, .regular ⟨.polynomial 41,[1, 58, 34],⟨areaIndex (0,2,7),false,(168717/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(168717/500000)⟩, ⟨areaIndex (0,1,6),false,(114543/1000000)⟩, ⟨areaIndex (0,1,2),true,(139503/500000)⟩,
   ⟨areaIndex (6,7,9),false,(158101/1000000)⟩, ⟨areaIndex (0,2,9),true,(7561/40000)⟩, ⟨areaIndex (3,6,9),false,(260821/500000)⟩,
   ⟨areaIndex (3,7,8),true,(488/3125)⟩, ⟨areaIndex (0,5,7),true,(350479/1000000)⟩, ⟨areaIndex (0,2,7),true,(221103/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(287989/1000000)⟩, ⟨areaIndex (1,4,7),true,(21049/100000)⟩, ⟨areaIndex (1,2,5),true,(188941/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 42,[104, 23, 85],⟨areaIndex (0,1,3),true,(488019/1000000)⟩⟩, .regular ⟨.polynomial 43,[105, 22, 82],⟨areaIndex (0,1,7),true,(360757/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 20, 76],⟨areaIndex (0,2,3),true,(539771/1000000)⟩⟩, .regular ⟨.polynomial 45,[104, 3, 75],⟨areaIndex (0,4,7),true,(338409/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[51, 89, 26],⟨areaIndex (1,2,3),false,(110597/250000)⟩⟩, .regular ⟨.polynomial 47,[16, 40, 30],⟨areaIndex (1,5,7),true,(447333/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[80, 78, 20],⟨areaIndex (2,3,4),true,(315957/1000000)⟩⟩, .regular ⟨.polynomial 49,[75, 13, 73],⟨areaIndex (3,5,7),true,(4277/12500)⟩⟩,
   .regular ⟨.polynomial 50,[76, 20, 72],⟨areaIndex (3,5,9),true,(18701/50000)⟩⟩, .support 51 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [11, 68] ⟨areaIndex (1,2,7),true,(6783/40000)⟩,
   .support 52 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [8, 71] ⟨areaIndex (0,2,7),true,(254769/1000000)⟩, .regular ⟨.polynomial 53,[80],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,7),true,(254769/1000000)⟩, ⟨areaIndex (1,2,7),true,(6783/40000)⟩,
   ⟨areaIndex (3,5,9),true,(18701/50000)⟩, ⟨areaIndex (3,5,7),true,(4277/12500)⟩, ⟨areaIndex (2,3,4),true,(315957/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(447333/1000000)⟩, ⟨areaIndex (1,2,3),false,(110597/250000)⟩, ⟨areaIndex (0,4,7),true,(338409/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(539771/1000000)⟩, ⟨areaIndex (0,1,7),true,(360757/1000000)⟩, ⟨areaIndex (0,1,3),true,(488019/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,2), 6,0,3, true⟩,[73, 32, 112, 116, 11, 9],⟨areaIndex (0,3,6),true,(318033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[74, 33, 113, 117, 11, 2],⟨areaIndex (0,6,7),true,(2976/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,4,7, true⟩,[75, 34, 114, 118, 10, 24, 86],⟨areaIndex (4,6,7),true,(102649/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,5,7, true⟩,[76, 35, 115, 119, 22, 9, 40],⟨areaIndex (5,6,7),true,(177681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,7,9, true⟩,[77, 36, 116, 120, 108, 31, 86],⟨areaIndex (6,7,9),true,(20179/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 6,5,9, false⟩,[77, 102, 4, 121, 70, 67, 8],⟨areaIndex (5,6,9),false,(734917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[72, 85, 111, 113, 36, 32, 10],⟨areaIndex (3,7,8),true,(701/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,6,7, false⟩,[73, 86, 112, 114, 5, 4, 3],⟨areaIndex (6,7,8),true,(216901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,3,4, false⟩,[15, 94, 104, 10, 107, 13],⟨areaIndex (3,4,7),true,(32819/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[70, 0, 93, 95, 9, 90],⟨areaIndex (3,5,7),false,(240929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,6,9, true⟩,[0, 88, 3, 90, 27, 4, 25],⟨areaIndex (6,8,9),false,(145607/250000)⟩⟩, .regular ⟨.barycentric ⟨(6,9,8), 7,0,1, true⟩,[0, 85, 6, 3, 24, 81, 80],⟨areaIndex (0,1,7),false,(380533/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),false,(380533/1000000)⟩, ⟨areaIndex (6,8,9),false,(145607/250000)⟩, ⟨areaIndex (3,5,7),false,(240929/500000)⟩,
   ⟨areaIndex (3,4,7),true,(32819/250000)⟩, ⟨areaIndex (6,7,8),true,(216901/1000000)⟩, ⟨areaIndex (3,7,8),true,(701/4000)⟩,
   ⟨areaIndex (5,6,9),false,(734917/1000000)⟩, ⟨areaIndex (6,7,9),true,(20179/200000)⟩, ⟨areaIndex (5,6,7),true,(177681/500000)⟩,
   ⟨areaIndex (4,6,7),true,(102649/500000)⟩, ⟨areaIndex (0,6,7),true,(2976/15625)⟩, ⟨areaIndex (0,3,6),true,(318033/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 2,[128, 10, 105],⟨areaIndex (0,1,7),true,(23529/62500)⟩⟩, .regular ⟨.polynomial 2,[1, 129, 106],⟨areaIndex (0,6,7),false,(194533/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[130, 15, 1, 126, 0],⟨areaIndex (0,1,2),true,(75443/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(75443/250000)⟩, ⟨areaIndex (0,6,7),false,(194533/1000000)⟩, ⟨areaIndex (0,1,7),true,(23529/62500)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  exact false_of_endpoints (l := 0) (u := 88)
    (index := areaIndex (0,1,2)) (low := (75443/250000))
    (high := (4696074947/15625000000)) hb7
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhmStage0
