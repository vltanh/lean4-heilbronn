module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLHp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhpStage0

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
   Bracket.fact (0,2,6) true, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) false,
   Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,9) true, Bracket.fact (5,6,8) true, Bracket.fact (2,6,8) false,
   Bracket.fact (6,8,9) false, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(544892344497/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(45506046649/62500000000)⟩, ⟨areaIndex (2,4,9),false,(834313876669/2000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(759401044121/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(945795601/1000000000)⟩, ⟨areaIndex (2,3,4),false,(834313393681/2000000000000)⟩,
   ⟨areaIndex (1,8,9),false,(761808055373/1000000000000)⟩, ⟨areaIndex (1,5,9),false,(2376286849/2500000000)⟩, ⟨areaIndex (1,5,8),false,(14459549991/40000000000)⟩,
   ⟨areaIndex (1,2,4),false,(47129/62500)⟩, ⟨areaIndex (1,2,3),false,(42746003/62500000)⟩, ⟨areaIndex (0,5,8),false,(657843708347/2000000000000)⟩,
   ⟨areaIndex (0,4,5),false,(158059694873/250000000000)⟩, ⟨areaIndex (0,3,5),false,(876731/1000000)⟩, ⟨areaIndex (0,2,3),false,(208972687873/250000000000)⟩,
   ⟨areaIndex (0,1,8),false,(138865975969/400000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(267995443407/2000000000000)⟩, ⟨areaIndex (4,7,8),true,(206838180937/2000000000000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(207674834967/1000000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(1165686724697/2000000000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(95015284379/500000000000)⟩,
   ⟨areaIndex (1,5,7),true,(59878062977/200000000000)⟩, ⟨areaIndex (1,4,5),true,(903175403289/2000000000000)⟩, ⟨areaIndex (1,3,8),true,(7096058929/20000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(169264772121/250000000000)⟩, ⟨areaIndex (1,3,4),true,(30850803/100000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(122923196977/1000000000000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(1763274387/8000000000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(14674018719/62500000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(1165686123269/2000000000000)⟩, ⟨areaIndex (0,2,3),true,(8096226223/20000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(329691552453/2000000000000)⟩, ⟨areaIndex (0,1,3),true,(139606823/800000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (544892344497/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (45506046649/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (834313876669/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (759401044121/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (945795601/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (761808055373/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (47129/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (42746003/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (657843708347/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (876731/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (138865975969/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,8,9) true true
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (267995443407/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,7,8) false true
      [((1),[8, 11]), ((-1),[8]), ((-1),[4, 11]), ((-1),[9, 10]), ((1),[4, 9]), ((1),[10])] (206838180937/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (59878062977/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,7,8) true true
      [((-1),[8, 11]), ((1),[0, 8]), ((1),[9, 10]), ((-1),[0, 10])] (122923196977/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (1763274387/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (14674018719/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (329691552453/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (139606823/800000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,8,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,8,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,3,4) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (2,4,9) 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .fan (2,5,9) 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .fan (4,5,7) 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .fan (4,5,9) 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨2,3,4,6,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 0 5 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 0 7 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 4 3 7 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 7 0 1 2 4

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 9 2 3 4 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 6 8 2 3 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 9 0 3 4 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,5,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,7,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,3,6,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,5,6,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,5,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((1),[(0,1,8)]), ((-1),[(1,8,9)]), ((-93/125),[])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,8)) (ps := [6, 7]) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,2,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,2,8) 6

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,3,6) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (3,5,6) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨5,3,6,7,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 8 2 3 4 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 3 5 0 1 4 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 5 8 2 3 4 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 5 9 0 1 3 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 7 9 2 3 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,4,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,4,7,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (4,5,6,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (4,5,8,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def terms57 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .six 2 4 3 5 8 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (3,5,7,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 2 4 3 5 7 8

def clause60 : Clause := [(relation60.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[58, 54, 18],⟨areaIndex (0,5,9),true,(406409/1000000)⟩⟩, .regular ⟨.polynomial 1,[56, 55, 17],⟨areaIndex (0,8,9),true,(308923/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 45, 20],⟨areaIndex (1,5,9),true,(48539/100000)⟩⟩, .regular ⟨.polynomial 3,[47, 46, 19],⟨areaIndex (1,8,9),true,(37603/100000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 43, 41],⟨areaIndex (3,4,7),false,(231157/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 42, 38],⟨areaIndex (4,7,9),false,(231157/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 39, 24],⟨areaIndex (2,5,7),false,(542097/1000000)⟩⟩, .regular ⟨.polynomial 7,[31, 29, 26],⟨areaIndex (4,5,7),true,(289419/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[32, 29, 25],⟨areaIndex (4,5,9),true,(319997/1000000)⟩⟩, .regular ⟨.polynomial 9,[77, 51, 72, 62, 23],⟨areaIndex (1,2,4),true,(225579/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[74, 47, 73, 49, 15],⟨areaIndex (0,2,7),true,(44037/200000)⟩⟩, .regular ⟨.polynomial 11,[64, 48, 1, 50, 16],⟨areaIndex (1,2,7),true,(112489/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(112489/1000000)⟩, ⟨areaIndex (0,2,7),true,(44037/200000)⟩, ⟨areaIndex (1,2,4),true,(225579/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(319997/1000000)⟩, ⟨areaIndex (4,5,7),true,(289419/1000000)⟩, ⟨areaIndex (2,5,7),false,(542097/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(231157/1000000)⟩, ⟨areaIndex (3,4,7),false,(231157/1000000)⟩, ⟨areaIndex (1,8,9),true,(37603/100000)⟩,
   ⟨areaIndex (1,5,9),true,(48539/100000)⟩, ⟨areaIndex (0,8,9),true,(308923/1000000)⟩, ⟨areaIndex (0,5,9),true,(406409/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 47, 52, 50, 16],⟨areaIndex (2,4,6),true,(99683/500000)⟩⟩, .regular ⟨.polynomial 13,[54, 50, 52, 51, 18],⟨areaIndex (2,5,7),true,(17791/62500)⟩⟩,
   .regular ⟨.polynomial 14,[54, 51, 53, 1, 19],⟨areaIndex (2,6,7),true,(21329/200000)⟩⟩, .regular ⟨.polynomial 15,[64, 32, 12, 43, 23],⟨areaIndex (3,5,9),true,(149531/500000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 8, 53, 45, 9],⟨areaIndex (3,4,7),true,(19503/200000)⟩⟩, .regular ⟨.polynomial 17,[64, 34, 13, 45, 25],⟨areaIndex (3,8,9),true,(9401/50000)⟩⟩,
   .regular ⟨.polynomial 18,[36, 81, 72, 56, 17, 55, 20],⟨areaIndex (0,5,7),true,(350479/1000000)⟩⟩, .regular ⟨.polynomial 19,[35, 82, 17, 56, 73, 55, 21],⟨areaIndex (0,7,8),true,(122553/500000)⟩⟩,
   .regular ⟨.polynomial 20,[36, 62, 2, 57, 46, 56, 22],⟨areaIndex (3,7,8),true,(75207/500000)⟩⟩, .regular ⟨.polynomial 21,[89, 4, 84, 69, 87, 60, 30],⟨areaIndex (0,3,7),true,(1303/12500)⟩⟩,
   .regular ⟨.polynomial 22,[64, 40, 59, 6, 61, 13, 23],⟨areaIndex (3,4,7),true,(114709/1000000)⟩⟩, .regular ⟨.polynomial 23,[65, 43, 55, 57, 64, 46, 26],⟨areaIndex (3,6,8),true,(130547/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,6,8),true,(130547/1000000)⟩, ⟨areaIndex (3,4,7),true,(114709/1000000)⟩, ⟨areaIndex (0,3,7),true,(1303/12500)⟩,
   ⟨areaIndex (3,7,8),true,(75207/500000)⟩, ⟨areaIndex (0,7,8),true,(122553/500000)⟩, ⟨areaIndex (0,5,7),true,(350479/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(9401/50000)⟩, ⟨areaIndex (3,4,7),true,(19503/200000)⟩, ⟨areaIndex (3,5,9),true,(149531/500000)⟩,
   ⟨areaIndex (2,6,7),true,(21329/200000)⟩, ⟨areaIndex (2,5,7),true,(17791/62500)⟩, ⟨areaIndex (2,4,6),true,(99683/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[85, 40, 55, 78, 84, 50, 18],⟨areaIndex (0,3,8),true,(169291/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 3, 64],⟨areaIndex (0,2,3),true,(16697/40000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 83, 54],⟨areaIndex (0,3,5),true,(355291/1000000)⟩⟩, .regular ⟨.polynomial 27,[8, 81, 45],⟨areaIndex (0,5,9),true,(536479/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 82, 44],⟨areaIndex (0,8,9),true,(215553/500000)⟩⟩, .regular ⟨.polynomial 29,[17, 77, 68],⟨areaIndex (1,2,3),true,(298489/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[69, 67, 7],⟨areaIndex (2,3,4),true,(300709/1000000)⟩⟩, .regular ⟨.polynomial 31,[70, 16, 58],⟨areaIndex (2,3,6),true,(58529/200000)⟩⟩,
   .regular ⟨.polynomial 32,[60, 8, 52],⟨areaIndex (3,5,6),true,(316547/1000000)⟩⟩, .regular ⟨.polynomial 33,[61, 15, 50],⟨areaIndex (3,5,9),true,(18701/50000)⟩⟩,
   .regular ⟨.polynomial 34,[49],⟨areaIndex (1,8,9),true,(79367/200000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (1,2,5),true,(298489/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(298489/1000000)⟩, ⟨areaIndex (1,8,9),true,(79367/200000)⟩, ⟨areaIndex (3,5,9),true,(18701/50000)⟩,
   ⟨areaIndex (3,5,6),true,(316547/1000000)⟩, ⟨areaIndex (2,3,6),true,(58529/200000)⟩, ⟨areaIndex (2,3,4),true,(300709/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(298489/1000000)⟩, ⟨areaIndex (0,8,9),true,(215553/500000)⟩, ⟨areaIndex (0,5,9),true,(536479/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(355291/1000000)⟩, ⟨areaIndex (0,2,3),true,(16697/40000)⟩, ⟨areaIndex (0,3,8),true,(169291/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[68],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 37,[6],⟨areaIndex (2,4,5),false,(699291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[50, 62, 95, 98, 27, 75, 24],⟨areaIndex (2,7,8),true,(1399/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[45, 55, 82, 83, 89, 70, 69],⟨areaIndex (3,4,7),true,(29827/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[45, 0, 77, 79, 108, 107, 106],⟨areaIndex (0,1,7),true,(31797/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[46, 1, 78, 80, 15, 104],⟨areaIndex (0,2,7),true,(222997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[47, 2, 79, 81, 6, 91, 88],⟨areaIndex (1,5,7),true,(208509/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[48, 3, 80, 82, 11, 30],⟨areaIndex (2,6,7),true,(109687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[49, 4, 81, 83, 7, 76],⟨areaIndex (3,5,7),false,(240929/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[50, 5, 82, 84, 80, 12, 70],⟨areaIndex (5,6,7),true,(184303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[46, 62, 79, 7, 15, 77, 76],⟨areaIndex (3,4,7),true,(2569/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 66, 26, 75, 114, 112, 6],⟨areaIndex (0,1,8),true,(115329/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(115329/1000000)⟩, ⟨areaIndex (3,4,7),true,(2569/20000)⟩, ⟨areaIndex (5,6,7),true,(184303/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(240929/500000)⟩, ⟨areaIndex (2,6,7),true,(109687/1000000)⟩, ⟨areaIndex (1,5,7),true,(208509/500000)⟩,
   ⟨areaIndex (0,2,7),true,(222997/1000000)⟩, ⟨areaIndex (0,1,7),true,(31797/250000)⟩, ⟨areaIndex (3,4,7),true,(29827/250000)⟩,
   ⟨areaIndex (2,7,8),true,(1399/10000)⟩, ⟨areaIndex (2,4,5),false,(699291/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[3, 67, 27, 76, 21, 29],⟨areaIndex (0,5,8),true,(27243/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[4, 68, 28, 77, 17, 84, 5],⟨areaIndex (2,6,8),true,(4211/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[5, 69, 29, 78, 17, 4],⟨areaIndex (5,6,8),true,(19333/200000)⟩⟩, .regular ⟨.polynomial 38,[12, 70],⟨areaIndex (2,3,5),true,(2959/4000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 30, 91],⟨areaIndex (0,2,3),true,(420237/1000000)⟩⟩, .regular ⟨.polynomial 40,[115, 109, 3],⟨areaIndex (0,2,8),true,(20047/62500)⟩⟩,
   .regular ⟨.polynomial 41,[29, 5, 82],⟨areaIndex (0,3,5),true,(199253/500000)⟩⟩, .regular ⟨.polynomial 4,[94, 92, 8],⟨areaIndex (2,3,4),true,(6289/20000)⟩⟩,
   .regular ⟨.polynomial 42,[95, 12, 83],⟨areaIndex (2,3,6),true,(295687/1000000)⟩⟩, .regular ⟨.polynomial 43,[85, 33, 6],⟨areaIndex (3,5,6),true,(80053/250000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 95, 121, 97, 63],⟨areaIndex (0,2,7),true,(27953/125000)⟩⟩, .regular ⟨.polynomial 12,[3, 94, 2, 97, 22],⟨areaIndex (2,4,6),true,(55563/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(55563/250000)⟩, ⟨areaIndex (0,2,7),true,(27953/125000)⟩, ⟨areaIndex (3,5,6),true,(80053/250000)⟩,
   ⟨areaIndex (2,3,6),true,(295687/1000000)⟩, ⟨areaIndex (2,3,4),true,(6289/20000)⟩, ⟨areaIndex (0,3,5),true,(199253/500000)⟩,
   ⟨areaIndex (0,2,8),true,(20047/62500)⟩, ⟨areaIndex (0,2,3),true,(420237/1000000)⟩, ⟨areaIndex (2,3,5),true,(2959/4000)⟩,
   ⟨areaIndex (5,6,8),true,(19333/200000)⟩, ⟨areaIndex (2,6,8),true,(4211/31250)⟩, ⟨areaIndex (0,5,8),true,(27243/200000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 13,[8, 97, 99, 98, 65],⟨areaIndex (2,5,7),true,(36857/125000)⟩⟩, .regular ⟨.polynomial 14,[4, 98, 100, 1, 66],⟨areaIndex (2,6,7),true,(28867/250000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 81, 43, 90, 17],⟨areaIndex (0,5,8),true,(36139/250000)⟩⟩, .regular ⟨.polynomial 45,[5, 82, 91, 17, 18],⟨areaIndex (5,6,8),true,(24343/250000)⟩⟩,
   .regular ⟨.polynomial 46,[112, 3, 21, 103, 19],⟨areaIndex (1,2,7),true,(137393/1000000)⟩⟩, .regular ⟨.polynomial 47,[125, 82, 36, 89, 76],⟨areaIndex (4,8,9),true,(74093/500000)⟩⟩,
   .regular ⟨.polynomial 17,[113, 83, 31, 94, 74],⟨areaIndex (3,8,9),true,(193373/1000000)⟩⟩, .regular ⟨.polynomial 48,[11, 4, 99, 13, 15, 127, 29],⟨areaIndex (0,3,8),true,(5151/25000)⟩⟩,
   .regular ⟨.polynomial 18,[86, 131, 122, 106, 40, 105, 70],⟨areaIndex (0,5,7),true,(94869/250000)⟩⟩, .regular ⟨.polynomial 19,[85, 132, 40, 106, 123, 105, 71],⟨areaIndex (0,7,8),true,(54469/200000)⟩⟩,
   .regular ⟨.polynomial 20,[86, 14, 3, 107, 96, 106, 72],⟨areaIndex (3,7,8),true,(159511/1000000)⟩⟩, .regular ⟨.polynomial 49,[137, 99, 131, 120, 23, 103, 84],⟨areaIndex (1,4,8),true,(101539/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(101539/1000000)⟩, ⟨areaIndex (3,7,8),true,(159511/1000000)⟩, ⟨areaIndex (0,7,8),true,(54469/200000)⟩,
   ⟨areaIndex (0,5,7),true,(94869/250000)⟩, ⟨areaIndex (0,3,8),true,(5151/25000)⟩, ⟨areaIndex (3,8,9),true,(193373/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(74093/500000)⟩, ⟨areaIndex (1,2,7),true,(137393/1000000)⟩, ⟨areaIndex (5,6,8),true,(24343/250000)⟩,
   ⟨areaIndex (0,5,8),true,(36139/250000)⟩, ⟨areaIndex (2,6,7),true,(28867/250000)⟩, ⟨areaIndex (2,5,7),true,(36857/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[16, 91, 109, 100, 111, 96, 67],⟨areaIndex (2,5,8),true,(201343/1000000)⟩⟩, .regular ⟨.polynomial 51,[140, 91, 121, 45, 32, 39, 80],⟨areaIndex (0,3,7),true,(119611/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 92, 111, 40, 113, 65, 75],⟨areaIndex (3,4,7),true,(128811/1000000)⟩⟩, .regular ⟨.polynomial 23,[19, 11, 107, 25, 23, 98, 37],⟨areaIndex (3,6,8),true,(80043/500000)⟩⟩,
   .regular ⟨.polynomial 52,[20, 94, 108, 109, 114, 102, 39],⟨areaIndex (4,7,9),true,(5077/50000)⟩⟩, .regular ⟨.polynomial 25,[18, 3, 116],⟨areaIndex (0,2,3),true,(87247/200000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 15, 106],⟨areaIndex (0,3,5),true,(110899/250000)⟩⟩, .regular ⟨.polynomial 53,[139, 16, 103],⟨areaIndex (0,4,5),true,(82639/250000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 134, 98],⟨areaIndex (0,5,9),true,(141369/250000)⟩⟩, .regular ⟨.polynomial 28,[11, 135, 97],⟨areaIndex (0,8,9),true,(91669/200000)⟩⟩,
   .regular ⟨.polynomial 30,[121, 119, 7],⟨areaIndex (2,3,4),true,(314811/1000000)⟩⟩, .regular ⟨.polynomial 31,[122, 21, 110],⟨areaIndex (2,3,6),true,(75367/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(75367/250000)⟩, ⟨areaIndex (2,3,4),true,(314811/1000000)⟩, ⟨areaIndex (0,8,9),true,(91669/200000)⟩,
   ⟨areaIndex (0,5,9),true,(141369/250000)⟩, ⟨areaIndex (0,4,5),true,(82639/250000)⟩, ⟨areaIndex (0,3,5),true,(110899/250000)⟩,
   ⟨areaIndex (0,2,3),true,(87247/200000)⟩, ⟨areaIndex (4,7,9),true,(5077/50000)⟩, ⟨areaIndex (3,6,8),true,(80043/500000)⟩,
   ⟨areaIndex (3,4,7),true,(128811/1000000)⟩, ⟨areaIndex (0,3,7),true,(119611/1000000)⟩, ⟨areaIndex (2,5,8),true,(201343/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[121, 117, 7],⟨areaIndex (2,4,9),true,(14377/50000)⟩⟩, .regular ⟨.polynomial 32,[113, 9, 21],⟨areaIndex (3,5,6),true,(175229/500000)⟩⟩,
   .regular ⟨.polynomial 33,[114, 19, 103],⟨areaIndex (3,5,9),true,(379373/1000000)⟩⟩, .regular ⟨.polynomial 55,[111, 110, 23],⟨areaIndex (4,5,6),true,(70843/250000)⟩⟩,
   .regular ⟨.polynomial 56,[112, 22, 105],⟨areaIndex (4,5,9),true,(167093/500000)⟩⟩, .regular ⟨.polynomial 57,[9],⟨areaIndex (0,2,5),true,(82639/250000)⟩⟩,
   .regular ⟨.polynomial 36,[38],⟨areaIndex (3,4,5),false,(1041/4000)⟩⟩, .regular ⟨.polynomial 37,[8],⟨areaIndex (2,4,5),false,(685189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[104, 116, 29, 152, 33, 129, 31],⟨areaIndex (2,7,8),true,(70953/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[103, 132, 141, 28, 21, 129, 124],⟨areaIndex (4,7,8),true,(54877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[99, 19, 131, 133, 16, 157],⟨areaIndex (0,2,7),true,(227191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[100, 20, 132, 134, 11, 35],⟨areaIndex (2,6,7),true,(29189/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(29189/250000)⟩, ⟨areaIndex (0,2,7),true,(227191/1000000)⟩, ⟨areaIndex (4,7,8),true,(54877/500000)⟩,
   ⟨areaIndex (2,7,8),true,(70953/500000)⟩, ⟨areaIndex (2,4,5),false,(685189/1000000)⟩, ⟨areaIndex (3,4,5),false,(1041/4000)⟩,
   ⟨areaIndex (0,2,5),true,(82639/250000)⟩, ⟨areaIndex (4,5,9),true,(167093/500000)⟩, ⟨areaIndex (4,5,6),true,(70843/250000)⟩,
   ⟨areaIndex (3,5,9),true,(379373/1000000)⟩, ⟨areaIndex (3,5,6),true,(175229/500000)⟩, ⟨areaIndex (2,4,9),true,(14377/50000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[101, 21, 133, 135, 4, 5],⟨areaIndex (4,5,7),false,(4377/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[102, 22, 134, 136, 132, 11, 9],⟨areaIndex (5,6,7),true,(96419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[6, 122, 25, 134, 100, 99],⟨areaIndex (2,8,9),false,(33619/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[101, 22, 132, 136, 9, 19, 18],⟨areaIndex (0,5,7),true,(23933/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 116, 133, 7, 17, 131, 130],⟨areaIndex (3,4,7),true,(131349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[56, 120, 30, 129, 22, 1],⟨areaIndex (0,5,8),true,(159521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[57, 121, 31, 130, 18, 137, 6],⟨areaIndex (2,6,8),true,(137819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[58, 122, 32, 131, 17, 5],⟨areaIndex (5,6,8),true,(104857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 123, 10, 128, 167, 14, 9],⟨areaIndex (0,2,8),true,(82169/250000)⟩⟩, .regular ⟨.polynomial 38,[12, 124],⟨areaIndex (2,3,5),true,(185439/250000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 32, 145],⟨areaIndex (0,2,3),true,(219901/500000)⟩⟩, .regular ⟨.polynomial 41,[39, 5, 135],⟨areaIndex (0,3,5),true,(458561/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(458561/1000000)⟩, ⟨areaIndex (0,2,3),true,(219901/500000)⟩, ⟨areaIndex (2,3,5),true,(185439/250000)⟩,
   ⟨areaIndex (0,2,8),true,(82169/250000)⟩, ⟨areaIndex (5,6,8),true,(104857/1000000)⟩, ⟨areaIndex (2,6,8),true,(137819/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(159521/1000000)⟩, ⟨areaIndex (3,4,7),true,(131349/1000000)⟩, ⟨areaIndex (0,5,7),true,(23933/62500)⟩,
   ⟨areaIndex (2,8,9),false,(33619/62500)⟩, ⟨areaIndex (5,6,7),true,(96419/500000)⟩, ⟨areaIndex (4,5,7),false,(4377/10000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 0,[8, 162, 126],⟨areaIndex (0,5,9),true,(17779/31250)⟩⟩, .regular ⟨.polynomial 4,[148, 146, 8],⟨areaIndex (2,3,4),true,(317349/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[149, 14, 137],⟨areaIndex (2,3,6),true,(75689/250000)⟩⟩, .regular ⟨.polynomial 43,[139, 35, 7],⟨areaIndex (3,5,6),true,(357943/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 149, 175, 151, 117],⟨areaIndex (0,2,7),true,(113993/500000)⟩⟩, .regular ⟨.polynomial 12,[3, 148, 2, 151, 76],⟨areaIndex (2,4,6),true,(56773/250000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 151, 153, 152, 119],⟨areaIndex (2,5,7),true,(295303/1000000)⟩⟩, .regular ⟨.polynomial 14,[4, 152, 154, 1, 120],⟨areaIndex (2,6,7),true,(118123/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 135, 16, 144, 71],⟨areaIndex (0,5,8),true,(162409/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 136, 145, 19, 72],⟨areaIndex (5,6,8),true,(53151/500000)⟩⟩,
   .regular ⟨.polynomial 47,[178, 135, 36, 142, 129],⟨areaIndex (4,8,9),true,(9743/62500)⟩⟩, .regular ⟨.polynomial 48,[9, 2, 151, 14, 13, 179, 27],⟨areaIndex (0,3,8),true,(220509/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(220509/1000000)⟩, ⟨areaIndex (4,8,9),true,(9743/62500)⟩, ⟨areaIndex (5,6,8),true,(53151/500000)⟩,
   ⟨areaIndex (0,5,8),true,(162409/1000000)⟩, ⟨areaIndex (2,6,7),true,(118123/1000000)⟩, ⟨areaIndex (2,5,7),true,(295303/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(56773/250000)⟩, ⟨areaIndex (0,2,7),true,(113993/500000)⟩, ⟨areaIndex (3,5,6),true,(357943/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(75689/250000)⟩, ⟨areaIndex (2,3,4),true,(317349/1000000)⟩, ⟨areaIndex (0,5,9),true,(17779/31250)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 18,[138, 183, 174, 158, 11, 157, 122],⟨areaIndex (0,5,7),true,(38671/100000)⟩⟩, .regular ⟨.polynomial 19,[137, 184, 39, 158, 175, 157, 123],⟨areaIndex (0,7,8),true,(139209/500000)⟩⟩,
   .regular ⟨.polynomial 58,[150, 37, 139, 12, 35, 158, 30],⟨areaIndex (3,8,9),true,(39417/200000)⟩⟩, .regular ⟨.polynomial 20,[139, 13, 0, 160, 149, 159, 125],⟨areaIndex (3,7,8),true,(32197/200000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 143, 161, 152, 163, 148, 119],⟨areaIndex (2,5,8),true,(202509/1000000)⟩⟩, .regular ⟨.polynomial 51,[192, 143, 173, 16, 84, 38, 132],⟨areaIndex (0,3,7),true,(61751/500000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 144, 163, 39, 165, 37, 127],⟨areaIndex (3,4,7),true,(65839/500000)⟩⟩, .regular ⟨.polynomial 23,[17, 9, 159, 24, 21, 150, 35],⟨areaIndex (3,6,8),true,(84309/500000)⟩⟩,
   .regular ⟨.polynomial 52,[18, 146, 160, 161, 166, 154, 91],⟨areaIndex (4,7,9),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 25,[16, 3, 168],⟨areaIndex (0,2,3),true,(55561/125000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 13, 158],⟨areaIndex (0,3,5),true,(237959/500000)⟩⟩, .regular ⟨.polynomial 53,[191, 14, 155],⟨areaIndex (0,4,5),true,(348409/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(348409/1000000)⟩, ⟨areaIndex (0,3,5),true,(237959/500000)⟩, ⟨areaIndex (0,2,3),true,(55561/125000)⟩,
   ⟨areaIndex (4,7,9),true,(101837/1000000)⟩, ⟨areaIndex (3,6,8),true,(84309/500000)⟩, ⟨areaIndex (3,4,7),true,(65839/500000)⟩,
   ⟨areaIndex (0,3,7),true,(61751/500000)⟩, ⟨areaIndex (2,5,8),true,(202509/1000000)⟩, ⟨areaIndex (3,7,8),true,(32197/200000)⟩,
   ⟨areaIndex (3,8,9),true,(39417/200000)⟩, ⟨areaIndex (0,7,8),true,(139209/500000)⟩, ⟨areaIndex (0,5,7),true,(38671/100000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[11, 186, 150],⟨areaIndex (0,5,9),true,(57271/100000)⟩⟩, .regular ⟨.polynomial 28,[11, 187, 149],⟨areaIndex (0,8,9),true,(232209/500000)⟩⟩,
   .regular ⟨.polynomial 30,[173, 171, 7],⟨areaIndex (2,3,4),true,(158839/500000)⟩⟩, .regular ⟨.polynomial 31,[174, 19, 162],⟨areaIndex (2,3,6),true,(304123/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[173, 169, 7],⟨areaIndex (2,4,9),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 32,[165, 9, 19],⟨areaIndex (3,5,6),true,(4599/12500)⟩⟩,
   .regular ⟨.polynomial 59,[166, 14, 157],⟨areaIndex (3,5,7),true,(69397/200000)⟩⟩, .regular ⟨.polynomial 33,[167, 16, 156],⟨areaIndex (3,5,9),true,(76617/200000)⟩⟩,
   .regular ⟨.polynomial 55,[164, 163, 22],⟨areaIndex (4,5,6),true,(146151/500000)⟩⟩, .regular ⟨.polynomial 56,[165, 22, 158],⟨areaIndex (4,5,9),true,(5342/15625)⟩⟩,
   .regular ⟨.polynomial 57,[10],⟨areaIndex (0,2,5),true,(348409/1000000)⟩⟩, .regular ⟨.polynomial 36,[37],⟨areaIndex (3,4,5),false,(64561/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(64561/250000)⟩, ⟨areaIndex (0,2,5),true,(348409/1000000)⟩, ⟨areaIndex (4,5,9),true,(5342/15625)⟩,
   ⟨areaIndex (4,5,6),true,(146151/500000)⟩, ⟨areaIndex (3,5,9),true,(76617/200000)⟩, ⟨areaIndex (3,5,7),true,(69397/200000)⟩,
   ⟨areaIndex (3,5,6),true,(4599/12500)⟩, ⟨areaIndex (2,4,9),true,(287837/1000000)⟩, ⟨areaIndex (2,3,6),true,(304123/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(158839/500000)⟩, ⟨areaIndex (0,8,9),true,(232209/500000)⟩, ⟨areaIndex (0,5,9),true,(57271/100000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 37,[9],⟨areaIndex (2,4,5),false,(341161/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[159, 184, 19, 32, 205, 181, 176],⟨areaIndex (4,7,8),true,(109943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[158, 170, 29, 206, 33, 183, 31],⟨areaIndex (2,7,8),true,(142613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[152, 20, 184, 186, 17, 210],⟨areaIndex (0,2,7),true,(22903/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[153, 21, 185, 187, 12, 34],⟨areaIndex (2,6,7),true,(118427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[154, 22, 186, 188, 4, 5],⟨areaIndex (4,5,7),false,(27229/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[155, 23, 187, 189, 185, 12, 9],⟨areaIndex (5,6,7),true,(99361/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[6, 175, 26, 187, 153, 152],⟨areaIndex (2,8,9),false,(536573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[154, 23, 185, 189, 9, 20, 19],⟨areaIndex (0,5,7),true,(199207/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 169, 186, 6, 18, 184, 183],⟨areaIndex (3,4,7),true,(131941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[109, 173, 30, 182, 23, 1],⟨areaIndex (0,5,8),true,(42187/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[110, 174, 31, 183, 19, 190, 6],⟨areaIndex (2,6,8),true,(69327/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(69327/500000)⟩, ⟨areaIndex (0,5,8),true,(42187/250000)⟩, ⟨areaIndex (3,4,7),true,(131941/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(199207/500000)⟩, ⟨areaIndex (2,8,9),false,(536573/1000000)⟩, ⟨areaIndex (5,6,7),true,(99361/500000)⟩,
   ⟨areaIndex (4,5,7),false,(27229/62500)⟩, ⟨areaIndex (2,6,7),true,(118427/1000000)⟩, ⟨areaIndex (0,2,7),true,(22903/100000)⟩,
   ⟨areaIndex (2,7,8),true,(142613/1000000)⟩, ⟨areaIndex (4,7,8),true,(109943/1000000)⟩, ⟨areaIndex (2,4,5),false,(341161/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[111, 175, 32, 184, 18, 5],⟨areaIndex (5,6,8),true,(109363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 176, 11, 181, 220, 14, 9],⟨areaIndex (0,2,8),true,(334683/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 177],⟨areaIndex (2,3,5),true,(742463/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 33, 198],⟨areaIndex (0,2,3),true,(111383/250000)⟩⟩,
   .regular ⟨.polynomial 41,[40, 5, 188],⟨areaIndex (0,3,5),true,(482257/1000000)⟩⟩, .regular ⟨.polynomial 0,[8, 215, 179],⟨areaIndex (0,5,9),true,(292207/500000)⟩⟩,
   .regular ⟨.polynomial 4,[201, 199, 8],⟨areaIndex (2,3,4),true,(317941/1000000)⟩⟩, .regular ⟨.polynomial 42,[202, 14, 190],⟨areaIndex (2,3,6),true,(304427/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[192, 36, 7],⟨areaIndex (3,5,6),true,(370981/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 202, 228, 204, 170],⟨areaIndex (0,2,7),true,(229263/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[3, 201, 2, 204, 129],⟨areaIndex (2,4,6),true,(114113/500000)⟩⟩, .regular ⟨.polynomial 13,[8, 204, 206, 205, 172],⟨areaIndex (2,5,7),true,(14773/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(14773/50000)⟩, ⟨areaIndex (2,4,6),true,(114113/500000)⟩, ⟨areaIndex (0,2,7),true,(229263/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(370981/1000000)⟩, ⟨areaIndex (2,3,6),true,(304427/1000000)⟩, ⟨areaIndex (2,3,4),true,(317941/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(292207/500000)⟩, ⟨areaIndex (0,3,5),true,(482257/1000000)⟩, ⟨areaIndex (0,2,3),true,(111383/250000)⟩,
   ⟨areaIndex (2,3,5),true,(742463/1000000)⟩, ⟨areaIndex (0,2,8),true,(334683/1000000)⟩, ⟨areaIndex (5,6,8),true,(109363/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 14,[4, 205, 207, 1, 173],⟨areaIndex (2,6,7),true,(29687/250000)⟩⟩, .regular ⟨.polynomial 44,[8, 188, 16, 197, 124],⟨areaIndex (0,5,8),true,(42493/250000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 189, 198, 19, 125],⟨areaIndex (5,6,8),true,(54977/500000)⟩⟩, .regular ⟨.polynomial 47,[231, 188, 37, 195, 182],⟨areaIndex (4,8,9),true,(31521/200000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 2, 204, 14, 13, 232, 27],⟨areaIndex (0,3,8),true,(45203/200000)⟩⟩, .regular ⟨.polynomial 19,[189, 236, 39, 210, 227, 209, 175],⟨areaIndex (0,7,8),true,(69943/250000)⟩⟩,
   .regular ⟨.polynomial 60,[35, 210, 193, 11, 202, 211, 29],⟨areaIndex (3,7,8),true,(161621/1000000)⟩⟩, .regular ⟨.polynomial 58,[203, 38, 192, 12, 35, 211, 30],⟨areaIndex (3,8,9),true,(49791/250000)⟩⟩,
   .regular ⟨.polynomial 51,[243, 194, 224, 14, 135, 36, 183],⟨areaIndex (0,3,7),true,(62757/500000)⟩⟩, .regular ⟨.polynomial 22,[14, 195, 214, 37, 216, 35, 178],⟨areaIndex (3,4,7),true,(133211/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 7, 210, 22, 19, 201, 33],⟨areaIndex (3,6,8),true,(17133/100000)⟩⟩, .regular ⟨.polynomial 52,[16, 197, 211, 212, 217, 205, 142],⟨areaIndex (4,7,9),true,(50949/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(50949/500000)⟩, ⟨areaIndex (3,6,8),true,(17133/100000)⟩, ⟨areaIndex (3,4,7),true,(133211/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(62757/500000)⟩, ⟨areaIndex (3,8,9),true,(49791/250000)⟩, ⟨areaIndex (3,7,8),true,(161621/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(69943/250000)⟩, ⟨areaIndex (0,3,8),true,(45203/200000)⟩, ⟨areaIndex (4,8,9),true,(31521/200000)⟩,
   ⟨areaIndex (5,6,8),true,(54977/500000)⟩, ⟨areaIndex (0,5,8),true,(42493/250000)⟩, ⟨areaIndex (2,6,7),true,(29687/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 25,[14, 3, 219],⟨areaIndex (0,2,3),true,(447777/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 11, 209],⟨areaIndex (0,3,5),true,(488987/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[242, 12, 206],⟨areaIndex (0,4,5),true,(88993/250000)⟩⟩, .regular ⟨.polynomial 28,[9, 237, 199],⟨areaIndex (0,8,9),true,(116443/250000)⟩⟩,
   .regular ⟨.polynomial 30,[223, 221, 6],⟨areaIndex (2,3,4),true,(319211/1000000)⟩⟩, .regular ⟨.polynomial 31,[224, 16, 212],⟨areaIndex (2,3,6),true,(76187/250000)⟩⟩,
   .regular ⟨.polynomial 54,[223, 219, 6],⟨areaIndex (2,4,9),true,(143949/500000)⟩⟩, .regular ⟨.polynomial 32,[215, 8, 16],⟨areaIndex (3,5,6),true,(93571/250000)⟩⟩,
   .regular ⟨.polynomial 59,[216, 13, 207],⟨areaIndex (3,5,7),true,(347621/1000000)⟩⟩, .regular ⟨.polynomial 33,[217, 13, 206],⟨areaIndex (3,5,9),true,(96291/250000)⟩⟩,
   .regular ⟨.polynomial 55,[214, 213, 19],⟨areaIndex (4,5,6),true,(147977/500000)⟩⟩, .regular ⟨.polynomial 56,[215, 19, 208],⟨areaIndex (4,5,9),true,(68721/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(68721/200000)⟩, ⟨areaIndex (4,5,6),true,(147977/500000)⟩, ⟨areaIndex (3,5,9),true,(96291/250000)⟩,
   ⟨areaIndex (3,5,7),true,(347621/1000000)⟩, ⟨areaIndex (3,5,6),true,(93571/250000)⟩, ⟨areaIndex (2,4,9),true,(143949/500000)⟩,
   ⟨areaIndex (2,3,6),true,(76187/250000)⟩, ⟨areaIndex (2,3,4),true,(319211/1000000)⟩, ⟨areaIndex (0,8,9),true,(116443/250000)⟩,
   ⟨areaIndex (0,4,5),true,(88993/250000)⟩, ⟨areaIndex (0,3,5),true,(488987/1000000)⟩, ⟨areaIndex (0,2,3),true,(447777/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 57,[9],⟨areaIndex (0,2,5),true,(88993/250000)⟩⟩, .regular ⟨.polynomial 36,[34],⟨areaIndex (3,4,5),false,(257537/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[9],⟨areaIndex (2,4,5),false,(680789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[209, 234, 18, 29, 255, 231, 226],⟨areaIndex (4,7,8),true,(110219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[208, 220, 26, 256, 30, 233, 28],⟨areaIndex (2,7,8),true,(17853/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[202, 19, 234, 236, 16, 260],⟨areaIndex (0,2,7),true,(57441/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[203, 20, 235, 237, 12, 31],⟨areaIndex (2,6,7),true,(5941/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[204, 21, 236, 238, 4, 5],⟨areaIndex (4,5,7),false,(434657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[205, 22, 237, 239, 235, 12, 9],⟨areaIndex (5,6,7),true,(100477/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[203, 21, 234, 238, 8, 18, 39],⟨areaIndex (0,5,7),true,(4069/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[157, 221, 27, 230, 20, 0],⟨areaIndex (0,5,8),true,(43227/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[158, 222, 28, 231, 17, 238, 4],⟨areaIndex (2,6,8),true,(138851/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(138851/1000000)⟩, ⟨areaIndex (0,5,8),true,(43227/250000)⟩, ⟨areaIndex (0,5,7),true,(4069/10000)⟩,
   ⟨areaIndex (5,6,7),true,(100477/500000)⟩, ⟨areaIndex (4,5,7),false,(434657/1000000)⟩, ⟨areaIndex (2,6,7),true,(5941/50000)⟩,
   ⟨areaIndex (0,2,7),true,(57441/250000)⟩, ⟨areaIndex (2,7,8),true,(17853/125000)⟩, ⟨areaIndex (4,7,8),true,(110219/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(680789/1000000)⟩, ⟨areaIndex (3,4,5),false,(257537/1000000)⟩, ⟨areaIndex (0,2,5),true,(88993/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[159, 223, 29, 232, 16, 3],⟨areaIndex (5,6,8),true,(55511/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 224, 9, 229, 268, 12, 7],⟨areaIndex (0,2,8),true,(10541/31250)⟩⟩,
   .regular ⟨.polynomial 38,[9, 225],⟨areaIndex (2,3,5),true,(371337/500000)⟩⟩, .regular ⟨.polynomial 39,[9, 30, 246],⟨areaIndex (0,2,3),true,(224139/500000)⟩⟩,
   .regular ⟨.polynomial 41,[35, 5, 236],⟨areaIndex (0,3,5),true,(491923/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 263, 227],⟨areaIndex (0,5,9),true,(5929/10000)⟩⟩,
   .regular ⟨.polynomial 42,[249, 11, 237],⟨areaIndex (2,3,6),true,(15241/50000)⟩⟩, .regular ⟨.polynomial 43,[239, 32, 6],⟨areaIndex (3,5,6),true,(46919/125000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 249, 275, 251, 217],⟨areaIndex (0,2,7),true,(1839/8000)⟩⟩, .regular ⟨.polynomial 12,[28, 248, 2, 251, 176],⟨areaIndex (2,4,6),true,(228609/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 251, 253, 252, 219],⟨areaIndex (2,5,7),true,(295507/1000000)⟩⟩, .regular ⟨.polynomial 14,[4, 252, 254, 1, 220],⟨areaIndex (2,6,7),true,(118921/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(118921/1000000)⟩, ⟨areaIndex (2,5,7),true,(295507/1000000)⟩, ⟨areaIndex (2,4,6),true,(228609/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(1839/8000)⟩, ⟨areaIndex (3,5,6),true,(46919/125000)⟩, ⟨areaIndex (2,3,6),true,(15241/50000)⟩,
   ⟨areaIndex (0,5,9),true,(5929/10000)⟩, ⟨areaIndex (0,3,5),true,(491923/1000000)⟩, ⟨areaIndex (0,2,3),true,(224139/500000)⟩,
   ⟨areaIndex (2,3,5),true,(371337/500000)⟩, ⟨areaIndex (0,2,8),true,(10541/31250)⟩, ⟨areaIndex (5,6,8),true,(55511/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 44,[7, 235, 14, 244, 171],⟨areaIndex (0,5,8),true,(6939/40000)⟩⟩, .regular ⟨.polynomial 45,[5, 236, 245, 16, 172],⟨areaIndex (5,6,8),true,(27807/250000)⟩⟩,
   .regular ⟨.polynomial 47,[278, 235, 34, 242, 229],⟨areaIndex (4,8,9),true,(39497/250000)⟩⟩, .regular ⟨.polynomial 48,[34, 2, 251, 13, 12, 279, 24],⟨areaIndex (0,3,8),true,(28609/125000)⟩⟩,
   .regular ⟨.polynomial 19,[236, 283, 36, 257, 274, 256, 222],⟨areaIndex (0,7,8),true,(140037/500000)⟩⟩, .regular ⟨.polynomial 60,[32, 257, 240, 36, 249, 258, 26],⟨areaIndex (3,7,8),true,(10147/62500)⟩⟩,
   .regular ⟨.polynomial 58,[250, 35, 239, 37, 32, 258, 27],⟨areaIndex (3,8,9),true,(200429/1000000)⟩⟩, .regular ⟨.polynomial 51,[290, 241, 271, 13, 182, 33, 230],⟨areaIndex (0,3,7),true,(126623/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[39, 242, 261, 34, 263, 32, 225],⟨areaIndex (3,4,7),true,(66929/500000)⟩⟩, .regular ⟨.polynomial 23,[40, 7, 257, 21, 18, 248, 30],⟨areaIndex (3,6,8),true,(86287/500000)⟩⟩,
   .regular ⟨.polynomial 52,[41, 244, 258, 259, 264, 252, 189],⟨areaIndex (4,7,9),true,(25507/250000)⟩⟩, .regular ⟨.polynomial 25,[14, 3, 266],⟨areaIndex (0,2,3),true,(224749/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(224749/500000)⟩, ⟨areaIndex (4,7,9),true,(25507/250000)⟩, ⟨areaIndex (3,6,8),true,(86287/500000)⟩,
   ⟨areaIndex (3,4,7),true,(66929/500000)⟩, ⟨areaIndex (0,3,7),true,(126623/1000000)⟩, ⟨areaIndex (3,8,9),true,(200429/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(10147/62500)⟩, ⟨areaIndex (0,7,8),true,(140037/500000)⟩, ⟨areaIndex (0,3,8),true,(28609/125000)⟩,
   ⟨areaIndex (4,8,9),true,(39497/250000)⟩, ⟨areaIndex (5,6,8),true,(27807/250000)⟩, ⟨areaIndex (0,5,8),true,(6939/40000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 26,[8, 11, 256],⟨areaIndex (0,3,5),true,(495347/1000000)⟩⟩, .regular ⟨.polynomial 53,[289, 12, 253],⟨areaIndex (0,4,5),true,(14379/40000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 284, 246],⟨areaIndex (0,8,9),true,(233037/500000)⟩⟩, .regular ⟨.polynomial 30,[270, 268, 6],⟨areaIndex (2,3,4),true,(159929/500000)⟩⟩,
   .regular ⟨.polynomial 31,[271, 16, 259],⟨areaIndex (2,3,6),true,(304921/1000000)⟩⟩, .regular ⟨.polynomial 54,[270, 266, 6],⟨areaIndex (2,4,9),true,(72007/250000)⟩⟩,
   .regular ⟨.polynomial 32,[262, 8, 16],⟨areaIndex (3,5,6),true,(188401/500000)⟩⟩, .regular ⟨.polynomial 59,[263, 13, 254],⟨areaIndex (3,5,7),true,(5443/15625)⟩⟩,
   .regular ⟨.polynomial 33,[264, 13, 253],⟨areaIndex (3,5,9),true,(386429/1000000)⟩⟩, .regular ⟨.polynomial 55,[261, 260, 19],⟨areaIndex (4,5,6),true,(74307/250000)⟩⟩,
   .regular ⟨.polynomial 56,[262, 19, 255],⟨areaIndex (4,5,9),true,(85997/250000)⟩⟩, .regular ⟨.polynomial 57,[9],⟨areaIndex (0,2,5),true,(14379/40000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(14379/40000)⟩, ⟨areaIndex (4,5,9),true,(85997/250000)⟩, ⟨areaIndex (4,5,6),true,(74307/250000)⟩,
   ⟨areaIndex (3,5,9),true,(386429/1000000)⟩, ⟨areaIndex (3,5,7),true,(5443/15625)⟩, ⟨areaIndex (3,5,6),true,(188401/500000)⟩,
   ⟨areaIndex (2,4,9),true,(72007/250000)⟩, ⟨areaIndex (2,3,6),true,(304921/1000000)⟩, ⟨areaIndex (2,3,4),true,(159929/500000)⟩,
   ⟨areaIndex (0,8,9),true,(233037/500000)⟩, ⟨areaIndex (0,4,5),true,(14379/40000)⟩, ⟨areaIndex (0,3,5),true,(495347/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 36,[33],⟨areaIndex (3,4,5),false,(128663/500000)⟩⟩, .regular ⟨.polynomial 37,[9],⟨areaIndex (2,4,5),false,(340071/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[256, 281, 18, 29, 302, 278, 273],⟨areaIndex (4,7,8),true,(110371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[255, 267, 26, 303, 30, 280, 28],⟨areaIndex (2,7,8),true,(142921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[249, 19, 281, 283, 16, 307],⟨areaIndex (0,2,7),true,(230147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[250, 20, 282, 284, 12, 31],⟨areaIndex (2,6,7),true,(3717/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[251, 21, 283, 285, 4, 5],⟨areaIndex (4,5,7),false,(434251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[252, 22, 284, 286, 282, 12, 9],⟨areaIndex (5,6,7),true,(1009/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[250, 21, 281, 285, 8, 18, 38],⟨areaIndex (0,5,7),true,(205757/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[204, 268, 27, 277, 20, 0],⟨areaIndex (0,5,8),true,(87513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[205, 269, 28, 278, 17, 285, 4],⟨areaIndex (2,6,8),true,(34727/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[206, 270, 29, 279, 16, 3],⟨areaIndex (5,6,8),true,(111671/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(111671/1000000)⟩, ⟨areaIndex (2,6,8),true,(34727/250000)⟩, ⟨areaIndex (0,5,8),true,(87513/500000)⟩,
   ⟨areaIndex (0,5,7),true,(205757/500000)⟩, ⟨areaIndex (5,6,7),true,(1009/5000)⟩, ⟨areaIndex (4,5,7),false,(434251/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(3717/31250)⟩, ⟨areaIndex (0,2,7),true,(230147/1000000)⟩, ⟨areaIndex (2,7,8),true,(142921/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(110371/1000000)⟩, ⟨areaIndex (2,4,5),false,(340071/500000)⟩, ⟨areaIndex (3,4,5),false,(128663/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 271, 9, 276, 315, 12, 7],⟨areaIndex (0,2,8),true,(338551/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 272],⟨areaIndex (2,3,5),true,(742771/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 30, 293],⟨areaIndex (0,2,3),true,(44977/100000)⟩⟩, .regular ⟨.polynomial 41,[35, 5, 283],⟨areaIndex (0,3,5),true,(248449/500000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 310, 274],⟨areaIndex (0,5,9),true,(298757/500000)⟩⟩, .regular ⟨.polynomial 42,[296, 11, 284],⟨areaIndex (2,3,6),true,(19059/62500)⟩⟩,
   .regular ⟨.polynomial 43,[286, 32, 6],⟨areaIndex (3,5,6),true,(75449/200000)⟩⟩, .regular ⟨.polynomial 10,[4, 296, 322, 298, 264],⟨areaIndex (0,2,7),true,(3597/15625)⟩⟩,
   .regular ⟨.polynomial 12,[28, 295, 2, 298, 223],⟨areaIndex (2,4,6),true,(45751/200000)⟩⟩, .regular ⟨.polynomial 13,[7, 298, 300, 299, 266],⟨areaIndex (2,5,7),true,(295529/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 299, 301, 1, 267],⟨areaIndex (2,6,7),true,(118981/1000000)⟩⟩, .regular ⟨.polynomial 44,[7, 282, 14, 291, 218],⟨areaIndex (0,5,8),true,(87663/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(87663/500000)⟩, ⟨areaIndex (2,6,7),true,(118981/1000000)⟩, ⟨areaIndex (2,5,7),true,(295529/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(45751/200000)⟩, ⟨areaIndex (0,2,7),true,(3597/15625)⟩, ⟨areaIndex (3,5,6),true,(75449/200000)⟩,
   ⟨areaIndex (2,3,6),true,(19059/62500)⟩, ⟨areaIndex (0,5,9),true,(298757/500000)⟩, ⟨areaIndex (0,3,5),true,(248449/500000)⟩,
   ⟨areaIndex (0,2,3),true,(44977/100000)⟩, ⟨areaIndex (2,3,5),true,(742771/1000000)⟩, ⟨areaIndex (0,2,8),true,(338551/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 45,[5, 283, 292, 16, 219],⟨areaIndex (5,6,8),true,(111757/1000000)⟩⟩, .regular ⟨.polynomial 47,[325, 282, 34, 289, 276],⟨areaIndex (4,8,9),true,(158073/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[34, 2, 298, 13, 12, 326, 24],⟨areaIndex (0,3,8),true,(57577/250000)⟩⟩, .regular ⟨.polynomial 19,[283, 330, 36, 304, 321, 303, 269],⟨areaIndex (0,7,8),true,(280141/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[32, 304, 287, 36, 296, 305, 26],⟨areaIndex (3,7,8),true,(81409/500000)⟩⟩, .regular ⟨.polynomial 58,[297, 35, 286, 37, 32, 305, 27],⟨areaIndex (3,8,9),true,(25139/125000)⟩⟩,
   .regular ⟨.polynomial 51,[337, 288, 318, 13, 229, 33, 277],⟨areaIndex (0,3,7),true,(127243/1000000)⟩⟩, .regular ⟨.polynomial 22,[39, 289, 308, 34, 310, 32, 272],⟨areaIndex (3,4,7),true,(134151/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[40, 7, 304, 21, 18, 295, 30],⟨areaIndex (3,6,8),true,(86557/500000)⟩⟩, .regular ⟨.polynomial 52,[41, 291, 305, 306, 311, 299, 236],⟨areaIndex (4,7,9),true,(20419/200000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 3, 313],⟨areaIndex (0,2,3),true,(450451/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 11, 303],⟨areaIndex (0,3,5),true,(249317/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(249317/500000)⟩, ⟨areaIndex (0,2,3),true,(450451/1000000)⟩, ⟨areaIndex (4,7,9),true,(20419/200000)⟩,
   ⟨areaIndex (3,6,8),true,(86557/500000)⟩, ⟨areaIndex (3,4,7),true,(134151/1000000)⟩, ⟨areaIndex (0,3,7),true,(127243/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(25139/125000)⟩, ⟨areaIndex (3,7,8),true,(81409/500000)⟩, ⟨areaIndex (0,7,8),true,(280141/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(57577/250000)⟩, ⟨areaIndex (4,8,9),true,(158073/1000000)⟩, ⟨areaIndex (5,6,8),true,(111757/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 53,[336, 12, 300],⟨areaIndex (0,4,5),true,(180663/500000)⟩⟩, .regular ⟨.polynomial 28,[9, 331, 293],⟨areaIndex (0,8,9),true,(466141/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[317, 315, 6],⟨areaIndex (2,3,4),true,(320151/1000000)⟩⟩, .regular ⟨.polynomial 31,[318, 16, 306],⟨areaIndex (2,3,6),true,(304981/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[317, 313, 6],⟨areaIndex (2,4,9),true,(57619/200000)⟩⟩, .regular ⟨.polynomial 32,[309, 8, 16],⟨areaIndex (3,5,6),true,(377871/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[310, 13, 301],⟨areaIndex (3,5,7),true,(174409/500000)⟩⟩, .regular ⟨.polynomial 33,[311, 13, 300],⟨areaIndex (3,5,9),true,(48389/125000)⟩⟩,
   .regular ⟨.polynomial 55,[308, 307, 19],⟨areaIndex (4,5,6),true,(297757/1000000)⟩⟩, .regular ⟨.polynomial 56,[309, 19, 302],⟨areaIndex (4,5,9),true,(344073/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[9],⟨areaIndex (0,2,5),true,(180663/500000)⟩⟩, .regular ⟨.polynomial 36,[33],⟨areaIndex (3,4,5),false,(257229/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(257229/1000000)⟩, ⟨areaIndex (0,2,5),true,(180663/500000)⟩, ⟨areaIndex (4,5,9),true,(344073/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(297757/1000000)⟩, ⟨areaIndex (3,5,9),true,(48389/125000)⟩, ⟨areaIndex (3,5,7),true,(174409/500000)⟩,
   ⟨areaIndex (3,5,6),true,(377871/1000000)⟩, ⟨areaIndex (2,4,9),true,(57619/200000)⟩, ⟨areaIndex (2,3,6),true,(304981/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(320151/1000000)⟩, ⟨areaIndex (0,8,9),true,(466141/1000000)⟩, ⟨areaIndex (0,4,5),true,(180663/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 37,[9],⟨areaIndex (2,4,5),false,(679849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[303, 328, 18, 29, 349, 325, 320],⟨areaIndex (4,7,8),true,(13807/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[302, 314, 26, 350, 30, 327, 28],⟨areaIndex (2,7,8),true,(71487/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[296, 19, 328, 330, 16, 354],⟨areaIndex (0,2,7),true,(5759/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[297, 20, 329, 331, 12, 31],⟨areaIndex (2,6,7),true,(118989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[298, 21, 330, 332, 4, 5],⟨areaIndex (4,5,7),false,(434067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[299, 22, 331, 333, 329, 12, 9],⟨areaIndex (5,6,7),true,(50539/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[297, 21, 328, 332, 8, 18, 38],⟨areaIndex (0,5,7),true,(413981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[251, 315, 27, 324, 20, 0],⟨areaIndex (0,5,8),true,(176137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[252, 316, 28, 325, 17, 332, 4],⟨areaIndex (2,6,8),true,(8683/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[253, 317, 29, 326, 16, 3],⟨areaIndex (5,6,8),true,(55973/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 318, 9, 323, 362, 12, 7],⟨areaIndex (0,2,8),true,(339207/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(339207/1000000)⟩, ⟨areaIndex (5,6,8),true,(55973/500000)⟩, ⟨areaIndex (2,6,8),true,(8683/62500)⟩,
   ⟨areaIndex (0,5,8),true,(176137/1000000)⟩, ⟨areaIndex (0,5,7),true,(413981/1000000)⟩, ⟨areaIndex (5,6,7),true,(50539/250000)⟩,
   ⟨areaIndex (4,5,7),false,(434067/1000000)⟩, ⟨areaIndex (2,6,7),true,(118989/1000000)⟩, ⟨areaIndex (0,2,7),true,(5759/25000)⟩,
   ⟨areaIndex (2,7,8),true,(71487/500000)⟩, ⟨areaIndex (4,7,8),true,(13807/125000)⟩, ⟨areaIndex (2,4,5),false,(679849/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 38,[9, 319],⟨areaIndex (2,3,5),true,(92853/125000)⟩⟩, .regular ⟨.polynomial 39,[9, 30, 340],⟨areaIndex (0,2,3),true,(450603/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[35, 5, 330],⟨areaIndex (0,3,5),true,(99889/200000)⟩⟩, .regular ⟨.polynomial 0,[7, 357, 321],⟨areaIndex (0,5,9),true,(599981/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[343, 11, 331],⟨areaIndex (2,3,6),true,(304989/1000000)⟩⟩, .regular ⟨.polynomial 43,[333, 32, 6],⟨areaIndex (3,5,6),true,(18903/50000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 343, 369, 345, 311],⟨areaIndex (0,2,7),true,(115197/500000)⟩⟩, .regular ⟨.polynomial 12,[28, 342, 2, 345, 270],⟨areaIndex (2,4,6),true,(114407/500000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 345, 347, 346, 313],⟨areaIndex (2,5,7),true,(295541/1000000)⟩⟩, .regular ⟨.polynomial 14,[4, 346, 348, 1, 314],⟨areaIndex (2,6,7),true,(29751/250000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 329, 14, 338, 265],⟨areaIndex (0,5,8),true,(176293/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 330, 339, 16, 266],⟨areaIndex (5,6,8),true,(111983/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(111983/1000000)⟩, ⟨areaIndex (0,5,8),true,(176293/1000000)⟩, ⟨areaIndex (2,6,7),true,(29751/250000)⟩,
   ⟨areaIndex (2,5,7),true,(295541/1000000)⟩, ⟨areaIndex (2,4,6),true,(114407/500000)⟩, ⟨areaIndex (0,2,7),true,(115197/500000)⟩,
   ⟨areaIndex (3,5,6),true,(18903/50000)⟩, ⟨areaIndex (2,3,6),true,(304989/1000000)⟩, ⟨areaIndex (0,5,9),true,(599981/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(99889/200000)⟩, ⟨areaIndex (0,2,3),true,(450603/1000000)⟩, ⟨areaIndex (2,3,5),true,(92853/125000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 47,[372, 329, 34, 336, 323],⟨areaIndex (4,8,9),true,(39523/250000)⟩⟩, .regular ⟨.polynomial 48,[34, 2, 345, 13, 12, 373, 24],⟨areaIndex (0,3,8),true,(46207/200000)⟩⟩,
   .regular ⟨.polynomial 19,[330, 377, 36, 351, 368, 350, 316],⟨areaIndex (0,7,8),true,(70039/250000)⟩⟩, .regular ⟨.polynomial 60,[32, 351, 334, 36, 343, 352, 26],⟨areaIndex (3,7,8),true,(163071/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[344, 35, 333, 37, 32, 352, 27],⟨areaIndex (3,8,9),true,(12591/62500)⟩⟩, .regular ⟨.polynomial 51,[384, 335, 365, 13, 276, 33, 324],⟨areaIndex (0,3,7),true,(15947/125000)⟩⟩,
   .regular ⟨.polynomial 22,[39, 336, 355, 34, 357, 32, 319],⟨areaIndex (3,4,7),true,(134287/1000000)⟩⟩, .regular ⟨.polynomial 23,[40, 7, 351, 21, 18, 342, 30],⟨areaIndex (3,6,8),true,(173353/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[41, 338, 352, 353, 358, 346, 283],⟨areaIndex (4,7,9),true,(817/8000)⟩⟩, .regular ⟨.polynomial 25,[14, 3, 360],⟨areaIndex (0,2,3),true,(45097/100000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 11, 350],⟨areaIndex (0,3,5),true,(62541/125000)⟩⟩, .regular ⟨.polynomial 53,[383, 12, 347],⟨areaIndex (0,4,5),true,(362293/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(362293/1000000)⟩, ⟨areaIndex (0,3,5),true,(62541/125000)⟩, ⟨areaIndex (0,2,3),true,(45097/100000)⟩,
   ⟨areaIndex (4,7,9),true,(817/8000)⟩, ⟨areaIndex (3,6,8),true,(173353/1000000)⟩, ⟨areaIndex (3,4,7),true,(134287/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(15947/125000)⟩, ⟨areaIndex (3,8,9),true,(12591/62500)⟩, ⟨areaIndex (3,7,8),true,(163071/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(70039/250000)⟩, ⟨areaIndex (0,3,8),true,(46207/200000)⟩, ⟨areaIndex (4,8,9),true,(39523/250000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 28,[9, 378, 340],⟨areaIndex (0,8,9),true,(116539/250000)⟩⟩, .regular ⟨.polynomial 30,[364, 362, 6],⟨areaIndex (2,3,4),true,(320287/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[365, 16, 353],⟨areaIndex (2,3,6),true,(76251/250000)⟩⟩, .regular ⟨.polynomial 54,[364, 360, 6],⟨areaIndex (2,4,9),true,(461/1600)⟩⟩,
   .regular ⟨.polynomial 32,[356, 8, 16],⟨areaIndex (3,5,6),true,(11823/31250)⟩⟩, .regular ⟨.polynomial 59,[357, 13, 348],⟨areaIndex (3,5,7),true,(349071/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[358, 13, 347],⟨areaIndex (3,5,9),true,(6054/15625)⟩⟩, .regular ⟨.polynomial 55,[355, 354, 19],⟨areaIndex (4,5,6),true,(297983/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[356, 19, 349],⟨areaIndex (4,5,9),true,(86023/250000)⟩⟩, .regular ⟨.polynomial 57,[9],⟨areaIndex (0,2,5),true,(362293/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[33],⟨areaIndex (3,4,5),false,(32147/125000)⟩⟩, .regular ⟨.polynomial 37,[9],⟨areaIndex (2,4,5),false,(679713/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(679713/1000000)⟩, ⟨areaIndex (3,4,5),false,(32147/125000)⟩, ⟨areaIndex (0,2,5),true,(362293/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(86023/250000)⟩, ⟨areaIndex (4,5,6),true,(297983/1000000)⟩, ⟨areaIndex (3,5,9),true,(6054/15625)⟩,
   ⟨areaIndex (3,5,7),true,(349071/1000000)⟩, ⟨areaIndex (3,5,6),true,(11823/31250)⟩, ⟨areaIndex (2,4,9),true,(461/1600)⟩,
   ⟨areaIndex (2,3,6),true,(76251/250000)⟩, ⟨areaIndex (2,3,4),true,(320287/1000000)⟩, ⟨areaIndex (0,8,9),true,(116539/250000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[350, 375, 18, 29, 396, 372, 367],⟨areaIndex (4,7,8),true,(110501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[349, 361, 26, 397, 30, 374, 28],⟨areaIndex (2,7,8),true,(143003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[343, 19, 375, 377, 16, 401],⟨areaIndex (0,2,7),true,(57619/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[344, 20, 376, 378, 12, 31],⟨areaIndex (2,6,7),true,(3719/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[345, 21, 377, 379, 4, 5],⟨areaIndex (4,5,7),false,(21699/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[346, 22, 378, 380, 376, 12, 9],⟨areaIndex (5,6,7),true,(20231/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[344, 21, 375, 379, 8, 18, 38],⟨areaIndex (0,5,7),true,(207641/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[298, 362, 27, 371, 20, 0],⟨areaIndex (0,5,8),true,(35343/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[299, 363, 28, 372, 17, 379, 4],⟨areaIndex (2,6,8),true,(138937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[300, 364, 29, 373, 16, 3],⟨areaIndex (5,6,8),true,(56033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 365, 9, 370, 409, 12, 7],⟨areaIndex (0,2,8),true,(6791/20000)⟩⟩, .regular ⟨.polynomial 38,[9, 366],⟨areaIndex (2,3,5),true,(742853/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(742853/1000000)⟩, ⟨areaIndex (0,2,8),true,(6791/20000)⟩, ⟨areaIndex (5,6,8),true,(56033/500000)⟩,
   ⟨areaIndex (2,6,8),true,(138937/1000000)⟩, ⟨areaIndex (0,5,8),true,(35343/200000)⟩, ⟨areaIndex (0,5,7),true,(207641/500000)⟩,
   ⟨areaIndex (5,6,7),true,(20231/100000)⟩, ⟨areaIndex (4,5,7),false,(21699/50000)⟩, ⟨areaIndex (2,6,7),true,(3719/31250)⟩,
   ⟨areaIndex (0,2,7),true,(57619/250000)⟩, ⟨areaIndex (2,7,8),true,(143003/1000000)⟩, ⟨areaIndex (4,7,8),true,(110501/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 39,[9, 30, 387],⟨areaIndex (0,2,3),true,(112763/250000)⟩⟩, .regular ⟨.polynomial 41,[35, 5, 377],⟨areaIndex (0,3,5),true,(2003/4000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 404, 368],⟨areaIndex (0,5,9),true,(300641/500000)⟩⟩, .regular ⟨.polynomial 42,[390, 11, 378],⟨areaIndex (2,3,6),true,(19063/62500)⟩⟩,
   .regular ⟨.polynomial 43,[380, 32, 6],⟨areaIndex (3,5,6),true,(378419/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 390, 416, 392, 358],⟨areaIndex (0,2,7),true,(115247/500000)⟩⟩,
   .regular ⟨.polynomial 12,[28, 389, 2, 392, 317],⟨areaIndex (2,4,6),true,(5721/25000)⟩⟩, .regular ⟨.polynomial 13,[7, 392, 394, 393, 360],⟨areaIndex (2,5,7),true,(295547/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 393, 395, 1, 361],⟨areaIndex (2,6,7),true,(59507/500000)⟩⟩, .regular ⟨.polynomial 44,[7, 376, 14, 385, 312],⟨areaIndex (0,5,8),true,(44199/250000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 377, 386, 16, 313],⟨areaIndex (5,6,8),true,(56041/500000)⟩⟩, .regular ⟨.polynomial 47,[419, 376, 34, 383, 370],⟨areaIndex (4,8,9),true,(9881/62500)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(9881/62500)⟩, ⟨areaIndex (5,6,8),true,(56041/500000)⟩, ⟨areaIndex (0,5,8),true,(44199/250000)⟩,
   ⟨areaIndex (2,6,7),true,(59507/500000)⟩, ⟨areaIndex (2,5,7),true,(295547/1000000)⟩, ⟨areaIndex (2,4,6),true,(5721/25000)⟩,
   ⟨areaIndex (0,2,7),true,(115247/500000)⟩, ⟨areaIndex (3,5,6),true,(378419/1000000)⟩, ⟨areaIndex (2,3,6),true,(19063/62500)⟩,
   ⟨areaIndex (0,5,9),true,(300641/500000)⟩, ⟨areaIndex (0,3,5),true,(2003/4000)⟩, ⟨areaIndex (0,2,3),true,(112763/250000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 48,[34, 2, 392, 13, 12, 420, 24],⟨areaIndex (0,3,8),true,(57851/250000)⟩⟩, .regular ⟨.polynomial 19,[377, 424, 36, 398, 415, 397, 363],⟨areaIndex (0,7,8),true,(280159/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[32, 398, 381, 36, 390, 399, 26],⟨areaIndex (3,7,8),true,(163199/1000000)⟩⟩, .regular ⟨.polynomial 58,[391, 35, 380, 37, 32, 399, 27],⟨areaIndex (3,8,9),true,(1613/8000)⟩⟩,
   .regular ⟨.polynomial 51,[431, 382, 412, 13, 323, 33, 371],⟨areaIndex (0,3,7),true,(511/4000)⟩⟩, .regular ⟨.polynomial 22,[39, 383, 402, 34, 404, 32, 366],⟨areaIndex (3,4,7),true,(134351/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[40, 7, 398, 21, 18, 389, 30],⟨areaIndex (3,6,8),true,(86731/500000)⟩⟩, .regular ⟨.polynomial 52,[41, 385, 399, 400, 405, 393, 330],⟨areaIndex (4,7,9),true,(102139/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 3, 407],⟨areaIndex (0,2,3),true,(112811/250000)⟩⟩, .regular ⟨.polynomial 26,[8, 11, 397],⟨areaIndex (0,3,5),true,(1253/2500)⟩⟩,
   .regular ⟨.polynomial 53,[430, 12, 394],⟨areaIndex (0,4,5),true,(90699/250000)⟩⟩, .regular ⟨.polynomial 28,[9, 425, 387],⟨areaIndex (0,8,9),true,(466159/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(466159/1000000)⟩, ⟨areaIndex (0,4,5),true,(90699/250000)⟩, ⟨areaIndex (0,3,5),true,(1253/2500)⟩,
   ⟨areaIndex (0,2,3),true,(112811/250000)⟩, ⟨areaIndex (4,7,9),true,(102139/1000000)⟩, ⟨areaIndex (3,6,8),true,(86731/500000)⟩,
   ⟨areaIndex (3,4,7),true,(134351/1000000)⟩, ⟨areaIndex (0,3,7),true,(511/4000)⟩, ⟨areaIndex (3,8,9),true,(1613/8000)⟩,
   ⟨areaIndex (3,7,8),true,(163199/1000000)⟩, ⟨areaIndex (0,7,8),true,(280159/1000000)⟩, ⟨areaIndex (0,3,8),true,(57851/250000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 30,[411, 409, 6],⟨areaIndex (2,3,4),true,(320351/1000000)⟩⟩, .regular ⟨.polynomial 31,[412, 16, 400],⟨areaIndex (2,3,6),true,(152507/500000)⟩⟩,
   .regular ⟨.polynomial 54,[411, 407, 6],⟨areaIndex (2,4,9),true,(288139/1000000)⟩⟩, .regular ⟨.polynomial 32,[403, 8, 16],⟨areaIndex (3,5,6),true,(23659/62500)⟩⟩,
   .regular ⟨.polynomial 59,[404, 13, 395],⟨areaIndex (3,5,7),true,(349199/1000000)⟩⟩, .regular ⟨.polynomial 33,[405, 13, 394],⟨areaIndex (3,5,9),true,(3101/8000)⟩⟩,
   .regular ⟨.polynomial 55,[402, 401, 19],⟨areaIndex (4,5,6),true,(149041/500000)⟩⟩, .regular ⟨.polynomial 56,[403, 19, 396],⟨areaIndex (4,5,9),true,(10753/31250)⟩⟩,
   .regular ⟨.polynomial 57,[9],⟨areaIndex (0,2,5),true,(90699/250000)⟩⟩, .regular ⟨.polynomial 37,[8],⟨areaIndex (2,4,5),false,(679649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[394, 406, 24, 442, 28, 419, 26],⟨areaIndex (2,7,8),true,(71509/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[388, 17, 420, 422, 14, 446],⟨areaIndex (0,2,7),true,(230537/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(230537/1000000)⟩, ⟨areaIndex (2,7,8),true,(71509/500000)⟩, ⟨areaIndex (2,4,5),false,(679649/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(90699/250000)⟩, ⟨areaIndex (4,5,9),true,(10753/31250)⟩, ⟨areaIndex (4,5,6),true,(149041/500000)⟩,
   ⟨areaIndex (3,5,9),true,(3101/8000)⟩, ⟨areaIndex (3,5,7),true,(349199/1000000)⟩, ⟨areaIndex (3,5,6),true,(23659/62500)⟩,
   ⟨areaIndex (2,4,9),true,(288139/1000000)⟩, ⟨areaIndex (2,3,6),true,(152507/500000)⟩, ⟨areaIndex (2,3,4),true,(320351/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[389, 18, 421, 423, 10, 29],⟨areaIndex (2,6,7),true,(14877/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[390, 19, 422, 424, 420, 9, 6],⟨areaIndex (5,6,7),true,(202379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[388, 18, 419, 423, 5, 15, 35],⟨areaIndex (0,5,7),true,(415963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[342, 406, 24, 415, 17, 0],⟨areaIndex (0,5,8),true,(35403/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[343, 407, 25, 416, 14, 423, 3],⟨areaIndex (2,6,8),true,(6947/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[344, 408, 26, 417, 13, 3],⟨areaIndex (5,6,8),true,(112119/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 409],⟨areaIndex (2,3,5),true,(185717/250000)⟩⟩, .regular ⟨.polynomial 39,[7, 26, 430],⟨areaIndex (0,2,3),true,(451287/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[31, 4, 420],⟨areaIndex (0,3,5),true,(501419/1000000)⟩⟩, .regular ⟨.polynomial 0,[6, 447, 411],⟨areaIndex (0,5,9),true,(601963/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[433, 9, 421],⟨areaIndex (2,3,6),true,(38127/125000)⟩⟩, .regular ⟨.polynomial 43,[423, 28, 5],⟨areaIndex (3,5,6),true,(378581/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(378581/1000000)⟩, ⟨areaIndex (2,3,6),true,(38127/125000)⟩, ⟨areaIndex (0,5,9),true,(601963/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(501419/1000000)⟩, ⟨areaIndex (0,2,3),true,(451287/1000000)⟩, ⟨areaIndex (2,3,5),true,(185717/250000)⟩,
   ⟨areaIndex (5,6,8),true,(112119/1000000)⟩, ⟨areaIndex (2,6,8),true,(6947/50000)⟩, ⟨areaIndex (0,5,8),true,(35403/200000)⟩,
   ⟨areaIndex (0,5,7),true,(415963/1000000)⟩, ⟨areaIndex (5,6,7),true,(202379/1000000)⟩, ⟨areaIndex (2,6,7),true,(14877/125000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 10,[4, 433, 459, 435, 401],⟨areaIndex (0,2,7),true,(115273/500000)⟩⟩, .regular ⟨.polynomial 12,[24, 432, 2, 435, 360],⟨areaIndex (2,4,6),true,(57213/250000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 435, 437, 436, 403],⟨areaIndex (2,5,7),true,(295551/1000000)⟩⟩, .regular ⟨.polynomial 14,[4, 436, 438, 1, 404],⟨areaIndex (2,6,7),true,(119019/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 419, 13, 428, 355],⟨areaIndex (0,5,8),true,(177057/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 420, 429, 15, 356],⟨areaIndex (5,6,8),true,(56063/500000)⟩⟩,
   .regular ⟨.polynomial 47,[462, 419, 30, 426, 413],⟨areaIndex (4,8,9),true,(158097/1000000)⟩⟩, .regular ⟨.polynomial 60,[26, 439, 422, 30, 431, 440, 21],⟨areaIndex (3,7,8),true,(81631/500000)⟩⟩,
   .regular ⟨.polynomial 58,[432, 29, 421, 31, 26, 440, 22],⟨areaIndex (3,8,9),true,(100853/500000)⟩⟩, .regular ⟨.polynomial 22,[32, 423, 442, 27, 444, 25, 406],⟨areaIndex (3,4,7),true,(134381/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[33, 4, 438, 17, 15, 429, 24],⟨areaIndex (3,6,8),true,(21689/125000)⟩⟩, .regular ⟨.polynomial 52,[34, 425, 439, 440, 445, 433, 370],⟨areaIndex (4,7,9),true,(20429/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(20429/200000)⟩, ⟨areaIndex (3,6,8),true,(21689/125000)⟩, ⟨areaIndex (3,4,7),true,(134381/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(100853/500000)⟩, ⟨areaIndex (3,7,8),true,(81631/500000)⟩, ⟨areaIndex (4,8,9),true,(158097/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(56063/500000)⟩, ⟨areaIndex (0,5,8),true,(177057/1000000)⟩, ⟨areaIndex (2,6,7),true,(119019/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(295551/1000000)⟩, ⟨areaIndex (2,4,6),true,(57213/250000)⟩, ⟨areaIndex (0,2,7),true,(115273/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 53,[468, 7, 432],⟨areaIndex (0,4,5),true,(363057/1000000)⟩⟩, .regular ⟨.polynomial 30,[448, 446, 3],⟨areaIndex (2,3,4),true,(320381/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[449, 10, 437],⟨areaIndex (2,3,6),true,(305019/1000000)⟩⟩, .regular ⟨.polynomial 54,[448, 444, 3],⟨areaIndex (2,4,9),true,(57629/200000)⟩⟩,
   .regular ⟨.polynomial 32,[440, 5, 10],⟨areaIndex (3,5,6),true,(189319/500000)⟩⟩, .regular ⟨.polynomial 59,[441, 9, 432],⟨areaIndex (3,5,7),true,(174631/500000)⟩⟩,
   .regular ⟨.polynomial 33,[442, 9, 431],⟨areaIndex (3,5,9),true,(193853/500000)⟩⟩, .regular ⟨.polynomial 55,[439, 438, 13],⟨areaIndex (4,5,6),true,(149063/500000)⟩⟩,
   .regular ⟨.polynomial 56,[440, 13, 433],⟨areaIndex (4,5,9),true,(344097/1000000)⟩⟩, .regular ⟨.polynomial 57,[8],⟨areaIndex (0,2,5),true,(363057/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8],⟨areaIndex (2,4,5),false,(679619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[431, 443, 18, 479, 22, 456, 20],⟨areaIndex (2,7,8),true,(143027/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(143027/1000000)⟩, ⟨areaIndex (2,4,5),false,(679619/1000000)⟩, ⟨areaIndex (0,2,5),true,(363057/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(344097/1000000)⟩, ⟨areaIndex (4,5,6),true,(149063/500000)⟩, ⟨areaIndex (3,5,9),true,(193853/500000)⟩,
   ⟨areaIndex (3,5,7),true,(174631/500000)⟩, ⟨areaIndex (3,5,6),true,(189319/500000)⟩, ⟨areaIndex (2,4,9),true,(57629/200000)⟩,
   ⟨areaIndex (2,3,6),true,(305019/1000000)⟩, ⟨areaIndex (2,3,4),true,(320381/1000000)⟩, ⟨areaIndex (0,4,5),true,(363057/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[425, 14, 457, 459, 9, 22],⟨areaIndex (2,6,7),true,(5951/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[426, 15, 458, 460, 456, 8, 5],⟨areaIndex (5,6,7),true,(202409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[424, 14, 455, 459, 4, 13, 28],⟨areaIndex (0,5,7),true,(208159/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[378, 442, 19, 451, 10, 1],⟨areaIndex (5,6,8),true,(112143/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 443],⟨areaIndex (2,3,5),true,(742877/1000000)⟩⟩, .regular ⟨.polynomial 0,[2, 479, 443],⟨areaIndex (0,5,9),true,(301159/500000)⟩⟩,
   .regular ⟨.polynomial 42,[465, 5, 453],⟨areaIndex (2,3,6),true,(15251/50000)⟩⟩, .regular ⟨.polynomial 43,[455, 20, 3],⟨areaIndex (3,5,6),true,(75731/200000)⟩⟩,
   .regular ⟨.polynomial 12,[18, 463, 1, 466, 391],⟨areaIndex (2,4,6),true,(114429/500000)⟩⟩, .regular ⟨.polynomial 14,[2, 466, 468, 0, 434],⟨areaIndex (2,6,7),true,(119021/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[2, 449, 458, 8, 385],⟨areaIndex (5,6,8),true,(112147/1000000)⟩⟩, .regular ⟨.polynomial 60,[17, 467, 450, 21, 459, 468, 12],⟨areaIndex (3,7,8),true,(163293/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(163293/1000000)⟩, ⟨areaIndex (5,6,8),true,(112147/1000000)⟩, ⟨areaIndex (2,6,7),true,(119021/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(114429/500000)⟩, ⟨areaIndex (3,5,6),true,(75731/200000)⟩, ⟨areaIndex (2,3,6),true,(15251/50000)⟩,
   ⟨areaIndex (0,5,9),true,(301159/500000)⟩, ⟨areaIndex (2,3,5),true,(742877/1000000)⟩, ⟨areaIndex (5,6,8),true,(112143/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(208159/500000)⟩, ⟨areaIndex (5,6,7),true,(202409/1000000)⟩, ⟨areaIndex (2,6,7),true,(5951/50000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 58,[460, 20, 449, 22, 17, 468, 13],⟨areaIndex (3,8,9),true,(12609/62500)⟩⟩, .regular ⟨.polynomial 22,[23, 451, 470, 18, 472, 16, 434],⟨areaIndex (3,4,7),true,(26879/200000)⟩⟩,
   .regular ⟨.polynomial 52,[24, 452, 466, 467, 472, 460, 397],⟨areaIndex (4,7,9),true,(25537/250000)⟩⟩, .regular ⟨.polynomial 30,[474, 472, 1],⟨areaIndex (2,3,4),true,(64079/200000)⟩⟩,
   .regular ⟨.polynomial 31,[475, 6, 463],⟨areaIndex (2,3,6),true,(305021/1000000)⟩⟩, .regular ⟨.polynomial 54,[474, 470, 2],⟨areaIndex (2,4,9),true,(72037/250000)⟩⟩,
   .regular ⟨.polynomial 33,[466, 5, 455],⟨areaIndex (3,5,9),true,(12117/31250)⟩⟩, .regular ⟨.polynomial 55,[463, 462, 8],⟨areaIndex (4,5,6),true,(298147/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[15],⟨areaIndex (3,4,5),false,(257123/1000000)⟩⟩, .regular ⟨.polynomial 37,[5],⟨areaIndex (2,4,5),false,(135921/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[447, 8, 479, 481, 0, 1],⟨areaIndex (4,5,7),false,(433909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[398, 462, 11, 471, 7, 1, 480],⟨areaIndex (2,4,8),false,(21093/62500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(21093/62500)⟩, ⟨areaIndex (4,5,7),false,(433909/1000000)⟩, ⟨areaIndex (2,4,5),false,(135921/200000)⟩,
   ⟨areaIndex (3,4,5),false,(257123/1000000)⟩, ⟨areaIndex (4,5,6),true,(298147/1000000)⟩, ⟨areaIndex (3,5,9),true,(12117/31250)⟩,
   ⟨areaIndex (2,4,9),true,(72037/250000)⟩, ⟨areaIndex (2,3,6),true,(305021/1000000)⟩, ⟨areaIndex (2,3,4),true,(64079/200000)⟩,
   ⟨areaIndex (4,7,9),true,(25537/250000)⟩, ⟨areaIndex (3,4,7),true,(26879/200000)⟩, ⟨areaIndex (3,8,9),true,(12609/62500)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(301159/500000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(305021/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(135921/200000)⟩, ⟨areaIndex (2,4,6),true,(114429/500000)⟩, ⟨areaIndex (2,4,8),false,(21093/62500)⟩,
   ⟨areaIndex (2,4,9),true,(72037/250000)⟩, ⟨areaIndex (3,5,9),true,(12117/31250)⟩, ⟨areaIndex (4,5,6),true,(298147/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(433909/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhpStage0
