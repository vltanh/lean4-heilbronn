module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmmpmpmLHpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((123711/1000000),(397529/1000000)), ((849/8000),(201211/500000)), ((582843/1000000),(428921/500000)), ((606353/1000000),(907/1000)), ((1165687/2000000),(143121/200000)), ((363091/500000),(1)), ((34307/250000),(15219/25000)), ((28377/200000),(583243/1000000)), ((675843/1000000),(842773/1000000)), ((256031/1000000),(558057/1000000)), ((6141/25000),(750337/2000000)), ((670331/1000000),(870041/1000000)), ((54439/62500),(1)), ((123711/1000000),(53101/100000))]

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
   Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false, Bracket.fact (0,3,6) false,
   Bracket.fact (1,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) false,
   Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,9) true, Bracket.fact (0,6,8) true, Bracket.fact (5,6,8) true,
   Bracket.fact (2,6,8) false, Bracket.fact (6,8,9) false, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(542001858467/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(72665246143/100000000000)⟩, ⟨areaIndex (2,4,9),false,(834313876289/2000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(945795601/1000000000)⟩, ⟨areaIndex (2,3,4),false,(834313393647/2000000000000)⟩, ⟨areaIndex (1,5,8),false,(2891012809/8000000000)⟩,
   ⟨areaIndex (1,2,3),false,(681807319/1000000000)⟩, ⟨areaIndex (0,4,5),false,(125415357969/200000000000)⟩, ⟨areaIndex (0,2,4),false,(840245718493/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(417287310791/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(269698295699/2000000000000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(415349670331/2000000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(582843363091/1000000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(380520626419/2000000000000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(568271469/1600000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(222117829479/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(47578201009/200000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(1165686123711/2000000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (542001858467/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (72665246143/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (834313876289/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (834313393647/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (2891012809/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (681807319/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (125415357969/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (840245718493/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (417287310791/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[10, 13]), ((1),[10]), ((1),[4, 13]), ((1),[11, 12]), ((-1),[4, 11]), ((-1),[12])] (269698295699/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (415349670331/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (582843363091/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[8, 11]), ((1),[1, 11]), ((1),[9, 10]), ((-1),[1, 9])] (380520626419/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (568271469/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (222117829479/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (47578201009/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (1165686123711/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,8,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (4,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,6,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 4 0 5 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 3 7 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 5 9 2 3 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 6 8 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 9 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,5,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,5,8,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (2,3,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,6,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,6,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (2,3,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,3,6) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,8,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (4,5,6) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨5,2,3,4,6⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨5,3,6,7,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 0 8 2 3 4 5

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 3 5 2 4 8 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 5 8 0 1 3 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 6 8 2 3 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (0,3,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,4,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (4,5,6,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (4,5,8,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (0,3,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,5,6) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (3,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 4 3 5 8 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 2 4 3 5 7 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (3,5,7,9)

def clause50 : Clause := [(relation50.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[46, 43, 12],⟨areaIndex (0,5,9),true,(408117/1000000)⟩⟩, .regular ⟨.polynomial 1,[37, 36, 11],⟨areaIndex (1,8,9),true,(18813/50000)⟩⟩,
   .regular ⟨.polynomial 2,[19, 17, 13],⟨areaIndex (4,5,9),true,(320849/1000000)⟩⟩, .regular ⟨.polynomial 3,[56, 32, 55, 34, 7],⟨areaIndex (0,2,7),true,(17791/62500)⟩⟩,
   .regular ⟨.polynomial 4,[38, 31, 36, 34, 7],⟨areaIndex (2,4,6),true,(99683/500000)⟩⟩, .regular ⟨.polynomial 5,[38, 34, 36, 35, 9],⟨areaIndex (2,5,7),true,(17791/62500)⟩⟩,
   .regular ⟨.polynomial 6,[38, 35, 37, 1, 10],⟨areaIndex (2,6,7),true,(21329/200000)⟩⟩, .regular ⟨.polynomial 7,[62, 38, 60, 47, 13],⟨areaIndex (0,3,7),true,(132719/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 19, 45, 29, 13],⟨areaIndex (3,5,9),true,(893/2500)⟩⟩, .regular ⟨.polynomial 9,[48, 20, 7, 30, 14],⟨areaIndex (3,8,9),true,(23529/125000)⟩⟩,
   .regular ⟨.polynomial 10,[22, 62, 53, 40, 9, 39, 12],⟨areaIndex (0,5,7),true,(17543/50000)⟩⟩, .regular ⟨.polynomial 11,[21, 45, 1, 40, 30, 39, 13],⟨areaIndex (3,7,8),true,(75231/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(75231/500000)⟩, ⟨areaIndex (0,5,7),true,(17543/50000)⟩, ⟨areaIndex (3,8,9),true,(23529/125000)⟩,
   ⟨areaIndex (3,5,9),true,(893/2500)⟩, ⟨areaIndex (0,3,7),true,(132719/1000000)⟩, ⟨areaIndex (2,6,7),true,(21329/200000)⟩,
   ⟨areaIndex (2,5,7),true,(17791/62500)⟩, ⟨areaIndex (2,4,6),true,(99683/500000)⟩, ⟨areaIndex (0,2,7),true,(17791/62500)⟩,
   ⟨areaIndex (4,5,9),true,(320849/1000000)⟩, ⟨areaIndex (1,8,9),true,(18813/50000)⟩, ⟨areaIndex (0,5,9),true,(408117/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 24, 41, 3, 43, 9, 13],⟨areaIndex (3,4,7),true,(122487/1000000)⟩⟩, .regular ⟨.polynomial 13,[66, 29, 47, 57, 62, 39, 21],⟨areaIndex (3,6,8),true,(134023/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[48, 26, 38, 39, 44, 33, 17],⟨areaIndex (4,7,9),true,(93889/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 58, 27],⟨areaIndex (0,5,9),true,(26843/50000)⟩⟩,
   .regular ⟨.polynomial 16,[21, 53, 27],⟨areaIndex (1,8,9),true,(425623/1000000)⟩⟩, .regular ⟨.polynomial 17,[48, 46, 4],⟨areaIndex (2,3,4),true,(308487/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[49, 11, 38],⟨areaIndex (2,3,6),true,(58529/200000)⟩⟩, .regular ⟨.polynomial 19,[48, 44, 4],⟨areaIndex (2,4,9),true,(279889/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[41, 6, 34],⟨areaIndex (3,5,6),true,(320023/1000000)⟩⟩, .regular ⟨.polynomial 21,[42, 9, 34],⟨areaIndex (3,5,7),true,(168231/500000)⟩⟩,
   .regular ⟨.polynomial 22,[43, 12, 33],⟨areaIndex (3,5,9),true,(46779/125000)⟩⟩, .regular ⟨.polynomial 23,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(46779/125000)⟩, ⟨areaIndex (3,5,7),true,(168231/500000)⟩,
   ⟨areaIndex (3,5,6),true,(320023/1000000)⟩, ⟨areaIndex (2,4,9),true,(279889/1000000)⟩, ⟨areaIndex (2,3,6),true,(58529/200000)⟩,
   ⟨areaIndex (2,3,4),true,(308487/1000000)⟩, ⟨areaIndex (1,8,9),true,(425623/1000000)⟩, ⟨areaIndex (0,5,9),true,(26843/50000)⟩,
   ⟨areaIndex (4,7,9),true,(93889/1000000)⟩, ⟨areaIndex (3,6,8),true,(134023/1000000)⟩, ⟨areaIndex (3,4,7),true,(122487/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[6],⟨areaIndex (2,4,5),false,(691513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[34, 6, 73, 75, 72, 53, 48],⟨areaIndex (4,6,8),true,(52889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[33, 43, 71, 73, 22, 55, 20],⟨areaIndex (2,7,8),true,(149847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[34, 44, 72, 74, 19, 14, 5],⟨areaIndex (3,7,8),true,(77869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[32, 15, 57, 59, 9, 23],⟨areaIndex (2,6,7),true,(109687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[33, 16, 58, 60, 5, 53],⟨areaIndex (3,5,7),false,(240929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[34, 17, 59, 61, 57, 9, 48],⟨areaIndex (5,6,7),true,(92539/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 9, 25, 62, 87, 86, 85],⟨areaIndex (0,1,7),true,(75687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[32, 42, 57, 5, 14, 55, 54],⟨areaIndex (3,4,7),true,(64987/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 46, 5, 54, 86, 84, 29],⟨areaIndex (0,2,8),true,(360187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[4, 47, 6, 55, 16, 9, 63],⟨areaIndex (2,4,8),false,(347097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[5, 48, 7, 56, 16, 62, 6],⟨areaIndex (2,6,8),true,(4211/31250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(4211/31250)⟩, ⟨areaIndex (2,4,8),false,(347097/1000000)⟩, ⟨areaIndex (0,2,8),true,(360187/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(64987/500000)⟩, ⟨areaIndex (0,1,7),true,(75687/500000)⟩, ⟨areaIndex (5,6,7),true,(92539/500000)⟩,
   ⟨areaIndex (3,5,7),false,(240929/500000)⟩, ⟨areaIndex (2,6,7),true,(109687/1000000)⟩, ⟨areaIndex (3,7,8),true,(77869/500000)⟩,
   ⟨areaIndex (2,7,8),true,(149847/1000000)⟩, ⟨areaIndex (4,6,8),true,(52889/500000)⟩, ⟨areaIndex (2,4,5),false,(691513/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[6, 49, 8, 57, 15, 5],⟨areaIndex (5,6,8),true,(19497/200000)⟩⟩, .regular ⟨.polynomial 25,[10, 50],⟨areaIndex (2,3,5),true,(749697/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[69, 67, 5],⟨areaIndex (2,3,4),true,(157987/500000)⟩⟩, .regular ⟨.polynomial 27,[70, 10, 59],⟨areaIndex (2,3,6),true,(295687/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 65, 50],⟨areaIndex (2,8,9),true,(335847/1000000)⟩⟩, .regular ⟨.polynomial 29,[58, 15, 4],⟨areaIndex (4,5,6),true,(296263/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 69, 2, 72, 18],⟨areaIndex (2,4,6),true,(27801/125000)⟩⟩, .regular ⟨.polynomial 5,[5, 72, 74, 73, 47],⟨areaIndex (2,5,7),true,(297073/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 73, 75, 1, 48],⟨areaIndex (2,6,7),true,(57751/500000)⟩⟩, .regular ⟨.polynomial 30,[7, 3, 72, 69, 20],⟨areaIndex (3,5,6),true,(333697/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 59, 2, 67, 16],⟨areaIndex (2,5,8),true,(202029/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 60, 68, 16, 17],⟨areaIndex (5,6,8),true,(801/8000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(801/8000)⟩, ⟨areaIndex (2,5,8),true,(202029/1000000)⟩, ⟨areaIndex (3,5,6),true,(333697/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(57751/500000)⟩, ⟨areaIndex (2,5,7),true,(297073/1000000)⟩, ⟨areaIndex (2,4,6),true,(27801/125000)⟩,
   ⟨areaIndex (4,5,6),true,(296263/1000000)⟩, ⟨areaIndex (2,8,9),true,(335847/1000000)⟩, ⟨areaIndex (2,3,6),true,(295687/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(157987/500000)⟩, ⟨areaIndex (2,3,5),true,(749697/1000000)⟩, ⟨areaIndex (5,6,8),true,(19497/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[14, 65, 95, 1, 13],⟨areaIndex (0,5,8),true,(75319/500000)⟩⟩, .regular ⟨.polynomial 9,[88, 60, 32, 70, 54],⟨areaIndex (3,8,9),true,(25117/125000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 1, 74, 16, 12, 97, 25],⟨areaIndex (0,3,8),true,(13631/62500)⟩⟩, .regular ⟨.polynomial 10,[63, 103, 94, 81, 35, 80, 53],⟨areaIndex (0,5,7),true,(379561/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[62, 13, 2, 81, 71, 80, 54],⟨areaIndex (3,7,8),true,(161537/1000000)⟩⟩, .regular ⟨.polynomial 35,[81, 30, 12, 77, 33, 74, 29],⟨areaIndex (4,8,9),true,(74411/500000)⟩⟩,
   .regular ⟨.polynomial 36,[109, 67, 94, 5, 22, 75, 59],⟨areaIndex (0,3,7),true,(149523/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 7, 79, 19, 17, 29, 30],⟨areaIndex (3,6,8),true,(3571/20000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 68, 80, 81, 86, 75, 32],⟨areaIndex (4,7,9),true,(1589/15625)⟩⟩, .regular ⟨.polynomial 38,[6, 8, 78],⟨areaIndex (0,3,5),true,(230867/500000)⟩⟩,
   .regular ⟨.polynomial 39,[105, 9, 75],⟨areaIndex (0,4,5),true,(168319/500000)⟩⟩, .regular ⟨.polynomial 15,[7, 102, 71],⟨areaIndex (0,5,9),true,(565561/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(565561/1000000)⟩, ⟨areaIndex (0,4,5),true,(168319/500000)⟩, ⟨areaIndex (0,3,5),true,(230867/500000)⟩,
   ⟨areaIndex (4,7,9),true,(1589/15625)⟩, ⟨areaIndex (3,6,8),true,(3571/20000)⟩, ⟨areaIndex (0,3,7),true,(149523/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(74411/500000)⟩, ⟨areaIndex (3,7,8),true,(161537/1000000)⟩, ⟨areaIndex (0,5,7),true,(379561/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(13631/62500)⟩, ⟨areaIndex (3,8,9),true,(25117/125000)⟩, ⟨areaIndex (0,5,8),true,(75319/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 18,[91, 15, 80],⟨areaIndex (2,3,6),true,(150751/500000)⟩⟩, .regular ⟨.polynomial 20,[82, 5, 13],⟨areaIndex (3,5,6),true,(14867/40000)⟩⟩,
   .regular ⟨.polynomial 21,[83, 9, 75],⟨areaIndex (3,5,7),true,(347537/1000000)⟩⟩, .regular ⟨.polynomial 22,[84, 13, 74],⟨areaIndex (3,5,9),true,(48367/125000)⟩⟩,
   .regular ⟨.polynomial 40,[81, 38, 16],⟨areaIndex (4,5,6),true,(298903/1000000)⟩⟩, .regular ⟨.polynomial 41,[82, 11, 76],⟨areaIndex (4,5,9),true,(167411/500000)⟩⟩,
   .regular ⟨.polynomial 42,[7],⟨areaIndex (0,2,5),true,(168319/500000)⟩⟩, .regular ⟨.polynomial 24,[28],⟨areaIndex (2,4,5),false,(342013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[75, 85, 19, 115, 64, 97, 24],⟨areaIndex (2,7,8),true,(151689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[76, 86, 20, 116, 14, 36, 6],⟨areaIndex (3,7,8),true,(165139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[74, 37, 99, 101, 9, 27],⟨areaIndex (2,6,7),true,(116799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[75, 38, 100, 102, 98, 9, 6],⟨areaIndex (5,6,7),true,(20103/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(20103/100000)⟩, ⟨areaIndex (2,6,7),true,(116799/1000000)⟩, ⟨areaIndex (3,7,8),true,(165139/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(151689/1000000)⟩, ⟨areaIndex (2,4,5),false,(342013/500000)⟩, ⟨areaIndex (0,2,5),true,(168319/500000)⟩,
   ⟨areaIndex (4,5,9),true,(167411/500000)⟩, ⟨areaIndex (4,5,6),true,(298903/1000000)⟩, ⟨areaIndex (3,5,9),true,(48367/125000)⟩,
   ⟨areaIndex (3,5,7),true,(347537/1000000)⟩, ⟨areaIndex (3,5,6),true,(14867/40000)⟩, ⟨areaIndex (2,3,6),true,(150751/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[48, 9, 28, 103, 128, 127, 126],⟨areaIndex (0,1,7),true,(153921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[5, 90, 26, 101, 75, 74],⟨areaIndex (2,8,9),false,(536447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[76, 17, 99, 103, 7, 15, 14],⟨areaIndex (0,5,7),true,(387673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 85, 100, 6, 36, 98, 97],⟨areaIndex (3,4,7),true,(26331/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[46, 89, 6, 97, 129, 9, 72],⟨areaIndex (0,2,8),true,(15259/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[47, 90, 7, 98, 19, 2],⟨areaIndex (0,5,8),true,(81969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[48, 91, 8, 99, 17, 105, 7],⟨areaIndex (2,6,8),true,(68917/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[49, 92, 9, 100, 17, 7],⟨areaIndex (5,6,8),true,(110533/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 93],⟨areaIndex (2,3,5),true,(751539/1000000)⟩⟩, .regular ⟨.polynomial 43,[30, 3, 102],⟨areaIndex (0,3,5),true,(237517/500000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 125, 94],⟨areaIndex (0,5,9),true,(573673/1000000)⟩⟩, .regular ⟨.polynomial 26,[114, 112, 7],⟨areaIndex (2,3,4),true,(63531/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(63531/200000)⟩, ⟨areaIndex (0,5,9),true,(573673/1000000)⟩, ⟨areaIndex (0,3,5),true,(237517/500000)⟩,
   ⟨areaIndex (2,3,5),true,(751539/1000000)⟩, ⟨areaIndex (5,6,8),true,(110533/1000000)⟩, ⟨areaIndex (2,6,8),true,(68917/500000)⟩,
   ⟨areaIndex (0,5,8),true,(81969/500000)⟩, ⟨areaIndex (0,2,8),true,(15259/40000)⟩, ⟨areaIndex (3,4,7),true,(26331/200000)⟩,
   ⟨areaIndex (0,5,7),true,(387673/1000000)⟩, ⟨areaIndex (2,8,9),false,(536447/1000000)⟩, ⟨areaIndex (0,1,7),true,(153921/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[115, 13, 104],⟨areaIndex (2,3,6),true,(302799/1000000)⟩⟩, .regular ⟨.polynomial 44,[106, 29, 5],⟨areaIndex (3,5,6),true,(382083/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[107, 16, 99],⟨areaIndex (3,5,7),true,(351139/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 114, 2, 117, 63],⟨areaIndex (2,4,6),true,(227151/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 117, 119, 118, 92],⟨areaIndex (2,5,7),true,(74371/250000)⟩⟩, .regular ⟨.polynomial 6,[4, 118, 120, 1, 93],⟨areaIndex (2,6,7),true,(23629/200000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 103, 15, 111, 60],⟨areaIndex (0,5,8),true,(20813/125000)⟩⟩, .regular ⟨.polynomial 32,[5, 104, 112, 19, 61],⟨areaIndex (5,6,8),true,(56271/500000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 1, 116, 15, 11, 139, 24],⟨areaIndex (0,3,8),true,(231367/1000000)⟩⟩, .regular ⟨.polynomial 10,[105, 145, 136, 123, 10, 122, 95],⟨areaIndex (0,5,7),true,(48471/125000)⟩⟩,
   .regular ⟨.polynomial 36,[149, 107, 134, 3, 21, 115, 99],⟨areaIndex (0,3,7),true,(154261/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 107, 124, 31, 126, 29, 96],⟨areaIndex (3,4,7),true,(33257/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(33257/250000)⟩, ⟨areaIndex (0,3,7),true,(154261/1000000)⟩, ⟨areaIndex (0,5,7),true,(48471/125000)⟩,
   ⟨areaIndex (0,3,8),true,(231367/1000000)⟩, ⟨areaIndex (5,6,8),true,(56271/500000)⟩, ⟨areaIndex (0,5,8),true,(20813/125000)⟩,
   ⟨areaIndex (2,6,7),true,(23629/200000)⟩, ⟨areaIndex (2,5,7),true,(74371/250000)⟩, ⟨areaIndex (2,4,6),true,(227151/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(351139/1000000)⟩, ⟨areaIndex (3,5,6),true,(382083/1000000)⟩, ⟨areaIndex (2,3,6),true,(302799/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 37,[12, 4, 120, 17, 15, 70, 28],⟨areaIndex (3,6,8),true,(187221/1000000)⟩⟩, .regular ⟨.polynomial 14,[13, 109, 121, 122, 127, 116, 73],⟨areaIndex (4,7,9),true,(101869/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 7, 119],⟨areaIndex (0,3,5),true,(490871/1000000)⟩⟩, .regular ⟨.polynomial 39,[146, 8, 116],⟨areaIndex (0,4,5),true,(44063/125000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 143, 112],⟨areaIndex (0,5,9),true,(71721/125000)⟩⟩, .regular ⟨.polynomial 17,[132, 130, 5],⟨areaIndex (2,3,4),true,(79757/250000)⟩⟩,
   .regular ⟨.polynomial 18,[133, 12, 122],⟨areaIndex (2,3,6),true,(60829/200000)⟩⟩, .regular ⟨.polynomial 20,[124, 6, 11],⟨areaIndex (3,5,6),true,(392763/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[121, 78, 12],⟨areaIndex (4,5,6),true,(7783/25000)⟩⟩, .regular ⟨.polynomial 42,[5],⟨areaIndex (0,2,5),true,(44063/125000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(170243/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[114, 124, 16, 154, 103, 136, 18],⟨areaIndex (2,7,8),true,(607/4000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(607/4000)⟩, ⟨areaIndex (2,4,5),false,(170243/250000)⟩, ⟨areaIndex (0,2,5),true,(44063/125000)⟩,
   ⟨areaIndex (4,5,6),true,(7783/25000)⟩, ⟨areaIndex (3,5,6),true,(392763/1000000)⟩, ⟨areaIndex (2,3,6),true,(60829/200000)⟩,
   ⟨areaIndex (2,3,4),true,(79757/250000)⟩, ⟨areaIndex (0,5,9),true,(71721/125000)⟩, ⟨areaIndex (0,4,5),true,(44063/125000)⟩,
   ⟨areaIndex (0,3,5),true,(490871/1000000)⟩, ⟨areaIndex (4,7,9),true,(101869/1000000)⟩, ⟨areaIndex (3,6,8),true,(187221/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[115, 125, 17, 155, 13, 12, 21],⟨areaIndex (3,7,8),true,(42131/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[113, 13, 138, 140, 6, 21],⟨areaIndex (2,6,7),true,(23689/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[114, 14, 139, 141, 137, 6, 5],⟨areaIndex (5,6,7),true,(417/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[87, 24, 22, 142, 167, 166, 165],⟨areaIndex (0,1,7),true,(30801/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[88, 25, 23, 143, 10, 136],⟨areaIndex (3,4,7),true,(26609/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[115, 15, 138, 142, 7, 13, 12],⟨areaIndex (0,5,7),true,(50229/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[84, 127, 5, 135, 167, 8, 110],⟨areaIndex (0,2,8),true,(387389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[85, 128, 6, 136, 16, 1],⟨areaIndex (0,5,8),true,(86147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[86, 129, 7, 137, 13, 143, 6],⟨areaIndex (2,6,8),true,(69331/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[87, 130, 8, 138, 13, 6],⟨areaIndex (5,6,8),true,(23209/200000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 131],⟨areaIndex (2,3,5),true,(1879/2500)⟩⟩, .regular ⟨.polynomial 43,[26, 3, 140],⟨areaIndex (0,3,5),true,(496661/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(496661/1000000)⟩, ⟨areaIndex (2,3,5),true,(1879/2500)⟩, ⟨areaIndex (5,6,8),true,(23209/200000)⟩,
   ⟨areaIndex (2,6,8),true,(69331/500000)⟩, ⟨areaIndex (0,5,8),true,(86147/500000)⟩, ⟨areaIndex (0,2,8),true,(387389/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(50229/125000)⟩, ⟨areaIndex (3,4,7),true,(26609/200000)⟩, ⟨areaIndex (0,1,7),true,(30801/200000)⟩,
   ⟨areaIndex (5,6,7),true,(417/2000)⟩, ⟨areaIndex (2,6,7),true,(23689/200000)⟩, ⟨areaIndex (3,7,8),true,(42131/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 0,[6, 163, 132],⟨areaIndex (0,5,9),true,(73479/125000)⟩⟩, .regular ⟨.polynomial 26,[152, 150, 8],⟨areaIndex (2,3,4),true,(63809/200000)⟩⟩,
   .regular ⟨.polynomial 27,[153, 12, 142],⟨areaIndex (2,3,6),true,(60889/200000)⟩⟩, .regular ⟨.polynomial 44,[144, 26, 5],⟨areaIndex (3,5,6),true,(198133/500000)⟩⟩,
   .regular ⟨.polynomial 45,[145, 15, 137],⟨areaIndex (3,5,7),true,(88631/250000)⟩⟩, .regular ⟨.polynomial 4,[3, 152, 2, 155, 101],⟨areaIndex (2,4,6),true,(228351/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 155, 157, 156, 130],⟨areaIndex (2,5,7),true,(297497/1000000)⟩⟩, .regular ⟨.polynomial 6,[4, 156, 158, 1, 131],⟨areaIndex (2,6,7),true,(5939/50000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 3, 159, 152, 104],⟨areaIndex (3,4,7),true,(67121/500000)⟩⟩, .regular ⟨.polynomial 46,[9, 142, 15, 150, 99],⟨areaIndex (0,5,8),true,(173411/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 143, 151, 19, 100],⟨areaIndex (5,6,8),true,(116721/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 1, 155, 16, 12, 178, 24],⟨areaIndex (0,3,8),true,(59199/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(59199/250000)⟩, ⟨areaIndex (5,6,8),true,(116721/1000000)⟩, ⟨areaIndex (0,5,8),true,(173411/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(67121/500000)⟩, ⟨areaIndex (2,6,7),true,(5939/50000)⟩, ⟨areaIndex (2,5,7),true,(297497/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(228351/1000000)⟩, ⟨areaIndex (3,5,7),true,(88631/250000)⟩, ⟨areaIndex (3,5,6),true,(198133/500000)⟩,
   ⟨areaIndex (2,3,6),true,(60889/200000)⟩, ⟨areaIndex (2,3,4),true,(63809/200000)⟩, ⟨areaIndex (0,5,9),true,(73479/125000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 36,[187, 145, 172, 2, 20, 153, 137],⟨areaIndex (0,3,7),true,(7803/50000)⟩⟩, .regular ⟨.polynomial 37,[11, 2, 157, 16, 14, 107, 26],⟨areaIndex (3,6,8),true,(190371/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 146, 158, 159, 164, 153, 110],⟨areaIndex (4,7,9),true,(102011/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 5, 156],⟨areaIndex (0,3,5),true,(503207/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[183, 6, 153],⟨areaIndex (0,4,5),true,(359411/1000000)⟩⟩, .regular ⟨.polynomial 17,[168, 166, 8],⟨areaIndex (2,3,4),true,(160121/500000)⟩⟩,
   .regular ⟨.polynomial 18,[169, 10, 158],⟨areaIndex (2,3,6),true,(15239/50000)⟩⟩, .regular ⟨.polynomial 19,[168, 164, 4],⟨areaIndex (2,4,9),true,(288011/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[161, 6, 9],⟨areaIndex (3,5,6),true,(100023/250000)⟩⟩, .regular ⟨.polynomial 40,[158, 115, 10],⟨areaIndex (4,5,6),true,(315499/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[5],⟨areaIndex (0,2,5),true,(359411/1000000)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (2,4,5),false,(339879/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(339879/500000)⟩, ⟨areaIndex (0,2,5),true,(359411/1000000)⟩, ⟨areaIndex (4,5,6),true,(315499/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(100023/250000)⟩, ⟨areaIndex (2,4,9),true,(288011/1000000)⟩, ⟨areaIndex (2,3,6),true,(15239/50000)⟩,
   ⟨areaIndex (2,3,4),true,(160121/500000)⟩, ⟨areaIndex (0,4,5),true,(359411/1000000)⟩, ⟨areaIndex (0,3,5),true,(503207/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(102011/1000000)⟩, ⟨areaIndex (3,6,8),true,(190371/1000000)⟩, ⟨areaIndex (0,3,7),true,(7803/50000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[151, 161, 14, 191, 140, 173, 17],⟨areaIndex (2,7,8),true,(18969/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[152, 162, 15, 192, 12, 16, 20],⟨areaIndex (3,7,8),true,(170147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[150, 17, 175, 177, 7, 20],⟨areaIndex (2,6,7),true,(23771/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[151, 18, 176, 178, 174, 6, 5],⟨areaIndex (5,6,7),true,(42213/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[124, 23, 21, 179, 204, 203, 202],⟨areaIndex (0,1,7),true,(19251/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[125, 24, 22, 180, 11, 173],⟨areaIndex (3,4,7),true,(13471/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[152, 15, 175, 179, 7, 13, 29],⟨areaIndex (0,5,7),true,(205167/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[121, 164, 5, 172, 204, 8, 147],⟨areaIndex (0,2,8),true,(390057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[122, 165, 6, 173, 16, 1],⟨areaIndex (0,5,8),true,(44079/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[123, 166, 7, 174, 14, 180, 6],⟨areaIndex (2,6,8),true,(8679/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[124, 167, 8, 175, 13, 6],⟨areaIndex (5,6,8),true,(23591/200000)⟩⟩, .regular ⟨.polynomial 25,[10, 168],⟨areaIndex (2,3,5),true,(375801/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(375801/500000)⟩, ⟨areaIndex (5,6,8),true,(23591/200000)⟩, ⟨areaIndex (2,6,8),true,(8679/62500)⟩,
   ⟨areaIndex (0,5,8),true,(44079/250000)⟩, ⟨areaIndex (0,2,8),true,(390057/1000000)⟩, ⟨areaIndex (0,5,7),true,(205167/500000)⟩,
   ⟨areaIndex (3,4,7),true,(13471/100000)⟩, ⟨areaIndex (0,1,7),true,(19251/125000)⟩, ⟨areaIndex (5,6,7),true,(42213/200000)⟩,
   ⟨areaIndex (2,6,7),true,(23771/200000)⟩, ⟨areaIndex (3,7,8),true,(170147/1000000)⟩, ⟨areaIndex (2,7,8),true,(18969/125000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 43,[24, 3, 177],⟨areaIndex (0,3,5),true,(7908/15625)⟩⟩, .regular ⟨.polynomial 0,[6, 200, 169],⟨areaIndex (0,5,9),true,(298167/500000)⟩⟩,
   .regular ⟨.polynomial 26,[189, 187, 8],⟨areaIndex (2,3,4),true,(32071/100000)⟩⟩, .regular ⟨.polynomial 27,[190, 12, 179],⟨areaIndex (2,3,6),true,(60971/200000)⟩⟩,
   .regular ⟨.polynomial 44,[181, 26, 5],⟨areaIndex (3,5,6),true,(200663/500000)⟩⟩, .regular ⟨.polynomial 45,[182, 15, 174],⟨areaIndex (3,5,7),true,(356147/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 189, 2, 192, 138],⟨areaIndex (2,4,6),true,(45757/200000)⟩⟩, .regular ⟨.polynomial 5,[7, 192, 194, 193, 167],⟨areaIndex (2,5,7),true,(148749/500000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 193, 195, 1, 168],⟨areaIndex (2,6,7),true,(14871/125000)⟩⟩, .regular ⟨.polynomial 47,[6, 3, 196, 189, 141],⟨areaIndex (3,4,7),true,(135467/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 179, 15, 187, 136],⟨areaIndex (0,5,8),true,(44219/250000)⟩⟩, .regular ⟨.polynomial 32,[6, 180, 188, 19, 137],⟨areaIndex (5,6,8),true,(118193/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(118193/1000000)⟩, ⟨areaIndex (0,5,8),true,(44219/250000)⟩, ⟨areaIndex (3,4,7),true,(135467/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(14871/125000)⟩, ⟨areaIndex (2,5,7),true,(148749/500000)⟩, ⟨areaIndex (2,4,6),true,(45757/200000)⟩,
   ⟨areaIndex (3,5,7),true,(356147/1000000)⟩, ⟨areaIndex (3,5,6),true,(200663/500000)⟩, ⟨areaIndex (2,3,6),true,(60971/200000)⟩,
   ⟨areaIndex (2,3,4),true,(32071/100000)⟩, ⟨areaIndex (0,5,9),true,(298167/500000)⟩, ⟨areaIndex (0,3,5),true,(7908/15625)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 34,[9, 1, 192, 16, 12, 215, 24],⟨areaIndex (0,3,8),true,(59911/250000)⟩⟩, .regular ⟨.polynomial 48,[190, 29, 180, 10, 105, 197, 25],⟨areaIndex (3,8,9),true,(40299/200000)⟩⟩,
   .regular ⟨.polynomial 36,[225, 183, 210, 3, 21, 191, 175],⟨areaIndex (0,3,7),true,(156953/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 3, 195, 17, 15, 145, 27],⟨areaIndex (3,6,8),true,(191719/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 184, 196, 197, 202, 191, 148],⟨areaIndex (4,7,9),true,(51091/500000)⟩⟩, .regular ⟨.polynomial 38,[4, 6, 194],⟨areaIndex (0,3,5),true,(6369/12500)⟩⟩,
   .regular ⟨.polynomial 39,[221, 7, 191],⟨areaIndex (0,4,5),true,(90719/250000)⟩⟩, .regular ⟨.polynomial 17,[206, 204, 9],⟨areaIndex (2,3,4),true,(321467/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[207, 11, 196],⟨areaIndex (2,3,6),true,(38121/125000)⟩⟩, .regular ⟨.polynomial 19,[206, 202, 4],⟨areaIndex (2,4,9),true,(144091/500000)⟩⟩,
   .regular ⟨.polynomial 20,[199, 6, 10],⟨areaIndex (3,5,6),true,(12591/31250)⟩⟩, .regular ⟨.polynomial 22,[200, 9, 190],⟨areaIndex (3,5,9),true,(77499/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(77499/200000)⟩, ⟨areaIndex (3,5,6),true,(12591/31250)⟩, ⟨areaIndex (2,4,9),true,(144091/500000)⟩,
   ⟨areaIndex (2,3,6),true,(38121/125000)⟩, ⟨areaIndex (2,3,4),true,(321467/1000000)⟩, ⟨areaIndex (0,4,5),true,(90719/250000)⟩,
   ⟨areaIndex (0,3,5),true,(6369/12500)⟩, ⟨areaIndex (4,7,9),true,(51091/500000)⟩, ⟨areaIndex (3,6,8),true,(191719/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(156953/1000000)⟩, ⟨areaIndex (3,8,9),true,(40299/200000)⟩, ⟨areaIndex (0,3,8),true,(59911/250000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 40,[197, 154, 12],⟨areaIndex (4,5,6),true,(316971/1000000)⟩⟩, .regular ⟨.polynomial 42,[6],⟨areaIndex (0,2,5),true,(90719/250000)⟩⟩,
   .regular ⟨.polynomial 23,[26],⟨areaIndex (3,4,5),false,(124199/500000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (2,4,5),false,(678533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[191, 201, 17, 231, 13, 18, 22],⟨areaIndex (3,7,8),true,(171381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[189, 19, 214, 216, 8, 22],⟨areaIndex (2,6,7),true,(118993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[190, 20, 215, 217, 213, 7, 5],⟨areaIndex (5,6,7),true,(106011/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[163, 25, 23, 218, 11, 211],⟨areaIndex (3,4,7),true,(33941/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[190, 15, 213, 217, 6, 13, 30],⟨areaIndex (0,5,7),true,(207461/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[159, 202, 4, 210, 242, 7, 185],⟨areaIndex (0,2,8),true,(9787/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[160, 203, 5, 211, 16, 1],⟨areaIndex (0,5,8),true,(8921/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[161, 204, 6, 212, 14, 218, 5],⟨areaIndex (2,6,8),true,(138927/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,6,8),true,(138927/1000000)⟩, ⟨areaIndex (0,5,8),true,(8921/50000)⟩, ⟨areaIndex (0,2,8),true,(9787/25000)⟩,
   ⟨areaIndex (0,5,7),true,(207461/500000)⟩, ⟨areaIndex (3,4,7),true,(33941/250000)⟩, ⟨areaIndex (5,6,7),true,(106011/500000)⟩,
   ⟨areaIndex (2,6,7),true,(118993/1000000)⟩, ⟨areaIndex (3,7,8),true,(171381/1000000)⟩, ⟨areaIndex (2,4,5),false,(678533/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(124199/500000)⟩, ⟨areaIndex (0,2,5),true,(90719/250000)⟩, ⟨areaIndex (4,5,6),true,(316971/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[162, 205, 7, 213, 13, 5],⟨areaIndex (5,6,8),true,(29671/250000)⟩⟩, .regular ⟨.polynomial 43,[24, 2, 214],⟨areaIndex (0,3,5),true,(63883/125000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 237, 206],⟨areaIndex (0,5,9),true,(300461/500000)⟩⟩, .regular ⟨.polynomial 26,[226, 224, 7],⟨areaIndex (2,3,4),true,(80441/250000)⟩⟩,
   .regular ⟨.polynomial 27,[227, 10, 216],⟨areaIndex (2,3,6),true,(304993/1000000)⟩⟩, .regular ⟨.polynomial 44,[218, 25, 4],⟨areaIndex (3,5,6),true,(403403/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[219, 13, 211],⟨areaIndex (3,5,7),true,(357381/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 226, 2, 229, 175],⟨areaIndex (2,4,6),true,(114491/500000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 229, 231, 0, 204],⟨areaIndex (2,6,7),true,(119043/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 2, 232, 225, 177],⟨areaIndex (3,4,7),true,(136319/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 215, 13, 223, 172],⟨areaIndex (0,5,8),true,(178717/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 216, 224, 16, 173],⟨areaIndex (5,6,8),true,(59389/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(59389/500000)⟩, ⟨areaIndex (0,5,8),true,(178717/1000000)⟩, ⟨areaIndex (3,4,7),true,(136319/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(119043/1000000)⟩, ⟨areaIndex (2,4,6),true,(114491/500000)⟩, ⟨areaIndex (3,5,7),true,(357381/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(403403/1000000)⟩, ⟨areaIndex (2,3,6),true,(304993/1000000)⟩, ⟨areaIndex (2,3,4),true,(80441/250000)⟩,
   ⟨areaIndex (0,5,9),true,(300461/500000)⟩, ⟨areaIndex (0,3,5),true,(63883/125000)⟩, ⟨areaIndex (5,6,8),true,(29671/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 34,[8, 1, 228, 14, 48, 251, 20],⟨areaIndex (0,3,8),true,(241419/1000000)⟩⟩, .regular ⟨.polynomial 48,[226, 27, 216, 9, 25, 233, 21],⟨areaIndex (3,8,9),true,(202197/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[261, 219, 246, 3, 57, 227, 211],⟨areaIndex (0,3,7),true,(78713/500000)⟩⟩, .regular ⟨.polynomial 37,[11, 3, 231, 15, 51, 181, 23],⟨areaIndex (3,6,8),true,(38507/200000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 220, 232, 233, 238, 227, 184],⟨areaIndex (4,7,9),true,(10229/100000)⟩⟩, .regular ⟨.polynomial 38,[4, 6, 230],⟨areaIndex (0,3,5),true,(32071/62500)⟩⟩,
   .regular ⟨.polynomial 39,[257, 7, 227],⟨areaIndex (0,4,5),true,(364717/1000000)⟩⟩, .regular ⟨.polynomial 17,[242, 240, 9],⟨areaIndex (2,3,4),true,(322319/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[243, 11, 232],⟨areaIndex (2,3,6),true,(305043/1000000)⟩⟩, .regular ⟨.polynomial 19,[242, 238, 4],⟨areaIndex (2,4,9),true,(28829/100000)⟩⟩,
   .regular ⟨.polynomial 20,[235, 6, 10],⟨areaIndex (3,5,6),true,(404313/1000000)⟩⟩, .regular ⟨.polynomial 22,[236, 9, 226],⟨areaIndex (3,5,9),true,(388197/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(388197/1000000)⟩, ⟨areaIndex (3,5,6),true,(404313/1000000)⟩, ⟨areaIndex (2,4,9),true,(28829/100000)⟩,
   ⟨areaIndex (2,3,6),true,(305043/1000000)⟩, ⟨areaIndex (2,3,4),true,(322319/1000000)⟩, ⟨areaIndex (0,4,5),true,(364717/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(32071/62500)⟩, ⟨areaIndex (4,7,9),true,(10229/100000)⟩, ⟨areaIndex (3,6,8),true,(38507/200000)⟩,
   ⟨areaIndex (0,3,7),true,(78713/500000)⟩, ⟨areaIndex (3,8,9),true,(202197/1000000)⟩, ⟨areaIndex (0,3,8),true,(241419/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 40,[233, 190, 12],⟨areaIndex (4,5,6),true,(79389/250000)⟩⟩, .regular ⟨.polynomial 42,[6],⟨areaIndex (0,2,5),true,(364717/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6],⟨areaIndex (2,4,5),false,(677681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[226, 236, 16, 266, 12, 17, 20],⟨areaIndex (3,7,8),true,(86117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[224, 18, 249, 251, 7, 20],⟨areaIndex (2,6,7),true,(59527/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[225, 19, 250, 252, 248, 6, 4],⟨areaIndex (5,6,7),true,(42493/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[198, 23, 58, 253, 10, 246],⟨areaIndex (3,4,7),true,(136537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[225, 14, 248, 252, 5, 12, 28],⟨areaIndex (0,5,7),true,(3339/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[194, 237, 4, 245, 277, 6, 220],⟨areaIndex (0,2,8),true,(392277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[195, 238, 5, 246, 15, 1],⟨areaIndex (0,5,8),true,(179591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[196, 239, 6, 247, 13, 253, 5],⟨areaIndex (2,6,8),true,(138953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[197, 240, 7, 248, 12, 5],⟨areaIndex (5,6,8),true,(119039/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,6,8),true,(119039/1000000)⟩, ⟨areaIndex (2,6,8),true,(138953/1000000)⟩, ⟨areaIndex (0,5,8),true,(179591/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(392277/1000000)⟩, ⟨areaIndex (0,5,7),true,(3339/8000)⟩, ⟨areaIndex (3,4,7),true,(136537/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(42493/200000)⟩, ⟨areaIndex (2,6,7),true,(59527/500000)⟩, ⟨areaIndex (3,7,8),true,(86117/500000)⟩,
   ⟨areaIndex (2,4,5),false,(677681/1000000)⟩, ⟨areaIndex (0,2,5),true,(364717/1000000)⟩, ⟨areaIndex (4,5,6),true,(79389/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 43,[23, 2, 249],⟨areaIndex (0,3,5),true,(51401/100000)⟩⟩, .regular ⟨.polynomial 0,[5, 272, 241],⟨areaIndex (0,5,9),true,(4827/8000)⟩⟩,
   .regular ⟨.polynomial 26,[261, 259, 7],⟨areaIndex (2,3,4),true,(322537/1000000)⟩⟩, .regular ⟨.polynomial 27,[262, 10, 251],⟨areaIndex (2,3,6),true,(152527/500000)⟩⟩,
   .regular ⟨.polynomial 44,[253, 24, 4],⟨areaIndex (3,5,6),true,(202287/500000)⟩⟩, .regular ⟨.polynomial 45,[254, 13, 246],⟨areaIndex (3,5,7),true,(179117/500000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 261, 2, 264, 210],⟨areaIndex (2,4,6),true,(229101/1000000)⟩⟩, .regular ⟨.polynomial 6,[3, 264, 266, 0, 239],⟨areaIndex (2,6,7),true,(119083/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 2, 267, 260, 212],⟨areaIndex (3,4,7),true,(68463/500000)⟩⟩, .regular ⟨.polynomial 46,[8, 250, 13, 258, 207],⟨areaIndex (0,5,8),true,(2247/12500)⟩⟩,
   .regular ⟨.polynomial 32,[5, 251, 259, 16, 208],⟨areaIndex (5,6,8),true,(11909/100000)⟩⟩, .regular ⟨.polynomial 34,[8, 1, 263, 14, 83, 286, 20],⟨areaIndex (0,3,8),true,(60633/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(60633/250000)⟩, ⟨areaIndex (5,6,8),true,(11909/100000)⟩, ⟨areaIndex (0,5,8),true,(2247/12500)⟩,
   ⟨areaIndex (3,4,7),true,(68463/500000)⟩, ⟨areaIndex (2,6,7),true,(119083/1000000)⟩, ⟨areaIndex (2,4,6),true,(229101/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(179117/500000)⟩, ⟨areaIndex (3,5,6),true,(202287/500000)⟩, ⟨areaIndex (2,3,6),true,(152527/500000)⟩,
   ⟨areaIndex (2,3,4),true,(322537/1000000)⟩, ⟨areaIndex (0,5,9),true,(4827/8000)⟩, ⟨areaIndex (0,3,5),true,(51401/100000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 48,[261, 26, 251, 9, 24, 268, 21],⟨areaIndex (3,8,9),true,(50697/250000)⟩⟩, .regular ⟨.polynomial 36,[296, 254, 281, 3, 92, 262, 246],⟨areaIndex (0,3,7),true,(31539/200000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 3, 266, 15, 86, 216, 23],⟨areaIndex (3,6,8),true,(38613/200000)⟩⟩, .regular ⟨.polynomial 14,[12, 255, 267, 268, 273, 262, 219],⟨areaIndex (4,7,9),true,(102369/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 6, 265],⟨areaIndex (0,3,5),true,(128823/250000)⟩⟩, .regular ⟨.polynomial 39,[292, 7, 262],⟨areaIndex (0,4,5),true,(1143/3125)⟩⟩,
   .regular ⟨.polynomial 17,[277, 275, 9],⟨areaIndex (2,3,4),true,(161463/500000)⟩⟩, .regular ⟨.polynomial 18,[278, 11, 267],⟨areaIndex (2,3,6),true,(305083/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[277, 273, 4],⟨areaIndex (2,4,9),true,(288369/1000000)⟩⟩, .regular ⟨.polynomial 20,[270, 6, 10],⟨areaIndex (3,5,6),true,(81031/200000)⟩⟩,
   .regular ⟨.polynomial 22,[271, 9, 261],⟨areaIndex (3,5,9),true,(97197/250000)⟩⟩, .regular ⟨.polynomial 40,[268, 225, 12],⟨areaIndex (4,5,6),true,(79467/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(79467/250000)⟩, ⟨areaIndex (3,5,9),true,(97197/250000)⟩, ⟨areaIndex (3,5,6),true,(81031/200000)⟩,
   ⟨areaIndex (2,4,9),true,(288369/1000000)⟩, ⟨areaIndex (2,3,6),true,(305083/1000000)⟩, ⟨areaIndex (2,3,4),true,(161463/500000)⟩,
   ⟨areaIndex (0,4,5),true,(1143/3125)⟩, ⟨areaIndex (0,3,5),true,(128823/250000)⟩, ⟨areaIndex (4,7,9),true,(102369/1000000)⟩,
   ⟨areaIndex (3,6,8),true,(38613/200000)⟩, ⟨areaIndex (0,3,7),true,(31539/200000)⟩, ⟨areaIndex (3,8,9),true,(50697/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 42,[6],⟨areaIndex (0,2,5),true,(1143/3125)⟩⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (2,4,5),false,(338537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[261, 271, 16, 301, 12, 17, 20],⟨areaIndex (3,7,8),true,(172827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[259, 18, 284, 286, 7, 20],⟨areaIndex (2,6,7),true,(119089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[260, 19, 285, 287, 283, 6, 4],⟨areaIndex (5,6,7),true,(106361/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[233, 23, 93, 288, 10, 281],⟨areaIndex (3,4,7),true,(3427/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[260, 14, 283, 287, 5, 12, 28],⟨areaIndex (0,5,7),true,(418733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[229, 272, 4, 280, 312, 6, 255],⟨areaIndex (0,2,8),true,(392749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[230, 273, 5, 281, 15, 1],⟨areaIndex (0,5,8),true,(180269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[231, 274, 6, 282, 13, 288, 5],⟨areaIndex (2,6,8),true,(138967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[232, 275, 7, 283, 12, 5],⟨areaIndex (5,6,8),true,(29813/250000)⟩⟩, .regular ⟨.polynomial 43,[23, 2, 284],⟨areaIndex (0,3,5),true,(515801/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(515801/1000000)⟩, ⟨areaIndex (5,6,8),true,(29813/250000)⟩, ⟨areaIndex (2,6,8),true,(138967/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(180269/1000000)⟩, ⟨areaIndex (0,2,8),true,(392749/1000000)⟩, ⟨areaIndex (0,5,7),true,(418733/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(3427/25000)⟩, ⟨areaIndex (5,6,7),true,(106361/500000)⟩, ⟨areaIndex (2,6,7),true,(119089/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(172827/1000000)⟩, ⟨areaIndex (2,4,5),false,(338537/500000)⟩, ⟨areaIndex (0,2,5),true,(1143/3125)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 0,[5, 307, 276],⟨areaIndex (0,5,9),true,(604733/1000000)⟩⟩, .regular ⟨.polynomial 26,[296, 294, 7],⟨areaIndex (2,3,4),true,(8077/25000)⟩⟩,
   .regular ⟨.polynomial 27,[297, 10, 286],⟨areaIndex (2,3,6),true,(305089/1000000)⟩⟩, .regular ⟨.polynomial 44,[288, 24, 4],⟨areaIndex (3,5,6),true,(405317/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[289, 13, 281],⟨areaIndex (3,5,7),true,(358827/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 296, 2, 299, 245],⟨areaIndex (2,4,6),true,(229179/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 299, 301, 0, 274],⟨areaIndex (2,6,7),true,(29777/250000)⟩⟩, .regular ⟨.polynomial 47,[5, 2, 302, 295, 247],⟨areaIndex (3,4,7),true,(17169/125000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 285, 13, 293, 242],⟨areaIndex (0,5,8),true,(180367/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 286, 294, 16, 243],⟨areaIndex (5,6,8),true,(119283/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 1, 298, 14, 118, 321, 20],⟨areaIndex (0,3,8),true,(243249/1000000)⟩⟩, .regular ⟨.polynomial 48,[296, 26, 286, 9, 24, 303, 21],⟨areaIndex (3,8,9),true,(50809/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(50809/250000)⟩, ⟨areaIndex (0,3,8),true,(243249/1000000)⟩, ⟨areaIndex (5,6,8),true,(119283/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(180367/1000000)⟩, ⟨areaIndex (3,4,7),true,(17169/125000)⟩, ⟨areaIndex (2,6,7),true,(29777/250000)⟩,
   ⟨areaIndex (2,4,6),true,(229179/1000000)⟩, ⟨areaIndex (3,5,7),true,(358827/1000000)⟩, ⟨areaIndex (3,5,6),true,(405317/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(305089/1000000)⟩, ⟨areaIndex (2,3,4),true,(8077/25000)⟩, ⟨areaIndex (0,5,9),true,(604733/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 36,[331, 289, 316, 3, 127, 297, 281],⟨areaIndex (0,3,7),true,(157851/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 3, 301, 15, 121, 251, 23],⟨areaIndex (3,6,8),true,(193427/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 290, 302, 303, 308, 297, 254],⟨areaIndex (4,7,9),true,(4097/40000)⟩⟩, .regular ⟨.polynomial 38,[4, 6, 300],⟨areaIndex (0,3,5),true,(64577/125000)⟩⟩,
   .regular ⟨.polynomial 39,[327, 7, 297],⟨areaIndex (0,4,5),true,(366367/1000000)⟩⟩, .regular ⟨.polynomial 17,[312, 310, 9],⟨areaIndex (2,3,4),true,(40419/125000)⟩⟩,
   .regular ⟨.polynomial 18,[313, 11, 302],⟨areaIndex (2,3,6),true,(76277/250000)⟩⟩, .regular ⟨.polynomial 19,[312, 308, 4],⟨areaIndex (2,4,9),true,(11537/40000)⟩⟩,
   .regular ⟨.polynomial 20,[305, 6, 10],⟨areaIndex (3,5,6),true,(40571/100000)⟩⟩, .regular ⟨.polynomial 22,[306, 9, 296],⟨areaIndex (3,5,9),true,(97309/250000)⟩⟩,
   .regular ⟨.polynomial 40,[303, 260, 12],⟨areaIndex (4,5,6),true,(318061/1000000)⟩⟩, .regular ⟨.polynomial 42,[6],⟨areaIndex (0,2,5),true,(366367/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(366367/1000000)⟩, ⟨areaIndex (4,5,6),true,(318061/1000000)⟩, ⟨areaIndex (3,5,9),true,(97309/250000)⟩,
   ⟨areaIndex (3,5,6),true,(40571/100000)⟩, ⟨areaIndex (2,4,9),true,(11537/40000)⟩, ⟨areaIndex (2,3,6),true,(76277/250000)⟩,
   ⟨areaIndex (2,3,4),true,(40419/125000)⟩, ⟨areaIndex (0,4,5),true,(366367/1000000)⟩, ⟨areaIndex (0,3,5),true,(64577/125000)⟩,
   ⟨areaIndex (4,7,9),true,(4097/40000)⟩, ⟨areaIndex (3,6,8),true,(193427/1000000)⟩, ⟨areaIndex (0,3,7),true,(157851/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 24,[6],⟨areaIndex (2,4,5),false,(84581/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[296, 306, 16, 336, 12, 17, 20],⟨areaIndex (3,7,8),true,(86619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[294, 18, 319, 321, 7, 20],⟨areaIndex (2,6,7),true,(14889/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[295, 19, 320, 322, 318, 6, 4],⟨areaIndex (5,6,7),true,(212889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[268, 23, 128, 323, 10, 316],⟨areaIndex (3,4,7),true,(6873/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[295, 14, 318, 322, 5, 12, 28],⟨areaIndex (0,5,7),true,(419507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[264, 307, 4, 315, 347, 6, 290],⟨areaIndex (0,2,8),true,(393037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[265, 308, 5, 316, 15, 1],⟨areaIndex (0,5,8),true,(90337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,6, true⟩,[266, 309, 6, 317, 13, 323, 5],⟨areaIndex (2,6,8),true,(138977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[267, 310, 7, 318, 12, 5],⟨areaIndex (5,6,8),true,(119391/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[23, 2, 319],⟨areaIndex (0,3,5),true,(516923/1000000)⟩⟩, .regular ⟨.polynomial 0,[5, 342, 311],⟨areaIndex (0,5,9),true,(605507/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(605507/1000000)⟩, ⟨areaIndex (0,3,5),true,(516923/1000000)⟩, ⟨areaIndex (5,6,8),true,(119391/1000000)⟩,
   ⟨areaIndex (2,6,8),true,(138977/1000000)⟩, ⟨areaIndex (0,5,8),true,(90337/500000)⟩, ⟨areaIndex (0,2,8),true,(393037/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(419507/1000000)⟩, ⟨areaIndex (3,4,7),true,(6873/50000)⟩, ⟨areaIndex (5,6,7),true,(212889/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(14889/125000)⟩, ⟨areaIndex (3,7,8),true,(86619/500000)⟩, ⟨areaIndex (2,4,5),false,(84581/125000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 26,[331, 329, 7],⟨areaIndex (2,3,4),true,(16173/50000)⟩⟩, .regular ⟨.polynomial 27,[332, 10, 321],⟨areaIndex (2,3,6),true,(38139/125000)⟩⟩,
   .regular ⟨.polynomial 44,[323, 24, 4],⟨areaIndex (3,5,6),true,(202909/500000)⟩⟩, .regular ⟨.polynomial 45,[324, 13, 316],⟨areaIndex (3,5,7),true,(179619/500000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 331, 2, 334, 280],⟨areaIndex (2,4,6),true,(14327/62500)⟩⟩, .regular ⟨.polynomial 6,[3, 334, 336, 0, 309],⟨areaIndex (2,6,7),true,(953/8000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 2, 337, 330, 282],⟨areaIndex (3,4,7),true,(137649/1000000)⟩⟩, .regular ⟨.polynomial 46,[8, 320, 13, 328, 277],⟨areaIndex (0,5,8),true,(180733/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 321, 329, 16, 278],⟨areaIndex (5,6,8),true,(29853/250000)⟩⟩, .regular ⟨.polynomial 34,[8, 1, 333, 14, 153, 356, 20],⟨areaIndex (0,3,8),true,(121859/500000)⟩⟩,
   .regular ⟨.polynomial 48,[331, 26, 321, 9, 24, 338, 21],⟨areaIndex (3,8,9),true,(101781/500000)⟩⟩, .regular ⟨.polynomial 36,[366, 324, 351, 3, 162, 332, 316],⟨areaIndex (0,3,7),true,(31589/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(31589/200000)⟩, ⟨areaIndex (3,8,9),true,(101781/500000)⟩, ⟨areaIndex (0,3,8),true,(121859/500000)⟩,
   ⟨areaIndex (5,6,8),true,(29853/250000)⟩, ⟨areaIndex (0,5,8),true,(180733/1000000)⟩, ⟨areaIndex (3,4,7),true,(137649/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(953/8000)⟩, ⟨areaIndex (2,4,6),true,(14327/62500)⟩, ⟨areaIndex (3,5,7),true,(179619/500000)⟩,
   ⟨areaIndex (3,5,6),true,(202909/500000)⟩, ⟨areaIndex (2,3,6),true,(38139/125000)⟩, ⟨areaIndex (2,3,4),true,(16173/50000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 37,[11, 3, 336, 15, 156, 286, 23],⟨areaIndex (3,6,8),true,(193679/1000000)⟩⟩, .regular ⟨.polynomial 14,[12, 325, 337, 338, 343, 332, 289],⟨areaIndex (4,7,9),true,(1601/15625)⟩⟩,
   .regular ⟨.polynomial 38,[4, 6, 335],⟨areaIndex (0,3,5),true,(517451/1000000)⟩⟩, .regular ⟨.polynomial 39,[362, 7, 332],⟨areaIndex (0,4,5),true,(366733/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[347, 345, 9],⟨areaIndex (2,3,4),true,(323649/1000000)⟩⟩, .regular ⟨.polynomial 18,[348, 11, 337],⟨areaIndex (2,3,6),true,(2441/8000)⟩⟩,
   .regular ⟨.polynomial 19,[347, 343, 4],⟨areaIndex (2,4,9),true,(18029/62500)⟩⟩, .regular ⟨.polynomial 20,[340, 6, 10],⟨areaIndex (3,5,6),true,(406091/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[341, 9, 331],⟨areaIndex (3,5,9),true,(194781/500000)⟩⟩, .regular ⟨.polynomial 40,[338, 295, 12],⟨areaIndex (4,5,6),true,(31819/100000)⟩⟩,
   .regular ⟨.polynomial 42,[6],⟨areaIndex (0,2,5),true,(366733/1000000)⟩⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (2,4,5),false,(676351/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(676351/1000000)⟩, ⟨areaIndex (0,2,5),true,(366733/1000000)⟩, ⟨areaIndex (4,5,6),true,(31819/100000)⟩,
   ⟨areaIndex (3,5,9),true,(194781/500000)⟩, ⟨areaIndex (3,5,6),true,(406091/1000000)⟩, ⟨areaIndex (2,4,9),true,(18029/62500)⟩,
   ⟨areaIndex (2,3,6),true,(2441/8000)⟩, ⟨areaIndex (2,3,4),true,(323649/1000000)⟩, ⟨areaIndex (0,4,5),true,(366733/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(517451/1000000)⟩, ⟨areaIndex (4,7,9),true,(1601/15625)⟩, ⟨areaIndex (3,6,8),true,(193679/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[331, 341, 16, 371, 12, 17, 20],⟨areaIndex (3,7,8),true,(86761/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,6, true⟩,[329, 18, 354, 356, 7, 20],⟨areaIndex (2,6,7),true,(14891/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,6, false⟩,[330, 19, 355, 357, 353, 6, 4],⟨areaIndex (5,6,7),true,(213003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[303, 23, 163, 358, 10, 351],⟨areaIndex (3,4,7),true,(34431/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[330, 14, 353, 357, 5, 12, 28],⟨areaIndex (0,5,7),true,(104991/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[299, 342, 4, 350, 14, 0],⟨areaIndex (0,5,8),true,(180923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,6, false⟩,[300, 343, 5, 351, 10, 3],⟨areaIndex (5,6,8),true,(59743/500000)⟩⟩, .regular ⟨.polynomial 43,[21, 1, 352],⟨areaIndex (0,3,5),true,(517641/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 375, 344],⟨areaIndex (0,5,9),true,(151491/250000)⟩⟩, .regular ⟨.polynomial 26,[364, 362, 5],⟨areaIndex (2,3,4),true,(80931/250000)⟩⟩,
   .regular ⟨.polynomial 27,[365, 8, 354],⟨areaIndex (2,3,6),true,(38141/125000)⟩⟩, .regular ⟨.polynomial 44,[356, 22, 4],⟨areaIndex (3,5,6),true,(81233/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(81233/200000)⟩, ⟨areaIndex (2,3,6),true,(38141/125000)⟩, ⟨areaIndex (2,3,4),true,(80931/250000)⟩,
   ⟨areaIndex (0,5,9),true,(151491/250000)⟩, ⟨areaIndex (0,3,5),true,(517641/1000000)⟩, ⟨areaIndex (5,6,8),true,(59743/500000)⟩,
   ⟨areaIndex (0,5,8),true,(180923/1000000)⟩, ⟨areaIndex (0,5,7),true,(104991/250000)⟩, ⟨areaIndex (3,4,7),true,(34431/250000)⟩,
   ⟨areaIndex (5,6,7),true,(213003/1000000)⟩, ⟨areaIndex (2,6,7),true,(14891/125000)⟩, ⟨areaIndex (3,7,8),true,(86761/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 45,[357, 11, 349],⟨areaIndex (3,5,7),true,(179761/500000)⟩⟩, .regular ⟨.polynomial 4,[3, 364, 2, 367, 313],⟨areaIndex (2,4,6),true,(22927/100000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 367, 369, 0, 342],⟨areaIndex (2,6,7),true,(119137/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 2, 370, 363, 315],⟨areaIndex (3,4,7),true,(27571/200000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 353, 11, 361, 310],⟨areaIndex (0,5,8),true,(1131/6250)⟩⟩, .regular ⟨.polynomial 32,[5, 354, 362, 14, 311],⟨areaIndex (5,6,8),true,(119501/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[312, 344, 354, 8, 21, 371, 372],⟨areaIndex (3,7,9),false,(115533/500000)⟩⟩, .regular ⟨.polynomial 48,[364, 24, 354, 9, 22, 371, 19],⟨areaIndex (3,8,9),true,(203793/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[399, 357, 384, 3, 195, 365, 349],⟨areaIndex (0,3,7),true,(39501/250000)⟩⟩, .regular ⟨.polynomial 14,[11, 357, 369, 370, 375, 364, 321],⟨areaIndex (4,7,9),true,(102491/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[377, 375, 6],⟨areaIndex (2,3,4),true,(64771/200000)⟩⟩, .regular ⟨.polynomial 18,[378, 8, 367],⟨areaIndex (2,3,6),true,(305137/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(305137/1000000)⟩, ⟨areaIndex (2,3,4),true,(64771/200000)⟩, ⟨areaIndex (4,7,9),true,(102491/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(39501/250000)⟩, ⟨areaIndex (3,8,9),true,(203793/1000000)⟩, ⟨areaIndex (3,7,9),false,(115533/500000)⟩,
   ⟨areaIndex (5,6,8),true,(119501/1000000)⟩, ⟨areaIndex (0,5,8),true,(1131/6250)⟩, ⟨areaIndex (3,4,7),true,(27571/200000)⟩,
   ⟨areaIndex (2,6,7),true,(119137/1000000)⟩, ⟨areaIndex (2,4,6),true,(22927/100000)⟩, ⟨areaIndex (3,5,7),true,(179761/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 19,[377, 373, 2],⟨areaIndex (2,4,9),true,(288491/1000000)⟩⟩, .regular ⟨.polynomial 50,[319, 6, 361],⟨areaIndex (3,5,9),false,(154981/250000)⟩⟩,
   .regular ⟨.polynomial 22,[371, 6, 361],⟨areaIndex (3,5,9),true,(389793/1000000)⟩⟩, .regular ⟨.polynomial 40,[368, 325, 9],⟨areaIndex (4,5,6),true,(318279/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (2,4,5),false,(135229/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[360, 370, 12, 400, 8, 13, 16],⟨areaIndex (3,7,8),true,(86859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[358, 14, 383, 385, 1, 171],⟨areaIndex (4,5,7),false,(215023/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[325, 368, 1, 376, 8, 2, 384],⟨areaIndex (2,4,8),false,(66939/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(66939/200000)⟩, ⟨areaIndex (4,5,7),false,(215023/500000)⟩, ⟨areaIndex (3,7,8),true,(86859/500000)⟩,
   ⟨areaIndex (2,4,5),false,(135229/200000)⟩, ⟨areaIndex (4,5,6),true,(318279/1000000)⟩, ⟨areaIndex (3,5,9),true,(389793/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(154981/250000)⟩, ⟨areaIndex (2,4,9),true,(288491/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(17791/62500)⟩, ⟨areaIndex (0,5,9),true,(151491/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(64771/200000)⟩,
   ⟨areaIndex (2,3,6),true,(305137/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(22927/100000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(66939/200000)⟩, ⟨areaIndex (2,4,9),true,(288491/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(389793/1000000)⟩, ⟨areaIndex (3,5,9),false,(154981/250000)⟩, ⟨areaIndex (4,5,6),true,(318279/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(215023/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmlhpmmStage0
