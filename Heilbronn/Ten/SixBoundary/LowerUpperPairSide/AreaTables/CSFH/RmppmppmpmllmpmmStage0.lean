module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((619403/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((619403/1000000),(881577/1000000)), ((178867/250000),(1)), ((2529/20000),(299641/500000)), ((71937/500000),(341761/500000)), ((209057/500000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((1914/15625),(679461/2000000)), ((634133/1000000),(223627/250000)), ((193059/250000),(1)), ((119863/1000000),(512337/1000000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false,
   Bracket.fact (0,3,6) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true,
   Bracket.fact (0,6,8) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) false,
   Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(202079763/250000000)⟩, ⟨areaIndex (2,5,9),false,(697940074811/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(942395521/1000000000)⟩, ⟨areaIndex (1,8,9),false,(797949158677/1000000000000)⟩, ⟨areaIndex (1,5,8),false,(16429026153/50000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(111869/400000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(806975927791/2000000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(70967622813/200000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(41817395501/250000000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (202079763/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (697940074811/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (942395521/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (797949158677/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (16429026153/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (844492432641/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (111869/400000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (806975927791/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (70967622813/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (155507567359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (41817395501/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,3,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 0 2 4 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 2 4 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 7 1 5 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 5 8 0 1 3 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 1 2 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,5,8,9)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (2,4,5,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (2,5,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (4,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (0,2,8) 6

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,2,3) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (2,4,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,5,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (4,5,6) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 5 1 3 4 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 6 7 2 3 4 5

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 8 1 2 3 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 7 9 2 3 4 5

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,2,4,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,6,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 61, 58],⟨areaIndex (2,3,6),false,(658493/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 30, 18],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[49, 45, 48, 46, 8],⟨areaIndex (1,7,8),true,(108717/1000000)⟩⟩, .regular ⟨.polynomial 3,[65, 29, 63, 35, 1],⟨areaIndex (0,2,7),true,(130091/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 32, 39, 38, 7],⟨areaIndex (2,4,9),true,(51773/500000)⟩⟩, .regular ⟨.polynomial 5,[53, 18, 47, 26, 5],⟨areaIndex (1,5,8),true,(79847/500000)⟩⟩,
   .regular ⟨.polynomial 5,[54, 19, 48, 27, 11],⟨areaIndex (3,5,9),true,(392853/1000000)⟩⟩, .regular ⟨.polynomial 5,[12, 7, 55, 20, 49],⟨areaIndex (3,5,8),false,(144853/500000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 21, 36, 29, 8],⟨areaIndex (2,5,8),true,(111947/1000000)⟩⟩, .regular ⟨.polynomial 7,[55, 24, 6, 30, 14],⟨areaIndex (3,7,8),true,(65601/500000)⟩⟩,
   .regular ⟨.polynomial 8,[72, 57, 42, 77, 6, 59, 17],⟨areaIndex (0,4,7),true,(160939/1000000)⟩⟩, .regular ⟨.polynomial 9,[43, 57, 37, 60, 42, 58, 18],⟨areaIndex (4,7,8),true,(26717/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(26717/250000)⟩, ⟨areaIndex (0,4,7),true,(160939/1000000)⟩, ⟨areaIndex (3,7,8),true,(65601/500000)⟩,
   ⟨areaIndex (2,5,8),true,(111947/1000000)⟩, ⟨areaIndex (3,5,8),false,(144853/500000)⟩, ⟨areaIndex (3,5,9),true,(392853/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(79847/500000)⟩, ⟨areaIndex (2,4,9),true,(51773/500000)⟩, ⟨areaIndex (0,2,7),true,(130091/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(108717/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (2,3,6),false,(658493/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[6, 37, 25, 63, 54, 38, 16],⟨areaIndex (2,5,7),true,(1724/15625)⟩⟩, .regular ⟨.polynomial 11,[80, 28, 60, 69, 77, 34, 18],⟨areaIndex (0,3,7),true,(131611/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[66, 26, 56, 40, 64, 29, 15],⟨areaIndex (1,7,8),true,(142043/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 69, 34],⟨areaIndex (0,3,9),true,(317611/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 58, 29],⟨areaIndex (1,8,9),true,(458419/1000000)⟩⟩, .regular ⟨.polynomial 15,[19, 49, 4],⟨areaIndex (4,5,7),false,(678241/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 44, 6],⟨areaIndex (2,4,8),true,(73217/250000)⟩⟩, .regular ⟨.polynomial 17,[6, 44, 33],⟨areaIndex (2,5,9),true,(18521/62500)⟩⟩,
   .regular ⟨.polynomial 18,[37, 8, 35],⟨areaIndex (4,5,7),true,(73217/250000)⟩⟩, .regular ⟨.polynomial 19,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 20,[56],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[34, 61, 81, 84, 80, 4, 46],⟨areaIndex (4,6,8),true,(11501/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(11501/100000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (4,5,7),true,(73217/250000)⟩, ⟨areaIndex (2,5,9),true,(18521/62500)⟩, ⟨areaIndex (2,4,8),true,(73217/250000)⟩,
   ⟨areaIndex (4,5,7),false,(678241/1000000)⟩, ⟨areaIndex (1,8,9),true,(458419/1000000)⟩, ⟨areaIndex (0,3,9),true,(317611/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(142043/1000000)⟩, ⟨areaIndex (0,3,7),true,(131611/1000000)⟩, ⟨areaIndex (2,5,7),true,(1724/15625)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[34, 56, 13, 20, 8, 59, 46],⟨areaIndex (3,7,9),true,(58347/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[34, 0, 79, 11, 93, 78, 75],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[33, 63, 73, 0, 92, 88, 85],⟨areaIndex (0,4,7),true,(57311/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[31, 39, 68, 12, 76, 50, 49],⟨areaIndex (3,4,7),true,(25289/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[6, 49, 19, 64, 96, 95, 93],⟨areaIndex (0,1,8),true,(115957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[7, 50, 20, 65, 7],⟨areaIndex (2,3,8),false,(702053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[8, 51, 21, 66, 70, 32],⟨areaIndex (2,4,8),false,(667759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[30, 51, 58, 68, 12, 54, 7],⟨areaIndex (4,7,8),true,(7771/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[2, 22, 58, 69, 100, 99, 3],⟨areaIndex (0,1,7),true,(3017/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[35, 12, 20, 65, 68, 55, 26],⟨areaIndex (3,7,9),true,(15579/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[36, 51, 25, 15, 69, 56, 27],⟨areaIndex (3,8,9),true,(192613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 3, 61, 67, 69, 26],⟨areaIndex (2,5,7),true,(22449/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(22449/200000)⟩, ⟨areaIndex (3,8,9),true,(192613/1000000)⟩, ⟨areaIndex (3,7,9),true,(15579/125000)⟩,
   ⟨areaIndex (0,1,7),true,(3017/25000)⟩, ⟨areaIndex (4,7,8),true,(7771/62500)⟩, ⟨areaIndex (2,4,8),false,(667759/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(702053/1000000)⟩, ⟨areaIndex (0,1,8),true,(115957/1000000)⟩, ⟨areaIndex (3,4,7),true,(25289/250000)⟩,
   ⟨areaIndex (0,4,7),true,(57311/250000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (3,7,9),true,(58347/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[5, 4, 62, 68, 14, 60, 28],⟨areaIndex (3,5,7),false,(681757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[6, 5, 63, 69, 67, 55, 53],⟨areaIndex (5,6,7),true,(14863/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 53, 28, 59, 105, 103, 5],⟨areaIndex (0,1,8),true,(30537/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[39, 52, 4, 60, 17, 74],⟨areaIndex (2,3,8),false,(687593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[40, 53, 5, 61, 80, 42, 35],⟨areaIndex (2,4,8),false,(326591/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[41, 54, 6, 62, 80, 21],⟨areaIndex (2,5,8),true,(113941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[24, 57, 10, 59, 75, 72, 69],⟨areaIndex (2,6,8),true,(14813/125000)⟩⟩, .regular ⟨.polynomial 21,[104, 98, 0],⟨areaIndex (0,2,8),true,(38063/125000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 91, 81],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 23,[77, 71, 13],⟨areaIndex (2,4,8),true,(4849/15625)⟩⟩,
   .regular ⟨.polynomial 24,[10, 71, 60],⟨areaIndex (2,5,9),true,(59649/200000)⟩⟩, .regular ⟨.polynomial 25,[64, 23, 63],⟨areaIndex (4,5,6),true,(30101/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(30101/100000)⟩, ⟨areaIndex (2,5,9),true,(59649/200000)⟩, ⟨areaIndex (2,4,8),true,(4849/15625)⟩,
   ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,2,8),true,(38063/125000)⟩, ⟨areaIndex (2,6,8),true,(14813/125000)⟩,
   ⟨areaIndex (2,5,8),true,(113941/1000000)⟩, ⟨areaIndex (2,4,8),false,(326591/500000)⟩, ⟨areaIndex (2,3,8),false,(687593/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(30537/250000)⟩, ⟨areaIndex (5,6,7),true,(14863/125000)⟩, ⟨areaIndex (3,5,7),false,(681757/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[110, 74, 4, 80, 7],⟨areaIndex (0,2,7),true,(71083/500000)⟩⟩, .regular ⟨.polynomial 4,[89, 2, 84, 83, 27],⟨areaIndex (2,4,9),true,(1101/10000)⟩⟩,
   .regular ⟨.polynomial 26,[84, 76, 82, 8, 9],⟨areaIndex (2,5,7),true,(57517/500000)⟩⟩, .regular ⟨.polynomial 6,[90, 64, 4, 72, 51],⟨areaIndex (2,5,8),true,(114161/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[98, 67, 37, 73, 57],⟨areaIndex (3,7,8),true,(28127/200000)⟩⟩, .regular ⟨.polynomial 27,[99, 66, 36, 74, 58],⟨areaIndex (3,8,9),true,(11509/50000)⟩⟩,
   .regular ⟨.polynomial 28,[103, 3, 26, 106, 101, 88, 32],⟨areaIndex (1,4,7),true,(122947/1000000)⟩⟩, .regular ⟨.polynomial 11,[122, 70, 102, 111, 22, 76, 60],⟨areaIndex (0,3,7),true,(69723/500000)⟩⟩,
   .regular ⟨.polynomial 29,[96, 18, 80, 83, 90, 76, 34],⟨areaIndex (4,6,7),true,(4811/50000)⟩⟩, .regular ⟨.polynomial 30,[12, 72, 105, 83, 109, 4, 35],⟨areaIndex (1,7,8),true,(454/3125)⟩⟩,
   .regular ⟨.polynomial 31,[98, 72, 82, 83, 92, 24, 36],⟨areaIndex (4,7,9),true,(117041/1000000)⟩⟩, .regular ⟨.polynomial 32,[33, 4, 91],⟨areaIndex (1,2,4),true,(165461/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(165461/500000)⟩, ⟨areaIndex (4,7,9),true,(117041/1000000)⟩, ⟨areaIndex (1,7,8),true,(454/3125)⟩,
   ⟨areaIndex (4,6,7),true,(4811/50000)⟩, ⟨areaIndex (0,3,7),true,(69723/500000)⟩, ⟨areaIndex (1,4,7),true,(122947/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(11509/50000)⟩, ⟨areaIndex (3,7,8),true,(28127/200000)⟩, ⟨areaIndex (2,5,8),true,(114161/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(57517/500000)⟩, ⟨areaIndex (2,4,9),true,(1101/10000)⟩, ⟨areaIndex (0,2,7),true,(71083/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[62, 92, 9],⟨areaIndex (4,5,7),false,(673543/1000000)⟩⟩, .regular ⟨.polynomial 33,[93, 88, 4],⟨areaIndex (2,4,6),true,(14111/50000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 87, 76],⟨areaIndex (2,5,9),true,(150517/500000)⟩⟩, .regular ⟨.polynomial 34,[84, 9, 76],⟨areaIndex (3,5,9),true,(20809/50000)⟩⟩,
   .regular ⟨.polynomial 35,[19],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[76, 103, 123, 126, 122, 19, 88],⟨areaIndex (4,6,8),true,(58467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[77, 103, 10, 17, 123, 20, 89],⟨areaIndex (4,7,8),true,(128887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[75, 8, 121, 40, 135, 7, 117],⟨areaIndex (1,2,7),true,(5907/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[28, 15, 94, 105, 136, 135, 29],⟨areaIndex (0,1,7),true,(122099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[28, 2, 95, 101, 103, 17],⟨areaIndex (2,5,7),true,(23013/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[29, 3, 96, 102, 48, 94, 62],⟨areaIndex (3,5,7),false,(67673/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[30, 4, 97, 103, 101, 23, 87],⟨areaIndex (5,6,7),true,(15327/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(15327/125000)⟩, ⟨areaIndex (3,5,7),false,(67673/100000)⟩, ⟨areaIndex (2,5,7),true,(23013/200000)⟩,
   ⟨areaIndex (0,1,7),true,(122099/1000000)⟩, ⟨areaIndex (1,2,7),true,(5907/50000)⟩, ⟨areaIndex (4,7,8),true,(128887/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(58467/500000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩, ⟨areaIndex (3,5,9),true,(20809/50000)⟩,
   ⟨areaIndex (2,5,9),true,(150517/500000)⟩, ⟨areaIndex (2,4,6),true,(14111/50000)⟩, ⟨areaIndex (4,5,7),false,(673543/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 87, 19, 93, 139, 137, 3],⟨areaIndex (0,1,8),true,(383/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[73, 86, 19, 94, 113, 75, 23],⟨areaIndex (2,4,8),false,(163107/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[74, 87, 20, 95, 113, 11],⟨areaIndex (2,5,8),true,(57241/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[14, 90, 8, 92, 13, 105, 102],⟨areaIndex (2,6,8),true,(59563/500000)⟩⟩,
   .regular ⟨.polynomial 21,[137, 131, 0],⟨areaIndex (0,2,8),true,(152563/500000)⟩⟩, .regular ⟨.polynomial 22,[9, 124, 114],⟨areaIndex (1,2,3),true,(15207/50000)⟩⟩,
   .regular ⟨.polynomial 23,[110, 104, 11],⟨areaIndex (2,4,8),true,(314887/1000000)⟩⟩, .regular ⟨.polynomial 24,[9, 104, 93],⟨areaIndex (2,5,9),true,(60213/200000)⟩⟩,
   .regular ⟨.polynomial 25,[97, 14, 96],⟨areaIndex (4,5,6),true,(151467/500000)⟩⟩, .regular ⟨.polynomial 3,[143, 107, 4, 113, 7],⟨areaIndex (0,2,7),true,(142419/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[122, 2, 117, 116, 60],⟨areaIndex (2,4,9),true,(27617/250000)⟩⟩, .regular ⟨.polynomial 26,[117, 109, 115, 8, 9],⟨areaIndex (2,5,7),true,(28811/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(28811/250000)⟩, ⟨areaIndex (2,4,9),true,(27617/250000)⟩, ⟨areaIndex (0,2,7),true,(142419/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(151467/500000)⟩, ⟨areaIndex (2,5,9),true,(60213/200000)⟩, ⟨areaIndex (2,4,8),true,(314887/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(15207/50000)⟩, ⟨areaIndex (0,2,8),true,(152563/500000)⟩, ⟨areaIndex (2,6,8),true,(59563/500000)⟩,
   ⟨areaIndex (2,5,8),true,(57241/500000)⟩, ⟨areaIndex (2,4,8),false,(163107/250000)⟩, ⟨areaIndex (0,1,8),true,(383/3125)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 6,[123, 97, 4, 105, 84],⟨areaIndex (2,5,8),true,(22897/200000)⟩⟩, .regular ⟨.polynomial 7,[131, 100, 27, 106, 90],⟨areaIndex (3,7,8),true,(141551/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[153, 101, 133, 142, 17, 107, 91],⟨areaIndex (0,3,7),true,(139847/1000000)⟩⟩, .regular ⟨.polynomial 29,[127, 15, 111, 114, 121, 107, 65],⟨areaIndex (4,6,7),true,(19341/200000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 103, 136, 114, 23, 2, 66],⟨areaIndex (1,7,8),true,(37329/250000)⟩⟩, .regular ⟨.polynomial 15,[91, 121, 5],⟨areaIndex (4,5,7),false,(673333/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[122, 117, 2],⟨areaIndex (2,4,6),true,(56541/200000)⟩⟩, .regular ⟨.polynomial 17,[7, 116, 105],⟨areaIndex (2,5,9),true,(75311/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[103, 129, 5, 10, 149, 13, 115],⟨areaIndex (4,7,8),true,(8109/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[53, 7, 119, 130, 161, 160, 20],⟨areaIndex (0,1,7),true,(24431/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[20, 1, 120, 126, 128, 9],⟨areaIndex (2,5,7),true,(23049/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[21, 2, 121, 127, 73, 119, 87],⟨areaIndex (3,5,7),false,(42279/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(42279/62500)⟩, ⟨areaIndex (2,5,7),true,(23049/200000)⟩, ⟨areaIndex (0,1,7),true,(24431/200000)⟩,
   ⟨areaIndex (4,7,8),true,(8109/62500)⟩, ⟨areaIndex (2,5,9),true,(75311/250000)⟩, ⟨areaIndex (2,4,6),true,(56541/200000)⟩,
   ⟨areaIndex (4,5,7),false,(673333/1000000)⟩, ⟨areaIndex (1,7,8),true,(37329/250000)⟩, ⟨areaIndex (4,6,7),true,(19341/200000)⟩,
   ⟨areaIndex (0,3,7),true,(139847/1000000)⟩, ⟨areaIndex (3,7,8),true,(141551/1000000)⟩, ⟨areaIndex (2,5,8),true,(22897/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[22, 3, 122, 128, 126, 15, 112],⟨areaIndex (5,6,7),true,(30731/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 112, 11, 118, 164, 162, 3],⟨areaIndex (0,1,8),true,(122579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[98, 111, 44, 119, 138, 100, 15],⟨areaIndex (2,4,8),false,(326193/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[99, 112, 45, 120, 138, 7],⟨areaIndex (2,5,8),true,(57253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[10, 115, 7, 117, 9, 130, 127],⟨areaIndex (2,6,8),true,(119201/1000000)⟩⟩, .regular ⟨.polynomial 21,[162, 156, 0],⟨areaIndex (0,2,8),true,(305201/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[134, 128, 9],⟨areaIndex (2,4,8),true,(9867/31250)⟩⟩, .regular ⟨.polynomial 24,[8, 128, 117],⟨areaIndex (2,5,9),true,(60249/200000)⟩⟩,
   .regular ⟨.polynomial 3,[166, 130, 2, 136, 5],⟨areaIndex (0,2,7),true,(142439/1000000)⟩⟩, .regular ⟨.polynomial 4,[145, 1, 140, 139, 83],⟨areaIndex (2,4,9),true,(27623/250000)⟩⟩,
   .regular ⟨.polynomial 26,[140, 132, 138, 6, 7],⟨areaIndex (2,5,7),true,(23051/200000)⟩⟩, .regular ⟨.polynomial 7,[153, 122, 18, 128, 112],⟨areaIndex (3,7,8),true,(142693/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(142693/1000000)⟩, ⟨areaIndex (2,5,7),true,(23051/200000)⟩, ⟨areaIndex (2,4,9),true,(27623/250000)⟩,
   ⟨areaIndex (0,2,7),true,(142439/1000000)⟩, ⟨areaIndex (2,5,9),true,(60249/200000)⟩, ⟨areaIndex (2,4,8),true,(9867/31250)⟩,
   ⟨areaIndex (0,2,8),true,(305201/1000000)⟩, ⟨areaIndex (2,6,8),true,(119201/1000000)⟩, ⟨areaIndex (2,5,8),true,(57253/500000)⟩,
   ⟨areaIndex (2,4,8),false,(326193/500000)⟩, ⟨areaIndex (0,1,8),true,(122579/1000000)⟩, ⟨areaIndex (5,6,7),true,(30731/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 11,[175, 123, 155, 164, 14, 129, 113],⟨areaIndex (0,3,7),true,(139863/1000000)⟩⟩, .regular ⟨.polynomial 29,[149, 12, 133, 136, 143, 129, 87],⟨areaIndex (4,6,7),true,(19349/200000)⟩⟩,
   .regular ⟨.polynomial 15,[112, 142, 3],⟨areaIndex (4,5,7),false,(336661/500000)⟩⟩, .regular ⟨.polynomial 33,[143, 138, 1],⟨areaIndex (2,4,6),true,(56549/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[123, 149, 3, 7, 169, 9, 135],⟨areaIndex (4,7,8),true,(12989/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[73, 5, 139, 150, 181, 180, 15],⟨areaIndex (0,1,7),true,(61079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[114, 127, 60, 135, 154, 116, 8],⟨areaIndex (2,4,8),false,(652383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,6, true⟩,[4, 130, 2, 132, 3, 145, 142],⟨areaIndex (2,6,8),true,(119207/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[177, 171, 0],⟨areaIndex (0,2,8),true,(305207/1000000)⟩⟩, .regular ⟨.polynomial 23,[149, 143, 4],⟨areaIndex (2,4,8),true,(31589/100000)⟩⟩,
   .regular ⟨.polynomial 3,[180, 144, 1, 150, 3],⟨areaIndex (0,2,7),true,(142441/1000000)⟩⟩, .regular ⟨.polynomial 11,[186, 134, 166, 175, 5, 140, 124],⟨areaIndex (0,3,7),true,(17483/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(17483/125000)⟩, ⟨areaIndex (0,2,7),true,(142441/1000000)⟩, ⟨areaIndex (2,4,8),true,(31589/100000)⟩,
   ⟨areaIndex (0,2,8),true,(305207/1000000)⟩, ⟨areaIndex (2,6,8),true,(119207/1000000)⟩, ⟨areaIndex (2,4,8),false,(652383/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(61079/500000)⟩, ⟨areaIndex (4,7,8),true,(12989/100000)⟩, ⟨areaIndex (2,4,6),true,(56549/200000)⟩,
   ⟨areaIndex (4,5,7),false,(336661/500000)⟩, ⟨areaIndex (4,6,7),true,(19349/200000)⟩, ⟨areaIndex (0,3,7),true,(139863/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[131, 158, 178, 181, 177, 2, 143],⟨areaIndex (4,6,8),true,(23509/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[132, 158, 1, 2, 178, 3, 144],⟨areaIndex (4,7,8),true,(64957/500000)⟩⟩,
   .regular ⟨.polynomial 23,[154, 148, 0],⟨areaIndex (2,4,8),true,(157957/500000)⟩⟩, .regular ⟨.polynomial 25,[140, 2, 139],⟨areaIndex (4,5,6),true,(60709/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[135, 161, 4, 5, 181, 1, 147],⟨areaIndex (4,7,8),true,(64959/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[10, 0, 151, 157, 155, 1, 141],⟨areaIndex (5,6,7),true,(61507/500000)⟩⟩,
   .regular ⟨.polynomial 23,[158, 152, 1],⟨areaIndex (2,4,8),true,(157959/500000)⟩⟩, .regular ⟨.polynomial 29,[167, 1, 151, 154, 161, 147, 105],⟨areaIndex (4,6,7),true,(96757/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[160, 155, 0],⟨areaIndex (2,4,6),true,(282757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[140, 166, 9, 10, 186, 2, 152],⟨areaIndex (4,7,8),true,(129919/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[162, 156, 0],⟨areaIndex (2,4,8),true,(315919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[142, 169, 189, 192, 188, 0, 154],⟨areaIndex (4,6,8),true,(117549/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(117549/1000000)⟩, ⟨areaIndex (2,4,8),true,(315919/1000000)⟩, ⟨areaIndex (4,7,8),true,(129919/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(282757/1000000)⟩, ⟨areaIndex (4,6,7),true,(96757/1000000)⟩, ⟨areaIndex (2,4,8),true,(157959/500000)⟩,
   ⟨areaIndex (5,6,7),true,(61507/500000)⟩, ⟨areaIndex (4,7,8),true,(64959/500000)⟩, ⟨areaIndex (4,5,6),true,(60709/200000)⟩,
   ⟨areaIndex (2,4,8),true,(157957/500000)⟩, ⟨areaIndex (4,7,8),true,(64957/500000)⟩, ⟨areaIndex (4,6,8),true,(23509/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 25,[149, 0, 148],⟨areaIndex (4,5,6),true,(303549/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,6),true,(303549/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(79847/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,4,6),true,(282757/1000000)⟩, ⟨areaIndex (3,5,9),true,(20809/50000)⟩, ⟨areaIndex (4,5,6),true,(303549/1000000)⟩]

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
  have hsub : exported.all (state11.contains) = true := by decide +kernel
  intro e he
  exact hb12 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmmStage0
