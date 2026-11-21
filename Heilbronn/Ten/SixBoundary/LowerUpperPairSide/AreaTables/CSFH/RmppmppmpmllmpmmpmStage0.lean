module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLmpmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((347/500),(881577/1000000)), ((736291/1000000),(907/1000)), ((347/500),(881577/1000000)), ((736291/1000000),(1)), ((13659/100000),(114209/200000)), ((73857/500000),(9181/15625)), ((209057/500000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((13893/100000),(679461/2000000)), ((321399/500000),(894087/1000000)), ((418487/500000),(1)), ((119863/1000000),(251971/500000))]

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
   Bracket.fact (0,3,6) false, Bracket.fact (1,4,6) true, Bracket.fact (6,7,9) false,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (0,6,8) true,
   Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (5,6,9) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(401149209/500000000)⟩, ⟨areaIndex (2,5,9),false,(163933937/250000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩, ⟨areaIndex (2,3,5),false,(467729/500000)⟩,
   ⟨areaIndex (1,8,9),false,(79560282773/100000000000)⟩, ⟨areaIndex (1,5,9),false,(94756914969/100000000000)⟩, ⟨areaIndex (1,5,8),false,(65707205093/200000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(48389/62500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩, ⟨areaIndex (0,1,7),false,(76655357151/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(708539/2000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(915083264849/2000000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(736291/1000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,6,9),true,(93/1000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(36258726689/100000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(736291/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(89281/250000)⟩,
   ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (401149209/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (163933937/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (153/500) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (120431961/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (467729/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (79560282773/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (94756914969/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (65707205093/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (48389/62500) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (76655357151/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (708539/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (915083264849/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (736291/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (36258726689/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (736291/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (89281/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (155507567359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,5) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,5,9) 6

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,6⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,4,5,6,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,1,4,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,1,5,6,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 2 1 3 4 6

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 5 6 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 9 2 5 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 5 1 3 4 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 7 2 3 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 5 9 2 3 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 5 9 2 4 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 6 7 1 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 0 2 3 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 1 2 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 9 1 4 5 6

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,1,4,6)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,3,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,4,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,5,6,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,5,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (3,5,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (4,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (4,6,7,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (5,6,7,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((1),[(0,1,4),(0,1,7)]), ((-1023/1000),[(0,1,4)]), ((-1023/1000),[(0,4,7)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 4) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (1,2,4) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,5,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (4,5,6) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (4,5,7) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 1 7 2 3 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 7 8 1 2 4 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 7 9 1 3 4 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 7 9 2 3 4 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (3,5,8,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,2,3,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (4,6,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,2,3) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,4,6) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (3,6,9) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[19, 73, 70],⟨areaIndex (2,3,6),false,(658493/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 58, 57],⟨areaIndex (4,5,6),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 58, 55],⟨areaIndex (5,6,9),false,(76157/100000)⟩⟩, .regular ⟨.polynomial 3,[78, 73, 76, 75, 22],⟨areaIndex (0,4,6),true,(5847/62500)⟩⟩,
   .regular ⟨.polynomial 4,[67, 59, 63, 62, 15],⟨areaIndex (1,4,9),true,(154891/500000)⟩⟩, .regular ⟨.polynomial 5,[62, 60, 0, 61, 14],⟨areaIndex (1,6,9),true,(105891/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[84, 53, 82, 70, 20],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 7,[69, 30, 62, 40, 15],⟨areaIndex (3,5,9),true,(202439/500000)⟩⟩,
   .regular ⟨.polynomial 8,[66, 31, 63, 36, 16],⟨areaIndex (4,5,9),true,(196453/500000)⟩⟩, .regular ⟨.polynomial 9,[60, 32, 51, 42, 9],⟨areaIndex (2,5,8),true,(117689/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[65, 32, 4, 34, 7],⟨areaIndex (1,7,9),true,(97679/1000000)⟩⟩, .regular ⟨.polynomial 11,[74, 84, 48, 89, 68, 87, 29],⟨areaIndex (1,3,6),true,(12527/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(12527/125000)⟩, ⟨areaIndex (1,7,9),true,(97679/1000000)⟩, ⟨areaIndex (2,5,8),true,(117689/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(196453/500000)⟩, ⟨areaIndex (3,5,9),true,(202439/500000)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩,
   ⟨areaIndex (1,6,9),true,(105891/1000000)⟩, ⟨areaIndex (1,4,9),true,(154891/500000)⟩, ⟨areaIndex (0,4,6),true,(5847/62500)⟩,
   ⟨areaIndex (5,6,9),false,(76157/100000)⟩, ⟨areaIndex (4,5,6),false,(695577/1000000)⟩, ⟨areaIndex (2,3,6),false,(658493/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34, 74, 36, 0, 38, 73, 22],⟨areaIndex (5,6,7),true,(147373/1000000)⟩⟩, .regular ⟨.polynomial 13,[38, 77, 53, 68, 3, 2, 19],⟨areaIndex (2,5,7),true,(106443/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[77, 0, 50, 81, 75, 60, 19],⟨areaIndex (1,4,7),true,(115277/1000000)⟩⟩, .regular ⟨.polynomial 15,[7, 60, 57, 51, 62, 44, 20],⟨areaIndex (4,7,9),true,(47863/500000)⟩⟩,
   .regular ⟨.polynomial 16,[65, 39, 56, 8, 64, 40, 17],⟨areaIndex (3,7,8),true,(67751/500000)⟩⟩, .regular ⟨.polynomial 17,[62, 40, 57, 8, 61, 41, 18],⟨areaIndex (4,7,8),true,(59579/500000)⟩⟩,
   .regular ⟨.polynomial 18,[81, 5, 56, 72, 76, 50, 29],⟨areaIndex (4,6,7),true,(3927/40000)⟩⟩, .regular ⟨.polynomial 19,[95, 44, 90, 59, 93, 2, 24],⟨areaIndex (0,7,8),true,(9057/62500)⟩⟩,
   .regular ⟨.polynomial 20,[87, 41, 75, 60, 84, 45, 21],⟨areaIndex (1,7,8),true,(30237/200000)⟩⟩, .regular ⟨.polynomial 21,[79, 43, 77, 5, 78, 45, 19],⟨areaIndex (1,7,9),true,(59011/500000)⟩⟩,
   .regular ⟨.polynomial 22,[99, 18, 79],⟨areaIndex (0,1,4),true,(4368/15625)⟩⟩, .regular ⟨.polynomial 23,[88, 8, 68],⟨areaIndex (1,2,4),true,(301277/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(301277/1000000)⟩, ⟨areaIndex (0,1,4),true,(4368/15625)⟩, ⟨areaIndex (1,7,9),true,(59011/500000)⟩,
   ⟨areaIndex (1,7,8),true,(30237/200000)⟩, ⟨areaIndex (0,7,8),true,(9057/62500)⟩, ⟨areaIndex (4,6,7),true,(3927/40000)⟩,
   ⟨areaIndex (4,7,8),true,(59579/500000)⟩, ⟨areaIndex (3,7,8),true,(67751/500000)⟩, ⟨areaIndex (4,7,9),true,(47863/500000)⟩,
   ⟨areaIndex (1,4,7),true,(115277/1000000)⟩, ⟨areaIndex (2,5,7),true,(106443/1000000)⟩, ⟨areaIndex (5,6,7),true,(147373/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[85, 2, 55],⟨areaIndex (1,3,9),true,(152011/500000)⟩⟩, .regular ⟨.polynomial 25,[10, 3, 9],⟨areaIndex (1,4,9),true,(13161/40000)⟩⟩,
   .regular ⟨.polynomial 26,[82, 80, 13],⟨areaIndex (1,5,7),true,(333373/1000000)⟩⟩, .regular ⟨.polynomial 27,[35, 82, 50],⟨areaIndex (1,8,9),true,(458463/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[61, 11, 53],⟨areaIndex (3,5,7),true,(160751/500000)⟩⟩, .regular ⟨.polynomial 29,[57, 11, 54],⟨areaIndex (4,5,7),true,(152579/500000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 14, 52],⟨areaIndex (4,6,9),true,(286901/1000000)⟩⟩, .regular ⟨.polynomial 31,[18, 55, 53],⟨areaIndex (5,6,9),true,(333373/1000000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,4), areaIndex (0,1,7), areaIndex (0,4,7), (1023/1000)⟩ [9, 52] ⟨areaIndex (0,4,7),true,(34963/200000)⟩, .regular ⟨.polynomial 33,[71],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,3,9, false⟩,[53, 84, 104, 107, 51, 38],⟨areaIndex (3,6,9),false,(128059/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[54, 85, 105, 108, 104, 79, 70],⟨areaIndex (4,6,8),true,(30443/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(30443/250000)⟩, ⟨areaIndex (3,6,9),false,(128059/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,4,7),true,(34963/200000)⟩, ⟨areaIndex (5,6,9),true,(333373/1000000)⟩, ⟨areaIndex (4,6,9),true,(286901/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(152579/500000)⟩, ⟨areaIndex (3,5,7),true,(160751/500000)⟩, ⟨areaIndex (1,8,9),true,(458463/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(333373/1000000)⟩, ⟨areaIndex (1,4,9),true,(13161/40000)⟩, ⟨areaIndex (1,3,9),true,(152011/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 6,4,9, false⟩,[55, 86, 106, 109, 52, 38, 70],⟨areaIndex (4,6,9),false,(709743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[53, 21, 105, 4, 115, 13, 101],⟨areaIndex (1,2,7),true,(115007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[53, 59, 106, 18, 110, 73, 72],⟨areaIndex (3,4,7),true,(25127/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[52, 84, 24, 1, 14, 86, 73],⟨areaIndex (3,7,9),true,(118293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,5), 6,3,4, false⟩,[52, 83, 96, 106, 103, 92, 78],⟨areaIndex (3,4,6),true,(20887/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[51, 1, 19, 102, 98, 0, 10],⟨areaIndex (4,6,7),true,(60267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,1,9, false⟩,[51, 72, 98, 99, 16, 97],⟨areaIndex (1,6,9),true,(107921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[52, 73, 99, 100, 104, 4, 14],⟨areaIndex (3,6,7),true,(117897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,3,4, false⟩,[51, 12, 1, 100, 107, 82, 78],⟨areaIndex (3,4,6),true,(117621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[51, 66, 23, 24, 108, 80, 79],⟨areaIndex (3,4,7),true,(5059/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[12, 79, 36, 94, 12],⟨areaIndex (2,3,8),false,(696311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[13, 80, 37, 95, 99, 50],⟨areaIndex (2,4,8),false,(165357/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(165357/250000)⟩, ⟨areaIndex (2,3,8),false,(696311/1000000)⟩, ⟨areaIndex (3,4,7),true,(5059/50000)⟩,
   ⟨areaIndex (3,4,6),true,(117621/1000000)⟩, ⟨areaIndex (3,6,7),true,(117897/1000000)⟩, ⟨areaIndex (1,6,9),true,(107921/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(60267/500000)⟩, ⟨areaIndex (3,4,6),true,(20887/200000)⟩, ⟨areaIndex (3,7,9),true,(118293/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(25127/250000)⟩, ⟨areaIndex (1,2,7),true,(115007/1000000)⟩, ⟨areaIndex (4,6,9),false,(709743/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[47, 4, 89, 97, 92, 83, 12],⟨areaIndex (4,7,8),true,(143841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 32, 89, 98, 100, 39],⟨areaIndex (2,5,7),true,(57029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[53, 20, 0, 95, 97, 84, 42],⟨areaIndex (3,7,9),true,(1259/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[54, 79, 41, 95, 98, 85, 43],⟨areaIndex (3,8,9),true,(21833/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 3, 92, 97, 98, 42],⟨areaIndex (2,5,7),true,(114127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[53, 76, 1, 86, 19, 100],⟨areaIndex (2,3,8),false,(685947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,2, false⟩,[19, 76, 3, 10, 130, 127, 47],⟨areaIndex (0,2,7),true,(182587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[18, 77, 39, 13, 31, 121, 119],⟨areaIndex (1,2,7),true,(120291/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[0, 41, 101],⟨areaIndex (1,2,4),true,(41071/125000)⟩⟩, .regular ⟨.polynomial 35,[4, 96, 81],⟨areaIndex (2,5,9),true,(300127/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[86, 22, 85],⟨areaIndex (4,5,6),true,(76943/250000)⟩⟩, .regular ⟨.polynomial 37,[87, 10, 84],⟨areaIndex (4,5,7),true,(329841/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(329841/1000000)⟩, ⟨areaIndex (4,5,6),true,(76943/250000)⟩, ⟨areaIndex (2,5,9),true,(300127/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(41071/125000)⟩, ⟨areaIndex (1,2,7),true,(120291/1000000)⟩, ⟨areaIndex (0,2,7),true,(182587/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(685947/1000000)⟩, ⟨areaIndex (2,5,7),true,(114127/1000000)⟩, ⟨areaIndex (3,8,9),true,(21833/100000)⟩,
   ⟨areaIndex (3,7,9),true,(1259/10000)⟩, ⟨areaIndex (2,5,7),true,(57029/500000)⟩, ⟨areaIndex (4,7,8),true,(143841/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[136, 105, 5, 112, 78],⟨areaIndex (2,3,7),true,(97739/1000000)⟩⟩, .regular ⟨.polynomial 9,[112, 84, 3, 94, 61],⟨areaIndex (2,5,8),true,(60069/500000)⟩⟩,
   .regular ⟨.polynomial 39,[122, 87, 41, 95, 70],⟨areaIndex (3,7,8),true,(29087/200000)⟩⟩, .regular ⟨.polynomial 40,[123, 86, 35, 96, 71],⟨areaIndex (3,8,9),true,(232417/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[127, 137, 19, 142, 121, 140, 82],⟨areaIndex (1,3,6),true,(102813/1000000)⟩⟩, .regular ⟨.polynomial 12,[87, 127, 89, 0, 33, 126, 75],⟨areaIndex (5,6,7),true,(154899/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[118, 39, 104, 10, 112, 127, 32],⟨areaIndex (1,4,7),true,(127021/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 92, 125, 107, 134, 18, 70],⟨areaIndex (1,7,8),true,(38349/250000)⟩⟩,
   .regular ⟨.polynomial 43,[131, 92, 106, 46, 126, 17, 79],⟨areaIndex (4,7,9),true,(22927/200000)⟩⟩, .regular ⟨.polynomial 21,[127, 91, 125, 0, 126, 93, 67],⟨areaIndex (1,7,9),true,(2411/20000)⟩⟩,
   .regular ⟨.polynomial 44,[122, 94, 108, 109, 116, 19, 36],⟨areaIndex (4,7,9),true,(29503/250000)⟩⟩, .regular ⟨.polynomial 23,[15, 4, 116],⟨areaIndex (1,2,4),true,(42539/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(42539/125000)⟩, ⟨areaIndex (4,7,9),true,(29503/250000)⟩, ⟨areaIndex (1,7,9),true,(2411/20000)⟩,
   ⟨areaIndex (4,7,9),true,(22927/200000)⟩, ⟨areaIndex (1,7,8),true,(38349/250000)⟩, ⟨areaIndex (1,4,7),true,(127021/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(154899/1000000)⟩, ⟨areaIndex (1,3,6),true,(102813/1000000)⟩, ⟨areaIndex (3,8,9),true,(232417/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(29087/200000)⟩, ⟨areaIndex (2,5,8),true,(60069/500000)⟩, ⟨areaIndex (2,3,7),true,(97739/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 25,[5, 2, 1],⟨areaIndex (1,4,9),true,(365583/1000000)⟩⟩, .regular ⟨.polynomial 26,[129, 127, 7],⟨areaIndex (1,5,7),true,(340899/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[107, 11, 99],⟨areaIndex (3,5,7),true,(66287/200000)⟩⟩, .regular ⟨.polynomial 45,[108, 11, 98],⟨areaIndex (3,5,9),true,(418417/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[34, 5, 98],⟨areaIndex (4,6,9),true,(165773/500000)⟩⟩, .regular ⟨.polynomial 31,[11, 101, 99],⟨areaIndex (5,6,9),true,(340899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[88, 27, 8, 139, 135, 33, 1],⟨areaIndex (4,6,7),true,(128731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,1,9, false⟩,[88, 20, 135, 136, 6, 134],⟨areaIndex (1,6,9),true,(55889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[89, 21, 136, 137, 141, 34, 5],⟨areaIndex (3,6,7),true,(14877/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,3,4, false⟩,[88, 3, 1, 137, 144, 119, 115],⟨areaIndex (3,4,6),true,(118177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[28, 19, 122, 21, 133, 20],⟨areaIndex (2,5,7),true,(116943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[86, 23, 0, 128, 130, 117, 7],⟨areaIndex (3,7,9),true,(127329/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(127329/1000000)⟩, ⟨areaIndex (2,5,7),true,(116943/1000000)⟩, ⟨areaIndex (3,4,6),true,(118177/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(14877/125000)⟩, ⟨areaIndex (1,6,9),true,(55889/500000)⟩, ⟨areaIndex (4,6,7),true,(128731/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(340899/1000000)⟩, ⟨areaIndex (4,6,9),true,(165773/500000)⟩, ⟨areaIndex (3,5,9),true,(418417/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(66287/200000)⟩, ⟨areaIndex (1,5,7),true,(340899/1000000)⟩, ⟨areaIndex (1,4,9),true,(365583/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,6,9), 7,0,2, false⟩,[49, 106, 0, 3, 160, 157, 77],⟨areaIndex (0,2,7),true,(11413/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[48, 107, 14, 6, 13, 151, 149],⟨areaIndex (1,2,7),true,(62703/500000)⟩⟩,
   .regular ⟨.polynomial 38,[162, 131, 1, 138, 104],⟨areaIndex (2,3,7),true,(97741/1000000)⟩⟩, .regular ⟨.polynomial 39,[147, 112, 19, 120, 95],⟨areaIndex (3,7,8),true,(146061/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[151, 161, 6, 166, 145, 164, 106],⟨areaIndex (1,3,6),true,(12859/125000)⟩⟩, .regular ⟨.polynomial 12,[111, 151, 113, 0, 11, 150, 99],⟨areaIndex (5,6,7),true,(77951/500000)⟩⟩,
   .regular ⟨.polynomial 41,[142, 16, 128, 4, 136, 151, 56],⟨areaIndex (1,4,7),true,(8033/62500)⟩⟩, .regular ⟨.polynomial 21,[149, 113, 147, 20, 148, 115, 89],⟨areaIndex (1,7,9),true,(121001/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[144, 116, 130, 131, 138, 8, 58],⟨areaIndex (4,7,9),true,(23821/200000)⟩⟩, .regular ⟨.polynomial 46,[7, 154, 6],⟨areaIndex (1,2,3),true,(316147/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 3, 139],⟨areaIndex (1,2,4),true,(173467/500000)⟩⟩, .regular ⟨.polynomial 25,[4, 3, 2],⟨areaIndex (1,4,9),true,(184317/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(184317/500000)⟩, ⟨areaIndex (1,2,4),true,(173467/500000)⟩, ⟨areaIndex (1,2,3),true,(316147/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(23821/200000)⟩, ⟨areaIndex (1,7,9),true,(121001/1000000)⟩, ⟨areaIndex (1,4,7),true,(8033/62500)⟩,
   ⟨areaIndex (5,6,7),true,(77951/500000)⟩, ⟨areaIndex (1,3,6),true,(12859/125000)⟩, ⟨areaIndex (3,7,8),true,(146061/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(97741/1000000)⟩, ⟨areaIndex (1,2,7),true,(62703/500000)⟩, ⟨areaIndex (0,2,7),true,(11413/62500)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[152, 150, 6],⟨areaIndex (1,5,7),true,(170951/500000)⟩⟩, .regular ⟨.polynomial 28,[130, 9, 122],⟨areaIndex (3,5,7),true,(332061/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[19, 5, 120],⟨areaIndex (4,6,9),true,(85209/250000)⟩⟩, .regular ⟨.polynomial 31,[9, 123, 121],⟨areaIndex (5,6,9),true,(170951/500000)⟩⟩,
   .regular ⟨.polynomial 47,[6],⟨areaIndex (1,2,5),true,(316147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[111, 17, 9, 162, 158, 19, 2],⟨areaIndex (4,6,7),true,(13007/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,1,9, false⟩,[111, 43, 158, 159, 6, 157],⟨areaIndex (1,6,9),true,(1121/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[112, 44, 159, 160, 164, 57, 5],⟨areaIndex (3,6,7),true,(59541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,3,4, false⟩,[111, 4, 1, 160, 167, 142, 138],⟨areaIndex (3,4,6),true,(118251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[104, 1, 146, 18, 149, 140, 69],⟨areaIndex (4,7,8),true,(72259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,2, false⟩,[71, 128, 22, 2, 182, 179, 99],⟨areaIndex (0,2,7),true,(18261/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[70, 129, 14, 5, 12, 173, 171],⟨areaIndex (1,2,7),true,(126273/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(126273/1000000)⟩, ⟨areaIndex (0,2,7),true,(18261/100000)⟩, ⟨areaIndex (4,7,8),true,(72259/500000)⟩,
   ⟨areaIndex (3,4,6),true,(118251/1000000)⟩, ⟨areaIndex (3,6,7),true,(59541/500000)⟩, ⟨areaIndex (1,6,9),true,(1121/10000)⟩,
   ⟨areaIndex (4,6,7),true,(13007/100000)⟩, ⟨areaIndex (1,2,5),true,(316147/1000000)⟩, ⟨areaIndex (5,6,9),true,(170951/500000)⟩,
   ⟨areaIndex (4,6,9),true,(85209/250000)⟩, ⟨areaIndex (3,5,7),true,(332061/1000000)⟩, ⟨areaIndex (1,5,7),true,(170951/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[0, 17, 153],⟨areaIndex (1,2,4),true,(347801/1000000)⟩⟩, .regular ⟨.polynomial 48,[7, 16, 131],⟨areaIndex (4,6,9),true,(13687/40000)⟩⟩,
   .regular ⟨.polynomial 38,[186, 155, 3, 162, 128],⟨areaIndex (2,3,7),true,(48871/500000)⟩⟩, .regular ⟨.polynomial 11,[174, 184, 6, 189, 168, 187, 129],⟨areaIndex (1,3,6),true,(643/6250)⟩⟩,
   .regular ⟨.polynomial 12,[134, 174, 136, 0, 12, 173, 122],⟨areaIndex (5,6,7),true,(31207/200000)⟩⟩, .regular ⟨.polynomial 41,[165, 16, 151, 5, 159, 174, 79],⟨areaIndex (1,4,7),true,(32187/250000)⟩⟩,
   .regular ⟨.polynomial 42,[5, 139, 172, 154, 13, 8, 117],⟨areaIndex (1,7,8),true,(2527/15625)⟩⟩, .regular ⟨.polynomial 21,[173, 137, 171, 22, 172, 139, 113],⟨areaIndex (1,7,9),true,(30287/250000)⟩⟩,
   .regular ⟨.polynomial 23,[8, 2, 161],⟨areaIndex (1,2,4),true,(348021/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 1, 24],⟨areaIndex (1,4,9),true,(369001/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[174, 172, 5],⟨areaIndex (1,5,7),true,(68407/200000)⟩⟩, .regular ⟨.polynomial 31,[6, 143, 141],⟨areaIndex (5,6,9),true,(68407/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(68407/200000)⟩, ⟨areaIndex (1,5,7),true,(68407/200000)⟩, ⟨areaIndex (1,4,9),true,(369001/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(348021/1000000)⟩, ⟨areaIndex (1,7,9),true,(30287/250000)⟩, ⟨areaIndex (1,7,8),true,(2527/15625)⟩,
   ⟨areaIndex (1,4,7),true,(32187/250000)⟩, ⟨areaIndex (5,6,7),true,(31207/200000)⟩, ⟨areaIndex (1,3,6),true,(643/6250)⟩,
   ⟨areaIndex (2,3,7),true,(48871/500000)⟩, ⟨areaIndex (4,6,9),true,(13687/40000)⟩, ⟨areaIndex (1,2,4),true,(347801/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[130, 36, 4, 181, 177, 15, 10],⟨areaIndex (4,6,7),true,(26053/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,1,9, false⟩,[130, 62, 177, 178, 3, 176],⟨areaIndex (1,6,9),true,(56069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,3,4, false⟩,[129, 2, 0, 178, 185, 160, 156],⟨areaIndex (3,4,6),true,(118261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[86, 145, 30, 2, 6, 189, 187],⟨areaIndex (1,2,7),true,(7901/62500)⟩⟩,
   .regular ⟨.polynomial 49,[0, 185, 13],⟨areaIndex (1,2,3),true,(158579/500000)⟩⟩, .regular ⟨.polynomial 48,[4, 32, 147],⟨areaIndex (4,6,9),true,(34237/100000)⟩⟩,
   .regular ⟨.polynomial 39,[186, 151, 11, 159, 134],⟨areaIndex (3,7,8),true,(7421/50000)⟩⟩, .regular ⟨.polynomial 11,[190, 200, 4, 205, 184, 203, 145],⟨areaIndex (1,3,6),true,(102881/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[150, 190, 152, 0, 8, 189, 138],⟨areaIndex (5,6,7),true,(156053/1000000)⟩⟩, .regular ⟨.polynomial 41,[181, 10, 167, 5, 175, 190, 95],⟨areaIndex (1,4,7),true,(6439/50000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 0, 175],⟨areaIndex (1,2,4),true,(87049/250000)⟩⟩, .regular ⟨.polynomial 25,[1, 15, 38],⟨areaIndex (1,4,9),true,(369033/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(369033/1000000)⟩, ⟨areaIndex (1,2,4),true,(87049/250000)⟩, ⟨areaIndex (1,4,7),true,(6439/50000)⟩,
   ⟨areaIndex (5,6,7),true,(156053/1000000)⟩, ⟨areaIndex (1,3,6),true,(102881/1000000)⟩, ⟨areaIndex (3,7,8),true,(7421/50000)⟩,
   ⟨areaIndex (4,6,9),true,(34237/100000)⟩, ⟨areaIndex (1,2,3),true,(158579/500000)⟩, ⟨areaIndex (1,2,7),true,(7901/62500)⟩,
   ⟨areaIndex (3,4,6),true,(118261/1000000)⟩, ⟨areaIndex (1,6,9),true,(56069/500000)⟩, ⟨areaIndex (4,6,7),true,(26053/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[165, 5, 157],⟨areaIndex (3,5,7),true,(16721/50000)⟩⟩, .regular ⟨.polynomial 31,[4, 157, 155],⟨areaIndex (5,6,9),true,(342053/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[9],⟨areaIndex (1,2,5),true,(158579/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[145, 51, 19, 196, 192, 12, 9],⟨areaIndex (4,6,7),true,(32573/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,1,9, false⟩,[145, 77, 192, 193, 4, 191],⟨areaIndex (1,6,9),true,(56071/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[146, 78, 193, 194, 198, 91, 4],⟨areaIndex (3,6,7),true,(11933/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,3,4, false⟩,[145, 4, 1, 194, 201, 176, 172],⟨areaIndex (3,4,6),true,(59131/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[138, 1, 180, 28, 183, 174, 103],⟨areaIndex (4,7,8),true,(144617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[103, 162, 47, 4, 9, 206, 204],⟨areaIndex (1,2,7),true,(126439/1000000)⟩⟩, .regular ⟨.polynomial 34,[0, 11, 186],⟨areaIndex (1,2,4),true,(348219/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 49, 164],⟨areaIndex (4,6,9),true,(342397/1000000)⟩⟩, .regular ⟨.polynomial 42,[1, 168, 201, 183, 8, 3, 146],⟨areaIndex (1,7,8),true,(80987/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(80987/500000)⟩, ⟨areaIndex (4,6,9),true,(342397/1000000)⟩, ⟨areaIndex (1,2,4),true,(348219/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(126439/1000000)⟩, ⟨areaIndex (4,7,8),true,(144617/1000000)⟩, ⟨areaIndex (3,4,6),true,(59131/500000)⟩,
   ⟨areaIndex (3,6,7),true,(11933/100000)⟩, ⟨areaIndex (1,6,9),true,(56071/500000)⟩, ⟨areaIndex (4,6,7),true,(32573/250000)⟩,
   ⟨areaIndex (1,2,5),true,(158579/500000)⟩, ⟨areaIndex (5,6,9),true,(342053/1000000)⟩, ⟨areaIndex (3,5,7),true,(16721/50000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[154, 60, 28, 205, 201, 5, 1],⟨areaIndex (4,6,7),true,(16287/125000)⟩⟩, .regular ⟨.polynomial 50,[190, 186, 0],⟨areaIndex (2,4,6),true,(39537/125000)⟩⟩,
   .regular ⟨.polynomial 39,[206, 171, 2, 179, 154],⟨areaIndex (3,7,8),true,(148489/1000000)⟩⟩, .regular ⟨.polynomial 28,[180, 0, 172],⟨areaIndex (3,5,7),true,(334489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[157, 89, 204, 205, 209, 102, 0],⟨areaIndex (3,6,7),true,(59669/500000)⟩⟩, .regular ⟨.polynomial 51,[0, 65, 171],⟨areaIndex (3,6,9),true,(339667/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(339667/1000000)⟩, ⟨areaIndex (3,6,7),true,(59669/500000)⟩, ⟨areaIndex (3,5,7),true,(334489/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(148489/1000000)⟩, ⟨areaIndex (2,4,6),true,(39537/125000)⟩, ⟨areaIndex (4,6,7),true,(16287/125000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(39537/125000)⟩, ⟨areaIndex (3,5,9),true,(418417/1000000)⟩,
   ⟨areaIndex (3,6,9),true,(339667/1000000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state12.contains) = true := by decide +kernel
  intro e he
  exact hb13 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmmpmStage0
