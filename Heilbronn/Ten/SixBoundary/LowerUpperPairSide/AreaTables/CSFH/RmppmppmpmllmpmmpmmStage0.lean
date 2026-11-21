module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLmpmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((347/500),(881577/1000000)), ((736291/1000000),(907/1000)), ((347/500),(881577/1000000)), ((736291/1000000),(1)), ((136911/1000000),(565281/1000000)), ((148497/1000000),(584541/1000000)), ((17583/40000),(788577/1000000)), ((234629/1000000),(117717/200000)), ((13893/100000),(679461/2000000)), ((12857/20000),(894087/1000000)), ((418487/500000),(1)), ((119863/1000000),(503731/1000000))]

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
   Bracket.fact (0,6,9) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(401149209/500000000)⟩, ⟨areaIndex (2,5,9),false,(327794657/500000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(79560282773/100000000000)⟩, ⟨areaIndex (1,5,9),false,(189509369609/200000000000)⟩, ⟨areaIndex (1,5,8),false,(65707205093/200000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(48389/62500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,8),false,(598018766157/2000000000000)⟩,
   ⟨areaIndex (0,5,7),false,(694055795049/1000000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩, ⟨areaIndex (0,1,7),false,(76655357151/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,6),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(708539/2000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(915115088849/2000000000000)⟩, ⟨areaIndex (2,3,5),true,(736291/1000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,8),true,(1450535083/4000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(736291/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(89281/250000)⟩,
   ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (327794657/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (79560282773/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (189509369609/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (598018766157/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (694055795049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (915115088849/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (1450535083/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,9) 6

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,4,5) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,6,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,3,5,6,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,3,6,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,1,4,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,1,2,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,5,6⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,3,6,7⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 2 3 6 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 9 1 3 4 6

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 9 1 3 7 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 9 1 4 5 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 3 0 5 7 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 3 0 7 8 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 3 5 6 7 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 1 6 0 3 4 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 1 6 0 5 7 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 7 0 3 4 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 7 0 5 8 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 5 8 0 1 3 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 9 2 3 7 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 6 9 0 2 3 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 7 9 1 4 5 6

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 8 9 0 1 3 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,1,3,6)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,1,4,6)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,2,3,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,3,6,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,5,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (3,5,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,5,8,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (3,6,7,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (5,6,7,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def terms46 : SignedPoly := [((1),[(0,1,4),(0,1,7)]), ((-1023/1000),[(0,1,4)]), ((-1023/1000),[(0,4,7)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 4) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (0,5,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (3,6,9) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (4,5,6) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 1 6 0 2 3 4

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 7 8 0 3 4 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (3,5,7) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (1,2,3) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   clause46_holds S hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 67, 62],⟨areaIndex (3,6,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 52, 51],⟨areaIndex (4,5,6),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 32, 24],⟨areaIndex (3,8,9),false,(616299/1000000)⟩⟩, .regular ⟨.polynomial 3,[80, 69, 79, 73, 21],⟨areaIndex (0,1,9),true,(107151/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[73, 66, 71, 68, 18],⟨areaIndex (0,4,6),true,(100369/1000000)⟩⟩, .regular ⟨.polynomial 5,[74, 65, 71, 70, 18],⟨areaIndex (0,3,8),true,(195951/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[74, 68, 73, 69, 20],⟨areaIndex (0,5,6),true,(124189/1000000)⟩⟩, .regular ⟨.polynomial 7,[74, 67, 1, 69, 21],⟨areaIndex (0,6,8),true,(105147/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 10, 67, 35, 60],⟨areaIndex (2,5,8),false,(379947/1000000)⟩⟩, .regular ⟨.polynomial 9,[64, 31, 58, 39, 9],⟨areaIndex (1,5,8),true,(82897/500000)⟩⟩,
   .regular ⟨.polynomial 9,[65, 32, 59, 40, 15],⟨areaIndex (3,5,9),true,(202439/500000)⟩⟩, .regular ⟨.polynomial 10,[63, 33, 60, 38, 16],⟨areaIndex (4,5,9),true,(196453/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(196453/500000)⟩, ⟨areaIndex (3,5,9),true,(202439/500000)⟩, ⟨areaIndex (1,5,8),true,(82897/500000)⟩,
   ⟨areaIndex (2,5,8),false,(379947/1000000)⟩, ⟨areaIndex (0,6,8),true,(105147/1000000)⟩, ⟨areaIndex (0,5,6),true,(124189/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(195951/1000000)⟩, ⟨areaIndex (0,4,6),true,(100369/1000000)⟩, ⟨areaIndex (0,1,9),true,(107151/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(616299/1000000)⟩, ⟨areaIndex (4,5,6),false,(695577/1000000)⟩, ⟨areaIndex (3,6,9),false,(601137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[58, 34, 52, 42, 12],⟨areaIndex (2,5,8),true,(117689/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 35, 73, 43, 10],⟨areaIndex (0,5,8),true,(67147/500000)⟩⟩,
   .regular ⟨.polynomial 12,[8, 36, 74, 44, 25],⟨areaIndex (3,8,9),true,(138399/500000)⟩⟩, .regular ⟨.polynomial 13,[60, 39, 52, 45, 6],⟨areaIndex (3,7,8),true,(3369/25000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 51, 76, 73, 19],⟨areaIndex (0,2,9),true,(59349/500000)⟩⟩, .regular ⟨.polynomial 15,[13, 42, 79, 66, 27],⟨areaIndex (1,6,9),true,(53649/500000)⟩⟩,
   .regular ⟨.polynomial 16,[84, 41, 79, 7, 28],⟨areaIndex (3,7,9),true,(116113/1000000)⟩⟩, .regular ⟨.polynomial 17,[85, 40, 81, 0, 18],⟨areaIndex (0,7,9),true,(12533/100000)⟩⟩,
   .regular ⟨.polynomial 18,[86, 40, 0, 5, 29],⟨areaIndex (3,7,9),true,(128171/1000000)⟩⟩, .regular ⟨.polynomial 19,[85, 44, 1, 9, 31],⟨areaIndex (4,7,9),true,(404/3125)⟩⟩,
   .regular ⟨.polynomial 20,[51, 5, 43, 94, 1, 93, 21],⟨areaIndex (0,2,7),true,(72779/500000)⟩⟩, .regular ⟨.polynomial 21,[79, 85, 56, 19, 74, 89, 36],⟨areaIndex (1,3,6),true,(163/1600)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(163/1600)⟩, ⟨areaIndex (0,2,7),true,(72779/500000)⟩, ⟨areaIndex (4,7,9),true,(404/3125)⟩,
   ⟨areaIndex (3,7,9),true,(128171/1000000)⟩, ⟨areaIndex (0,7,9),true,(12533/100000)⟩, ⟨areaIndex (3,7,9),true,(116113/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(53649/500000)⟩, ⟨areaIndex (0,2,9),true,(59349/500000)⟩, ⟨areaIndex (3,7,8),true,(3369/25000)⟩,
   ⟨areaIndex (3,8,9),true,(138399/500000)⟩, ⟨areaIndex (0,5,8),true,(67147/500000)⟩, ⟨areaIndex (2,5,8),true,(117689/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[78, 84, 8, 20, 77, 4, 38],⟨areaIndex (1,7,8),true,(158079/1000000)⟩⟩, .regular ⟨.polynomial 23,[77, 85, 52, 21, 30, 38, 35],⟨areaIndex (1,4,8),true,(115007/500000)⟩⟩,
   .regular ⟨.polynomial 24,[49, 102, 6, 81, 89, 80, 33],⟨areaIndex (0,5,7),true,(64909/250000)⟩⟩, .regular ⟨.polynomial 25,[47, 103, 87, 81, 7, 80, 34],⟨areaIndex (0,7,8),true,(193109/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[49, 83, 51, 4, 53, 82, 35],⟨areaIndex (5,6,7),true,(18449/125000)⟩⟩, .regular ⟨.polynomial 27,[98, 11, 60, 103, 95, 80, 42],⟨areaIndex (1,3,6),true,(25529/250000)⟩⟩,
   .regular ⟨.polynomial 28,[53, 104, 10, 80, 93, 78, 42],⟨areaIndex (1,6,9),true,(122247/1000000)⟩⟩, .regular ⟨.polynomial 29,[100, 67, 62, 8, 97, 74, 44],⟨areaIndex (2,3,7),true,(105143/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 68, 54, 9, 95, 69, 41],⟨areaIndex (2,5,7),true,(116979/1000000)⟩⟩, .regular ⟨.polynomial 31,[109, 57, 87, 19, 106, 63, 38],⟨areaIndex (0,3,7),true,(71659/500000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 56, 71, 23, 79, 57, 35],⟨areaIndex (3,7,8),true,(137257/1000000)⟩⟩, .regular ⟨.polynomial 33,[107, 56, 3, 97, 1, 73, 34],⟨areaIndex (0,2,7),true,(29161/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(29161/200000)⟩, ⟨areaIndex (3,7,8),true,(137257/1000000)⟩, ⟨areaIndex (0,3,7),true,(71659/500000)⟩,
   ⟨areaIndex (2,5,7),true,(116979/1000000)⟩, ⟨areaIndex (2,3,7),true,(105143/1000000)⟩, ⟨areaIndex (1,6,9),true,(122247/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(25529/250000)⟩, ⟨areaIndex (5,6,7),true,(18449/125000)⟩, ⟨areaIndex (0,7,8),true,(193109/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(64909/250000)⟩, ⟨areaIndex (1,4,8),true,(115007/500000)⟩, ⟨areaIndex (1,7,8),true,(158079/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[88, 57, 86, 14, 87, 59, 34],⟨areaIndex (1,7,9),true,(30627/250000)⟩⟩, .regular ⟨.polynomial 35,[113, 57, 91, 97, 110, 22, 40],⟨areaIndex (0,3,7),true,(36523/250000)⟩⟩,
   .regular ⟨.polynomial 36,[112, 105, 8],⟨areaIndex (0,1,3),true,(72029/250000)⟩⟩, .regular ⟨.polynomial 37,[113, 34, 90],⟨areaIndex (0,1,4),true,(286369/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[34, 26, 70],⟨areaIndex (0,3,5),true,(84649/200000)⟩⟩, .regular ⟨.polynomial 39,[99, 95, 9],⟨areaIndex (1,2,3),true,(291143/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 81, 71],⟨areaIndex (2,3,6),true,(291143/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 79, 66],⟨areaIndex (2,5,9),true,(302979/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[74, 9, 68],⟨areaIndex (3,5,7),true,(323257/1000000)⟩⟩, .regular ⟨.polynomial 43,[75, 30, 67],⟨areaIndex (3,5,9),true,(231399/500000)⟩⟩,
   .regular ⟨.polynomial 44,[75, 25, 67],⟨areaIndex (3,6,9),true,(314171/1000000)⟩⟩, .regular ⟨.polynomial 45,[18, 70, 68],⟨areaIndex (5,6,9),true,(41699/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,6,9),true,(41699/125000)⟩, ⟨areaIndex (3,6,9),true,(314171/1000000)⟩, ⟨areaIndex (3,5,9),true,(231399/500000)⟩,
   ⟨areaIndex (3,5,7),true,(323257/1000000)⟩, ⟨areaIndex (2,5,9),true,(302979/1000000)⟩, ⟨areaIndex (2,3,6),true,(291143/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(291143/1000000)⟩, ⟨areaIndex (0,3,5),true,(84649/200000)⟩, ⟨areaIndex (0,1,4),true,(286369/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(72029/250000)⟩, ⟨areaIndex (0,3,7),true,(36523/250000)⟩, ⟨areaIndex (1,7,9),true,(30627/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 46 ⟨areaIndex (0,1,4), areaIndex (0,1,7), areaIndex (0,4,7), (1023/1000)⟩ [8, 67] ⟨areaIndex (0,4,7),true,(89539/500000)⟩, .regular ⟨.polynomial 47,[83],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[68, 7, 117, 121, 115, 92, 82],⟨areaIndex (4,6,8),true,(30443/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[68, 94, 2, 15, 117, 95, 82],⟨areaIndex (3,7,9),true,(156401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[68, 93, 45, 123, 24, 89, 76],⟨areaIndex (6,7,8),true,(104999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, true⟩,[68, 83, 39, 47, 67, 63],⟨areaIndex (0,8,9),false,(772947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,0,2, false⟩,[68, 7, 116, 121, 126, 37],⟨areaIndex (0,2,6),true,(4801/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,0,5, true⟩,[69, 8, 117, 122, 14, 118],⟨areaIndex (0,5,6),true,(66001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,1,2, false⟩,[70, 9, 118, 123, 133, 14, 113],⟨areaIndex (1,2,6),true,(11641/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,5,9, false⟩,[71, 10, 119, 124, 67, 11],⟨areaIndex (5,6,9),false,(308741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[72, 6, 38, 20, 135, 16, 115],⟨areaIndex (1,2,7),true,(31137/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[69, 82, 39, 32, 134, 63],⟨areaIndex (1,5,7),false,(702669/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(702669/1000000)⟩, ⟨areaIndex (1,2,7),true,(31137/250000)⟩, ⟨areaIndex (5,6,9),false,(308741/500000)⟩,
   ⟨areaIndex (1,2,6),true,(11641/100000)⟩, ⟨areaIndex (0,5,6),true,(66001/500000)⟩, ⟨areaIndex (0,2,6),true,(4801/50000)⟩,
   ⟨areaIndex (0,8,9),false,(772947/1000000)⟩, ⟨areaIndex (6,7,8),true,(104999/1000000)⟩, ⟨areaIndex (3,7,9),true,(156401/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(30443/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,4,7),true,(89539/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[6, 80, 40, 32, 129, 92, 91],⟨areaIndex (3,4,7),true,(2513/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[69, 29, 115, 2, 35, 103, 93],⟨areaIndex (4,7,8),true,(148769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[68, 90, 112, 113, 116, 1, 17],⟨areaIndex (3,6,7),true,(118083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[3, 34, 111, 113, 120, 19, 99],⟨areaIndex (2,6,9),true,(120791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,3,4, false⟩,[68, 16, 33, 114, 120, 98, 95],⟨areaIndex (3,4,6),true,(58819/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[68, 85, 28, 40, 121, 97, 96],⟨areaIndex (3,4,7),true,(5059/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[16, 96, 53, 111, 49, 80, 76],⟨areaIndex (0,8,9),false,(382827/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,6,9, true⟩,[17, 97, 54, 112, 3, 66, 9],⟨areaIndex (6,8,9),false,(269831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[68, 90, 53, 98, 114, 24],⟨areaIndex (2,5,8),true,(120469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,2, false⟩,[68, 90, 17, 6, 141, 14, 52],⟨areaIndex (0,2,7),true,(96493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[69, 91, 18, 7, 29, 14, 133],⟨areaIndex (0,5,7),true,(143727/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[70, 92, 19, 8, 65, 63, 131],⟨areaIndex (0,7,8),true,(46973/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(46973/200000)⟩, ⟨areaIndex (0,5,7),true,(143727/500000)⟩, ⟨areaIndex (0,2,7),true,(96493/500000)⟩,
   ⟨areaIndex (2,5,8),true,(120469/1000000)⟩, ⟨areaIndex (6,8,9),false,(269831/500000)⟩, ⟨areaIndex (0,8,9),false,(382827/500000)⟩,
   ⟨areaIndex (3,4,7),true,(5059/50000)⟩, ⟨areaIndex (3,4,6),true,(58819/500000)⟩, ⟨areaIndex (2,6,9),true,(120791/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(118083/1000000)⟩, ⟨areaIndex (4,7,8),true,(148769/1000000)⟩, ⟨areaIndex (3,4,7),true,(2513/25000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[71, 93, 20, 9, 30, 15, 129],⟨areaIndex (1,2,7),true,(8109/62500)⟩⟩, .regular ⟨.barycentric ⟨(6,9,8), 7,0,9, false⟩,[5, 93, 94, 20, 135, 133],⟨areaIndex (0,7,9),true,(135623/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[84, 0, 97],⟨areaIndex (0,5,7),false,(325757/500000)⟩⟩, .regular ⟨.polynomial 49,[12, 23, 96],⟨areaIndex (3,6,9),true,(91871/250000)⟩⟩,
   .regular ⟨.polynomial 50,[103, 25, 102],⟨areaIndex (4,5,6),true,(76943/250000)⟩⟩, .regular ⟨.polynomial 3,[154, 143, 38, 60, 95],⟨areaIndex (0,1,9),true,(116923/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 113, 138, 135, 81],⟨areaIndex (0,2,9),true,(977/8000)⟩⟩, .regular ⟨.polynomial 21,[135, 141, 14, 1, 130, 145, 92],⟨areaIndex (1,3,6),true,(106181/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[132, 140, 107, 2, 85, 93, 90],⟨areaIndex (1,4,8),true,(231047/1000000)⟩⟩, .regular ⟨.polynomial 26,[102, 136, 104, 1, 33, 135, 88],⟨areaIndex (5,6,7),true,(155373/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[154, 133, 129, 156, 151, 25, 99],⟨areaIndex (1,3,6),true,(106239/1000000)⟩⟩, .regular ⟨.polynomial 28,[106, 157, 9, 133, 146, 131, 8],⟨areaIndex (1,6,9),true,(131699/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(131699/1000000)⟩, ⟨areaIndex (1,3,6),true,(106239/1000000)⟩, ⟨areaIndex (5,6,7),true,(155373/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(231047/1000000)⟩, ⟨areaIndex (1,3,6),true,(106181/1000000)⟩, ⟨areaIndex (0,2,9),true,(977/8000)⟩,
   ⟨areaIndex (0,1,9),true,(116923/1000000)⟩, ⟨areaIndex (4,5,6),true,(76943/250000)⟩, ⟨areaIndex (3,6,9),true,(91871/250000)⟩,
   ⟨areaIndex (0,5,7),false,(325757/500000)⟩, ⟨areaIndex (0,7,9),true,(135623/1000000)⟩, ⟨areaIndex (1,2,7),true,(8109/62500)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[153, 120, 115, 14, 150, 127, 97],⟨areaIndex (2,3,7),true,(22031/200000)⟩⟩, .regular ⟨.polynomial 30,[71, 121, 107, 15, 148, 122, 18],⟨areaIndex (2,5,7),true,(124049/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[155, 106, 117, 14, 152, 24, 99],⟨areaIndex (3,7,8),true,(31711/200000)⟩⟩, .regular ⟨.polynomial 36,[161, 154, 4],⟨areaIndex (0,1,3),true,(292239/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 142, 3],⟨areaIndex (1,2,3),true,(332899/1000000)⟩⟩, .regular ⟨.polynomial 41,[3, 125, 112],⟨areaIndex (2,5,9),true,(310049/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[120, 3, 114],⟨areaIndex (3,5,7),true,(68911/200000)⟩⟩, .regular ⟨.polynomial 45,[9, 114, 112],⟨areaIndex (5,6,9),true,(341373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[108, 133, 36, 37, 20, 129, 116],⟨areaIndex (6,7,8),true,(110003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,0,2, false⟩,[107, 17, 155, 160, 165, 14],⟨areaIndex (0,2,6),true,(12053/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,1,2, false⟩,[108, 18, 156, 161, 171, 5, 151],⟨areaIndex (1,2,6),true,(121343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[105, 118, 21, 24, 170, 99],⟨areaIndex (1,5,7),false,(691587/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(691587/1000000)⟩, ⟨areaIndex (1,2,6),true,(121343/1000000)⟩, ⟨areaIndex (0,2,6),true,(12053/125000)⟩,
   ⟨areaIndex (6,7,8),true,(110003/1000000)⟩, ⟨areaIndex (5,6,9),true,(341373/1000000)⟩, ⟨areaIndex (3,5,7),true,(68911/200000)⟩,
   ⟨areaIndex (2,5,9),true,(310049/1000000)⟩, ⟨areaIndex (1,2,3),true,(332899/1000000)⟩, ⟨areaIndex (0,1,3),true,(292239/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(31711/200000)⟩, ⟨areaIndex (2,5,7),true,(124049/1000000)⟩, ⟨areaIndex (2,3,7),true,(22031/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[102, 19, 146, 147, 150, 30, 5],⟨areaIndex (3,6,7),true,(301/2500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[103, 124, 87, 16, 151, 31, 6],⟨areaIndex (3,7,8),true,(80233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[2, 16, 146, 148, 155, 8, 134],⟨areaIndex (2,6,9),true,(122187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,3,4, false⟩,[103, 7, 15, 149, 155, 133, 130],⟨areaIndex (3,4,6),true,(118213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[50, 130, 31, 145, 21, 114, 110],⟨areaIndex (0,8,9),false,(765017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,6,9, true⟩,[51, 131, 32, 146, 2, 100, 43],⟨areaIndex (6,8,9),false,(539469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[102, 124, 87, 132, 148, 12],⟨areaIndex (2,5,8),true,(15161/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,2, false⟩,[102, 124, 51, 6, 175, 9, 24],⟨areaIndex (0,2,7),true,(9701/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[103, 125, 52, 7, 63, 48, 167],⟨areaIndex (0,5,7),true,(14481/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[104, 126, 53, 8, 99, 97, 165],⟨areaIndex (0,7,8),true,(118567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[105, 127, 54, 9, 17, 11, 163],⟨areaIndex (1,2,7),true,(8593/62500)⟩⟩, .regular ⟨.barycentric ⟨(6,9,8), 7,0,9, false⟩,[5, 127, 128, 14, 169, 167],⟨areaIndex (0,7,9),true,(16959/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(16959/125000)⟩, ⟨areaIndex (1,2,7),true,(8593/62500)⟩, ⟨areaIndex (0,7,8),true,(118567/500000)⟩,
   ⟨areaIndex (0,5,7),true,(14481/50000)⟩, ⟨areaIndex (0,2,7),true,(9701/50000)⟩, ⟨areaIndex (2,5,8),true,(15161/125000)⟩,
   ⟨areaIndex (6,8,9),false,(539469/1000000)⟩, ⟨areaIndex (0,8,9),false,(765017/1000000)⟩, ⟨areaIndex (3,4,6),true,(118213/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(122187/1000000)⟩, ⟨areaIndex (3,7,8),true,(80233/500000)⟩, ⟨areaIndex (3,6,7),true,(301/2500)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 53,[138, 10, 132],⟨areaIndex (3,5,7),true,(173233/500000)⟩⟩, .regular ⟨.polynomial 49,[12, 57, 130],⟨areaIndex (3,6,9),true,(369801/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[187, 176, 22, 31, 128],⟨areaIndex (0,1,9),true,(3709/31250)⟩⟩, .regular ⟨.polynomial 14,[0, 146, 171, 168, 114],⟨areaIndex (0,2,9),true,(15343/125000)⟩⟩,
   .regular ⟨.polynomial 21,[168, 174, 12, 1, 163, 178, 125],⟨areaIndex (1,3,6),true,(53247/500000)⟩⟩, .regular ⟨.polynomial 23,[165, 173, 140, 2, 118, 126, 123],⟨areaIndex (1,4,8),true,(231233/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[135, 169, 137, 1, 22, 168, 121],⟨areaIndex (5,6,7),true,(156443/1000000)⟩⟩, .regular ⟨.polynomial 51,[187, 166, 162, 189, 184, 20, 132],⟨areaIndex (1,3,6),true,(107109/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[185, 152, 147, 12, 182, 159, 129],⟨areaIndex (2,3,7),true,(13783/125000)⟩⟩, .regular ⟨.polynomial 30,[103, 153, 139, 13, 180, 154, 16],⟨areaIndex (2,5,7),true,(62139/500000)⟩⟩,
   .regular ⟨.polynomial 36,[192, 185, 2],⟨areaIndex (0,1,3),true,(293109/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 173, 2],⟨areaIndex (1,2,3),true,(21297/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(21297/62500)⟩, ⟨areaIndex (0,1,3),true,(293109/1000000)⟩, ⟨areaIndex (2,5,7),true,(62139/500000)⟩,
   ⟨areaIndex (2,3,7),true,(13783/125000)⟩, ⟨areaIndex (1,3,6),true,(107109/1000000)⟩, ⟨areaIndex (5,6,7),true,(156443/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(231233/1000000)⟩, ⟨areaIndex (1,3,6),true,(53247/500000)⟩, ⟨areaIndex (0,2,9),true,(15343/125000)⟩,
   ⟨areaIndex (0,1,9),true,(3709/31250)⟩, ⟨areaIndex (3,6,9),true,(369801/1000000)⟩, ⟨areaIndex (3,5,7),true,(173233/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[2, 156, 143],⟨areaIndex (2,5,9),true,(155139/500000)⟩⟩, .regular ⟨.polynomial 45,[6, 144, 142],⟨areaIndex (5,6,9),true,(342443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[138, 163, 66, 28, 16, 159, 146],⟨areaIndex (6,7,8),true,(4411/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,0,2, false⟩,[137, 13, 185, 190, 195, 11],⟨areaIndex (0,2,6),true,(48249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,1,2, false⟩,[138, 14, 186, 191, 201, 4, 181],⟨areaIndex (1,2,6),true,(122271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[135, 148, 17, 20, 200, 129],⟨areaIndex (1,5,7),false,(345767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[132, 49, 176, 177, 180, 60, 17],⟨areaIndex (3,6,7),true,(120601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[133, 154, 117, 13, 181, 61, 18],⟨areaIndex (3,7,8),true,(161021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[2, 13, 176, 178, 185, 7, 164],⟨areaIndex (2,6,9),true,(6111/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[79, 159, 26, 174, 17, 143, 139],⟨areaIndex (0,8,9),false,(76487/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,6,9, true⟩,[80, 160, 27, 175, 1, 129, 72],⟨areaIndex (6,8,9),false,(539451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[131, 153, 116, 161, 177, 10],⟨areaIndex (2,5,8),true,(24263/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(24263/200000)⟩, ⟨areaIndex (6,8,9),false,(539451/1000000)⟩, ⟨areaIndex (0,8,9),false,(76487/100000)⟩,
   ⟨areaIndex (2,6,9),true,(6111/50000)⟩, ⟨areaIndex (3,7,8),true,(161021/1000000)⟩, ⟨areaIndex (3,6,7),true,(120601/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(345767/500000)⟩, ⟨areaIndex (1,2,6),true,(122271/1000000)⟩, ⟨areaIndex (0,2,6),true,(48249/500000)⟩,
   ⟨areaIndex (6,7,8),true,(4411/40000)⟩, ⟨areaIndex (5,6,9),true,(342443/1000000)⟩, ⟨areaIndex (2,5,9),true,(155139/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,6,9), 7,0,2, false⟩,[131, 153, 80, 5, 204, 8, 20],⟨areaIndex (0,2,7),true,(194201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,5, true⟩,[132, 154, 81, 6, 92, 77, 196],⟨areaIndex (0,5,7),true,(18113/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,8, true⟩,[133, 155, 82, 7, 128, 126, 194],⟨areaIndex (0,7,8),true,(237331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[134, 156, 83, 8, 15, 10, 192],⟨areaIndex (1,2,7),true,(2171/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(6,9,8), 7,0,9, false⟩,[5, 156, 157, 13, 198, 196],⟨areaIndex (0,7,9),true,(33919/250000)⟩⟩, .regular ⟨.polynomial 53,[167, 9, 161],⟨areaIndex (3,5,7),true,(347021/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 86, 159],⟨areaIndex (3,6,9),true,(185001/500000)⟩⟩, .regular ⟨.polynomial 3,[216, 205, 20, 27, 157],⟨areaIndex (0,1,9),true,(119029/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 175, 200, 197, 143],⟨areaIndex (0,2,9),true,(7679/62500)⟩⟩, .regular ⟨.polynomial 23,[193, 201, 168, 1, 146, 154, 151],⟨areaIndex (1,4,8),true,(231269/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[163, 197, 165, 26, 20, 196, 149],⟨areaIndex (5,6,7),true,(31333/200000)⟩⟩, .regular ⟨.polynomial 51,[215, 194, 190, 217, 212, 18, 160],⟨areaIndex (1,3,6),true,(13409/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,6),true,(13409/125000)⟩, ⟨areaIndex (5,6,7),true,(31333/200000)⟩, ⟨areaIndex (1,4,8),true,(231269/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(7679/62500)⟩, ⟨areaIndex (0,1,9),true,(119029/1000000)⟩, ⟨areaIndex (3,6,9),true,(185001/500000)⟩,
   ⟨areaIndex (3,5,7),true,(347021/1000000)⟩, ⟨areaIndex (0,7,9),true,(33919/250000)⟩, ⟨areaIndex (1,2,7),true,(2171/15625)⟩,
   ⟨areaIndex (0,7,8),true,(237331/1000000)⟩, ⟨areaIndex (0,5,7),true,(18113/62500)⟩, ⟨areaIndex (0,2,7),true,(194201/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[213, 180, 175, 11, 210, 187, 157],⟨areaIndex (2,3,7),true,(110283/1000000)⟩⟩, .regular ⟨.polynomial 30,[131, 181, 167, 12, 208, 182, 15],⟨areaIndex (2,5,7),true,(31081/250000)⟩⟩,
   .regular ⟨.polynomial 36,[220, 213, 2],⟨areaIndex (0,1,3),true,(36659/125000)⟩⟩, .regular ⟨.polynomial 39,[11, 201, 2],⟨areaIndex (1,2,3),true,(342227/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 184, 171],⟨areaIndex (2,5,9),true,(77581/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,7,8, false⟩,[165, 190, 93, 25, 14, 186, 173],⟨areaIndex (6,7,8),true,(110299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,0,2, false⟩,[164, 11, 212, 217, 222, 9],⟨areaIndex (0,2,6),true,(1508/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,1,2, false⟩,[165, 12, 213, 218, 228, 3, 208],⟨areaIndex (1,2,6),true,(61223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,5, false⟩,[162, 175, 15, 18, 227, 156],⟨areaIndex (1,5,7),false,(69153/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[159, 76, 203, 204, 207, 87, 15],⟨areaIndex (3,6,7),true,(6033/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[160, 181, 144, 12, 208, 88, 16],⟨areaIndex (3,7,8),true,(161177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[2, 12, 203, 205, 212, 6, 191],⟨areaIndex (2,6,9),true,(61113/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(61113/500000)⟩, ⟨areaIndex (3,7,8),true,(161177/1000000)⟩, ⟨areaIndex (3,6,7),true,(6033/50000)⟩,
   ⟨areaIndex (1,5,7),false,(69153/100000)⟩, ⟨areaIndex (1,2,6),true,(61223/500000)⟩, ⟨areaIndex (0,2,6),true,(1508/15625)⟩,
   ⟨areaIndex (6,7,8),true,(110299/1000000)⟩, ⟨areaIndex (2,5,9),true,(77581/250000)⟩, ⟨areaIndex (1,2,3),true,(342227/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(36659/125000)⟩, ⟨areaIndex (2,5,7),true,(31081/250000)⟩, ⟨areaIndex (2,3,7),true,(110283/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,6,9, true⟩,[106, 186, 24, 201, 0, 155, 98],⟨areaIndex (6,8,9),false,(10789/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[157, 179, 142, 187, 203, 8],⟨areaIndex (2,5,8),true,(3033/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,2, false⟩,[157, 179, 106, 4, 230, 7, 17],⟨areaIndex (0,2,7),true,(48559/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[158, 180, 107, 5, 11, 7, 216],⟨areaIndex (1,2,7),true,(69609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(6,9,8), 7,0,9, false⟩,[3, 180, 181, 10, 222, 220],⟨areaIndex (0,7,9),true,(135677/1000000)⟩⟩, .regular ⟨.polynomial 53,[191, 6, 185],⟨areaIndex (3,5,7),true,(347177/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 110, 183],⟨areaIndex (3,6,9),true,(370061/1000000)⟩⟩, .regular ⟨.polynomial 3,[240, 229, 16, 22, 181],⟨areaIndex (0,1,9),true,(59547/500000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 199, 224, 221, 167],⟨areaIndex (0,2,9),true,(61443/500000)⟩⟩, .regular ⟨.polynomial 23,[217, 225, 192, 1, 170, 178, 175],⟨areaIndex (1,4,8),true,(57819/250000)⟩⟩,
   .regular ⟨.polynomial 51,[238, 217, 213, 240, 235, 14, 183],⟨areaIndex (1,3,6),true,(107303/1000000)⟩⟩, .regular ⟨.polynomial 29,[236, 203, 198, 8, 233, 210, 180],⟨areaIndex (2,3,7),true,(110287/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(110287/1000000)⟩, ⟨areaIndex (1,3,6),true,(107303/1000000)⟩, ⟨areaIndex (1,4,8),true,(57819/250000)⟩,
   ⟨areaIndex (0,2,9),true,(61443/500000)⟩, ⟨areaIndex (0,1,9),true,(59547/500000)⟩, ⟨areaIndex (3,6,9),true,(370061/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(347177/1000000)⟩, ⟨areaIndex (0,7,9),true,(135677/1000000)⟩, ⟨areaIndex (1,2,7),true,(69609/500000)⟩,
   ⟨areaIndex (0,2,7),true,(48559/250000)⟩, ⟨areaIndex (2,5,8),true,(3033/25000)⟩, ⟨areaIndex (6,8,9),false,(10789/20000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[242, 235, 1],⟨areaIndex (0,1,3),true,(293303/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 223, 1],⟨areaIndex (1,2,3),true,(68501/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,0,2, false⟩,[184, 7, 232, 237, 242, 5],⟨areaIndex (0,2,6),true,(48257/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,1,2, false⟩,[185, 8, 233, 238, 248, 1, 228],⟨areaIndex (1,2,6),true,(61239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[178, 95, 222, 223, 226, 106, 10],⟨areaIndex (3,6,7),true,(30169/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[179, 200, 163, 7, 227, 107, 11],⟨areaIndex (3,7,8),true,(8061/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[124, 204, 16, 219, 9, 188, 184],⟨areaIndex (0,8,9),false,(191213/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,2, false⟩,[174, 196, 123, 2, 247, 4, 10],⟨areaIndex (0,2,7),true,(194243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[175, 197, 124, 3, 6, 4, 233],⟨areaIndex (1,2,7),true,(139269/1000000)⟩⟩, .regular ⟨.polynomial 53,[207, 3, 201],⟨areaIndex (3,5,7),true,(17361/50000)⟩⟩,
   .regular ⟨.polynomial 49,[5, 126, 199],⟨areaIndex (3,6,9),true,(370077/1000000)⟩⟩, .regular ⟨.polynomial 3,[256, 245, 10, 14, 197],⟨areaIndex (0,1,9),true,(59553/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(59553/500000)⟩, ⟨areaIndex (3,6,9),true,(370077/1000000)⟩, ⟨areaIndex (3,5,7),true,(17361/50000)⟩,
   ⟨areaIndex (1,2,7),true,(139269/1000000)⟩, ⟨areaIndex (0,2,7),true,(194243/1000000)⟩, ⟨areaIndex (0,8,9),false,(191213/250000)⟩,
   ⟨areaIndex (3,7,8),true,(8061/50000)⟩, ⟨areaIndex (3,6,7),true,(30169/250000)⟩, ⟨areaIndex (1,2,6),true,(61239/500000)⟩,
   ⟨areaIndex (0,2,6),true,(48257/500000)⟩, ⟨areaIndex (1,2,3),true,(68501/200000)⟩, ⟨areaIndex (0,1,3),true,(293303/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 14,[0, 215, 240, 237, 183],⟨areaIndex (0,2,9),true,(122891/1000000)⟩⟩, .regular ⟨.polynomial 23,[233, 241, 208, 1, 186, 194, 191],⟨areaIndex (1,4,8),true,(231277/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[251, 218, 213, 6, 248, 225, 195],⟨areaIndex (2,3,7),true,(6893/62500)⟩⟩, .regular ⟨.polynomial 30,[169, 219, 205, 7, 246, 220, 8],⟨areaIndex (2,5,7),true,(31083/250000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 238, 1],⟨areaIndex (1,2,3),true,(342557/1000000)⟩⟩, .regular ⟨.polynomial 41,[1, 221, 208],⟨areaIndex (2,5,9),true,(77583/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,0,2, false⟩,[200, 7, 248, 253, 258, 5],⟨areaIndex (0,2,6),true,(19303/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,1,2, false⟩,[201, 8, 249, 254, 264, 2, 244],⟨areaIndex (1,2,6),true,(24497/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[194, 111, 238, 239, 242, 122, 10],⟨areaIndex (3,6,7),true,(120681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[195, 216, 179, 7, 243, 123, 11],⟨areaIndex (3,7,8),true,(161231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,2, false⟩,[189, 211, 138, 1, 262, 3, 9],⟨areaIndex (0,2,7),true,(38849/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,1,2, false⟩,[190, 212, 139, 2, 6, 3, 248],⟨areaIndex (1,2,7),true,(139279/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(139279/1000000)⟩, ⟨areaIndex (0,2,7),true,(38849/200000)⟩, ⟨areaIndex (3,7,8),true,(161231/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(120681/1000000)⟩, ⟨areaIndex (1,2,6),true,(24497/200000)⟩, ⟨areaIndex (0,2,6),true,(19303/200000)⟩,
   ⟨areaIndex (2,5,9),true,(77583/250000)⟩, ⟨areaIndex (1,2,3),true,(342557/1000000)⟩, ⟨areaIndex (2,5,7),true,(31083/250000)⟩,
   ⟨areaIndex (2,3,7),true,(6893/62500)⟩, ⟨areaIndex (1,4,8),true,(231277/1000000)⟩, ⟨areaIndex (0,2,9),true,(122891/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 54,[0, 246, 9],⟨areaIndex (1,2,3),true,(342567/1000000)⟩⟩, .regular ⟨.polynomial 53,[223, 3, 217],⟨areaIndex (3,5,7),true,(347231/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[5, 142, 215],⟨areaIndex (3,6,9),true,(185041/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,1,2, false⟩,[209, 0, 257, 262, 272, 2, 252],⟨areaIndex (1,2,6),true,(61243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[202, 119, 246, 247, 250, 130, 2],⟨areaIndex (3,6,7),true,(60341/500000)⟩⟩, .regular ⟨.polynomial 49,[0, 145, 218],⟨areaIndex (3,6,9),true,(370083/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(370083/1000000)⟩, ⟨areaIndex (3,6,7),true,(60341/500000)⟩, ⟨areaIndex (1,2,6),true,(61243/500000)⟩,
   ⟨areaIndex (3,6,9),true,(185041/500000)⟩, ⟨areaIndex (3,5,7),true,(347231/1000000)⟩, ⟨areaIndex (1,2,3),true,(342567/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(286369/1000000)⟩, ⟨areaIndex (0,2,7),true,(38849/200000)⟩,
   ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(66001/500000)⟩,
   ⟨areaIndex (0,5,8),true,(67147/500000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,6,8),true,(105147/1000000)⟩,
   ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(135677/1000000)⟩, ⟨areaIndex (0,8,9),true,(347/500)⟩,
   ⟨areaIndex (1,2,6),true,(61243/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(82897/500000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(77583/250000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,6,9),true,(370083/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmmpmmStage0
