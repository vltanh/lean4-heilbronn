module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((576479/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((576479/1000000),(881577/1000000)), ((614811/1000000),(1)), ((21133/200000),(301067/500000)), ((119863/1000000),(774649/1000000)), ((209057/500000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((21133/200000),(679461/2000000)), ((102513/200000),(223627/250000)), ((91873/125000),(1)), ((119863/1000000),(276443/500000))]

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
   Bracket.fact (0,4,6) true, Bracket.fact (1,3,6) true, Bracket.fact (0,2,6) true,
   Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (0,6,7) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(205380943249/250000000000)⟩, ⟨areaIndex (3,5,9),false,(12684117/15625000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(946387453/1000000000)⟩, ⟨areaIndex (1,8,9),false,(312492017/390625000)⟩, ⟨areaIndex (1,5,9),false,(95274228577/100000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,8),false,(598018766157/2000000000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,7),false,(101547147909/200000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(721132148047/2000000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(576479/1000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(2533196603/15625000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (205380943249/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (12684117/15625000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (946387453/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (312492017/390625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95274228577/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (154929/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (101547147909/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (844492432641/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (177093245907/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (721132148047/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (576479/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (2533196603/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,4,6,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 9 2 5 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 7 0 3 5 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 7 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 7 0 1 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 7 0 5 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 5 9 0 1 3 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,4,5,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (2,4,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (2,5,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .fan (2,4,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (4,5,7) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 3 7 0 1 2 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,1,2,5)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,2,4,5)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,2,5,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (3,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((1),[(0,2,5),(0,2,7)]), ((-1023/1000),[(0,2,5)]), ((-1023/1000),[(0,5,7)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 8) (d := 7) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation36 : Relation := .affine (0,2,5,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (3,5,7) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 5 1 3 4 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,2,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (0,3,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[59, 46, 56, 52, 14],⟨areaIndex (0,1,9),true,(94329/1000000)⟩⟩, .regular ⟨.polynomial 1,[40, 31, 36, 35, 4],⟨areaIndex (2,4,9),true,(10311/100000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 4, 55, 24, 52],⟨areaIndex (2,5,8),false,(8561/25000)⟩⟩, .regular ⟨.polynomial 3,[54, 21, 49, 26, 4],⟨areaIndex (0,5,8),true,(39753/250000)⟩⟩,
   .regular ⟨.polynomial 3,[55, 22, 50, 27, 14],⟨areaIndex (3,5,9),true,(86341/200000)⟩⟩, .regular ⟨.polynomial 4,[55, 26, 53, 27, 15],⟨areaIndex (4,5,6),true,(122389/500000)⟩⟩,
   .regular ⟨.polynomial 5,[56, 26, 53, 28, 16],⟨areaIndex (4,5,7),true,(302629/1000000)⟩⟩, .regular ⟨.polynomial 6,[17, 7, 57, 25, 53],⟨areaIndex (4,5,8),false,(260953/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[46, 26, 38, 31, 9],⟨areaIndex (2,5,8),true,(111469/1000000)⟩⟩, .regular ⟨.polynomial 8,[41, 29, 38, 31, 6],⟨areaIndex (4,7,8),true,(101027/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 40, 56, 53, 15],⟨areaIndex (0,2,9),true,(47683/500000)⟩⟩, .regular ⟨.polynomial 10,[31, 0, 40, 57, 2, 56, 19],⟨areaIndex (2,5,7),true,(108149/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(108149/1000000)⟩, ⟨areaIndex (0,2,9),true,(47683/500000)⟩, ⟨areaIndex (4,7,8),true,(101027/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(111469/1000000)⟩, ⟨areaIndex (4,5,8),false,(260953/1000000)⟩, ⟨areaIndex (4,5,7),true,(302629/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(122389/500000)⟩, ⟨areaIndex (3,5,9),true,(86341/200000)⟩, ⟨areaIndex (0,5,8),true,(39753/250000)⟩,
   ⟨areaIndex (2,5,8),false,(8561/25000)⟩, ⟨areaIndex (2,4,9),true,(10311/100000)⟩, ⟨areaIndex (0,1,9),true,(94329/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[63, 52, 7, 67, 58, 53, 24],⟨areaIndex (1,5,7),true,(214997/1000000)⟩⟩, .regular ⟨.polynomial 12,[52, 0, 39, 57, 47, 54, 16],⟨areaIndex (1,4,7),true,(1303/12500)⟩⟩,
   .regular ⟨.polynomial 13,[71, 2, 64, 58, 70, 47, 20],⟨areaIndex (0,2,7),true,(102911/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 43, 33, 0, 61, 44, 23],⟨areaIndex (2,5,7),true,(114763/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[74, 35, 57, 62, 71, 11, 21],⟨areaIndex (0,3,7),true,(126599/1000000)⟩⟩, .regular ⟨.polynomial 16,[67, 27, 9],⟨areaIndex (0,4,8),true,(134037/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[51, 47, 8],⟨areaIndex (2,4,8),true,(287027/1000000)⟩⟩, .regular ⟨.polynomial 18,[3, 47, 38],⟨areaIndex (2,5,9),true,(300763/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[70],⟨areaIndex (0,2,5),true,(347/500)⟩⟩, .regular ⟨.polynomial 20,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[37, 59, 5, 7, 4, 3, 47],⟨areaIndex (4,7,8),true,(63303/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[34, 45, 19, 5, 78, 9, 10],⟨areaIndex (1,7,8),true,(58189/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(58189/500000)⟩, ⟨areaIndex (4,7,8),true,(63303/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(347/500)⟩, ⟨areaIndex (2,5,9),true,(300763/1000000)⟩, ⟨areaIndex (2,4,8),true,(287027/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(134037/1000000)⟩, ⟨areaIndex (0,3,7),true,(126599/1000000)⟩, ⟨areaIndex (2,5,7),true,(114763/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(102911/1000000)⟩, ⟨areaIndex (1,4,7),true,(1303/12500)⟩, ⟨areaIndex (1,5,7),true,(214997/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[28, 41, 64, 0, 66, 49, 48],⟨areaIndex (3,4,7),true,(20227/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[27, 18, 9, 58, 79, 4],⟨areaIndex (0,2,7),true,(148257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[28, 19, 10, 59, 61, 50, 21],⟨areaIndex (3,7,9),true,(12873/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[29, 49, 18, 8, 62, 51, 22],⟨areaIndex (3,8,9),true,(50819/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,9, true⟩,[29, 46, 0, 51, 40, 37],⟨areaIndex (0,8,9),false,(192163/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[30, 47, 1, 52, 68, 31, 27],⟨areaIndex (2,4,8),false,(654207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[31, 48, 2, 53, 68, 10],⟨areaIndex (2,5,8),true,(56981/500000)⟩⟩, .regular ⟨.polynomial 21,[64, 60, 8],⟨areaIndex (2,4,8),true,(156303/500000)⟩⟩,
   .regular ⟨.polynomial 22,[54, 9, 52],⟨areaIndex (4,5,7),true,(156303/500000)⟩⟩, .regular ⟨.polynomial 23,[92, 13, 12, 76, 40],⟨areaIndex (0,2,9),true,(23847/200000)⟩⟩,
   .regular ⟨.polynomial 24,[68, 63, 67, 3, 4],⟨areaIndex (2,5,7),true,(114857/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 2, 85, 0, 37],⟨areaIndex (0,5,7),true,(336509/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(336509/1000000)⟩, ⟨areaIndex (2,5,7),true,(114857/1000000)⟩, ⟨areaIndex (0,2,9),true,(23847/200000)⟩,
   ⟨areaIndex (4,5,7),true,(156303/500000)⟩, ⟨areaIndex (2,4,8),true,(156303/500000)⟩, ⟨areaIndex (2,5,8),true,(56981/500000)⟩,
   ⟨areaIndex (2,4,8),false,(654207/1000000)⟩, ⟨areaIndex (0,8,9),false,(192163/250000)⟩, ⟨areaIndex (3,8,9),true,(50819/250000)⟩,
   ⟨areaIndex (3,7,9),true,(12873/100000)⟩, ⟨areaIndex (0,2,7),true,(148257/1000000)⟩, ⟨areaIndex (3,4,7),true,(20227/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 2,[15, 58, 86, 5, 38],⟨areaIndex (0,5,8),true,(6517/40000)⟩⟩, .regular ⟨.polynomial 2,[47, 39, 16, 59, 87],⟨areaIndex (2,5,8),false,(286827/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[47, 40, 88, 18, 17],⟨areaIndex (4,5,9),false,(817261/1000000)⟩⟩, .regular ⟨.polynomial 27,[18, 57, 2, 19, 48],⟨areaIndex (2,5,8),true,(64503/500000)⟩⟩,
   .regular ⟨.polynomial 28,[91, 60, 4, 63, 50],⟨areaIndex (3,5,7),true,(80129/250000)⟩⟩, .regular ⟨.polynomial 6,[51, 2, 91, 59, 87],⟨areaIndex (4,5,8),false,(259117/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[78, 62, 71, 65, 4],⟨areaIndex (3,7,8),true,(147063/1000000)⟩⟩, .regular ⟨.polynomial 8,[11, 63, 72, 65, 5],⟨areaIndex (4,7,8),true,(16439/125000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 72, 62, 18, 90, 73, 15],⟨areaIndex (2,5,7),true,(60809/500000)⟩⟩, .regular ⟨.polynomial 30,[104, 4, 24, 86, 101, 82, 52],⟨areaIndex (0,3,7),true,(531/4000)⟩⟩,
   .regular ⟨.polynomial 31,[105, 62, 25],⟨areaIndex (1,2,5),true,(432813/1000000)⟩⟩, .regular ⟨.polynomial 32,[26, 58, 81],⟨areaIndex (0,2,4),true,(612091/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(612091/1000000)⟩, ⟨areaIndex (1,2,5),true,(432813/1000000)⟩, ⟨areaIndex (0,3,7),true,(531/4000)⟩,
   ⟨areaIndex (2,5,7),true,(60809/500000)⟩, ⟨areaIndex (4,7,8),true,(16439/125000)⟩, ⟨areaIndex (3,7,8),true,(147063/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(259117/1000000)⟩, ⟨areaIndex (3,5,7),true,(80129/250000)⟩, ⟨areaIndex (2,5,8),true,(64503/500000)⟩,
   ⟨areaIndex (4,5,9),false,(817261/1000000)⟩, ⟨areaIndex (2,5,8),false,(286827/1000000)⟩, ⟨areaIndex (0,5,8),true,(6517/40000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[27, 58, 8],⟨areaIndex (0,2,8),true,(130999/250000)⟩⟩, .regular ⟨.polynomial 16,[99, 59, 7],⟨areaIndex (0,4,8),true,(135873/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[83, 79, 6],⟨areaIndex (2,4,8),true,(39689/125000)⟩⟩, .regular ⟨.polynomial 18,[6, 79, 70],⟨areaIndex (2,5,9),true,(153809/500000)⟩⟩,
   .regular ⟨.polynomial 34,[75, 9, 72],⟨areaIndex (3,5,7),true,(333063/1000000)⟩⟩, .support 35 ⟨areaIndex (0,2,5), areaIndex (0,2,7), areaIndex (0,5,7), (1023/1000)⟩ [32, 66] ⟨areaIndex (0,5,7),true,(349553/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[69, 91, 8, 28, 4, 3, 79],⟨areaIndex (4,7,8),true,(133013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[64, 74, 100, 1, 114, 8, 98],⟨areaIndex (1,2,7),true,(64453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[34, 79, 16, 92, 22, 68, 65],⟨areaIndex (0,8,9),false,(382219/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[35, 80, 17, 93, 96, 59],⟨areaIndex (2,4,8),false,(648951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[60, 80, 18, 7, 37, 108],⟨areaIndex (0,5,8),true,(10923/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 4, 88, 92, 11, 10],⟨areaIndex (0,2,7),true,(16281/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(16281/100000)⟩, ⟨areaIndex (0,5,8),true,(10923/62500)⟩, ⟨areaIndex (2,4,8),false,(648951/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(382219/500000)⟩, ⟨areaIndex (1,2,7),true,(64453/500000)⟩, ⟨areaIndex (4,7,8),true,(133013/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(349553/1000000)⟩, ⟨areaIndex (3,5,7),true,(333063/1000000)⟩, ⟨areaIndex (2,5,9),true,(153809/500000)⟩,
   ⟨areaIndex (2,4,8),true,(39689/125000)⟩, ⟨areaIndex (0,4,8),true,(135873/1000000)⟩, ⟨areaIndex (0,2,8),true,(130999/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 21,[93, 89, 5],⟨areaIndex (2,4,8),true,(319013/1000000)⟩⟩, .regular ⟨.polynomial 2,[71, 63, 111, 21, 40],⟨areaIndex (4,5,8),false,(250821/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[41, 80, 3, 10, 71],⟨areaIndex (2,5,8),true,(26883/200000)⟩⟩, .regular ⟨.polynomial 8,[2, 83, 92, 85, 25],⟨areaIndex (4,7,8),true,(133589/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 92, 82, 4, 110, 93, 7],⟨areaIndex (2,5,7),true,(125499/1000000)⟩⟩, .regular ⟨.polynomial 30,[124, 12, 44, 106, 121, 102, 72],⟨areaIndex (0,3,7),true,(67127/500000)⟩⟩,
   .regular ⟨.polynomial 33,[45, 76, 3],⟨areaIndex (0,2,8),true,(105881/200000)⟩⟩, .regular ⟨.polynomial 36,[46, 76, 15],⟨areaIndex (0,2,9),true,(121481/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[118, 78, 6],⟨areaIndex (0,4,8),true,(144169/1000000)⟩⟩, .regular ⟨.polynomial 17,[102, 98, 5],⟨areaIndex (2,4,8),true,(319589/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 98, 89],⟨areaIndex (2,5,9),true,(311499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[86, 108, 5, 11, 2, 1, 96],⟨areaIndex (4,7,8),true,(134657/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(134657/1000000)⟩, ⟨areaIndex (2,5,9),true,(311499/1000000)⟩, ⟨areaIndex (2,4,8),true,(319589/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(144169/1000000)⟩, ⟨areaIndex (0,2,9),true,(121481/1000000)⟩, ⟨areaIndex (0,2,8),true,(105881/200000)⟩,
   ⟨areaIndex (0,3,7),true,(67127/500000)⟩, ⟨areaIndex (2,5,7),true,(125499/1000000)⟩, ⟨areaIndex (4,7,8),true,(133589/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(26883/200000)⟩, ⟨areaIndex (4,5,8),false,(250821/1000000)⟩, ⟨areaIndex (2,4,8),true,(319013/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[83, 94, 13, 3, 6, 47, 19],⟨areaIndex (3,7,8),true,(74099/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[51, 96, 10, 109, 5, 85, 82],⟨areaIndex (0,8,9),false,(763653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[52, 97, 11, 110, 113, 76],⟨areaIndex (2,4,8),false,(642987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[77, 97, 12, 5, 54, 125],⟨areaIndex (0,5,8),true,(89513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 4, 105, 109, 28, 9],⟨areaIndex (0,2,7),true,(165103/1000000)⟩⟩, .regular ⟨.polynomial 21,[110, 106, 5],⟨areaIndex (2,4,8),true,(320657/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[101, 5, 98],⟨areaIndex (3,5,7),true,(167099/500000)⟩⟩, .regular ⟨.polynomial 2,[89, 81, 129, 16, 58],⟨areaIndex (4,5,8),false,(61353/250000)⟩⟩,
   .regular ⟨.polynomial 27,[59, 98, 4, 9, 89],⟨areaIndex (2,5,8),true,(34173/250000)⟩⟩, .regular ⟨.polynomial 14,[5, 109, 99, 4, 127, 110, 7],⟨areaIndex (2,5,7),true,(63213/500000)⟩⟩,
   .regular ⟨.polynomial 30,[141, 3, 61, 123, 138, 119, 89],⟨areaIndex (0,3,7),true,(13439/100000)⟩⟩, .regular ⟨.polynomial 33,[62, 93, 2],⟨areaIndex (0,2,8),true,(265841/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(265841/500000)⟩, ⟨areaIndex (0,3,7),true,(13439/100000)⟩, ⟨areaIndex (2,5,7),true,(63213/500000)⟩,
   ⟨areaIndex (2,5,8),true,(34173/250000)⟩, ⟨areaIndex (4,5,8),false,(61353/250000)⟩, ⟨areaIndex (3,5,7),true,(167099/500000)⟩,
   ⟨areaIndex (2,4,8),true,(320657/1000000)⟩, ⟨areaIndex (0,2,7),true,(165103/1000000)⟩, ⟨areaIndex (0,5,8),true,(89513/500000)⟩,
   ⟨areaIndex (2,4,8),false,(642987/1000000)⟩, ⟨areaIndex (0,8,9),false,(763653/1000000)⟩, ⟨areaIndex (3,7,8),true,(74099/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 36,[63, 93, 13],⟨areaIndex (0,2,9),true,(62681/500000)⟩⟩, .regular ⟨.polynomial 16,[135, 95, 5],⟨areaIndex (0,4,8),true,(74789/500000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 114, 105],⟨areaIndex (2,5,9),true,(156213/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[102, 124, 4, 10, 1, 9, 112],⟨areaIndex (4,7,8),true,(135459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[99, 110, 12, 2, 5, 63, 9],⟨areaIndex (3,7,8),true,(3001/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[67, 112, 8, 125, 4, 101, 98],⟨areaIndex (0,8,9),false,(381511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[68, 113, 9, 126, 129, 92],⟨areaIndex (2,4,8),false,(160119/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[93, 113, 10, 13, 70, 141],⟨areaIndex (0,5,8),true,(180819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 4, 121, 125, 44, 8],⟨areaIndex (0,2,7),true,(519/3125)⟩⟩, .regular ⟨.polynomial 21,[126, 122, 5],⟨areaIndex (2,4,8),true,(321459/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[117, 5, 114],⟨areaIndex (3,5,7),true,(6721/20000)⟩⟩, .regular ⟨.polynomial 2,[105, 97, 145, 14, 74],⟨areaIndex (4,5,8),false,(48627/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(48627/200000)⟩, ⟨areaIndex (3,5,7),true,(6721/20000)⟩, ⟨areaIndex (2,4,8),true,(321459/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(519/3125)⟩, ⟨areaIndex (0,5,8),true,(180819/1000000)⟩, ⟨areaIndex (2,4,8),false,(160119/250000)⟩,
   ⟨areaIndex (0,8,9),false,(381511/500000)⟩, ⟨areaIndex (3,7,8),true,(3001/20000)⟩, ⟨areaIndex (4,7,8),true,(135459/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(156213/500000)⟩, ⟨areaIndex (0,4,8),true,(74789/500000)⟩, ⟨areaIndex (0,2,9),true,(62681/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[75, 114, 4, 9, 105],⟨areaIndex (2,5,8),true,(137517/1000000)⟩⟩, .regular ⟨.polynomial 14,[5, 125, 115, 4, 143, 126, 7],⟨areaIndex (2,5,7),true,(31717/250000)⟩⟩,
   .regular ⟨.polynomial 30,[157, 3, 77, 139, 154, 135, 105],⟨areaIndex (0,3,7),true,(33653/250000)⟩⟩, .regular ⟨.polynomial 33,[78, 109, 2],⟨areaIndex (0,2,8),true,(532507/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[79, 109, 13],⟨areaIndex (0,2,9),true,(126289/1000000)⟩⟩, .regular ⟨.polynomial 16,[151, 111, 5],⟨areaIndex (0,4,8),true,(30371/200000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 130, 121],⟨areaIndex (2,5,9),true,(78217/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[118, 140, 4, 10, 1, 9, 128],⟨areaIndex (4,7,8),true,(135897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[115, 126, 12, 2, 5, 79, 9],⟨areaIndex (3,7,8),true,(151123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[83, 128, 8, 141, 4, 117, 114],⟨areaIndex (0,8,9),false,(381421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[84, 129, 9, 142, 145, 108],⟨areaIndex (2,4,8),false,(639567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[109, 129, 10, 13, 86, 157],⟨areaIndex (0,5,8),true,(45367/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(45367/250000)⟩, ⟨areaIndex (2,4,8),false,(639567/1000000)⟩, ⟨areaIndex (0,8,9),false,(381421/500000)⟩,
   ⟨areaIndex (3,7,8),true,(151123/1000000)⟩, ⟨areaIndex (4,7,8),true,(135897/1000000)⟩, ⟨areaIndex (2,5,9),true,(78217/250000)⟩,
   ⟨areaIndex (0,4,8),true,(30371/200000)⟩, ⟨areaIndex (0,2,9),true,(126289/1000000)⟩, ⟨areaIndex (0,2,8),true,(532507/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(33653/250000)⟩, ⟨areaIndex (2,5,7),true,(31717/250000)⟩, ⟨areaIndex (2,5,8),true,(137517/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 4, 137, 141, 60, 8],⟨areaIndex (0,2,7),true,(166437/1000000)⟩⟩, .regular ⟨.polynomial 21,[142, 138, 5],⟨areaIndex (2,4,8),true,(321897/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[133, 5, 130],⟨areaIndex (3,5,7),true,(337123/1000000)⟩⟩, .regular ⟨.polynomial 2,[121, 113, 161, 14, 90],⟨areaIndex (4,5,8),false,(24231/100000)⟩⟩,
   .regular ⟨.polynomial 27,[91, 130, 4, 9, 121],⟨areaIndex (2,5,8),true,(137839/1000000)⟩⟩, .regular ⟨.polynomial 14,[5, 141, 131, 4, 159, 142, 7],⟨areaIndex (2,5,7),true,(127021/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[173, 3, 93, 155, 170, 151, 121],⟨areaIndex (0,3,7),true,(134741/1000000)⟩⟩, .regular ⟨.polynomial 33,[94, 125, 2],⟨areaIndex (0,2,8),true,(532829/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[95, 125, 13],⟨areaIndex (0,2,9),true,(126731/1000000)⟩⟩, .regular ⟨.polynomial 16,[167, 127, 5],⟨areaIndex (0,4,8),true,(3817/25000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 146, 137],⟨areaIndex (2,5,9),true,(313021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[134, 156, 4, 10, 1, 9, 144],⟨areaIndex (4,7,8),true,(136093/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(136093/1000000)⟩, ⟨areaIndex (2,5,9),true,(313021/1000000)⟩, ⟨areaIndex (0,4,8),true,(3817/25000)⟩,
   ⟨areaIndex (0,2,9),true,(126731/1000000)⟩, ⟨areaIndex (0,2,8),true,(532829/1000000)⟩, ⟨areaIndex (0,3,7),true,(134741/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(127021/1000000)⟩, ⟨areaIndex (2,5,8),true,(137839/1000000)⟩, ⟨areaIndex (4,5,8),false,(24231/100000)⟩,
   ⟨areaIndex (3,5,7),true,(337123/1000000)⟩, ⟨areaIndex (2,4,8),true,(321897/1000000)⟩, ⟨areaIndex (0,2,7),true,(166437/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[131, 142, 12, 2, 5, 95, 9],⟨areaIndex (3,7,8),true,(151599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[99, 144, 8, 157, 4, 133, 130],⟨areaIndex (0,8,9),false,(190691/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[100, 145, 9, 158, 161, 124],⟨areaIndex (2,4,8),false,(159803/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[125, 145, 10, 13, 102, 173],⟨areaIndex (0,5,8),true,(90861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 4, 153, 157, 76, 8],⟨areaIndex (0,2,7),true,(10411/62500)⟩⟩, .regular ⟨.polynomial 21,[158, 154, 5],⟨areaIndex (2,4,8),true,(322093/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[149, 5, 146],⟨areaIndex (3,5,7),true,(337599/1000000)⟩⟩, .regular ⟨.polynomial 2,[137, 129, 177, 14, 106],⟨areaIndex (4,5,8),false,(60497/250000)⟩⟩,
   .regular ⟨.polynomial 27,[107, 146, 4, 9, 137],⟨areaIndex (2,5,8),true,(137961/1000000)⟩⟩, .regular ⟨.polynomial 14,[5, 157, 147, 4, 175, 158, 7],⟨areaIndex (2,5,7),true,(63541/500000)⟩⟩,
   .regular ⟨.polynomial 30,[189, 3, 109, 171, 186, 167, 137],⟨areaIndex (0,3,7),true,(67399/500000)⟩⟩, .regular ⟨.polynomial 33,[110, 141, 2],⟨areaIndex (0,2,8),true,(532951/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(532951/1000000)⟩, ⟨areaIndex (0,3,7),true,(67399/500000)⟩, ⟨areaIndex (2,5,7),true,(63541/500000)⟩,
   ⟨areaIndex (2,5,8),true,(137961/1000000)⟩, ⟨areaIndex (4,5,8),false,(60497/250000)⟩, ⟨areaIndex (3,5,7),true,(337599/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(322093/1000000)⟩, ⟨areaIndex (0,2,7),true,(10411/62500)⟩, ⟨areaIndex (0,5,8),true,(90861/500000)⟩,
   ⟨areaIndex (2,4,8),false,(159803/250000)⟩, ⟨areaIndex (0,8,9),false,(190691/250000)⟩, ⟨areaIndex (3,7,8),true,(151599/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 36,[111, 141, 13],⟨areaIndex (0,2,9),true,(31721/250000)⟩⟩, .regular ⟨.polynomial 16,[183, 143, 5],⟨areaIndex (0,4,8),true,(76501/500000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 162, 153],⟨areaIndex (2,5,9),true,(156541/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[150, 172, 4, 10, 1, 9, 160],⟨areaIndex (4,7,8),true,(5447/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[147, 158, 12, 2, 5, 111, 9],⟨areaIndex (3,7,8),true,(75899/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[115, 160, 8, 173, 4, 149, 146],⟨areaIndex (0,8,9),false,(47671/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[116, 161, 9, 174, 177, 140],⟨areaIndex (2,4,8),false,(639077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[141, 161, 10, 13, 118, 189],⟨areaIndex (0,5,8),true,(90909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 4, 169, 173, 92, 8],⟨areaIndex (0,2,7),true,(166629/1000000)⟩⟩, .regular ⟨.polynomial 21,[174, 170, 5],⟨areaIndex (2,4,8),true,(12887/40000)⟩⟩,
   .regular ⟨.polynomial 37,[165, 5, 162],⟨areaIndex (3,5,7),true,(168899/500000)⟩⟩, .regular ⟨.polynomial 2,[153, 145, 193, 14, 122],⟨areaIndex (4,5,8),false,(120933/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(120933/500000)⟩, ⟨areaIndex (3,5,7),true,(168899/500000)⟩, ⟨areaIndex (2,4,8),true,(12887/40000)⟩,
   ⟨areaIndex (0,2,7),true,(166629/1000000)⟩, ⟨areaIndex (0,5,8),true,(90909/500000)⟩, ⟨areaIndex (2,4,8),false,(639077/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(47671/62500)⟩, ⟨areaIndex (3,7,8),true,(75899/500000)⟩, ⟨areaIndex (4,7,8),true,(5447/40000)⟩,
   ⟨areaIndex (2,5,9),true,(156541/500000)⟩, ⟨areaIndex (0,4,8),true,(76501/500000)⟩, ⟨areaIndex (0,2,9),true,(31721/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 27,[123, 162, 4, 9, 153],⟨areaIndex (2,5,8),true,(138007/1000000)⟩⟩, .regular ⟨.polynomial 38,[187, 15, 120, 98, 186, 179, 123],⟨areaIndex (1,4,7),true,(8891/62500)⟩⟩,
   .regular ⟨.polynomial 14,[6, 174, 164, 5, 192, 175, 8],⟨areaIndex (2,5,7),true,(25421/200000)⟩⟩, .regular ⟨.polynomial 30,[206, 4, 126, 188, 203, 184, 154],⟨areaIndex (0,3,7),true,(67411/500000)⟩⟩,
   .regular ⟨.polynomial 33,[127, 158, 3],⟨areaIndex (0,2,8),true,(532997/1000000)⟩⟩, .regular ⟨.polynomial 36,[128, 158, 14],⟨areaIndex (0,2,9),true,(25389/200000)⟩⟩,
   .regular ⟨.polynomial 16,[200, 160, 6],⟨areaIndex (0,4,8),true,(38281/250000)⟩⟩, .regular ⟨.polynomial 39,[95, 5, 184],⟨areaIndex (1,2,4),true,(182081/500000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 180, 171],⟨areaIndex (2,5,9),true,(62621/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[168, 190, 5, 12, 2, 11, 178],⟨areaIndex (4,7,8),true,(8513/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[165, 148, 202, 203, 213, 2, 107],⟨areaIndex (1,2,6),true,(166231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[166, 177, 15, 4, 7, 130, 12],⟨areaIndex (3,7,8),true,(151877/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(151877/1000000)⟩, ⟨areaIndex (1,2,6),true,(166231/1000000)⟩, ⟨areaIndex (4,7,8),true,(8513/62500)⟩,
   ⟨areaIndex (2,5,9),true,(62621/200000)⟩, ⟨areaIndex (1,2,4),true,(182081/500000)⟩, ⟨areaIndex (0,4,8),true,(38281/250000)⟩,
   ⟨areaIndex (0,2,9),true,(25389/200000)⟩, ⟨areaIndex (0,2,8),true,(532997/1000000)⟩, ⟨areaIndex (0,3,7),true,(67411/500000)⟩,
   ⟨areaIndex (2,5,7),true,(25421/200000)⟩, ⟨areaIndex (1,4,7),true,(8891/62500)⟩, ⟨areaIndex (2,5,8),true,(138007/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[134, 179, 11, 192, 6, 168, 165],⟨areaIndex (0,8,9),false,(30509/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[135, 180, 12, 193, 196, 159],⟨areaIndex (2,4,8),false,(639027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[160, 180, 13, 16, 137, 208],⟨areaIndex (0,5,8),true,(90927/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 5, 188, 192, 111, 10],⟨areaIndex (0,2,7),true,(20831/125000)⟩⟩,
   .regular ⟨.polynomial 21,[193, 189, 6],⟨areaIndex (2,4,8),true,(10069/31250)⟩⟩, .regular ⟨.polynomial 37,[184, 5, 181],⟨areaIndex (3,5,7),true,(337877/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[172, 164, 212, 17, 141],⟨areaIndex (4,5,8),false,(12091/50000)⟩⟩, .regular ⟨.polynomial 27,[142, 181, 4, 10, 172],⟨areaIndex (2,5,8),true,(5521/40000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 192, 182, 4, 210, 193, 7],⟨areaIndex (2,5,7),true,(127113/1000000)⟩⟩, .regular ⟨.polynomial 30,[224, 3, 144, 206, 221, 202, 172],⟨areaIndex (0,3,7),true,(134831/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[145, 176, 2],⟨areaIndex (0,2,8),true,(106603/200000)⟩⟩, .regular ⟨.polynomial 36,[146, 176, 14],⟨areaIndex (0,2,9),true,(15871/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(15871/125000)⟩, ⟨areaIndex (0,2,8),true,(106603/200000)⟩, ⟨areaIndex (0,3,7),true,(134831/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(127113/1000000)⟩, ⟨areaIndex (2,5,8),true,(5521/40000)⟩, ⟨areaIndex (4,5,8),false,(12091/50000)⟩,
   ⟨areaIndex (3,5,7),true,(337877/1000000)⟩, ⟨areaIndex (2,4,8),true,(10069/31250)⟩, ⟨areaIndex (0,2,7),true,(20831/125000)⟩,
   ⟨areaIndex (0,5,8),true,(90927/500000)⟩, ⟨areaIndex (2,4,8),false,(639027/1000000)⟩, ⟨areaIndex (0,8,9),false,(30509/40000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 16,[218, 178, 5],⟨areaIndex (0,4,8),true,(15317/100000)⟩⟩, .regular ⟨.polynomial 18,[4, 197, 188],⟨areaIndex (2,5,9),true,(313113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[185, 207, 4, 10, 1, 9, 195],⟨areaIndex (4,7,8),true,(136221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[182, 193, 12, 2, 5, 146, 9],⟨areaIndex (3,7,8),true,(37977/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,9, true⟩,[150, 195, 8, 208, 4, 184, 181],⟨areaIndex (0,8,9),false,(762721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[151, 196, 9, 209, 212, 175],⟨areaIndex (2,4,8),false,(639007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[176, 196, 10, 13, 153, 224],⟨areaIndex (0,5,8),true,(45467/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 4, 204, 208, 127, 8],⟨areaIndex (0,2,7),true,(2604/15625)⟩⟩,
   .regular ⟨.polynomial 21,[209, 205, 5],⟨areaIndex (2,4,8),true,(322221/1000000)⟩⟩, .regular ⟨.polynomial 37,[200, 5, 197],⟨areaIndex (3,5,7),true,(84477/250000)⟩⟩,
   .regular ⟨.polynomial 2,[188, 180, 228, 14, 157],⟨areaIndex (4,5,8),false,(120901/500000)⟩⟩, .regular ⟨.polynomial 27,[158, 197, 4, 9, 188],⟨areaIndex (2,5,8),true,(8627/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(8627/62500)⟩, ⟨areaIndex (4,5,8),false,(120901/500000)⟩, ⟨areaIndex (3,5,7),true,(84477/250000)⟩,
   ⟨areaIndex (2,4,8),true,(322221/1000000)⟩, ⟨areaIndex (0,2,7),true,(2604/15625)⟩, ⟨areaIndex (0,5,8),true,(45467/250000)⟩,
   ⟨areaIndex (2,4,8),false,(639007/1000000)⟩, ⟨areaIndex (0,8,9),false,(762721/1000000)⟩, ⟨areaIndex (3,7,8),true,(37977/250000)⟩,
   ⟨areaIndex (4,7,8),true,(136221/1000000)⟩, ⟨areaIndex (2,5,9),true,(313113/1000000)⟩, ⟨areaIndex (0,4,8),true,(15317/100000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 14,[5, 208, 198, 4, 226, 209, 7],⟨areaIndex (2,5,7),true,(31779/250000)⟩⟩, .regular ⟨.polynomial 30,[240, 3, 160, 222, 237, 218, 188],⟨areaIndex (0,3,7),true,(26967/200000)⟩⟩,
   .regular ⟨.polynomial 40,[0, 227, 155],⟨areaIndex (0,3,9),true,(71313/200000)⟩⟩, .regular ⟨.polynomial 18,[2, 211, 202],⟨areaIndex (2,5,9),true,(78279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[186, 206, 4, 7, 163, 234],⟨areaIndex (0,5,8),true,(90937/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(90937/500000)⟩, ⟨areaIndex (2,5,9),true,(78279/250000)⟩, ⟨areaIndex (0,3,9),true,(71313/200000)⟩,
   ⟨areaIndex (0,3,7),true,(26967/200000)⟩, ⟨areaIndex (2,5,7),true,(31779/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩, ⟨areaIndex (0,3,9),true,(71313/200000)⟩,
   ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(90937/500000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(166231/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(8627/62500)⟩, ⟨areaIndex (2,5,9),true,(78279/250000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(122389/500000)⟩, ⟨areaIndex (4,5,8),false,(120901/500000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state15.contains) = true := by decide +kernel
  intro e he
  exact hb16 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllpStage0
