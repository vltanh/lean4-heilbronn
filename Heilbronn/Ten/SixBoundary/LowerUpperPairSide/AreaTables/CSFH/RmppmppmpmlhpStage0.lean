module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((576479/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((576479/1000000),(881577/1000000)), ((614811/1000000),(1)), ((21133/200000),(149917/250000)), ((119863/1000000),(774649/1000000)), ((481381/1000000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((679461/2000000),(143449/250000)), ((564531/1000000),(437703/500000)), ((745937/1000000),(1)), ((119863/1000000),(8623/15625))]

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
  [⟨areaIndex (4,5,8),false,(383899454613/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(810764859/1000000000)⟩, ⟨areaIndex (2,4,8),false,(1083693/2000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(946387453/1000000000)⟩, ⟨areaIndex (1,8,9),false,(1509655531387/2000000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,8),true,(471346095699/2000000000000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(576479/1000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (383899454613/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (810764859/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (1083693/2000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (1509655531387/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (471346095699/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (576479/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,2,4,6⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 7 0 3 5 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 5 1 3 4 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def terms9 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause9 : Clause := [(terms9.index facts).getD []]

theorem clause9_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause9).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms9 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms9,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms10 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation12 : Relation := .fan (2,4,8) 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .fan (2,5,9) 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .fan (3,5,7) 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 3 7 0 1 2 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,1,2,5)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,2,4,5)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 8 0 2 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,7,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   clause9_holds S hs,
   clause10_holds S hs,
   clause11_holds S hs,
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[56, 37, 51, 42, 12],⟨areaIndex (1,2,5),true,(168601/1000000)⟩⟩, .regular ⟨.polynomial 1,[53, 29, 51, 34, 3],⟨areaIndex (0,2,7),true,(139393/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[36, 30, 35, 32, 4],⟨areaIndex (2,5,7),true,(135077/1000000)⟩⟩, .regular ⟨.polynomial 3,[58, 24, 52, 42, 9],⟨areaIndex (0,3,7),true,(28359/250000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 35, 49, 38, 15],⟨areaIndex (4,5,6),true,(41591/250000)⟩⟩, .regular ⟨.polynomial 5,[54, 20, 49, 25, 6],⟨areaIndex (0,5,8),true,(39803/250000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 21, 35, 26, 7],⟨areaIndex (2,5,8),true,(111609/1000000)⟩⟩, .regular ⟨.polynomial 7,[56, 45, 26, 60, 51, 46, 17],⟨areaIndex (1,5,7),true,(39391/200000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 5, 32, 7, 47, 42, 12],⟨areaIndex (1,4,7),true,(108029/1000000)⟩⟩, .support 9 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [35, 11] ⟨areaIndex (2,4,9),true,(131223/1000000)⟩,
   .regular ⟨.polynomial 10,[58],⟨areaIndex (0,2,5),true,(347/500)⟩⟩, .regular ⟨.polynomial 11,[36],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩, ⟨areaIndex (2,4,9),true,(131223/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(108029/1000000)⟩, ⟨areaIndex (1,5,7),true,(39391/200000)⟩, ⟨areaIndex (2,5,8),true,(111609/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(39803/250000)⟩, ⟨areaIndex (4,5,6),true,(41591/250000)⟩, ⟨areaIndex (0,3,7),true,(28359/250000)⟩,
   ⟨areaIndex (2,5,7),true,(135077/1000000)⟩, ⟨areaIndex (0,2,7),true,(139393/1000000)⟩, ⟨areaIndex (1,2,5),true,(168601/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[24, 48, 8, 10, 58, 44, 35],⟨areaIndex (4,7,8),true,(3687/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[22, 31, 7, 59, 66, 4, 5],⟨areaIndex (1,7,8),true,(108543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[23, 32, 8, 60, 10, 38, 35],⟨areaIndex (3,7,8),true,(117743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[20, 29, 53, 1, 55, 38, 37],⟨areaIndex (3,4,7),true,(50811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[19, 34, 9, 48, 5, 64],⟨areaIndex (0,5,8),true,(161073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[19, 4, 45, 50, 6, 65, 0],⟨areaIndex (0,5,7),true,(368583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[20, 5, 46, 51, 52, 11],⟨areaIndex (2,5,7),true,(13827/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[21, 6, 47, 52, 22, 19],⟨areaIndex (4,5,7),false,(644849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[0, 37, 7, 38, 54, 1],⟨areaIndex (2,5,8),true,(120029/1000000)⟩⟩, .regular ⟨.polynomial 12,[54, 49, 8],⟨areaIndex (2,4,8),true,(18999/62500)⟩⟩,
   .regular ⟨.polynomial 13,[3, 49, 38],⟨areaIndex (2,5,9),true,(32427/100000)⟩⟩, .regular ⟨.polynomial 14,[43, 8, 40],⟨areaIndex (3,5,7),true,(303743/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(303743/1000000)⟩, ⟨areaIndex (2,5,9),true,(32427/100000)⟩, ⟨areaIndex (2,4,8),true,(18999/62500)⟩,
   ⟨areaIndex (2,5,8),true,(120029/1000000)⟩, ⟨areaIndex (4,5,7),false,(644849/1000000)⟩, ⟨areaIndex (2,5,7),true,(13827/100000)⟩,
   ⟨areaIndex (0,5,7),true,(368583/1000000)⟩, ⟨areaIndex (0,5,8),true,(161073/1000000)⟩, ⟨areaIndex (3,4,7),true,(50811/500000)⟩,
   ⟨areaIndex (3,7,8),true,(117743/1000000)⟩, ⟨areaIndex (1,7,8),true,(108543/1000000)⟩, ⟨areaIndex (4,7,8),true,(3687/31250)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 15,[76, 5, 13, 57, 27],⟨areaIndex (0,2,7),true,(163629/1000000)⟩⟩, .regular ⟨.polynomial 16,[14, 43, 73, 4, 28],⟨areaIndex (0,5,8),true,(167701/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 41, 0, 3, 34],⟨areaIndex (2,5,8),true,(67559/500000)⟩⟩, .regular ⟨.polynomial 18,[83, 3, 16, 66, 81, 63, 34],⟨areaIndex (0,3,7),true,(6537/50000)⟩⟩,
   .regular ⟨.polynomial 19,[84, 41, 17],⟨areaIndex (1,2,5),true,(432813/1000000)⟩⟩, .regular ⟨.polynomial 20,[18, 38, 63],⟨areaIndex (0,2,4),true,(612091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[42, 66, 2, 5, 76, 8, 53],⟨areaIndex (4,7,8),true,(125663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[40, 49, 5, 77, 3, 15, 7],⟨areaIndex (3,7,8),true,(64669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[40, 48, 75, 14, 88, 3, 73],⟨areaIndex (1,2,7),true,(64453/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[36, 51, 6, 11, 22, 81],⟨areaIndex (0,5,8),true,(8979/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[36, 3, 62, 67, 68, 7],⟨areaIndex (2,5,7),true,(28461/200000)⟩⟩, .regular ⟨.polynomial 12,[68, 63, 4],⟨areaIndex (2,4,8),true,(311663/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(311663/1000000)⟩, ⟨areaIndex (2,5,7),true,(28461/200000)⟩, ⟨areaIndex (0,5,8),true,(8979/50000)⟩,
   ⟨areaIndex (1,2,7),true,(64453/500000)⟩, ⟨areaIndex (3,7,8),true,(64669/500000)⟩, ⟨areaIndex (4,7,8),true,(125663/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(612091/1000000)⟩, ⟨areaIndex (1,2,5),true,(432813/1000000)⟩, ⟨areaIndex (0,3,7),true,(6537/50000)⟩,
   ⟨areaIndex (2,5,8),true,(67559/500000)⟩, ⟨areaIndex (0,5,8),true,(167701/1000000)⟩, ⟨areaIndex (0,2,7),true,(163629/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 13,[1, 63, 52],⟨areaIndex (2,5,9),true,(65661/200000)⟩⟩, .regular ⟨.polynomial 14,[57, 5, 54],⟨areaIndex (3,5,7),true,(157669/500000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 3, 27, 71, 41],⟨areaIndex (0,2,7),true,(10751/62500)⟩⟩, .regular ⟨.polynomial 17,[28, 54, 5, 2, 47],⟨areaIndex (2,5,8),true,(140317/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[96, 2, 29, 79, 94, 76, 47],⟨areaIndex (0,3,7),true,(13213/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[53, 77, 0, 2, 87, 5, 64],⟨areaIndex (4,7,8),true,(31803/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[51, 60, 8, 88, 1, 26, 4],⟨areaIndex (3,7,8),true,(65447/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[46, 61, 3, 7, 32, 91],⟨areaIndex (0,5,8),true,(183673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[46, 2, 72, 77, 78, 4],⟨areaIndex (2,5,7),true,(71599/500000)⟩⟩, .regular ⟨.polynomial 12,[78, 73, 3],⟨areaIndex (2,4,8),true,(78303/250000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 73, 62],⟨areaIndex (2,5,9),true,(164599/500000)⟩⟩, .regular ⟨.polynomial 14,[67, 4, 64],⟨areaIndex (3,5,7),true,(158447/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(158447/500000)⟩, ⟨areaIndex (2,5,9),true,(164599/500000)⟩, ⟨areaIndex (2,4,8),true,(78303/250000)⟩,
   ⟨areaIndex (2,5,7),true,(71599/500000)⟩, ⟨areaIndex (0,5,8),true,(183673/1000000)⟩, ⟨areaIndex (3,7,8),true,(65447/500000)⟩,
   ⟨areaIndex (4,7,8),true,(31803/250000)⟩, ⟨areaIndex (0,3,7),true,(13213/100000)⟩, ⟨areaIndex (2,5,8),true,(140317/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(10751/62500)⟩, ⟨areaIndex (3,5,7),true,(157669/500000)⟩, ⟨areaIndex (2,5,9),true,(65661/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 15,[18, 3, 37, 81, 51],⟨areaIndex (0,2,7),true,(43159/250000)⟩⟩, .regular ⟨.polynomial 17,[38, 64, 5, 2, 57],⟨areaIndex (2,5,8),true,(142031/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[106, 2, 39, 89, 104, 86, 57],⟨areaIndex (0,3,7),true,(33079/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[63, 87, 0, 2, 97, 5, 74],⟨areaIndex (4,7,8),true,(127503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[61, 70, 8, 98, 1, 36, 4],⟨areaIndex (3,7,8),true,(131103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[56, 71, 3, 7, 42, 101],⟨areaIndex (0,5,8),true,(92511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[56, 2, 82, 87, 88, 4],⟨areaIndex (2,5,7),true,(35873/250000)⟩⟩, .regular ⟨.polynomial 12,[88, 83, 3],⟨areaIndex (2,4,8),true,(313503/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 83, 72],⟨areaIndex (2,5,9),true,(82373/250000)⟩⟩, .regular ⟨.polynomial 14,[77, 4, 74],⟨areaIndex (3,5,7),true,(317103/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[28, 3, 47, 91, 61],⟨areaIndex (0,2,7),true,(4321/25000)⟩⟩, .regular ⟨.polynomial 17,[48, 74, 5, 2, 67],⟨areaIndex (2,5,8),true,(142597/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(142597/1000000)⟩, ⟨areaIndex (0,2,7),true,(4321/25000)⟩, ⟨areaIndex (3,5,7),true,(317103/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(82373/250000)⟩, ⟨areaIndex (2,4,8),true,(313503/1000000)⟩, ⟨areaIndex (2,5,7),true,(35873/250000)⟩,
   ⟨areaIndex (0,5,8),true,(92511/500000)⟩, ⟨areaIndex (3,7,8),true,(131103/1000000)⟩, ⟨areaIndex (4,7,8),true,(127503/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(33079/250000)⟩, ⟨areaIndex (2,5,8),true,(142031/1000000)⟩, ⟨areaIndex (0,2,7),true,(43159/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 18,[116, 2, 49, 99, 114, 96, 67],⟨areaIndex (0,3,7),true,(132341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[73, 97, 0, 2, 107, 5, 84],⟨areaIndex (4,7,8),true,(25511/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[71, 80, 8, 108, 1, 46, 4],⟨areaIndex (3,7,8),true,(131131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[66, 81, 3, 7, 52, 111],⟨areaIndex (0,5,8),true,(185467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[66, 2, 92, 97, 98, 4],⟨areaIndex (2,5,7),true,(143589/1000000)⟩⟩, .regular ⟨.polynomial 12,[98, 93, 3],⟨areaIndex (2,4,8),true,(62711/200000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 93, 82],⟨areaIndex (2,5,9),true,(329589/1000000)⟩⟩, .regular ⟨.polynomial 14,[87, 4, 84],⟨areaIndex (3,5,7),true,(317131/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[38, 3, 57, 101, 71],⟨areaIndex (0,2,7),true,(172907/1000000)⟩⟩, .regular ⟨.polynomial 17,[58, 84, 5, 2, 77],⟨areaIndex (2,5,8),true,(2231/15625)⟩⟩,
   .regular ⟨.polynomial 18,[126, 2, 59, 109, 124, 106, 77],⟨areaIndex (0,3,7),true,(26469/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[83, 107, 0, 2, 117, 5, 94],⟨areaIndex (4,7,8),true,(31891/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(31891/250000)⟩, ⟨areaIndex (0,3,7),true,(26469/200000)⟩, ⟨areaIndex (2,5,8),true,(2231/15625)⟩,
   ⟨areaIndex (0,2,7),true,(172907/1000000)⟩, ⟨areaIndex (3,5,7),true,(317131/1000000)⟩, ⟨areaIndex (2,5,9),true,(329589/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(62711/200000)⟩, ⟨areaIndex (2,5,7),true,(143589/1000000)⟩, ⟨areaIndex (0,5,8),true,(185467/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(131131/1000000)⟩, ⟨areaIndex (4,7,8),true,(25511/200000)⟩, ⟨areaIndex (0,3,7),true,(132341/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[75, 90, 2, 6, 61, 120],⟨areaIndex (0,5,8),true,(37123/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[75, 1, 101, 106, 107, 3],⟨areaIndex (2,5,7),true,(143621/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[107, 102, 2],⟨areaIndex (2,4,8),true,(78391/250000)⟩⟩, .regular ⟨.polynomial 13,[1, 102, 91],⟨areaIndex (2,5,9),true,(329621/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[46, 2, 65, 109, 79],⟨areaIndex (0,2,7),true,(17293/100000)⟩⟩, .regular ⟨.polynomial 17,[66, 92, 4, 1, 85],⟨areaIndex (2,5,8),true,(71423/500000)⟩⟩,
   .regular ⟨.polynomial 8,[118, 4, 62, 49, 117, 112, 66],⟨areaIndex (1,4,7),true,(145461/1000000)⟩⟩, .regular ⟨.polynomial 21,[46, 0, 112],⟨areaIndex (1,2,4),true,(367367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[92, 116, 9, 3, 126, 5, 103],⟨areaIndex (4,7,8),true,(25513/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[90, 76, 126, 128, 137, 1, 52],⟨areaIndex (1,2,6),true,(33323/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[85, 100, 4, 7, 71, 130],⟨areaIndex (0,5,8),true,(2901/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[85, 2, 111, 116, 117, 5],⟨areaIndex (2,5,7),true,(8977/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(8977/62500)⟩, ⟨areaIndex (0,5,8),true,(2901/15625)⟩, ⟨areaIndex (1,2,6),true,(33323/200000)⟩,
   ⟨areaIndex (4,7,8),true,(25513/200000)⟩, ⟨areaIndex (1,2,4),true,(367367/1000000)⟩, ⟨areaIndex (1,4,7),true,(145461/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(71423/500000)⟩, ⟨areaIndex (0,2,7),true,(17293/100000)⟩, ⟨areaIndex (2,5,9),true,(329621/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(78391/250000)⟩, ⟨areaIndex (2,5,7),true,(143621/1000000)⟩, ⟨areaIndex (0,5,8),true,(37123/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 12,[117, 112, 3],⟨areaIndex (2,4,8),true,(62713/200000)⟩⟩, .regular ⟨.polynomial 13,[1, 112, 101],⟨areaIndex (2,5,9),true,(10301/31250)⟩⟩,
   .regular ⟨.polynomial 17,[75, 101, 3, 0, 94],⟨areaIndex (2,5,8),true,(142867/1000000)⟩⟩, .regular ⟨.polynomial 22,[57, 104, 135, 115, 76, 6, 90],⟨areaIndex (0,7,8),true,(47641/200000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 131, 102],⟨areaIndex (0,8,9),true,(84841/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[92, 107, 2, 4, 78, 137],⟨areaIndex (0,5,8),true,(2321/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[92, 9, 118, 123, 124, 3],⟨areaIndex (2,5,7),true,(28727/200000)⟩⟩, .regular ⟨.polynomial 13,[0, 118, 107],⟨areaIndex (2,5,9),true,(65927/200000)⟩⟩,
   .regular ⟨.polynomial 17,[81, 107, 2, 0, 100],⟨areaIndex (2,5,8),true,(142873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[95, 12, 121, 126, 127, 0],⟨areaIndex (2,5,7),true,(35909/250000)⟩⟩,
   .regular ⟨.polynomial 13,[0, 121, 110],⟨areaIndex (2,5,9),true,(82409/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(82409/250000)⟩, ⟨areaIndex (2,5,7),true,(35909/250000)⟩, ⟨areaIndex (2,5,8),true,(142873/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(65927/200000)⟩, ⟨areaIndex (2,5,7),true,(28727/200000)⟩, ⟨areaIndex (0,5,8),true,(2321/12500)⟩,
   ⟨areaIndex (0,8,9),true,(84841/200000)⟩, ⟨areaIndex (0,7,8),true,(47641/200000)⟩, ⟨areaIndex (2,5,8),true,(142867/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(10301/31250)⟩, ⟨areaIndex (2,4,8),true,(62713/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(347/500)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(84841/200000)⟩,
   ⟨areaIndex (1,2,6),true,(33323/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(62713/200000)⟩, ⟨areaIndex (2,4,9),true,(131223/1000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(82409/250000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state7.contains) = true := by decide +kernel
  intro e he
  exact hb8 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhpStage0
