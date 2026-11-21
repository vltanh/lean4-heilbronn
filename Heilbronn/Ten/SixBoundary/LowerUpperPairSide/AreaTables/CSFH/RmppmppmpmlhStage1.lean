module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((576479/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((576479/1000000),(881577/1000000)), ((614811/1000000),(1)), ((21133/200000),(599701/1000000)), ((119863/1000000),(774649/1000000)), ((481381/1000000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((679461/2000000),(143449/250000)), ((564531/1000000),(437703/500000)), ((372947/500000),(1)), ((119863/1000000),(552033/1000000))]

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
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false, Bracket.fact (3,5,6) true,
   Bracket.fact (5,6,9) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(383899454613/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(405384429/500000000)⟩, ⟨areaIndex (2,4,8),false,(1083693/2000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(946387453/1000000000)⟩, ⟨areaIndex (1,8,9),false,(1509655531387/2000000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,3),false,(295789305763/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(244515923/400000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩,
   ⟨areaIndex (0,2,8),true,(471346095699/2000000000000)⟩, ⟨areaIndex (0,2,4),true,(576479/1000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(2533196603/15625000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (405384429/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (295789305763/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (244515923/400000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (155507567359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (471346095699/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 1 3 0 2 4 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 2 4 0 1 3 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 3 5 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 5 1 3 4 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 7 8 1 2 3 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,3,7,9)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (3,5,8,9)

def clause11 : Clause := [(relation11.index facts false).getD []]

def terms12 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .fan (1,2,3) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (2,4,8) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (3,5,9) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (4,5,7) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 9 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,2,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 3 4 6 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,6,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   clause12_holds S hs,
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[57, 45, 54, 48, 11],⟨areaIndex (1,2,5),true,(139959/1000000)⟩⟩, .regular ⟨.polynomial 1,[53, 30, 52, 36, 3],⟨areaIndex (0,2,7),true,(139393/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 33, 39, 38, 6],⟨areaIndex (2,4,9),true,(10311/100000)⟩⟩, .regular ⟨.polynomial 3,[39, 32, 38, 35, 5],⟨areaIndex (2,5,7),true,(135077/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 17, 35, 25, 5],⟨areaIndex (2,5,8),true,(13951/125000)⟩⟩, .regular ⟨.polynomial 5,[57, 49, 40, 61, 3, 51, 12],⟨areaIndex (0,4,7),true,(16617/125000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 41, 50, 58, 59, 46, 12],⟨areaIndex (0,3,7),true,(5191/50000)⟩⟩, .regular ⟨.polynomial 7,[28, 4, 20, 47, 27, 41, 10],⟨areaIndex (3,8,9),true,(111667/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 4, 32, 7, 52, 44, 12],⟨areaIndex (1,4,7),true,(52607/500000)⟩⟩, .regular ⟨.polynomial 9,[57, 24, 54, 38, 8, 27, 13],⟨areaIndex (1,7,8),true,(2531/25000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 59, 27],⟨areaIndex (0,3,9),true,(14491/50000)⟩⟩, .regular ⟨.polynomial 11,[32, 3, 24],⟨areaIndex (3,5,9),true,(297667/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(297667/1000000)⟩, ⟨areaIndex (0,3,9),true,(14491/50000)⟩, ⟨areaIndex (1,7,8),true,(2531/25000)⟩,
   ⟨areaIndex (1,4,7),true,(52607/500000)⟩, ⟨areaIndex (3,8,9),true,(111667/1000000)⟩, ⟨areaIndex (0,3,7),true,(5191/50000)⟩,
   ⟨areaIndex (0,4,7),true,(16617/125000)⟩, ⟨areaIndex (2,5,8),true,(13951/125000)⟩, ⟨areaIndex (2,5,7),true,(135077/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(10311/100000)⟩, ⟨areaIndex (0,2,7),true,(139393/1000000)⟩, ⟨areaIndex (1,2,5),true,(139959/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 13,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[24, 49, 8, 12, 3, 51, 36],⟨areaIndex (3,7,9),true,(113763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[24, 0, 64, 8, 72, 63, 62],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[23, 54, 60, 0, 71, 68, 66],⟨areaIndex (0,4,7),true,(106403/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[24, 55, 61, 1, 59, 51, 40],⟨areaIndex (4,7,8),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[24, 53, 9, 2, 61, 55, 40],⟨areaIndex (3,7,9),true,(57647/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[24, 31, 60, 9, 65, 42, 41],⟨areaIndex (3,4,7),true,(50811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[23, 36, 15, 54, 57, 42, 8],⟨areaIndex (3,8,9),true,(39443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[23, 3, 50, 56, 57, 16],⟨areaIndex (2,5,7),true,(13827/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[24, 4, 51, 57, 25, 22],⟨areaIndex (4,5,7),false,(644849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[0, 38, 5, 39, 59, 1],⟨areaIndex (2,5,8),true,(120029/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(120029/1000000)⟩, ⟨areaIndex (4,5,7),false,(644849/1000000)⟩, ⟨areaIndex (2,5,7),true,(13827/100000)⟩,
   ⟨areaIndex (3,8,9),true,(39443/250000)⟩, ⟨areaIndex (3,4,7),true,(50811/500000)⟩, ⟨areaIndex (3,7,9),true,(57647/500000)⟩,
   ⟨areaIndex (4,7,8),true,(4717/40000)⟩, ⟨areaIndex (0,4,7),true,(106403/500000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (3,7,9),true,(113763/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 14,[8, 68, 62],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 15,[60, 54, 7],⟨areaIndex (2,4,8),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 5, 39],⟨areaIndex (3,5,9),true,(85943/250000)⟩⟩, .regular ⟨.polynomial 17,[43, 9, 42],⟨areaIndex (4,5,7),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 3,[64, 57, 63, 4, 30],⟨areaIndex (2,5,7),true,(34929/250000)⟩⟩, .regular ⟨.polynomial 18,[65, 44, 0, 45, 6],⟨areaIndex (2,5,8),true,(60119/500000)⟩⟩,
   .regular ⟨.polynomial 8,[76, 1, 10, 17, 74, 66, 16],⟨areaIndex (1,4,7),true,(5101/40000)⟩⟩, .regular ⟨.polynomial 19,[71, 45, 57, 59, 67, 12, 17],⟨areaIndex (4,7,9),true,(13737/125000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 1, 67],⟨areaIndex (1,2,4),true,(671/2000)⟩⟩, .regular ⟨.polynomial 12,[8],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[42, 2, 83, 17, 91, 1, 81],⟨areaIndex (1,2,7),true,(118623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[42, 73, 79, 0, 77, 9, 58],⟨areaIndex (4,7,8),true,(24253/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(24253/200000)⟩, ⟨areaIndex (1,2,7),true,(118623/1000000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩,
   ⟨areaIndex (1,2,4),true,(671/2000)⟩, ⟨areaIndex (4,7,9),true,(13737/125000)⟩, ⟨areaIndex (1,4,7),true,(5101/40000)⟩,
   ⟨areaIndex (2,5,8),true,(60119/500000)⟩, ⟨areaIndex (2,5,7),true,(34929/250000)⟩, ⟨areaIndex (4,5,7),true,(12157/40000)⟩,
   ⟨areaIndex (3,5,9),true,(85943/250000)⟩, ⟨areaIndex (2,4,8),true,(12157/40000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[39, 8, 7, 71, 73, 58, 9],⟨areaIndex (3,7,9),true,(59727/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[40, 53, 7, 11, 74, 59, 10],⟨areaIndex (3,8,9),true,(89727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[40, 2, 67, 73, 74, 8],⟨areaIndex (2,5,7),true,(17469/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[16, 54, 3, 55, 75, 0],⟨areaIndex (2,5,8),true,(120243/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 84, 78],⟨areaIndex (1,2,3),true,(304623/1000000)⟩⟩, .regular ⟨.polynomial 15,[76, 70, 5],⟨areaIndex (2,4,8),true,(61453/200000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 4, 55],⟨areaIndex (3,5,9),true,(182727/500000)⟩⟩, .regular ⟨.polynomial 17,[59, 7, 58],⟨areaIndex (4,5,7),true,(61453/200000)⟩⟩,
   .regular ⟨.polynomial 8,[90, 5, 24, 10, 88, 80, 30],⟨areaIndex (1,4,7),true,(64997/500000)⟩⟩, .regular ⟨.polynomial 21,[70, 6, 64, 81, 25, 78, 31],⟨areaIndex (4,6,7),true,(95909/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[86, 60, 72, 74, 82, 9, 32],⟨areaIndex (4,7,9),true,(113079/1000000)⟩⟩, .regular ⟨.polynomial 20,[12, 2, 82],⟨areaIndex (1,2,4),true,(341617/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(341617/1000000)⟩, ⟨areaIndex (4,7,9),true,(113079/1000000)⟩, ⟨areaIndex (4,6,7),true,(95909/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(64997/500000)⟩, ⟨areaIndex (4,5,7),true,(61453/200000)⟩, ⟨areaIndex (3,5,9),true,(182727/500000)⟩,
   ⟨areaIndex (2,4,8),true,(61453/200000)⟩, ⟨areaIndex (1,2,3),true,(304623/1000000)⟩, ⟨areaIndex (2,5,8),true,(120243/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(17469/125000)⟩, ⟨areaIndex (3,8,9),true,(89727/500000)⟩, ⟨areaIndex (3,7,9),true,(59727/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 22,[83, 78, 2],⟨areaIndex (2,4,6),true,(281909/1000000)⟩⟩, .regular ⟨.polynomial 12,[8],⟨areaIndex (1,2,5),true,(304623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[58, 3, 99, 33, 107, 2, 97],⟨areaIndex (1,2,7),true,(11927/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[58, 89, 95, 0, 93, 9, 74],⟨areaIndex (4,7,8),true,(7607/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[55, 8, 13, 87, 89, 74, 9],⟨areaIndex (3,7,9),true,(121741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[56, 69, 13, 11, 90, 75, 10],⟨areaIndex (3,8,9),true,(187961/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 98, 92],⟨areaIndex (1,2,3),true,(30527/100000)⟩⟩, .regular ⟨.polynomial 15,[90, 84, 3],⟨areaIndex (2,4,8),true,(4808/15625)⟩⟩,
   .regular ⟨.polynomial 16,[77, 2, 69],⟨areaIndex (3,5,9),true,(373961/1000000)⟩⟩, .regular ⟨.polynomial 17,[73, 5, 72],⟨areaIndex (4,5,7),true,(4808/15625)⟩⟩,
   .regular ⟨.polynomial 8,[104, 19, 38, 8, 102, 94, 44],⟨areaIndex (1,4,7),true,(130403/1000000)⟩⟩, .regular ⟨.polynomial 19,[99, 73, 85, 87, 95, 6, 45],⟨areaIndex (4,7,9),true,(114829/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(114829/1000000)⟩, ⟨areaIndex (1,4,7),true,(130403/1000000)⟩, ⟨areaIndex (4,5,7),true,(4808/15625)⟩,
   ⟨areaIndex (3,5,9),true,(373961/1000000)⟩, ⟨areaIndex (2,4,8),true,(4808/15625)⟩, ⟨areaIndex (1,2,3),true,(30527/100000)⟩,
   ⟨areaIndex (3,8,9),true,(187961/1000000)⟩, ⟨areaIndex (3,7,9),true,(121741/1000000)⟩, ⟨areaIndex (4,7,8),true,(7607/62500)⟩,
   ⟨areaIndex (1,2,7),true,(11927/100000)⟩, ⟨areaIndex (1,2,5),true,(304623/1000000)⟩, ⟨areaIndex (2,4,6),true,(281909/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 20,[9, 1, 95],⟨areaIndex (1,2,4),true,(342673/1000000)⟩⟩, .regular ⟨.polynomial 12,[6],⟨areaIndex (1,2,5),true,(30527/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[70, 2, 111, 45, 119, 1, 109],⟨areaIndex (1,2,7),true,(119381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[70, 101, 107, 0, 105, 7, 86],⟨areaIndex (4,7,8),true,(30443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[67, 6, 25, 99, 101, 86, 7],⟨areaIndex (3,7,9),true,(122639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[68, 81, 25, 9, 102, 87, 8],⟨areaIndex (3,8,9),true,(47767/250000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 110, 104],⟨areaIndex (1,2,3),true,(305381/1000000)⟩⟩, .regular ⟨.polynomial 15,[102, 96, 3],⟨areaIndex (2,4,8),true,(76943/250000)⟩⟩,
   .regular ⟨.polynomial 16,[89, 2, 81],⟨areaIndex (3,5,9),true,(94267/250000)⟩⟩, .regular ⟨.polynomial 17,[85, 5, 84],⟨areaIndex (4,5,7),true,(76943/250000)⟩⟩,
   .regular ⟨.polynomial 8,[116, 31, 50, 8, 114, 106, 56],⟨areaIndex (1,4,7),true,(5219/40000)⟩⟩, .regular ⟨.polynomial 19,[111, 85, 97, 99, 107, 6, 57],⟨areaIndex (4,7,9),true,(28879/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(28879/250000)⟩, ⟨areaIndex (1,4,7),true,(5219/40000)⟩, ⟨areaIndex (4,5,7),true,(76943/250000)⟩,
   ⟨areaIndex (3,5,9),true,(94267/250000)⟩, ⟨areaIndex (2,4,8),true,(76943/250000)⟩, ⟨areaIndex (1,2,3),true,(305381/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(47767/250000)⟩, ⟨areaIndex (3,7,9),true,(122639/1000000)⟩, ⟨areaIndex (4,7,8),true,(30443/250000)⟩,
   ⟨areaIndex (1,2,7),true,(119381/1000000)⟩, ⟨areaIndex (1,2,5),true,(30527/100000)⟩, ⟨areaIndex (1,2,4),true,(342673/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 20,[9, 1, 107],⟨areaIndex (1,2,4),true,(42857/125000)⟩⟩, .regular ⟨.polynomial 12,[6],⟨areaIndex (1,2,5),true,(305381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[82, 2, 123, 57, 131, 1, 121],⟨areaIndex (1,2,7),true,(119401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[82, 113, 119, 0, 117, 7, 98],⟨areaIndex (4,7,8),true,(6089/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[79, 6, 37, 111, 113, 98, 7],⟨areaIndex (3,7,9),true,(122967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[80, 93, 37, 9, 114, 99, 8],⟨areaIndex (3,8,9),true,(48043/250000)⟩⟩,
   .regular ⟨.polynomial 15,[113, 107, 2],⟨areaIndex (2,4,8),true,(15389/50000)⟩⟩, .regular ⟨.polynomial 16,[100, 1, 92],⟨areaIndex (3,5,9),true,(94543/250000)⟩⟩,
   .regular ⟨.polynomial 8,[126, 41, 60, 6, 124, 116, 66],⟨areaIndex (1,4,7),true,(16311/125000)⟩⟩, .regular ⟨.polynomial 19,[121, 95, 107, 109, 117, 4, 67],⟨areaIndex (4,7,9),true,(115767/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 1, 117],⟨areaIndex (1,2,4),true,(342889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[91, 1, 132, 66, 140, 0, 130],⟨areaIndex (1,2,7),true,(29851/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(29851/250000)⟩, ⟨areaIndex (1,2,4),true,(342889/1000000)⟩, ⟨areaIndex (4,7,9),true,(115767/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(16311/125000)⟩, ⟨areaIndex (3,5,9),true,(94543/250000)⟩, ⟨areaIndex (2,4,8),true,(15389/50000)⟩,
   ⟨areaIndex (3,8,9),true,(48043/250000)⟩, ⟨areaIndex (3,7,9),true,(122967/1000000)⟩, ⟨areaIndex (4,7,8),true,(6089/50000)⟩,
   ⟨areaIndex (1,2,7),true,(119401/1000000)⟩, ⟨areaIndex (1,2,5),true,(305381/1000000)⟩, ⟨areaIndex (1,2,4),true,(42857/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[91, 122, 128, 0, 126, 5, 107],⟨areaIndex (4,7,8),true,(121781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[88, 101, 45, 6, 122, 107, 5],⟨areaIndex (3,8,9),true,(2407/12500)⟩⟩,
   .regular ⟨.polynomial 15,[121, 115, 1],⟨areaIndex (2,4,8),true,(307781/1000000)⟩⟩, .regular ⟨.polynomial 16,[108, 1, 100],⟨areaIndex (3,5,9),true,(1183/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[91, 104, 48, 1, 125, 110, 0],⟨areaIndex (3,8,9),true,(24087/125000)⟩⟩, .regular ⟨.polynomial 16,[110, 0, 102],⟨areaIndex (3,5,9),true,(47337/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[93, 106, 50, 3, 127, 112, 0],⟨areaIndex (3,8,9),true,(192743/1000000)⟩⟩, .regular ⟨.polynomial 16,[112, 0, 104],⟨areaIndex (3,5,9),true,(378743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[95, 108, 52, 5, 129, 114, 0],⟨areaIndex (3,8,9),true,(4819/25000)⟩⟩, .regular ⟨.polynomial 16,[114, 0, 106],⟨areaIndex (3,5,9),true,(9469/25000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(9469/25000)⟩, ⟨areaIndex (3,8,9),true,(4819/25000)⟩, ⟨areaIndex (3,5,9),true,(378743/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(192743/1000000)⟩, ⟨areaIndex (3,5,9),true,(47337/125000)⟩, ⟨areaIndex (3,8,9),true,(24087/125000)⟩,
   ⟨areaIndex (3,5,9),true,(1183/3125)⟩, ⟨areaIndex (2,4,8),true,(307781/1000000)⟩, ⟨areaIndex (3,8,9),true,(2407/12500)⟩,
   ⟨areaIndex (4,7,8),true,(121781/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(281909/1000000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(9469/25000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhStage1
