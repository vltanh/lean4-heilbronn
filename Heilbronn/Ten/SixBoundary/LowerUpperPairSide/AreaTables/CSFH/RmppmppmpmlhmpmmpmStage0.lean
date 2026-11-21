module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLHmpmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((347/500),(881577/1000000)), ((736291/1000000),(907/1000)), ((347/500),(881577/1000000)), ((736291/1000000),(1)), ((13659/100000),(285519/500000)), ((73857/500000),(29379/50000)), ((254873/500000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((679461/2000000),(17409/31250)), ((626951/1000000),(437703/500000)), ((418487/500000),(1)), ((119863/1000000),(106969/200000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (2,4,6) true,
   Bracket.fact (3,5,6) true, Bracket.fact (4,6,9) true, Bracket.fact (5,6,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,6,9) true, Bracket.fact (2,6,8) false,
   Bracket.fact (6,8,9) false, Bracket.fact (2,6,7) false, Bracket.fact (5,6,7) true,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true, Bracket.fact (4,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(401149209/500000000)⟩, ⟨areaIndex (3,5,8),false,(682908127/2000000000)⟩, ⟨areaIndex (2,5,9),false,(67718243/100000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (2,4,8),false,(1083693/2000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩, ⟨areaIndex (2,3,5),false,(467729/500000)⟩, ⟨areaIndex (1,8,9),false,(1509655531387/2000000000000)⟩,
   ⟨areaIndex (1,5,9),false,(38033417691/40000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(755543/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,8),false,(146568714051/200000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(844492432641/1000000000000)⟩, ⟨areaIndex (0,1,7),false,(76655357151/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(32281757/100000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,6),true,(279/1000)⟩, ⟨areaIndex (3,6,9),true,(279/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(736291/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(736291/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(60662957541/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(601553380987/2000000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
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
   box_seed hbox hs (3,5,8) true false
      [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10])] (682908127/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (67718243/100000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (1509655531387/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (38033417691/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (755543/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (146568714051/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (32281757/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (60662957541/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (155507567359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (601553380987/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,5) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,6⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 2 1 3 4 6

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 5 6 7 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 4 0 1 3 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 5 1 3 4 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 5 9 2 4 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 6 7 1 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 8 0 2 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 1 2 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 8 2 3 4 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 9 1 4 5 6

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,1,4,6)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,6,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (3,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (5,6,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((1),[(0,1,4),(0,1,7)]), ((-1023/1000),[(0,1,4)]), ((-1023/1000),[(0,4,7)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 4) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (2,4,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (3,5,7) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (3,6,9) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (4,5,6) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 7 9 1 3 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 7 9 2 3 4 5

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (1,2,3,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,3,7,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,3,6,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (4,6,7,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def terms39 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (2,3,6) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,4,6) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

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
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[21, 74, 71],⟨areaIndex (2,3,6),false,(658493/1000000)⟩⟩, .regular ⟨.polynomial 1,[71, 70, 33],⟨areaIndex (0,4,5),true,(12293/40000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 60, 59],⟨areaIndex (4,5,6),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[79, 74, 77, 75, 24],⟨areaIndex (0,4,6),true,(5847/62500)⟩⟩,
   .regular ⟨.polynomial 4,[85, 55, 81, 67, 18],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 5,[81, 48, 78, 54, 9],⟨areaIndex (0,2,7),true,(85369/500000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 49, 55, 53, 10],⟨areaIndex (2,5,7),true,(135077/1000000)⟩⟩, .regular ⟨.polynomial 7,[60, 32, 53, 43, 7],⟨areaIndex (2,5,8),true,(117689/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[70, 82, 48, 89, 66, 85, 28],⟨areaIndex (1,3,6),true,(12527/125000)⟩⟩, .regular ⟨.polynomial 9,[33, 70, 35, 0, 37, 69, 20],⟨areaIndex (5,6,7),true,(147373/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[90, 59, 70, 86, 88, 64, 23],⟨areaIndex (0,3,7),true,(130821/1000000)⟩⟩, .regular ⟨.polynomial 11,[73, 4, 50, 77, 71, 61, 18],⟨areaIndex (1,4,7),true,(60133/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(60133/500000)⟩, ⟨areaIndex (0,3,7),true,(130821/1000000)⟩, ⟨areaIndex (5,6,7),true,(147373/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(12527/125000)⟩, ⟨areaIndex (2,5,8),true,(117689/1000000)⟩, ⟨areaIndex (2,5,7),true,(135077/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(85369/500000)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (0,4,6),true,(5847/62500)⟩,
   ⟨areaIndex (4,5,6),false,(695577/1000000)⟩, ⟨areaIndex (0,4,5),true,(12293/40000)⟩, ⟨areaIndex (2,3,6),false,(658493/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[61, 37, 55, 43, 60, 38, 14],⟨areaIndex (4,7,8),true,(95421/1000000)⟩⟩, .regular ⟨.polynomial 13,[75, 3, 54, 68, 72, 48, 25],⟨areaIndex (4,6,7),true,(3927/40000)⟩⟩,
   .regular ⟨.polynomial 14,[90, 41, 12, 57, 89, 1, 19],⟨areaIndex (0,7,8),true,(135831/1000000)⟩⟩, .regular ⟨.polynomial 15,[81, 38, 71, 58, 78, 42, 17],⟨areaIndex (1,7,8),true,(146397/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[70, 39, 53, 59, 67, 3, 19],⟨areaIndex (3,7,8),true,(11657/125000)⟩⟩, .regular ⟨.polynomial 17,[76, 41, 74, 47, 75, 43, 14],⟨areaIndex (1,7,9),true,(117657/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[97, 14, 76],⟨areaIndex (0,1,4),true,(4368/15625)⟩⟩, .regular ⟨.polynomial 19,[83, 7, 68],⟨areaIndex (1,2,4),true,(153133/500000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 2, 50],⟨areaIndex (1,4,9),true,(330923/1000000)⟩⟩, .regular ⟨.polynomial 21,[70, 66, 7],⟨areaIndex (2,4,6),true,(11367/40000)⟩⟩,
   .regular ⟨.polynomial 22,[71, 65, 9],⟨areaIndex (2,4,8),true,(281421/1000000)⟩⟩, .regular ⟨.polynomial 23,[59, 6, 50],⟨areaIndex (3,5,7),true,(34907/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(34907/125000)⟩, ⟨areaIndex (2,4,8),true,(281421/1000000)⟩, ⟨areaIndex (2,4,6),true,(11367/40000)⟩,
   ⟨areaIndex (1,4,9),true,(330923/1000000)⟩, ⟨areaIndex (1,2,4),true,(153133/500000)⟩, ⟨areaIndex (0,1,4),true,(4368/15625)⟩,
   ⟨areaIndex (1,7,9),true,(117657/1000000)⟩, ⟨areaIndex (3,7,8),true,(11657/125000)⟩, ⟨areaIndex (1,7,8),true,(146397/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(135831/1000000)⟩, ⟨areaIndex (4,6,7),true,(3927/40000)⟩, ⟨areaIndex (4,7,8),true,(95421/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[14, 50, 48],⟨areaIndex (5,6,9),true,(333373/1000000)⟩⟩, .support 25 ⟨areaIndex (0,1,4), areaIndex (0,1,7), areaIndex (0,4,7), (1023/1000)⟩ [6, 47] ⟨areaIndex (0,4,7),true,(34963/200000)⟩,
   .regular ⟨.polynomial 26,[67],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,2,4, true⟩,[48, 79, 98, 101, 47, 81],⟨areaIndex (2,4,6),false,(10537/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,3,9, false⟩,[49, 80, 99, 102, 46, 34],⟨areaIndex (3,6,9),false,(128059/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[50, 81, 100, 103, 99, 6, 67],⟨areaIndex (4,6,8),true,(113749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,9, false⟩,[51, 82, 101, 104, 46, 33, 67],⟨areaIndex (4,6,9),false,(709743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[51, 80, 5, 25, 108, 85],⟨areaIndex (2,3,7),true,(96147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,3,4, false⟩,[51, 76, 100, 106, 104, 86, 70],⟨areaIndex (3,4,6),true,(52079/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[50, 65, 102, 103, 22, 72, 9],⟨areaIndex (3,7,8),true,(119857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[50, 64, 101, 8, 115, 14, 97],⟨areaIndex (1,2,7),true,(57767/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[50, 58, 102, 20, 107, 73, 72],⟨areaIndex (3,4,7),true,(50347/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(50347/500000)⟩, ⟨areaIndex (1,2,7),true,(57767/500000)⟩, ⟨areaIndex (3,7,8),true,(119857/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(52079/500000)⟩, ⟨areaIndex (2,3,7),true,(96147/1000000)⟩, ⟨areaIndex (4,6,9),false,(709743/1000000)⟩,
   ⟨areaIndex (4,6,8),true,(113749/1000000)⟩, ⟨areaIndex (3,6,9),false,(128059/200000)⟩, ⟨areaIndex (2,4,6),false,(10537/15625)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,4,7),true,(34963/200000)⟩, ⟨areaIndex (5,6,9),true,(333373/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,6, false⟩,[50, 4, 96, 1, 94, 14, 3],⟨areaIndex (4,6,7),true,(30119/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,1,9, false⟩,[47, 70, 94, 95, 16, 93],⟨areaIndex (1,6,9),true,(108121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[48, 71, 95, 96, 98, 2, 14],⟨areaIndex (3,6,7),true,(5673/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,3,4, false⟩,[48, 14, 1, 96, 101, 80, 76],⟨areaIndex (3,4,6),true,(117537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[48, 63, 22, 24, 102, 78, 77],⟨areaIndex (3,4,7),true,(50811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[40, 2, 86, 9, 18, 79, 11],⟨areaIndex (4,7,8),true,(64247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[14, 5, 87, 91, 93, 79, 76],⟨areaIndex (3,7,9),true,(2373/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[47, 1, 86, 92, 93, 35],⟨areaIndex (2,5,7),true,(69657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[48, 2, 87, 93, 17, 85, 45],⟨areaIndex (3,5,7),false,(319149/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[0, 72, 11, 81, 98, 1],⟨areaIndex (2,5,8),true,(5103/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,2, false⟩,[17, 70, 3, 7, 123, 120, 41],⟨areaIndex (0,2,7),true,(73/400)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[44, 76, 17, 79, 6, 23, 8],⟨areaIndex (3,7,8),true,(132253/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(132253/1000000)⟩, ⟨areaIndex (0,2,7),true,(73/400)⟩, ⟨areaIndex (2,5,8),true,(5103/40000)⟩,
   ⟨areaIndex (3,5,7),false,(319149/500000)⟩, ⟨areaIndex (2,5,7),true,(69657/500000)⟩, ⟨areaIndex (3,7,9),true,(2373/20000)⟩,
   ⟨areaIndex (4,7,8),true,(64247/500000)⟩, ⟨areaIndex (3,4,7),true,(50811/500000)⟩, ⟨areaIndex (3,4,6),true,(117537/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(5673/50000)⟩, ⟨areaIndex (1,6,9),true,(108121/1000000)⟩, ⟨areaIndex (4,6,7),true,(30119/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[17, 72, 78, 11, 28, 113, 111],⟨areaIndex (1,2,7),true,(7559/62500)⟩⟩, .regular ⟨.polynomial 27,[98, 92, 7],⟨areaIndex (2,4,8),true,(157247/500000)⟩⟩,
   .regular ⟨.polynomial 28,[86, 2, 77],⟨areaIndex (3,5,7),true,(318253/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 8, 75],⟨areaIndex (3,6,9),true,(32511/100000)⟩⟩,
   .regular ⟨.polynomial 30,[84, 22, 81],⟨areaIndex (4,5,6),true,(299749/1000000)⟩⟩, .regular ⟨.polynomial 31,[130, 102, 6, 107, 73],⟨areaIndex (2,3,7),true,(97727/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[104, 97, 103, 8, 58],⟨areaIndex (2,5,7),true,(141011/1000000)⟩⟩, .regular ⟨.polynomial 32,[108, 82, 0, 91, 10],⟨areaIndex (2,5,8),true,(63911/500000)⟩⟩,
   .regular ⟨.polynomial 8,[118, 130, 16, 137, 114, 133, 76],⟨areaIndex (1,3,6),true,(25701/250000)⟩⟩, .regular ⟨.polynomial 9,[81, 118, 83, 0, 32, 117, 68],⟨areaIndex (5,6,7),true,(77449/500000)⟩⟩,
   .regular ⟨.polynomial 11,[120, 3, 17, 124, 118, 108, 31],⟨areaIndex (1,4,7),true,(63879/500000)⟩⟩, .regular ⟨.polynomial 33,[121, 85, 100, 41, 118, 16, 71],⟨areaIndex (4,7,9),true,(109519/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(109519/1000000)⟩, ⟨areaIndex (1,4,7),true,(63879/500000)⟩, ⟨areaIndex (5,6,7),true,(77449/500000)⟩,
   ⟨areaIndex (1,3,6),true,(25701/250000)⟩, ⟨areaIndex (2,5,8),true,(63911/500000)⟩, ⟨areaIndex (2,5,7),true,(141011/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(97727/1000000)⟩, ⟨areaIndex (4,5,6),true,(299749/1000000)⟩, ⟨areaIndex (3,6,9),true,(32511/100000)⟩,
   ⟨areaIndex (3,5,7),true,(318253/1000000)⟩, ⟨areaIndex (2,4,8),true,(157247/500000)⟩, ⟨areaIndex (1,2,7),true,(7559/62500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 17,[119, 84, 117, 0, 118, 86, 57],⟨areaIndex (1,7,9),true,(59933/500000)⟩⟩, .regular ⟨.polynomial 34,[115, 87, 102, 103, 111, 18, 34],⟨areaIndex (4,7,9),true,(7029/62500)⟩⟩,
   .regular ⟨.polynomial 35,[13, 122, 8],⟨areaIndex (1,2,3),true,(311671/1000000)⟩⟩, .regular ⟨.polynomial 19,[14, 4, 112],⟨areaIndex (1,2,4),true,(170851/500000)⟩⟩,
   .regular ⟨.polynomial 36,[124, 3, 21],⟨areaIndex (1,3,9),true,(82879/250000)⟩⟩, .regular ⟨.polynomial 20,[6, 4, 3],⟨areaIndex (1,4,9),true,(45011/125000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 111, 27],⟨areaIndex (2,3,6),true,(304187/1000000)⟩⟩, .regular ⟨.polynomial 38,[30, 5, 91],⟨areaIndex (4,6,9),true,(16297/50000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 94, 92],⟨areaIndex (5,6,9),true,(170449/500000)⟩⟩, .regular ⟨.polynomial 39,[6],⟨areaIndex (1,2,5),true,(311671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[91, 3, 141, 144, 140, 20, 108],⟨areaIndex (4,6,8),true,(7337/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[84, 120, 12, 22, 6, 122, 108],⟨areaIndex (3,7,9),true,(121589/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(121589/1000000)⟩, ⟨areaIndex (4,6,8),true,(7337/62500)⟩, ⟨areaIndex (1,2,5),true,(311671/1000000)⟩,
   ⟨areaIndex (5,6,9),true,(170449/500000)⟩, ⟨areaIndex (4,6,9),true,(16297/50000)⟩, ⟨areaIndex (2,3,6),true,(304187/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(45011/125000)⟩, ⟨areaIndex (1,3,9),true,(82879/250000)⟩, ⟨areaIndex (1,2,4),true,(170851/500000)⟩,
   ⟨areaIndex (1,2,3),true,(311671/1000000)⟩, ⟨areaIndex (4,7,9),true,(7029/62500)⟩, ⟨areaIndex (1,7,9),true,(59933/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[83, 0, 11, 132, 130, 32, 4],⟨areaIndex (4,6,7),true,(7997/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,1,9, false⟩,[83, 20, 130, 131, 7, 129],⟨areaIndex (1,6,9),true,(55599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[84, 21, 131, 132, 134, 33, 23],⟨areaIndex (3,6,7),true,(14709/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,3,4, false⟩,[84, 6, 1, 132, 137, 116, 112],⟨areaIndex (3,4,6),true,(118091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[75, 1, 121, 22, 26, 114, 5],⟨areaIndex (4,7,8),true,(681/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[49, 4, 122, 126, 128, 114, 25],⟨areaIndex (3,7,9),true,(125009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[82, 1, 121, 127, 128, 22],⟨areaIndex (2,5,7),true,(141053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[34, 106, 31, 115, 132, 0],⟨areaIndex (2,5,8),true,(31957/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,6,9), 7,0,2, false⟩,[51, 104, 2, 5, 157, 154, 75],⟨areaIndex (0,2,7),true,(91291/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[78, 110, 10, 113, 40, 30, 6],⟨areaIndex (3,7,8),true,(17541/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[51, 106, 20, 9, 18, 147, 145],⟨areaIndex (1,2,7),true,(31397/250000)⟩⟩, .regular ⟨.polynomial 27,[132, 126, 6],⟨areaIndex (2,4,8),true,(1611/5000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(1611/5000)⟩, ⟨areaIndex (1,2,7),true,(31397/250000)⟩, ⟨areaIndex (3,7,8),true,(17541/125000)⟩,
   ⟨areaIndex (0,2,7),true,(91291/500000)⟩, ⟨areaIndex (2,5,8),true,(31957/250000)⟩, ⟨areaIndex (2,5,7),true,(141053/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(125009/1000000)⟩, ⟨areaIndex (4,7,8),true,(681/5000)⟩, ⟨areaIndex (3,4,6),true,(118091/1000000)⟩,
   ⟨areaIndex (3,6,7),true,(14709/125000)⟩, ⟨areaIndex (1,6,9),true,(55599/500000)⟩, ⟨areaIndex (4,6,7),true,(7997/62500)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[120, 2, 111],⟨areaIndex (3,5,7),true,(40791/125000)⟩⟩, .regular ⟨.polynomial 29,[10, 7, 109],⟨areaIndex (3,6,9),true,(335681/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[118, 15, 115],⟨areaIndex (4,5,6),true,(9481/31250)⟩⟩, .regular ⟨.polynomial 31,[164, 136, 6, 141, 107],⟨areaIndex (2,3,7),true,(48869/500000)⟩⟩,
   .regular ⟨.polynomial 6,[138, 131, 137, 8, 92],⟨areaIndex (2,5,7),true,(70527/500000)⟩⟩, .regular ⟨.polynomial 8,[151, 163, 13, 170, 147, 166, 109],⟨areaIndex (1,3,6),true,(102863/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[114, 151, 116, 0, 21, 150, 101],⟨areaIndex (5,6,7),true,(1559/10000)⟩⟩, .regular ⟨.polynomial 11,[153, 2, 50, 21, 151, 141, 64],⟨areaIndex (1,4,7),true,(65713/500000)⟩⟩,
   .regular ⟨.polynomial 33,[154, 118, 133, 31, 151, 14, 104],⟨areaIndex (4,7,9),true,(114183/1000000)⟩⟩, .regular ⟨.polynomial 17,[152, 117, 150, 0, 151, 119, 90],⟨areaIndex (1,7,9),true,(120489/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[148, 120, 135, 136, 144, 16, 67],⟨areaIndex (4,7,9),true,(11733/100000)⟩⟩, .regular ⟨.polynomial 35,[12, 155, 7],⟨areaIndex (1,2,3),true,(158163/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(158163/500000)⟩, ⟨areaIndex (4,7,9),true,(11733/100000)⟩, ⟨areaIndex (1,7,9),true,(120489/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(114183/1000000)⟩, ⟨areaIndex (1,4,7),true,(65713/500000)⟩, ⟨areaIndex (5,6,7),true,(1559/10000)⟩,
   ⟨areaIndex (1,3,6),true,(102863/1000000)⟩, ⟨areaIndex (2,5,7),true,(70527/500000)⟩, ⟨areaIndex (2,3,7),true,(48869/500000)⟩,
   ⟨areaIndex (4,5,6),true,(9481/31250)⟩, ⟨areaIndex (3,6,9),true,(335681/1000000)⟩, ⟨areaIndex (3,5,7),true,(40791/125000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 19,[13, 4, 145],⟨areaIndex (1,2,4),true,(175007/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 3, 2],⟨areaIndex (1,4,9),true,(73849/200000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 143, 23],⟨areaIndex (2,3,6),true,(30841/100000)⟩⟩, .regular ⟨.polynomial 38,[26, 4, 123],⟨areaIndex (4,6,9),true,(169141/500000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 126, 124],⟨areaIndex (5,6,9),true,(3419/10000)⟩⟩, .regular ⟨.polynomial 39,[5],⟨areaIndex (1,2,5),true,(158163/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[123, 3, 173, 176, 172, 18, 140],⟨areaIndex (4,6,8),true,(739/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[114, 25, 9, 163, 161, 27, 3],⟨areaIndex (4,6,7),true,(129699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,1,9, false⟩,[114, 17, 161, 162, 6, 160],⟨areaIndex (1,6,9),true,(28041/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[115, 18, 162, 163, 165, 64, 20],⟨areaIndex (3,6,7),true,(118523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 6,3,4, false⟩,[115, 5, 1, 163, 168, 147, 143],⟨areaIndex (3,4,6),true,(29541/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[106, 1, 152, 19, 23, 145, 4],⟨areaIndex (4,7,8),true,(69/500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(69/500)⟩, ⟨areaIndex (3,4,6),true,(29541/250000)⟩, ⟨areaIndex (3,6,7),true,(118523/1000000)⟩,
   ⟨areaIndex (1,6,9),true,(28041/250000)⟩, ⟨areaIndex (4,6,7),true,(129699/1000000)⟩, ⟨areaIndex (4,6,8),true,(739/6250)⟩,
   ⟨areaIndex (1,2,5),true,(158163/500000)⟩, ⟨areaIndex (5,6,9),true,(3419/10000)⟩, ⟨areaIndex (4,6,9),true,(169141/500000)⟩,
   ⟨areaIndex (2,3,6),true,(30841/100000)⟩, ⟨areaIndex (1,4,9),true,(73849/200000)⟩, ⟨areaIndex (1,2,4),true,(175007/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[80, 4, 153, 157, 159, 145, 22],⟨areaIndex (3,7,9),true,(126467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,2, false⟩,[80, 133, 0, 3, 186, 183, 104],⟨areaIndex (0,2,7),true,(182599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[107, 139, 7, 142, 69, 25, 4],⟨areaIndex (3,7,8),true,(142079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,6,9), 7,1,2, false⟩,[80, 135, 16, 7, 14, 176, 174],⟨areaIndex (1,2,7),true,(126677/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[161, 155, 4],⟨areaIndex (2,4,8),true,(81/250)⟩⟩, .regular ⟨.polynomial 28,[149, 2, 140],⟨areaIndex (3,5,7),true,(328079/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 5, 138],⟨areaIndex (3,6,9),true,(33799/100000)⟩⟩, .regular ⟨.polynomial 30,[147, 12, 144],⟨areaIndex (4,5,6),true,(3803/12500)⟩⟩,
   .regular ⟨.polynomial 31,[193, 165, 6, 170, 136],⟨areaIndex (2,3,7),true,(4887/50000)⟩⟩, .regular ⟨.polynomial 8,[179, 191, 10, 198, 175, 194, 137],⟨areaIndex (1,3,6),true,(102871/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[142, 179, 144, 0, 17, 178, 129],⟨areaIndex (5,6,7),true,(78017/500000)⟩⟩, .regular ⟨.polynomial 11,[181, 30, 78, 17, 179, 169, 92],⟨areaIndex (1,4,7),true,(32987/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(32987/250000)⟩, ⟨areaIndex (5,6,7),true,(78017/500000)⟩, ⟨areaIndex (1,3,6),true,(102871/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(4887/50000)⟩, ⟨areaIndex (4,5,6),true,(3803/12500)⟩, ⟨areaIndex (3,6,9),true,(33799/100000)⟩,
   ⟨areaIndex (3,5,7),true,(328079/1000000)⟩, ⟨areaIndex (2,4,8),true,(81/250)⟩, ⟨areaIndex (1,2,7),true,(126677/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(142079/1000000)⟩, ⟨areaIndex (0,2,7),true,(182599/1000000)⟩, ⟨areaIndex (3,7,9),true,(126467/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 17,[179, 144, 177, 25, 178, 146, 117],⟨areaIndex (1,7,9),true,(12091/100000)⟩⟩, .regular ⟨.polynomial 34,[175, 147, 162, 163, 171, 12, 94],⟨areaIndex (4,7,9),true,(23689/200000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 182, 5],⟨areaIndex (1,2,3),true,(317417/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 2, 1],⟨areaIndex (1,4,9),true,(371303/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 169, 18],⟨areaIndex (2,3,6),true,(309263/1000000)⟩⟩, .regular ⟨.polynomial 38,[21, 3, 149],⟨areaIndex (4,6,9),true,(42643/125000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 152, 150],⟨areaIndex (5,6,9),true,(171017/500000)⟩⟩, .regular ⟨.polynomial 39,[4],⟨areaIndex (1,2,5),true,(317417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[149, 3, 199, 202, 198, 15, 166],⟨areaIndex (4,6,8),true,(59219/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[140, 20, 8, 189, 187, 22, 3],⟨areaIndex (4,6,7),true,(26021/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,1,9, false⟩,[140, 14, 187, 188, 6, 186],⟨areaIndex (1,6,9),true,(112381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[141, 15, 188, 189, 191, 90, 17],⟨areaIndex (3,6,7),true,(29677/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,6,7),true,(29677/250000)⟩, ⟨areaIndex (1,6,9),true,(112381/1000000)⟩, ⟨areaIndex (4,6,7),true,(26021/200000)⟩,
   ⟨areaIndex (4,6,8),true,(59219/500000)⟩, ⟨areaIndex (1,2,5),true,(317417/1000000)⟩, ⟨areaIndex (5,6,9),true,(171017/500000)⟩,
   ⟨areaIndex (4,6,9),true,(42643/125000)⟩, ⟨areaIndex (2,3,6),true,(309263/1000000)⟩, ⟨areaIndex (1,4,9),true,(371303/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(317417/1000000)⟩, ⟨areaIndex (4,7,9),true,(23689/200000)⟩, ⟨areaIndex (1,7,9),true,(12091/100000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 6,3,4, false⟩,[141, 5, 1, 189, 194, 173, 169],⟨areaIndex (3,4,6),true,(59087/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[132, 1, 178, 16, 20, 171, 4],⟨areaIndex (4,7,8),true,(69209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[106, 4, 179, 183, 185, 171, 19],⟨areaIndex (3,7,9),true,(25357/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,0,2, false⟩,[106, 159, 0, 3, 212, 209, 130],⟨areaIndex (0,2,7),true,(91301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[133, 165, 7, 168, 95, 22, 4],⟨areaIndex (3,7,8),true,(28493/200000)⟩⟩, .regular ⟨.polynomial 27,[186, 180, 3],⟨areaIndex (2,4,8),true,(162209/500000)⟩⟩,
   .regular ⟨.polynomial 28,[174, 1, 165],⟨areaIndex (3,5,7),true,(65693/200000)⟩⟩, .regular ⟨.polynomial 29,[7, 4, 163],⟨areaIndex (3,6,9),true,(338493/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[172, 11, 169],⟨areaIndex (4,5,6),true,(152219/500000)⟩⟩, .regular ⟨.polynomial 31,[218, 190, 5, 195, 161],⟨areaIndex (2,3,7),true,(97741/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[204, 216, 9, 223, 200, 219, 162],⟨areaIndex (1,3,6),true,(12859/125000)⟩⟩, .regular ⟨.polynomial 9,[167, 204, 169, 0, 16, 203, 154],⟨areaIndex (5,6,7),true,(156051/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(156051/1000000)⟩, ⟨areaIndex (1,3,6),true,(12859/125000)⟩, ⟨areaIndex (2,3,7),true,(97741/1000000)⟩,
   ⟨areaIndex (4,5,6),true,(152219/500000)⟩, ⟨areaIndex (3,6,9),true,(338493/1000000)⟩, ⟨areaIndex (3,5,7),true,(65693/200000)⟩,
   ⟨areaIndex (2,4,8),true,(162209/500000)⟩, ⟨areaIndex (3,7,8),true,(28493/200000)⟩, ⟨areaIndex (0,2,7),true,(91301/500000)⟩,
   ⟨areaIndex (3,7,9),true,(25357/200000)⟩, ⟨areaIndex (4,7,8),true,(69209/500000)⟩, ⟨areaIndex (3,4,6),true,(59087/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 11,[206, 55, 103, 16, 204, 194, 117],⟨areaIndex (1,4,7),true,(13207/100000)⟩⟩, .regular ⟨.polynomial 17,[204, 169, 202, 23, 203, 171, 142],⟨areaIndex (1,7,9),true,(121059/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[200, 172, 187, 188, 196, 11, 119],⟨areaIndex (4,7,9),true,(118689/1000000)⟩⟩, .regular ⟨.polynomial 20,[2, 1, 0],⟨areaIndex (1,4,9),true,(185909/500000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 193, 16],⟨areaIndex (2,3,6),true,(309449/1000000)⟩⟩, .regular ⟨.polynomial 38,[19, 2, 173],⟨areaIndex (4,6,9),true,(170897/500000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 176, 174],⟨areaIndex (5,6,9),true,(342051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[172, 2, 222, 225, 221, 13, 189],⟨areaIndex (4,6,8),true,(29621/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[163, 17, 6, 212, 210, 19, 2],⟨areaIndex (4,6,7),true,(65099/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,1,9, false⟩,[163, 12, 210, 211, 5, 209],⟨areaIndex (1,6,9),true,(28109/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[164, 13, 211, 212, 214, 113, 15],⟨areaIndex (3,6,7),true,(118749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 6,3,4, false⟩,[164, 4, 1, 212, 217, 196, 192],⟨areaIndex (3,4,6),true,(3693/31250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(3693/31250)⟩, ⟨areaIndex (3,6,7),true,(118749/1000000)⟩, ⟨areaIndex (1,6,9),true,(28109/250000)⟩,
   ⟨areaIndex (4,6,7),true,(65099/500000)⟩, ⟨areaIndex (4,6,8),true,(29621/250000)⟩, ⟨areaIndex (5,6,9),true,(342051/1000000)⟩,
   ⟨areaIndex (4,6,9),true,(170897/500000)⟩, ⟨areaIndex (2,3,6),true,(309449/1000000)⟩, ⟨areaIndex (1,4,9),true,(185909/500000)⟩,
   ⟨areaIndex (4,7,9),true,(118689/1000000)⟩, ⟨areaIndex (1,7,9),true,(121059/1000000)⟩, ⟨areaIndex (1,4,7),true,(13207/100000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[155, 1, 201, 14, 18, 194, 4],⟨areaIndex (4,7,8),true,(27703/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[129, 4, 202, 206, 208, 194, 17],⟨areaIndex (3,7,9),true,(25371/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[155, 187, 6, 190, 117, 19, 3],⟨areaIndex (3,7,8),true,(17819/125000)⟩⟩, .regular ⟨.polynomial 40,[17, 204, 4],⟨areaIndex (2,3,6),true,(30949/100000)⟩⟩,
   .regular ⟨.polynomial 27,[209, 203, 3],⟨areaIndex (2,4,8),true,(64903/200000)⟩⟩, .regular ⟨.polynomial 28,[197, 2, 188],⟨areaIndex (3,5,7),true,(41069/125000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 4, 186],⟨areaIndex (3,6,9),true,(84651/250000)⟩⟩, .regular ⟨.polynomial 30,[195, 11, 192],⟨areaIndex (4,5,6),true,(76121/250000)⟩⟩,
   .regular ⟨.polynomial 17,[223, 188, 221, 17, 222, 190, 161],⟨areaIndex (1,7,9),true,(30273/250000)⟩⟩, .regular ⟨.polynomial 34,[219, 191, 206, 207, 215, 7, 138],⟨areaIndex (4,7,9),true,(59371/500000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 0, 190],⟨areaIndex (4,6,9),true,(17097/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[188, 7, 238, 241, 237, 6, 205],⟨areaIndex (4,6,8),true,(23699/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,6,8),true,(23699/200000)⟩, ⟨areaIndex (4,6,9),true,(17097/50000)⟩, ⟨areaIndex (4,7,9),true,(59371/500000)⟩,
   ⟨areaIndex (1,7,9),true,(30273/250000)⟩, ⟨areaIndex (4,5,6),true,(76121/250000)⟩, ⟨areaIndex (3,6,9),true,(84651/250000)⟩,
   ⟨areaIndex (3,5,7),true,(41069/125000)⟩, ⟨areaIndex (2,4,8),true,(64903/200000)⟩, ⟨areaIndex (2,3,6),true,(30949/100000)⟩,
   ⟨areaIndex (3,7,8),true,(17819/125000)⟩, ⟨areaIndex (3,7,9),true,(25371/200000)⟩, ⟨areaIndex (4,7,8),true,(27703/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[179, 10, 3, 228, 226, 12, 1],⟨areaIndex (4,6,7),true,(130219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[179, 5, 226, 227, 229, 128, 7],⟨areaIndex (3,6,7),true,(59379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[169, 0, 215, 28, 9, 208, 2],⟨areaIndex (4,7,8),true,(138537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[143, 2, 216, 220, 222, 208, 8],⟨areaIndex (3,7,9),true,(12687/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[169, 201, 4, 204, 131, 10, 2],⟨areaIndex (3,7,8),true,(142571/1000000)⟩⟩, .regular ⟨.polynomial 40,[31, 218, 3],⟨areaIndex (2,3,6),true,(309499/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[223, 217, 3],⟨areaIndex (2,4,8),true,(324537/1000000)⟩⟩, .regular ⟨.polynomial 28,[211, 2, 202],⟨areaIndex (3,5,7),true,(328571/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 4, 200],⟨areaIndex (3,6,9),true,(84657/250000)⟩⟩, .regular ⟨.polynomial 30,[209, 9, 206],⟨areaIndex (4,5,6),true,(60899/200000)⟩⟩,
   .regular ⟨.polynomial 17,[237, 202, 235, 12, 236, 204, 175],⟨areaIndex (1,7,9),true,(121099/1000000)⟩⟩, .regular ⟨.polynomial 34,[233, 205, 220, 221, 229, 7, 152],⟨areaIndex (4,7,9),true,(59377/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(59377/500000)⟩, ⟨areaIndex (1,7,9),true,(121099/1000000)⟩, ⟨areaIndex (4,5,6),true,(60899/200000)⟩,
   ⟨areaIndex (3,6,9),true,(84657/250000)⟩, ⟨areaIndex (3,5,7),true,(328571/1000000)⟩, ⟨areaIndex (2,4,8),true,(324537/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(309499/1000000)⟩, ⟨areaIndex (3,7,8),true,(142571/1000000)⟩, ⟨areaIndex (3,7,9),true,(12687/100000)⟩,
   ⟨areaIndex (4,7,8),true,(138537/1000000)⟩, ⟨areaIndex (3,6,7),true,(59379/500000)⟩, ⟨areaIndex (4,6,7),true,(130219/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[11, 0, 204],⟨areaIndex (4,6,9),true,(341973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,4,8, false⟩,[202, 7, 252, 255, 251, 6, 219],⟨areaIndex (4,6,8),true,(59249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[193, 10, 3, 242, 240, 26, 1],⟨areaIndex (4,6,7),true,(130223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[193, 5, 240, 241, 243, 142, 7],⟨areaIndex (3,6,7),true,(2969/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[183, 0, 229, 42, 9, 222, 2],⟨areaIndex (4,7,8),true,(69271/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[157, 2, 230, 234, 236, 222, 8],⟨areaIndex (3,7,9),true,(126873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,6), 8,3,7, true⟩,[183, 215, 4, 218, 145, 10, 2],⟨areaIndex (3,7,8),true,(8911/62500)⟩⟩, .regular ⟨.polynomial 27,[236, 230, 2],⟨areaIndex (2,4,8),true,(162271/500000)⟩⟩,
   .regular ⟨.polynomial 28,[224, 1, 215],⟨areaIndex (3,5,7),true,(5134/15625)⟩⟩, .regular ⟨.polynomial 29,[5, 3, 213],⟨areaIndex (3,6,9),true,(338633/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[222, 8, 219],⟨areaIndex (4,5,6),true,(152249/500000)⟩⟩, .regular ⟨.polynomial 17,[250, 215, 248, 11, 249, 217, 188],⟨areaIndex (1,7,9),true,(121101/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(121101/1000000)⟩, ⟨areaIndex (4,5,6),true,(152249/500000)⟩, ⟨areaIndex (3,6,9),true,(338633/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(5134/15625)⟩, ⟨areaIndex (2,4,8),true,(162271/500000)⟩, ⟨areaIndex (3,7,8),true,(8911/62500)⟩,
   ⟨areaIndex (3,7,9),true,(126873/1000000)⟩, ⟨areaIndex (4,7,8),true,(69271/500000)⟩, ⟨areaIndex (3,6,7),true,(2969/25000)⟩,
   ⟨areaIndex (4,6,7),true,(130223/1000000)⟩, ⟨areaIndex (4,6,8),true,(59249/500000)⟩, ⟨areaIndex (4,6,9),true,(341973/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 34,[246, 218, 233, 234, 242, 6, 165],⟨areaIndex (4,7,9),true,(29689/250000)⟩⟩, .regular ⟨.polynomial 38,[10, 0, 217],⟨areaIndex (4,6,9),true,(341979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,6, false⟩,[205, 8, 2, 254, 252, 38, 0],⟨areaIndex (4,6,7),true,(8139/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 6,3,7, true⟩,[205, 4, 252, 253, 255, 154, 6],⟨areaIndex (3,6,7),true,(118761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[195, 0, 241, 54, 8, 234, 14],⟨areaIndex (4,7,8),true,(138543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,6), 7,3,9, true⟩,[169, 2, 242, 246, 248, 234, 7],⟨areaIndex (3,7,9),true,(63437/500000)⟩⟩,
   .regular ⟨.polynomial 41,[258, 6, 0],⟨areaIndex (1,3,9),true,(13639/40000)⟩⟩, .regular ⟨.polynomial 42,[248, 244, 4],⟨areaIndex (2,4,6),true,(4941/15625)⟩⟩,
   .regular ⟨.polynomial 27,[249, 243, 3],⟨areaIndex (2,4,8),true,(324543/1000000)⟩⟩, .regular ⟨.polynomial 29,[5, 3, 225],⟨areaIndex (3,6,9),true,(67727/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,4,8, false⟩,[201, 6, 247, 60, 1, 240, 20],⟨areaIndex (4,7,8),true,(8659/62500)⟩⟩, .regular ⟨.polynomial 27,[252, 246, 0],⟨areaIndex (2,4,8),true,(5071/15625)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(5071/15625)⟩, ⟨areaIndex (4,7,8),true,(8659/62500)⟩, ⟨areaIndex (3,6,9),true,(67727/200000)⟩,
   ⟨areaIndex (2,4,8),true,(324543/1000000)⟩, ⟨areaIndex (2,4,6),true,(4941/15625)⟩, ⟨areaIndex (1,3,9),true,(13639/40000)⟩,
   ⟨areaIndex (3,7,9),true,(63437/500000)⟩, ⟨areaIndex (4,7,8),true,(138543/1000000)⟩, ⟨areaIndex (3,6,7),true,(118761/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(8139/62500)⟩, ⟨areaIndex (4,6,9),true,(341979/1000000)⟩, ⟨areaIndex (4,7,9),true,(29689/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(13639/40000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(4941/15625)⟩, ⟨areaIndex (2,4,8),true,(5071/15625)⟩,
   ⟨areaIndex (3,6,9),true,(67727/200000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhmpmmpmStage0
