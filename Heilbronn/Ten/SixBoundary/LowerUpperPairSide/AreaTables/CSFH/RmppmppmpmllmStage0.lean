module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmStage0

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
   Bracket.fact (0,4,6) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (3,6,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(12684117/15625000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(946387453/1000000000)⟩,
   ⟨areaIndex (1,8,9),false,(312492017/390625000)⟩, ⟨areaIndex (1,5,8),false,(16429026153/50000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,8),false,(704910614223/2000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(295789305763/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(721132148047/2000000000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(9844769753/40000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(244515923/400000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(576479/1000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(2533196603/15625000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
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
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (16429026153/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (704910614223/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (9844769753/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (155507567359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨8,1,3,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 0 2 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 1 3 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 7 8 1 2 3 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,3,7,9)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,5,7,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (3,5,7,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (3,5,8,9)

def clause13 : Clause := [(relation13.index facts false).getD []]

def terms14 : SignedPoly := [((1),[(0,1,8)]), ((-1),[(1,8,9)]), ((-93/125),[])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,8)) (ps := [6, 7]) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (1,2,3) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (2,4,8) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,5,9) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .fan (4,5,7) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 1 3 4 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 9 2 3 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,2,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (3,5,9) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 6 7 2 3 4 5

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,4,6,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 32, 18],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[63, 49, 60, 52, 13],⟨areaIndex (1,2,5),true,(139959/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[43, 33, 39, 38, 4],⟨areaIndex (2,4,9),true,(10311/100000)⟩⟩, .regular ⟨.polynomial 3,[39, 32, 38, 35, 2],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 18, 35, 27, 4],⟨areaIndex (2,5,8),true,(111469/1000000)⟩⟩, .regular ⟨.polynomial 5,[51, 21, 49, 28, 9],⟨areaIndex (3,7,8),true,(47991/500000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 20, 48, 29, 10],⟨areaIndex (3,8,9),true,(148627/1000000)⟩⟩, .regular ⟨.polynomial 7,[64, 54, 42, 68, 63, 56, 13],⟨areaIndex (0,4,7),true,(122041/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[69, 43, 55, 65, 66, 49, 13],⟨areaIndex (0,3,7),true,(5191/50000)⟩⟩, .regular ⟨.polynomial 9,[60, 25, 57, 38, 7, 3, 11],⟨areaIndex (1,7,8),true,(101681/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 62, 31],⟨areaIndex (0,3,9),true,(14491/50000)⟩⟩, .regular ⟨.polynomial 11,[7, 39, 26],⟨areaIndex (2,5,9),true,(291223/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(291223/1000000)⟩, ⟨areaIndex (0,3,9),true,(14491/50000)⟩, ⟨areaIndex (1,7,8),true,(101681/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(5191/50000)⟩, ⟨areaIndex (0,4,7),true,(122041/1000000)⟩, ⟨areaIndex (3,8,9),true,(148627/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(47991/500000)⟩, ⟨areaIndex (2,5,8),true,(111469/1000000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(10311/100000)⟩, ⟨areaIndex (1,2,5),true,(139959/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[35, 6, 28],⟨areaIndex (3,5,7),true,(140991/500000)⟩⟩, .regular ⟨.polynomial 13,[36, 6, 27],⟨areaIndex (3,5,9),true,(334627/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[25],⟨areaIndex (1,8,9),true,(48943/125000)⟩⟩, .regular ⟨.polynomial 15,[66],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 16,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[27, 52, 9, 73, 6, 54, 41],⟨areaIndex (3,7,9),true,(113763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[27, 0, 70, 9, 80, 69, 68],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[27, 37, 72, 73, 10, 45, 6],⟨areaIndex (3,7,8),true,(29237/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[26, 59, 67, 1, 80, 77, 75],⟨areaIndex (0,4,7),true,(106403/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[27, 60, 68, 2, 66, 55, 46],⟨areaIndex (4,7,8),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[25, 35, 65, 12, 71, 47, 46],⟨areaIndex (3,4,7),true,(20227/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[6, 46, 18, 61, 6],⟨areaIndex (2,3,8),false,(702531/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(702531/1000000)⟩, ⟨areaIndex (3,4,7),true,(20227/200000)⟩, ⟨areaIndex (4,7,8),true,(4717/40000)⟩,
   ⟨areaIndex (0,4,7),true,(106403/500000)⟩, ⟨areaIndex (3,7,8),true,(29237/250000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (3,7,9),true,(113763/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(48943/125000)⟩, ⟨areaIndex (3,5,9),true,(334627/1000000)⟩, ⟨areaIndex (3,5,7),true,(140991/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[7, 47, 19, 62, 65, 25],⟨areaIndex (2,4,8),false,(334143/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[1, 5, 54, 64, 65, 20],⟨areaIndex (2,5,7),true,(53313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[27, 45, 0, 61, 63, 50, 12],⟨areaIndex (3,7,9),true,(118489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[28, 45, 22, 61, 64, 51, 13],⟨areaIndex (3,8,9),true,(169469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[3, 6, 57, 63, 64, 23],⟨areaIndex (2,5,7),true,(11209/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[29, 43, 1, 52, 70, 30, 26],⟨areaIndex (2,4,8),false,(654207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[30, 44, 2, 53, 70, 18],⟨areaIndex (2,5,8),true,(112869/1000000)⟩⟩, .regular ⟨.polynomial 17,[12, 78, 70],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 61, 10],⟨areaIndex (2,4,8),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 19,[4, 61, 48],⟨areaIndex (2,5,9),true,(29809/100000)⟩⟩,
   .regular ⟨.polynomial 20,[52, 12, 50],⟨areaIndex (4,5,7),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 2,[76, 1, 72, 71, 18],⟨areaIndex (2,4,9),true,(344/3125)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(344/3125)⟩, ⟨areaIndex (4,5,7),true,(12157/40000)⟩, ⟨areaIndex (2,5,9),true,(29809/100000)⟩,
   ⟨areaIndex (2,4,8),true,(12157/40000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (2,5,8),true,(112869/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(654207/1000000)⟩, ⟨areaIndex (2,5,7),true,(11209/100000)⟩, ⟨areaIndex (3,8,9),true,(169469/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(118489/1000000)⟩, ⟨areaIndex (2,5,7),true,(53313/500000)⟩, ⟨areaIndex (2,4,8),false,(334143/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 3,[72, 65, 71, 5, 6],⟨areaIndex (2,5,7),true,(114701/1000000)⟩⟩, .regular ⟨.polynomial 4,[77, 51, 3, 60, 37],⟨areaIndex (2,5,8),true,(14207/125000)⟩⟩,
   .regular ⟨.polynomial 6,[84, 52, 23, 61, 42],⟨areaIndex (3,8,9),true,(180481/1000000)⟩⟩, .regular ⟨.polynomial 21,[88, 2, 16, 23, 86, 75, 22],⟨areaIndex (1,4,7),true,(122881/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[81, 55, 67, 68, 76, 13, 23],⟨areaIndex (4,7,9),true,(112341/1000000)⟩⟩, .regular ⟨.polynomial 23,[22, 1, 76],⟨areaIndex (1,2,4),true,(41357/125000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 70, 57],⟨areaIndex (2,5,9),true,(300701/1000000)⟩⟩, .regular ⟨.polynomial 13,[66, 4, 57],⟨areaIndex (3,5,9),true,(366481/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[52, 4, 97, 24, 107, 3, 95],⟨areaIndex (1,2,7),true,(118133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[52, 85, 93, 0, 91, 13, 71],⟨areaIndex (4,7,8),true,(24253/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[48, 12, 10, 82, 84, 71, 3],⟨areaIndex (3,7,9),true,(2437/20000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(2437/20000)⟩, ⟨areaIndex (4,7,8),true,(24253/200000)⟩, ⟨areaIndex (1,2,7),true,(118133/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(12039/40000)⟩, ⟨areaIndex (3,5,9),true,(366481/1000000)⟩, ⟨areaIndex (2,5,9),true,(300701/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(41357/125000)⟩, ⟨areaIndex (4,7,9),true,(112341/1000000)⟩, ⟨areaIndex (1,4,7),true,(122881/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(180481/1000000)⟩, ⟨areaIndex (2,5,8),true,(14207/125000)⟩, ⟨areaIndex (2,5,7),true,(114701/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[49, 66, 10, 15, 85, 72, 4],⟨areaIndex (3,8,9),true,(93641/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[19, 2, 78, 84, 85, 11],⟨areaIndex (2,5,7),true,(114813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[50, 64, 1, 73, 91, 51, 14],⟨areaIndex (2,4,8),false,(20419/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[51, 65, 2, 74, 91, 8],⟨areaIndex (2,5,8),true,(22791/200000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 99, 91],⟨areaIndex (1,2,3),true,(304133/1000000)⟩⟩, .regular ⟨.polynomial 18,[88, 82, 6],⟨areaIndex (2,4,8),true,(61453/200000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 82, 69],⟨areaIndex (2,5,9),true,(300813/1000000)⟩⟩, .regular ⟨.polynomial 24,[78, 6, 69],⟨areaIndex (3,5,9),true,(186641/500000)⟩⟩,
   .regular ⟨.polynomial 20,[74, 9, 72],⟨areaIndex (4,5,7),true,(61453/200000)⟩⟩, .regular ⟨.polynomial 2,[98, 2, 94, 93, 40],⟨areaIndex (2,4,9),true,(22087/200000)⟩⟩,
   .regular ⟨.polynomial 3,[94, 87, 93, 6, 7],⟨areaIndex (2,5,7),true,(28749/250000)⟩⟩, .regular ⟨.polynomial 4,[99, 73, 4, 82, 59],⟨areaIndex (2,5,8),true,(7123/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(7123/62500)⟩, ⟨areaIndex (2,5,7),true,(28749/250000)⟩, ⟨areaIndex (2,4,9),true,(22087/200000)⟩,
   ⟨areaIndex (4,5,7),true,(61453/200000)⟩, ⟨areaIndex (3,5,9),true,(186641/500000)⟩, ⟨areaIndex (2,5,9),true,(300813/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(61453/200000)⟩, ⟨areaIndex (1,2,3),true,(304133/1000000)⟩, ⟨areaIndex (2,5,8),true,(22791/200000)⟩,
   ⟨areaIndex (2,4,8),false,(20419/31250)⟩, ⟨areaIndex (2,5,7),true,(114813/1000000)⟩, ⟨areaIndex (3,8,9),true,(93641/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 21,[109, 1, 37, 15, 107, 96, 43],⟨areaIndex (1,4,7),true,(15673/125000)⟩⟩, .regular ⟨.polynomial 22,[102, 76, 88, 89, 97, 13, 44],⟨areaIndex (4,7,9),true,(114913/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 1, 97],⟨areaIndex (1,2,4),true,(336517/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 91, 78],⟨areaIndex (2,5,9),true,(75249/250000)⟩⟩,
   .regular ⟨.polynomial 15,[11],⟨areaIndex (1,2,5),true,(304133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[72, 3, 117, 44, 127, 2, 115],⟨areaIndex (1,2,7),true,(118731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[72, 105, 113, 0, 111, 12, 91],⟨areaIndex (4,7,8),true,(7607/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[68, 10, 8, 102, 104, 91, 11],⟨areaIndex (3,7,9),true,(122567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[69, 86, 8, 14, 105, 92, 12],⟨areaIndex (3,8,9),true,(190689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[69, 83, 0, 92, 110, 70, 11],⟨areaIndex (2,4,8),false,(653367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[70, 84, 1, 93, 110, 6],⟨areaIndex (2,5,8),true,(113989/1000000)⟩⟩, .regular ⟨.polynomial 18,[106, 100, 4],⟨areaIndex (2,4,8),true,(4808/15625)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(4808/15625)⟩, ⟨areaIndex (2,5,8),true,(113989/1000000)⟩, ⟨areaIndex (2,4,8),false,(653367/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(190689/1000000)⟩, ⟨areaIndex (3,7,9),true,(122567/1000000)⟩, ⟨areaIndex (4,7,8),true,(7607/62500)⟩,
   ⟨areaIndex (1,2,7),true,(118731/1000000)⟩, ⟨areaIndex (1,2,5),true,(304133/1000000)⟩, ⟨areaIndex (2,5,9),true,(75249/250000)⟩,
   ⟨areaIndex (1,2,4),true,(336517/1000000)⟩, ⟨areaIndex (4,7,9),true,(114913/1000000)⟩, ⟨areaIndex (1,4,7),true,(15673/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 3,[108, 101, 107, 1, 2],⟨areaIndex (2,5,7),true,(1797/15625)⟩⟩, .regular ⟨.polynomial 21,[122, 0, 50, 8, 120, 109, 56],⟨areaIndex (1,4,7),true,(62869/500000)⟩⟩,
   .regular ⟨.polynomial 22,[115, 89, 101, 102, 110, 6, 57],⟨areaIndex (4,7,9),true,(115461/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 1, 110],⟨areaIndex (1,2,4),true,(337469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[83, 1, 128, 55, 138, 0, 126],⟨areaIndex (1,2,7),true,(118831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[83, 116, 124, 0, 122, 5, 102],⟨areaIndex (4,7,8),true,(30443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[8, 0, 107, 113, 111, 98, 95],⟨areaIndex (5,6,7),true,(4779/40000)⟩⟩, .regular ⟨.polynomial 25,[120, 0, 106, 109, 115, 101, 62],⟨areaIndex (4,6,7),true,(19259/200000)⟩⟩,
   .regular ⟨.polynomial 26,[115, 110, 0],⟨areaIndex (2,4,6),true,(56459/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(56459/200000)⟩, ⟨areaIndex (4,6,7),true,(19259/200000)⟩, ⟨areaIndex (5,6,7),true,(4779/40000)⟩,
   ⟨areaIndex (4,7,8),true,(30443/250000)⟩, ⟨areaIndex (1,2,7),true,(118831/1000000)⟩, ⟨areaIndex (1,2,4),true,(337469/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(115461/1000000)⟩, ⟨areaIndex (1,4,7),true,(62869/500000)⟩, ⟨areaIndex (2,5,7),true,(1797/15625)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(56459/200000)⟩, ⟨areaIndex (4,5,6),true,(279/1000)⟩]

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
  have hsub : exported.all (state6.contains) = true := by decide +kernel
  intro e he
  exact hb7 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmStage0
