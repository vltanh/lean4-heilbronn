module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((576479/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((576479/1000000),(881577/1000000)), ((614811/1000000),(1)), ((21133/200000),(18817/31250)), ((119863/1000000),(774649/1000000)), ((209057/500000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((21133/200000),(679461/2000000)), ((102513/200000),(223627/250000)), ((91873/125000),(1)), ((119863/1000000),(276443/500000))]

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
  [⟨areaIndex (3,5,9),false,(12684117/15625000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(946387453/1000000000)⟩,
   ⟨areaIndex (1,8,9),false,(312492017/390625000)⟩, ⟨areaIndex (1,5,8),false,(16429026153/50000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,8),false,(1447260664173/2000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(295789305763/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(721132148047/2000000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(9844769753/40000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(244515923/400000000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (1447260664173/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms14 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation16 : Relation := .fan (1,2,3) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (2,4,8) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (2,5,9) 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .fan (3,5,9) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (4,5,7) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 1 3 4 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 9 2 3 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,2,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 6 0 2 4 8

def clause24 : Clause := [(relation24.index facts false).getD []]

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
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 31, 18],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[63, 48, 60, 51, 13],⟨areaIndex (1,2,5),true,(139959/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 32, 38, 37, 4],⟨areaIndex (2,4,9),true,(10311/100000)⟩⟩, .regular ⟨.polynomial 3,[38, 31, 37, 34, 2],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 18, 34, 26, 4],⟨areaIndex (2,5,8),true,(111469/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 21, 48, 27, 9],⟨areaIndex (3,7,8),true,(47991/500000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 20, 47, 28, 10],⟨areaIndex (3,8,9),true,(148627/1000000)⟩⟩, .regular ⟨.polynomial 7,[64, 53, 41, 68, 63, 55, 13],⟨areaIndex (0,4,7),true,(122041/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[69, 42, 54, 65, 66, 48, 13],⟨areaIndex (0,3,7),true,(5191/50000)⟩⟩, .regular ⟨.polynomial 9,[59, 25, 56, 37, 7, 3, 11],⟨areaIndex (1,7,8),true,(101681/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 61, 30],⟨areaIndex (0,3,9),true,(14491/50000)⟩⟩, .regular ⟨.polynomial 11,[7, 38, 26],⟨areaIndex (2,5,9),true,(291223/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(291223/1000000)⟩, ⟨areaIndex (0,3,9),true,(14491/50000)⟩, ⟨areaIndex (1,7,8),true,(101681/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(5191/50000)⟩, ⟨areaIndex (0,4,7),true,(122041/1000000)⟩, ⟨areaIndex (3,8,9),true,(148627/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(47991/500000)⟩, ⟨areaIndex (2,5,8),true,(111469/1000000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(10311/100000)⟩, ⟨areaIndex (1,2,5),true,(139959/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34, 6, 28],⟨areaIndex (3,5,7),true,(140991/500000)⟩⟩, .regular ⟨.polynomial 13,[35, 6, 27],⟨areaIndex (3,5,9),true,(334627/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[64],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 15,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[27, 50, 8, 72, 5, 52, 39],⟨areaIndex (3,7,9),true,(113763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[26, 0, 68, 8, 79, 67, 66],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[26, 36, 70, 72, 9, 43, 5],⟨areaIndex (3,7,8),true,(29237/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[25, 57, 65, 1, 79, 76, 74],⟨areaIndex (0,4,7),true,(106403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[26, 58, 66, 2, 64, 53, 44],⟨areaIndex (4,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[24, 34, 63, 11, 69, 45, 44],⟨areaIndex (3,4,7),true,(20227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[6, 44, 17, 59, 6],⟨areaIndex (2,3,8),false,(702531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[7, 45, 18, 60, 63, 24],⟨areaIndex (2,4,8),false,(334143/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(334143/500000)⟩, ⟨areaIndex (2,3,8),false,(702531/1000000)⟩, ⟨areaIndex (3,4,7),true,(20227/200000)⟩,
   ⟨areaIndex (4,7,8),true,(4717/40000)⟩, ⟨areaIndex (0,4,7),true,(106403/500000)⟩, ⟨areaIndex (3,7,8),true,(29237/250000)⟩,
   ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (3,7,9),true,(113763/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(334627/1000000)⟩, ⟨areaIndex (3,5,7),true,(140991/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[1, 5, 52, 62, 63, 19],⟨areaIndex (2,5,7),true,(53313/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[26, 44, 0, 59, 61, 48, 11],⟨areaIndex (3,7,9),true,(118489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[27, 44, 21, 59, 62, 49, 12],⟨areaIndex (3,8,9),true,(169469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[3, 6, 55, 61, 62, 22],⟨areaIndex (2,5,7),true,(11209/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[28, 42, 1, 50, 68, 29, 25],⟨areaIndex (2,4,8),false,(654207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[29, 43, 2, 51, 68, 17],⟨areaIndex (2,5,8),true,(112869/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 76, 68],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 17,[65, 59, 10],⟨areaIndex (2,4,8),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 59, 47],⟨areaIndex (2,5,9),true,(29809/100000)⟩⟩, .regular ⟨.polynomial 19,[55, 6, 47],⟨areaIndex (3,5,9),true,(355469/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[52, 13, 50],⟨areaIndex (4,5,7),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 2,[75, 2, 71, 70, 19],⟨areaIndex (2,4,9),true,(344/3125)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(344/3125)⟩, ⟨areaIndex (4,5,7),true,(12157/40000)⟩, ⟨areaIndex (3,5,9),true,(355469/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(29809/100000)⟩, ⟨areaIndex (2,4,8),true,(12157/40000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩,
   ⟨areaIndex (2,5,8),true,(112869/1000000)⟩, ⟨areaIndex (2,4,8),false,(654207/1000000)⟩, ⟨areaIndex (2,5,7),true,(11209/100000)⟩,
   ⟨areaIndex (3,8,9),true,(169469/1000000)⟩, ⟨areaIndex (3,7,9),true,(118489/1000000)⟩, ⟨areaIndex (2,5,7),true,(53313/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 3,[71, 64, 70, 6, 7],⟨areaIndex (2,5,7),true,(114701/1000000)⟩⟩, .regular ⟨.polynomial 4,[76, 51, 4, 59, 37],⟨areaIndex (2,5,8),true,(14207/125000)⟩⟩,
   .regular ⟨.polynomial 21,[86, 1, 16, 23, 84, 73, 22],⟨areaIndex (1,4,7),true,(122881/1000000)⟩⟩, .regular ⟨.polynomial 22,[79, 54, 65, 66, 74, 13, 23],⟨areaIndex (4,7,9),true,(112341/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[22, 1, 74],⟨areaIndex (1,2,4),true,(41357/125000)⟩⟩, .regular ⟨.polynomial 11,[4, 68, 56],⟨areaIndex (2,5,9),true,(300701/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[50, 3, 94, 23, 105, 2, 92],⟨areaIndex (1,2,7),true,(118133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[50, 82, 90, 0, 88, 12, 68],⟨areaIndex (4,7,8),true,(24253/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[46, 10, 8, 79, 81, 68, 11],⟨areaIndex (3,7,9),true,(7543/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[47, 64, 8, 14, 82, 69, 12],⟨areaIndex (3,8,9),true,(91743/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[18, 2, 75, 81, 82, 9],⟨areaIndex (2,5,7),true,(114813/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(114813/1000000)⟩, ⟨areaIndex (3,8,9),true,(91743/500000)⟩, ⟨areaIndex (3,7,9),true,(7543/62500)⟩,
   ⟨areaIndex (4,7,8),true,(24253/200000)⟩, ⟨areaIndex (1,2,7),true,(118133/1000000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩,
   ⟨areaIndex (2,5,9),true,(300701/1000000)⟩, ⟨areaIndex (1,2,4),true,(41357/125000)⟩, ⟨areaIndex (4,7,9),true,(112341/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(122881/1000000)⟩, ⟨areaIndex (2,5,8),true,(14207/125000)⟩, ⟨areaIndex (2,5,7),true,(114701/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[48, 62, 1, 70, 88, 49, 12],⟨areaIndex (2,4,8),false,(20419/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[49, 63, 2, 71, 88, 7],⟨areaIndex (2,5,8),true,(22791/200000)⟩⟩,
   .regular ⟨.polynomial 16,[6, 96, 88],⟨areaIndex (1,2,3),true,(304133/1000000)⟩⟩, .regular ⟨.polynomial 17,[85, 79, 6],⟨areaIndex (2,4,8),true,(61453/200000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 79, 67],⟨areaIndex (2,5,9),true,(300813/1000000)⟩⟩, .regular ⟨.polynomial 19,[75, 6, 67],⟨areaIndex (3,5,9),true,(184743/500000)⟩⟩,
   .regular ⟨.polynomial 20,[72, 9, 70],⟨areaIndex (4,5,7),true,(61453/200000)⟩⟩, .regular ⟨.polynomial 2,[95, 2, 91, 90, 39],⟨areaIndex (2,4,9),true,(22087/200000)⟩⟩,
   .regular ⟨.polynomial 3,[91, 84, 90, 6, 7],⟨areaIndex (2,5,7),true,(28749/250000)⟩⟩, .regular ⟨.polynomial 4,[96, 71, 4, 79, 57],⟨areaIndex (2,5,8),true,(7123/62500)⟩⟩,
   .regular ⟨.polynomial 21,[106, 1, 36, 15, 104, 93, 42],⟨areaIndex (1,4,7),true,(15673/125000)⟩⟩, .regular ⟨.polynomial 22,[99, 74, 85, 86, 94, 13, 43],⟨areaIndex (4,7,9),true,(14253/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(14253/125000)⟩, ⟨areaIndex (1,4,7),true,(15673/125000)⟩, ⟨areaIndex (2,5,8),true,(7123/62500)⟩,
   ⟨areaIndex (2,5,7),true,(28749/250000)⟩, ⟨areaIndex (2,4,9),true,(22087/200000)⟩, ⟨areaIndex (4,5,7),true,(61453/200000)⟩,
   ⟨areaIndex (3,5,9),true,(184743/500000)⟩, ⟨areaIndex (2,5,9),true,(300813/1000000)⟩, ⟨areaIndex (2,4,8),true,(61453/200000)⟩,
   ⟨areaIndex (1,2,3),true,(304133/1000000)⟩, ⟨areaIndex (2,5,8),true,(22791/200000)⟩, ⟨areaIndex (2,4,8),false,(20419/31250)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 23,[16, 1, 94],⟨areaIndex (1,2,4),true,(336517/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 88, 76],⟨areaIndex (2,5,9),true,(75249/250000)⟩⟩,
   .regular ⟨.polynomial 14,[11],⟨areaIndex (1,2,5),true,(304133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[70, 3, 114, 43, 125, 2, 112],⟨areaIndex (1,2,7),true,(118731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[70, 102, 110, 0, 108, 12, 88],⟨areaIndex (4,7,8),true,(7607/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[66, 10, 8, 99, 101, 88, 11],⟨areaIndex (3,7,9),true,(122167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[67, 84, 8, 14, 102, 89, 12],⟨areaIndex (3,8,9),true,(94683/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[67, 81, 0, 89, 107, 68, 11],⟨areaIndex (2,4,8),false,(653367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[68, 82, 1, 90, 107, 6],⟨areaIndex (2,5,8),true,(113989/1000000)⟩⟩, .regular ⟨.polynomial 17,[103, 97, 4],⟨areaIndex (2,4,8),true,(4808/15625)⟩⟩,
   .regular ⟨.polynomial 3,[105, 98, 104, 1, 2],⟨areaIndex (2,5,7),true,(1797/15625)⟩⟩, .regular ⟨.polynomial 21,[119, 0, 49, 8, 117, 106, 55],⟨areaIndex (1,4,7),true,(62869/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(62869/500000)⟩, ⟨areaIndex (2,5,7),true,(1797/15625)⟩, ⟨areaIndex (2,4,8),true,(4808/15625)⟩,
   ⟨areaIndex (2,5,8),true,(113989/1000000)⟩, ⟨areaIndex (2,4,8),false,(653367/1000000)⟩, ⟨areaIndex (3,8,9),true,(94683/500000)⟩,
   ⟨areaIndex (3,7,9),true,(122167/1000000)⟩, ⟨areaIndex (4,7,8),true,(7607/62500)⟩, ⟨areaIndex (1,2,7),true,(118731/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(304133/1000000)⟩, ⟨areaIndex (2,5,9),true,(75249/250000)⟩, ⟨areaIndex (1,2,4),true,(336517/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 24,[129, 89, 2, 125, 126, 104, 82],⟨areaIndex (4,5,6),true,(125587/1000000)⟩⟩, .regular ⟨.polynomial 22,[113, 88, 99, 100, 108, 7, 57],⟨areaIndex (4,7,9),true,(23031/200000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 2, 108],⟨areaIndex (1,2,4),true,(337469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[82, 1, 126, 55, 137, 0, 124],⟨areaIndex (1,2,7),true,(118831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[82, 114, 122, 0, 120, 6, 100],⟨areaIndex (4,7,8),true,(30443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[9, 0, 105, 111, 109, 4, 94],⟨areaIndex (5,6,7),true,(48819/500000)⟩⟩,
   .regular ⟨.polynomial 25,[118, 0, 104, 107, 113, 99, 62],⟨areaIndex (4,6,7),true,(93443/1000000)⟩⟩, .regular ⟨.polynomial 26,[113, 108, 0],⟨areaIndex (2,4,6),true,(279443/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(279443/1000000)⟩, ⟨areaIndex (4,6,7),true,(93443/1000000)⟩, ⟨areaIndex (5,6,7),true,(48819/500000)⟩,
   ⟨areaIndex (4,7,8),true,(30443/250000)⟩, ⟨areaIndex (1,2,7),true,(118831/1000000)⟩, ⟨areaIndex (1,2,4),true,(337469/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(23031/200000)⟩, ⟨areaIndex (4,5,6),true,(125587/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(279443/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllStage1
