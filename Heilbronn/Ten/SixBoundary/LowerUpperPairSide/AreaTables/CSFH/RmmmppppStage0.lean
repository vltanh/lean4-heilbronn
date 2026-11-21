module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmppppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((147761/250000),(881577/1000000)), ((645631/1000000),(907/1000)), ((147761/250000),(881577/1000000)), ((645631/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(28819/50000)), ((27347/200000),(36517/62500)), ((56049/200000),(189147/250000)), ((93453/125000),(1)), ((119863/1000000),(33337/62500))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,7) true,
   Bracket.fact (1,2,7) true, Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true,
   Bracket.fact (3,4,7) true, Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false,
   Bracket.fact (2,5,7) false, Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true,
   Bracket.fact (1,2,8) true, Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true,
   Bracket.fact (3,4,8) true, Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false,
   Bracket.fact (2,5,8) false, Bracket.fact (2,3,8) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(17241749633/31250000000)⟩, ⟨areaIndex (2,5,9),false,(11315845957/15625000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(236258227/250000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,9),false,(12932789117/31250000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,9),false,(39356525603/62500000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,4),false,(1541688559/2000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(4309154043/15625000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(419051360219/1000000000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(645631/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(60890105241/500000000000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(58690777851/200000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(1093542163/10000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (17241749633/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (11315845957/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (236258227/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (12932789117/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (39356525603/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1541688559/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (4309154043/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (419051360219/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (645631/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (60890105241/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (58690777851/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1093542163/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,2,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,4,5) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,1,2,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 3 2 4 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 4 2 5 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 4 0 2 3 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 7 0 2 3 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 7 0 2 4 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 9 2 3 7 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 9 2 4 7 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 4 0 3 5 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 4 0 3 8 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 5 1 3 4 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 7 0 2 4 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 7 8 0 2 4 5

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 7 9 0 1 2 3

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 7 9 1 2 3 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,1,3,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,2,3,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,3,8,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,4,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,4,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,2,3,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,2,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,3,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,4,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def terms41 : SignedPoly := [((-1),[(2,8,9),(1,2,9)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(1,8,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 8) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (0,1,3) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,1,4) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,2,3) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,2,9) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,3,9) 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (2,3,8) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (2,4,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (2,4,8) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (2,5,9) 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (2,8,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 0 3 2 5 7 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 0 8 2 3 4 5

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 2 5 1 3 4 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 2 5 1 3 7 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 3 8 0 2 4 5

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 3 9 0 2 4 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,1,4,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (2,4,5,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .fan (1,2,3) 7

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .fan (1,2,4) 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨2,1,5,7,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 4 8 0 2 3 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 8 9 0 1 2 3

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 2 5 1 3 8 9

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (2,3,5,8)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (2,3,5) 8

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨5,0,1,2,8⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (4,5,7,8)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (3,5,7) 8

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (2,4,5,8)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨0,2,3,4,5⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 7 8 1 2 3 5

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (0,1,7,8)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (0,2,5,8)

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .six 7 9 1 2 3 8

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (0,1,2,5)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (0,2,7,9)

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .affine (0,3,5,8)

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .affine (1,2,7,9)

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .affine (2,5,7,9)

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .affine (2,7,8,9)

def clause98 : Clause := [(relation98.index facts false).getD []]

def terms99 : SignedPoly := [((-1),[(1,3,4),(1,4,7)]), ((-1023/1000),[(1,3,4)]), ((1023/1000),[(3,4,7)])]

def clause99 : Clause := [(terms99.index facts).getD []]

theorem clause99_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause99).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms99 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms99,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   clause99_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 57, 29],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[13, 57, 50],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 38, 25],⟨areaIndex (1,2,7),false,(4557/20000)⟩⟩, .regular ⟨.polynomial 3,[6, 36, 29],⟨areaIndex (3,5,7),false,(759033/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 33, 30],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 5,[70, 55, 67, 63, 19],⟨areaIndex (0,2,5),true,(94949/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 51, 61, 58, 16],⟨areaIndex (0,2,8),true,(114959/1000000)⟩⟩, .regular ⟨.polynomial 7,[72, 46, 71, 49, 16],⟨areaIndex (0,1,9),true,(997/8000)⟩⟩,
   .regular ⟨.polynomial 8,[73, 39, 67, 50, 17],⟨areaIndex (0,2,9),true,(145731/500000)⟩⟩, .regular ⟨.polynomial 9,[74, 36, 67, 51, 20],⟨areaIndex (1,2,4),true,(160611/500000)⟩⟩,
   .regular ⟨.polynomial 10,[68, 41, 1, 45, 23],⟨areaIndex (2,4,9),true,(5561/50000)⟩⟩, .regular ⟨.polynomial 11,[69, 35, 4, 40, 9],⟨areaIndex (0,2,7),true,(108159/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(108159/1000000)⟩, ⟨areaIndex (2,4,9),true,(5561/50000)⟩, ⟨areaIndex (1,2,4),true,(160611/500000)⟩,
   ⟨areaIndex (0,2,9),true,(145731/500000)⟩, ⟨areaIndex (0,1,9),true,(997/8000)⟩, ⟨areaIndex (0,2,8),true,(114959/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(94949/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩, ⟨areaIndex (3,5,7),false,(759033/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(4557/20000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[42, 36, 41, 37, 10],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 13,[66, 45, 65, 47, 26],⟨areaIndex (3,5,8),true,(101599/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 32, 54, 1, 17],⟨areaIndex (1,5,7),true,(107839/1000000)⟩⟩, .regular ⟨.polynomial 15,[55, 30, 0, 1, 11],⟨areaIndex (1,5,8),true,(4677/50000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 47, 67, 58, 27],⟨areaIndex (1,3,9),true,(7101/50000)⟩⟩, .regular ⟨.polynomial 17,[9, 39, 62, 59, 28],⟨areaIndex (1,8,9),true,(48211/500000)⟩⟩,
   .regular ⟨.polynomial 18,[46, 69, 40, 72, 7, 70, 31],⟨areaIndex (4,8,9),true,(133267/1000000)⟩⟩, .regular ⟨.polynomial 19,[6, 68, 34, 77, 43, 69, 18],⟨areaIndex (2,5,8),true,(119291/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[51, 83, 71, 10, 11, 61, 33],⟨areaIndex (1,4,9),true,(183093/1000000)⟩⟩, .regular ⟨.polynomial 21,[80, 57, 52, 82, 72, 64, 32],⟨areaIndex (1,3,7),true,(31487/200000)⟩⟩,
   .regular ⟨.polynomial 22,[80, 58, 11, 83, 70, 65, 33],⟨areaIndex (1,4,7),true,(162261/1000000)⟩⟩, .regular ⟨.polynomial 23,[56, 5, 47, 6, 55, 59, 29],⟨areaIndex (3,7,8),true,(116279/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(116279/1000000)⟩, ⟨areaIndex (1,4,7),true,(162261/1000000)⟩, ⟨areaIndex (1,3,7),true,(31487/200000)⟩,
   ⟨areaIndex (1,4,9),true,(183093/1000000)⟩, ⟨areaIndex (2,5,8),true,(119291/1000000)⟩, ⟨areaIndex (4,8,9),true,(133267/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(48211/500000)⟩, ⟨areaIndex (1,3,9),true,(7101/50000)⟩, ⟨areaIndex (1,5,8),true,(4677/50000)⟩,
   ⟨areaIndex (1,5,7),true,(107839/1000000)⟩, ⟨areaIndex (3,5,8),true,(101599/1000000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[53, 6, 48, 3, 52, 60, 30],⟨areaIndex (4,7,8),true,(125509/1000000)⟩⟩, .regular ⟨.polynomial 25,[78, 53, 71, 60, 77, 55, 37],⟨areaIndex (3,5,8),true,(115137/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[78, 15, 71, 61, 77, 54, 38],⟨areaIndex (3,8,9),true,(112523/1000000)⟩⟩, .regular ⟨.polynomial 27,[68, 7, 47, 71, 64, 61, 29],⟨areaIndex (1,3,8),true,(108113/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[86, 43, 56, 75, 77, 15, 23],⟨areaIndex (0,2,8),true,(901/6250)⟩⟩, .regular ⟨.polynomial 29,[87, 44, 79, 53, 23, 4, 31],⟨areaIndex (0,7,8),true,(4827/50000)⟩⟩,
   .regular ⟨.polynomial 30,[95, 47, 89, 66, 94, 53, 39],⟨areaIndex (0,7,9),true,(2857/20000)⟩⟩, .regular ⟨.polynomial 31,[65, 67, 71, 54, 75, 48, 40],⟨areaIndex (5,7,9),true,(195837/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[92, 84, 4],⟨areaIndex (0,1,3),true,(294113/1000000)⟩⟩, .regular ⟨.polynomial 33,[46, 4, 85],⟨areaIndex (2,3,8),false,(326743/500000)⟩⟩,
   .regular ⟨.polynomial 34,[86, 79, 7],⟨areaIndex (0,3,9),true,(298523/1000000)⟩⟩, .regular ⟨.polynomial 35,[84, 5, 10],⟨areaIndex (0,4,7),true,(315049/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(315049/1000000)⟩, ⟨areaIndex (0,3,9),true,(298523/1000000)⟩, ⟨areaIndex (2,3,8),false,(326743/500000)⟩,
   ⟨areaIndex (0,1,3),true,(294113/1000000)⟩, ⟨areaIndex (5,7,9),true,(195837/1000000)⟩, ⟨areaIndex (0,7,9),true,(2857/20000)⟩,
   ⟨areaIndex (0,7,8),true,(4827/50000)⟩, ⟨areaIndex (0,2,8),true,(901/6250)⟩, ⟨areaIndex (1,3,8),true,(108113/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(112523/1000000)⟩, ⟨areaIndex (3,5,8),true,(115137/1000000)⟩, ⟨areaIndex (4,7,8),true,(125509/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[85, 81, 17],⟨areaIndex (0,4,9),true,(319267/1000000)⟩⟩, .regular ⟨.polynomial 37,[80, 15, 70],⟨areaIndex (1,2,3),true,(68687/200000)⟩⟩,
   .regular ⟨.polynomial 38,[81, 15, 67],⟨areaIndex (1,2,4),true,(348261/1000000)⟩⟩, .regular ⟨.polynomial 39,[72, 63, 15],⟨areaIndex (2,3,8),true,(302279/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[69, 64, 15],⟨areaIndex (2,4,8),true,(311509/1000000)⟩⟩, .support 41 ⟨areaIndex (2,8,9), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [63, 47] ⟨areaIndex (1,8,9),true,(41533/250000)⟩,
   .support 42 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [1, 42] ⟨areaIndex (4,8,9),true,(71751/500000)⟩, .regular ⟨.polynomial 43,[5],⟨areaIndex (1,2,5),true,(68687/200000)⟩⟩,
   .regular ⟨.polynomial 44,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 44,[79],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 45,[76],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[60, 7, 99, 18, 97, 77, 68],⟨areaIndex (4,5,8),true,(31151/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(31151/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(68687/200000)⟩, ⟨areaIndex (4,8,9),true,(71751/500000)⟩,
   ⟨areaIndex (1,8,9),true,(41533/250000)⟩, ⟨areaIndex (2,4,8),true,(311509/1000000)⟩, ⟨areaIndex (2,3,8),true,(302279/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(348261/1000000)⟩, ⟨areaIndex (1,2,3),true,(68687/200000)⟩, ⟨areaIndex (0,4,9),true,(319267/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[60, 77, 12, 36, 13, 79, 67],⟨areaIndex (3,7,9),true,(114681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[61, 8, 98, 20, 14, 80, 68],⟨areaIndex (3,8,9),true,(82811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[56, 73, 86, 93, 113, 108, 13],⟨areaIndex (0,4,7),true,(381307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[57, 74, 87, 94, 111, 22, 96],⟨areaIndex (0,7,8),true,(6531/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[58, 75, 88, 95, 93, 87, 71],⟨areaIndex (3,4,7),true,(114439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[59, 76, 89, 96, 25, 13, 3],⟨areaIndex (3,7,8),true,(164669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[60, 77, 90, 97, 92, 84, 70],⟨areaIndex (4,5,7),true,(401961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[61, 78, 91, 98, 92, 14, 12],⟨areaIndex (4,7,8),true,(38363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[61, 30, 40, 28, 92, 7, 24],⟨areaIndex (7,8,9),true,(26569/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 31, 37, 17, 122, 24, 119],⟨areaIndex (0,1,8),true,(2389/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[24, 4, 82, 91, 92, 38],⟨areaIndex (2,5,7),true,(57871/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[61, 4, 0, 88, 72, 113, 112],⟨areaIndex (0,3,7),false,(655589/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(655589/1000000)⟩, ⟨areaIndex (2,5,7),true,(57871/500000)⟩, ⟨areaIndex (0,1,8),true,(2389/20000)⟩,
   ⟨areaIndex (7,8,9),true,(26569/250000)⟩, ⟨areaIndex (4,7,8),true,(38363/250000)⟩, ⟨areaIndex (4,5,7),true,(401961/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(164669/1000000)⟩, ⟨areaIndex (3,4,7),true,(114439/1000000)⟩, ⟨areaIndex (0,7,8),true,(6531/62500)⟩,
   ⟨areaIndex (0,4,7),true,(381307/1000000)⟩, ⟨areaIndex (3,8,9),true,(82811/500000)⟩, ⟨areaIndex (3,7,9),true,(114681/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[62, 5, 1, 89, 62],⟨areaIndex (4,5,7),false,(134567/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[63, 13, 41, 20, 63],⟨areaIndex (2,4,8),false,(606531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[64, 14, 42, 21, 15, 16],⟨areaIndex (3,4,8),false,(132297/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[1, 7, 87, 92, 128, 126, 5],⟨areaIndex (0,1,7),true,(5023/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[2, 8, 88, 93, 122, 35],⟨areaIndex (0,2,7),true,(25703/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[3, 9, 89, 94, 95, 45],⟨areaIndex (2,5,7),true,(62351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[4, 10, 90, 95, 19, 3],⟨areaIndex (3,4,7),false,(63183/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[6, 82, 11, 19, 130, 129, 3],⟨areaIndex (0,1,8),true,(126249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[7, 83, 12, 20, 126, 62, 3],⟨areaIndex (0,2,8),true,(2319/12500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[8, 84, 13, 21, 99, 3],⟨areaIndex (2,5,8),true,(15599/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[9, 85, 14, 22, 24, 3],⟨areaIndex (3,4,8),false,(125687/500000)⟩⟩, .regular ⟨.polynomial 46,[19, 95],⟨areaIndex (0,2,3),true,(352173/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(352173/500000)⟩, ⟨areaIndex (3,4,8),false,(125687/500000)⟩, ⟨areaIndex (2,5,8),true,(15599/125000)⟩,
   ⟨areaIndex (0,2,8),true,(2319/12500)⟩, ⟨areaIndex (0,1,8),true,(126249/1000000)⟩, ⟨areaIndex (3,4,7),false,(63183/250000)⟩,
   ⟨areaIndex (2,5,7),true,(62351/500000)⟩, ⟨areaIndex (0,2,7),true,(25703/200000)⟩, ⟨areaIndex (0,1,7),true,(5023/40000)⟩,
   ⟨areaIndex (3,4,8),false,(132297/500000)⟩, ⟨areaIndex (2,4,8),false,(606531/1000000)⟩, ⟨areaIndex (4,5,7),false,(134567/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[20, 96],⟨areaIndex (0,2,4),true,(352173/500000)⟩⟩, .regular ⟨.polynomial 48,[5, 125, 45],⟨areaIndex (0,1,3),true,(163681/500000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 123, 111],⟨areaIndex (0,1,4),true,(312249/1000000)⟩⟩, .regular ⟨.polynomial 50,[88, 6, 127],⟨areaIndex (2,3,8),false,(306063/500000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 45, 99],⟨areaIndex (0,2,9),true,(72873/200000)⟩⟩, .regular ⟨.polynomial 52,[129, 122, 27],⟨areaIndex (0,3,9),true,(175811/500000)⟩⟩,
   .regular ⟨.polynomial 53,[111, 102, 24],⟨areaIndex (2,3,8),true,(350669/1000000)⟩⟩, .regular ⟨.polynomial 54,[81, 9, 31],⟨areaIndex (2,4,8),false,(60103/100000)⟩⟩,
   .regular ⟨.polynomial 55,[109, 104, 24],⟨areaIndex (2,4,8),true,(84863/250000)⟩⟩, .regular ⟨.polynomial 56,[15, 104, 49],⟨areaIndex (2,5,9),true,(413539/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[106, 105, 25],⟨areaIndex (2,8,9),true,(73069/250000)⟩⟩, .regular ⟨.polynomial 58,[148, 5, 9, 6, 96],⟨areaIndex (0,1,9),true,(2133/12500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(2133/12500)⟩, ⟨areaIndex (2,8,9),true,(73069/250000)⟩, ⟨areaIndex (2,5,9),true,(413539/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(84863/250000)⟩, ⟨areaIndex (2,4,8),false,(60103/100000)⟩, ⟨areaIndex (2,3,8),true,(350669/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(175811/500000)⟩, ⟨areaIndex (0,2,9),true,(72873/200000)⟩, ⟨areaIndex (2,3,8),false,(306063/500000)⟩,
   ⟨areaIndex (0,1,4),true,(312249/1000000)⟩, ⟨areaIndex (0,1,3),true,(163681/500000)⟩, ⟨areaIndex (0,2,4),true,(352173/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 11,[11, 108, 15, 113, 4],⟨areaIndex (0,2,7),true,(34423/250000)⟩⟩, .regular ⟨.polynomial 59,[120, 3, 116, 115, 40],⟨areaIndex (2,4,9),true,(125153/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[116, 110, 115, 16, 6],⟨areaIndex (2,5,7),true,(25339/200000)⟩⟩, .regular ⟨.polynomial 60,[149, 117, 137, 43, 91],⟨areaIndex (0,2,5),true,(109441/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[44, 62, 128, 18, 43],⟨areaIndex (1,5,8),true,(132427/1000000)⟩⟩, .regular ⟨.polynomial 16,[5, 120, 11, 131, 100],⟨areaIndex (1,3,9),true,(2828/15625)⟩⟩,
   .regular ⟨.polynomial 18,[9, 12, 7, 144, 4, 142, 103],⟨areaIndex (4,8,9),true,(182967/1000000)⟩⟩, .regular ⟨.polynomial 62,[4, 143, 106, 19, 115, 144, 31],⟨areaIndex (2,5,8),true,(131081/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[127, 138, 113, 23, 122, 144, 47],⟨areaIndex (0,4,8),true,(25581/250000)⟩⟩, .regular ⟨.polynomial 20,[124, 18, 15, 54, 16, 134, 106],⟨areaIndex (1,4,9),true,(236773/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[22, 130, 125, 30, 16, 137, 105],⟨areaIndex (1,3,7),true,(349/2000)⟩⟩, .regular ⟨.polynomial 24,[124, 53, 119, 1, 14, 131, 101],⟨areaIndex (4,7,8),true,(83411/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(83411/500000)⟩, ⟨areaIndex (1,3,7),true,(349/2000)⟩, ⟨areaIndex (1,4,9),true,(236773/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(25581/250000)⟩, ⟨areaIndex (2,5,8),true,(131081/1000000)⟩, ⟨areaIndex (4,8,9),true,(182967/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(2828/15625)⟩, ⟨areaIndex (1,5,8),true,(132427/1000000)⟩, ⟨areaIndex (0,2,5),true,(109441/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(25339/200000)⟩, ⟨areaIndex (2,4,9),true,(125153/1000000)⟩, ⟨areaIndex (0,2,7),true,(34423/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 64,[137, 9, 43, 52, 1, 126, 51],⟨areaIndex (1,4,7),true,(199619/1000000)⟩⟩, .regular ⟨.polynomial 27,[138, 5, 117, 53, 134, 131, 99],⟨areaIndex (1,3,8),true,(5347/40000)⟩⟩,
   .regular ⟨.polynomial 65,[49, 54, 134, 132, 8, 11, 99],⟨areaIndex (1,3,7),true,(87583/500000)⟩⟩, .regular ⟨.polynomial 66,[129, 151, 149, 20, 11, 119, 111],⟨areaIndex (3,5,8),true,(487/4000)⟩⟩,
   .regular ⟨.polynomial 67,[19, 22, 7, 131, 31, 119, 112],⟨areaIndex (3,8,9),true,(165757/1000000)⟩⟩, .regular ⟨.polynomial 30,[166, 52, 29, 137, 27, 124, 110],⟨areaIndex (0,7,9),true,(76811/500000)⟩⟩,
   .regular ⟨.polynomial 31,[136, 138, 142, 125, 58, 53, 111],⟨areaIndex (5,7,9),true,(236269/1000000)⟩⟩, .regular ⟨.polynomial 32,[35, 155, 5],⟨areaIndex (0,1,3),true,(88231/250000)⟩⟩,
   .regular ⟨.polynomial 68,[36, 11, 141],⟨areaIndex (0,1,4),true,(321573/1000000)⟩⟩, .regular ⟨.polynomial 34,[157, 150, 4],⟨areaIndex (0,3,9),true,(351757/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 151, 15],⟨areaIndex (0,4,9),true,(378291/1000000)⟩⟩, .regular ⟨.polynomial 37,[150, 8, 140],⟨areaIndex (1,2,3),true,(180583/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(180583/500000)⟩, ⟨areaIndex (0,4,9),true,(378291/1000000)⟩, ⟨areaIndex (0,3,9),true,(351757/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(321573/1000000)⟩, ⟨areaIndex (0,1,3),true,(88231/250000)⟩, ⟨areaIndex (5,7,9),true,(236269/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(76811/500000)⟩, ⟨areaIndex (3,8,9),true,(165757/1000000)⟩, ⟨areaIndex (3,5,8),true,(487/4000)⟩,
   ⟨areaIndex (1,3,7),true,(87583/500000)⟩, ⟨areaIndex (1,3,8),true,(5347/40000)⟩, ⟨areaIndex (1,4,7),true,(199619/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 69,[110, 137, 21],⟨areaIndex (4,5,7),false,(330941/500000)⟩⟩, .regular ⟨.polynomial 40,[138, 133, 13],⟨areaIndex (2,4,8),true,(176411/500000)⟩⟩,
   .support 41 ⟨areaIndex (2,8,9), areaIndex (1,2,9), areaIndex (1,8,9), (1023/1000)⟩ [27, 116] ⟨areaIndex (1,8,9),true,(174037/1000000)⟩, .regular ⟨.polynomial 43,[3],⟨areaIndex (1,2,5),true,(180583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[125, 33, 164, 43, 124, 147],⟨areaIndex (2,4,8),false,(290613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[125, 142, 62, 28, 7, 144, 132],⟨areaIndex (3,7,9),true,(15037/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[126, 4, 21, 45, 8, 145, 133],⟨areaIndex (3,8,9),true,(98279/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[121, 138, 151, 158, 10, 42, 8],⟨areaIndex (0,4,7),true,(84067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[122, 139, 152, 159, 48, 47, 161],⟨areaIndex (0,7,8),true,(60631/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[123, 140, 153, 160, 19, 38, 2],⟨areaIndex (3,7,8),true,(24571/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[124, 141, 154, 161, 155, 8, 27],⟨areaIndex (4,7,8),true,(42901/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,7,9, false⟩,[124, 19, 30, 21, 155, 5, 16],⟨areaIndex (7,8,9),true,(14499/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(14499/125000)⟩, ⟨areaIndex (4,7,8),true,(42901/250000)⟩, ⟨areaIndex (3,7,8),true,(24571/125000)⟩,
   ⟨areaIndex (0,7,8),true,(60631/500000)⟩, ⟨areaIndex (0,4,7),true,(84067/200000)⟩, ⟨areaIndex (3,8,9),true,(98279/500000)⟩,
   ⟨areaIndex (3,7,9),true,(15037/125000)⟩, ⟨areaIndex (2,4,8),false,(290613/500000)⟩, ⟨areaIndex (1,2,5),true,(180583/500000)⟩,
   ⟨areaIndex (1,8,9),true,(174037/1000000)⟩, ⟨areaIndex (2,4,8),true,(176411/500000)⟩, ⟨areaIndex (4,5,7),false,(330941/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[75, 20, 28, 41, 185, 16, 182],⟨areaIndex (0,1,8),true,(32641/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[45, 3, 145, 154, 186, 17, 0],⟨areaIndex (0,1,7),true,(138197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[124, 74, 30, 12, 77, 143],⟨areaIndex (3,5,8),false,(79063/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[10, 4, 147, 152, 50, 54],⟨areaIndex (0,2,7),true,(8899/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[11, 5, 148, 153, 154, 32],⟨areaIndex (2,5,7),true,(66009/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[12, 6, 149, 154, 78, 54],⟨areaIndex (3,4,7),false,(124149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[13, 7, 150, 155, 81, 147, 3],⟨areaIndex (3,5,7),false,(665121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,2, false⟩,[128, 24, 150, 2, 15, 169],⟨areaIndex (1,2,7),true,(48619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 143, 10, 28, 24, 190, 6],⟨areaIndex (0,1,8),true,(8601/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[20, 144, 10, 81, 56, 41, 5],⟨areaIndex (0,2,8),true,(100391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[21, 145, 11, 82, 84, 4],⟨areaIndex (3,4,8),false,(124713/500000)⟩⟩, .regular ⟨.polynomial 46,[14, 155],⟨areaIndex (0,2,3),true,(90139/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(90139/125000)⟩, ⟨areaIndex (3,4,8),false,(124713/500000)⟩, ⟨areaIndex (0,2,8),true,(100391/500000)⟩,
   ⟨areaIndex (0,1,8),true,(8601/62500)⟩, ⟨areaIndex (1,2,7),true,(48619/500000)⟩, ⟨areaIndex (3,5,7),false,(665121/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(124149/500000)⟩, ⟨areaIndex (2,5,7),true,(66009/500000)⟩, ⟨areaIndex (0,2,7),true,(8899/62500)⟩,
   ⟨areaIndex (3,5,8),false,(79063/200000)⟩, ⟨areaIndex (0,1,7),true,(138197/1000000)⟩, ⟨areaIndex (0,1,8),true,(32641/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 47,[15, 156],⟨areaIndex (0,2,4),true,(90139/125000)⟩⟩, .regular ⟨.polynomial 48,[4, 185, 35],⟨areaIndex (0,1,3),true,(364291/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[5, 41, 171],⟨areaIndex (0,1,4),true,(16647/50000)⟩⟩, .regular ⟨.polynomial 50,[148, 5, 187],⟨areaIndex (2,3,8),false,(9326/15625)⟩⟩,
   .regular ⟨.polynomial 0,[148, 12, 165],⟨areaIndex (0,4,7),false,(646193/1000000)⟩⟩, .regular ⟨.polynomial 1,[149, 7, 44],⟨areaIndex (2,4,8),false,(578471/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 36, 161],⟨areaIndex (0,2,9),true,(194503/500000)⟩⟩, .regular ⟨.polynomial 52,[191, 184, 24],⟨areaIndex (0,3,9),true,(191279/500000)⟩⟩,
   .regular ⟨.polynomial 70,[12, 41, 173],⟨areaIndex (1,2,3),true,(91351/250000)⟩⟩, .regular ⟨.polynomial 71,[13, 44, 170],⟨areaIndex (1,2,4),true,(389857/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 178, 165],⟨areaIndex (1,2,9),true,(141619/500000)⟩⟩, .regular ⟨.polynomial 53,[176, 167, 25],⟨areaIndex (2,3,8),true,(47821/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(47821/125000)⟩, ⟨areaIndex (1,2,9),true,(141619/500000)⟩, ⟨areaIndex (1,2,4),true,(389857/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(91351/250000)⟩, ⟨areaIndex (0,3,9),true,(191279/500000)⟩, ⟨areaIndex (0,2,9),true,(194503/500000)⟩,
   ⟨areaIndex (2,4,8),false,(578471/1000000)⟩, ⟨areaIndex (0,4,7),false,(646193/1000000)⟩, ⟨areaIndex (2,3,8),false,(9326/15625)⟩,
   ⟨areaIndex (0,1,4),true,(16647/50000)⟩, ⟨areaIndex (0,1,3),true,(364291/1000000)⟩, ⟨areaIndex (0,2,4),true,(90139/125000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 55,[173, 168, 25],⟨areaIndex (2,4,8),true,(89401/250000)⟩⟩, .regular ⟨.polynomial 57,[169, 168, 25],⟨areaIndex (2,8,9),true,(37749/125000)⟩⟩,
   .regular ⟨.polynomial 72,[14, 175, 22, 181, 158],⟨areaIndex (2,3,7),true,(47599/500000)⟩⟩, .regular ⟨.polynomial 11,[14, 171, 17, 176, 9],⟨areaIndex (0,2,7),true,(148211/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[36, 171, 5, 23, 149],⟨areaIndex (1,2,7),true,(98011/1000000)⟩⟩, .regular ⟨.polynomial 12,[179, 173, 178, 57, 11],⟨areaIndex (2,5,7),true,(132647/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[212, 180, 200, 38, 154],⟨areaIndex (0,2,5),true,(6957/62500)⟩⟩, .regular ⟨.polynomial 19,[1, 58, 166, 18, 175, 201, 14],⟨areaIndex (2,5,8),true,(138171/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[187, 198, 173, 22, 182, 204, 107],⟨areaIndex (0,4,8),true,(103889/1000000)⟩⟩, .regular ⟨.polynomial 20,[184, 18, 13, 11, 14, 194, 166],⟨areaIndex (1,4,9),true,(136703/500000)⟩⟩,
   .regular ⟨.polynomial 21,[22, 190, 185, 32, 14, 5, 165],⟨areaIndex (1,3,7),true,(186453/1000000)⟩⟩, .regular ⟨.polynomial 24,[184, 44, 179, 1, 10, 191, 161],⟨areaIndex (4,7,8),true,(180909/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(180909/1000000)⟩, ⟨areaIndex (1,3,7),true,(186453/1000000)⟩, ⟨areaIndex (1,4,9),true,(136703/500000)⟩,
   ⟨areaIndex (0,4,8),true,(103889/1000000)⟩, ⟨areaIndex (2,5,8),true,(138171/1000000)⟩, ⟨areaIndex (0,2,5),true,(6957/62500)⟩,
   ⟨areaIndex (2,5,7),true,(132647/1000000)⟩, ⟨areaIndex (1,2,7),true,(98011/1000000)⟩, ⟨areaIndex (0,2,7),true,(148211/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(47599/500000)⟩, ⟨areaIndex (2,8,9),true,(37749/125000)⟩, ⟨areaIndex (2,4,8),true,(89401/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 64,[197, 6, 103, 44, 1, 186, 111],⟨areaIndex (1,4,7),true,(212071/1000000)⟩⟩, .regular ⟨.polynomial 27,[198, 5, 177, 45, 194, 191, 159],⟨areaIndex (1,3,8),true,(136857/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[188, 210, 208, 14, 7, 178, 170],⟨areaIndex (3,5,8),true,(1958/15625)⟩⟩, .regular ⟨.polynomial 74,[190, 6, 19, 14, 20, 179, 172],⟨areaIndex (4,8,9),true,(51267/250000)⟩⟩,
   .regular ⟨.polynomial 30,[225, 46, 28, 196, 26, 183, 169],⟨areaIndex (0,7,9),true,(16157/100000)⟩⟩, .regular ⟨.polynomial 31,[195, 197, 201, 184, 49, 47, 170],⟨areaIndex (5,7,9),true,(242121/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[227, 47, 21, 207, 28, 16, 175],⟨areaIndex (1,8,9),true,(182199/1000000)⟩⟩, .regular ⟨.polynomial 32,[34, 215, 5],⟨areaIndex (0,1,3),true,(367473/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[35, 11, 201],⟨areaIndex (0,1,4),true,(66901/200000)⟩⟩, .regular ⟨.polynomial 36,[12, 210, 5],⟨areaIndex (0,4,9),true,(401957/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 11, 19],⟨areaIndex (1,2,3),true,(189831/500000)⟩⟩, .regular ⟨.polynomial 38,[18, 10, 196],⟨areaIndex (1,2,4),true,(201541/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(201541/500000)⟩, ⟨areaIndex (1,2,3),true,(189831/500000)⟩, ⟨areaIndex (0,4,9),true,(401957/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(66901/200000)⟩, ⟨areaIndex (0,1,3),true,(367473/1000000)⟩, ⟨areaIndex (1,8,9),true,(182199/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(242121/1000000)⟩, ⟨areaIndex (0,7,9),true,(16157/100000)⟩, ⟨areaIndex (4,8,9),true,(51267/250000)⟩,
   ⟨areaIndex (3,5,8),true,(1958/15625)⟩, ⟨areaIndex (1,3,8),true,(136857/1000000)⟩, ⟨areaIndex (1,4,7),true,(212071/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[21, 192, 50],⟨areaIndex (2,3,8),true,(192383/500000)⟩⟩, .regular ⟨.polynomial 40,[198, 193, 13],⟨areaIndex (2,4,8),true,(366909/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[3],⟨areaIndex (1,2,5),true,(189831/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[184, 2, 223, 41, 183, 206],⟨areaIndex (2,4,8),false,(56409/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[184, 201, 56, 24, 40, 207],⟨areaIndex (2,3,7),true,(95981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[185, 202, 57, 25, 33, 204, 192],⟨areaIndex (3,7,9),true,(61773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[186, 4, 21, 44, 34, 205, 193],⟨areaIndex (3,8,9),true,(26689/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[181, 198, 211, 26, 10, 42, 9],⟨areaIndex (0,4,7),true,(437357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[182, 199, 212, 27, 47, 46, 221],⟨areaIndex (0,7,8),true,(63623/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[183, 200, 213, 28, 19, 8, 2],⟨areaIndex (3,7,8),true,(210721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[184, 201, 214, 29, 215, 8, 18],⟨areaIndex (4,7,8),true,(181093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[43, 1, 203, 6, 244, 15, 50],⟨areaIndex (0,1,7),true,(142941/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(142941/1000000)⟩, ⟨areaIndex (4,7,8),true,(181093/1000000)⟩, ⟨areaIndex (3,7,8),true,(210721/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(63623/500000)⟩, ⟨areaIndex (0,4,7),true,(437357/1000000)⟩, ⟨areaIndex (3,8,9),true,(26689/125000)⟩,
   ⟨areaIndex (3,7,9),true,(61773/500000)⟩, ⟨areaIndex (2,3,7),true,(95981/1000000)⟩, ⟨areaIndex (2,4,8),false,(56409/100000)⟩,
   ⟨areaIndex (1,2,5),true,(189831/500000)⟩, ⟨areaIndex (2,4,8),true,(366909/1000000)⟩, ⟨areaIndex (2,3,8),true,(192383/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[182, 132, 28, 10, 12, 9],⟨areaIndex (1,2,8),true,(221189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[183, 133, 29, 11, 136, 202],⟨areaIndex (3,5,8),false,(372779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[184, 134, 30, 12, 184],⟨areaIndex (4,5,8),false,(376497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[11, 4, 207, 212, 50, 53],⟨areaIndex (0,2,7),true,(15199/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[12, 5, 208, 213, 16, 3],⟨areaIndex (1,2,7),true,(102921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[13, 6, 209, 214, 215, 33],⟨areaIndex (2,5,7),true,(137197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[14, 7, 210, 215, 139, 55],⟨areaIndex (3,4,7),false,(15389/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[15, 8, 211, 216, 142, 208, 5],⟨areaIndex (3,5,7),false,(327029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[16, 9, 212, 217, 190, 5],⟨areaIndex (4,5,7),false,(652963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 204, 11, 30, 25, 251, 9],⟨areaIndex (0,1,8),true,(28319/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 205, 12, 31, 23, 19, 5],⟨areaIndex (1,2,8),true,(231429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,5, true⟩,[3, 206, 13, 32, 3],⟨areaIndex (3,5,8),false,(350337/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(350337/1000000)⟩, ⟨areaIndex (1,2,8),true,(231429/1000000)⟩, ⟨areaIndex (0,1,8),true,(28319/200000)⟩,
   ⟨areaIndex (4,5,7),false,(652963/1000000)⟩, ⟨areaIndex (3,5,7),false,(327029/500000)⟩, ⟨areaIndex (3,4,7),false,(15389/62500)⟩,
   ⟨areaIndex (2,5,7),true,(137197/1000000)⟩, ⟨areaIndex (1,2,7),true,(102921/1000000)⟩, ⟨areaIndex (0,2,7),true,(15199/100000)⟩,
   ⟨areaIndex (4,5,8),false,(376497/1000000)⟩, ⟨areaIndex (3,5,8),false,(372779/1000000)⟩, ⟨areaIndex (1,2,8),true,(221189/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 207, 13, 144, 59, 41, 8],⟨areaIndex (0,2,8),true,(207867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 208, 14, 145, 147, 6],⟨areaIndex (3,4,8),false,(248159/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 218],⟨areaIndex (0,2,3),true,(90887/125000)⟩⟩, .regular ⟨.polynomial 47,[18, 219],⟨areaIndex (0,2,4),true,(90887/125000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 248, 38],⟨areaIndex (0,1,3),true,(92863/250000)⟩⟩, .regular ⟨.polynomial 49,[7, 44, 234],⟨areaIndex (0,1,4),true,(84621/250000)⟩⟩,
   .regular ⟨.polynomial 50,[211, 5, 250],⟨areaIndex (2,3,8),false,(589779/1000000)⟩⟩, .regular ⟨.polynomial 0,[211, 15, 228],⟨areaIndex (0,4,7),false,(636587/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 39, 223],⟨areaIndex (0,2,9),true,(2541/6250)⟩⟩, .regular ⟨.polynomial 52,[253, 246, 26],⟨areaIndex (0,3,9),true,(49939/125000)⟩⟩,
   .regular ⟨.polynomial 71,[17, 45, 231],⟨areaIndex (1,2,4),true,(50999/125000)⟩⟩, .regular ⟨.polynomial 2,[18, 239, 226],⟨areaIndex (1,2,9),true,(288921/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(288921/1000000)⟩, ⟨areaIndex (1,2,4),true,(50999/125000)⟩, ⟨areaIndex (0,3,9),true,(49939/125000)⟩,
   ⟨areaIndex (0,2,9),true,(2541/6250)⟩, ⟨areaIndex (0,4,7),false,(636587/1000000)⟩, ⟨areaIndex (2,3,8),false,(589779/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(84621/250000)⟩, ⟨areaIndex (0,1,3),true,(92863/250000)⟩, ⟨areaIndex (0,2,4),true,(90887/125000)⟩,
   ⟨areaIndex (0,2,3),true,(90887/125000)⟩, ⟨areaIndex (3,4,8),false,(248159/1000000)⟩, ⟨areaIndex (0,2,8),true,(207867/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 53,[31, 228, 26],⟨areaIndex (2,3,8),true,(199851/500000)⟩⟩, .regular ⟨.polynomial 55,[234, 229, 26],⟨areaIndex (2,4,8),true,(367093/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[20, 229, 44],⟨areaIndex (2,5,9),true,(236159/500000)⟩⟩, .regular ⟨.polynomial 58,[272, 5, 10, 6, 220],⟨areaIndex (0,1,9),true,(52819/250000)⟩⟩,
   .regular ⟨.polynomial 72,[13, 237, 24, 243, 220],⟨areaIndex (2,3,7),true,(607/6250)⟩⟩, .regular ⟨.polynomial 11,[13, 233, 16, 238, 37],⟨areaIndex (0,2,7),true,(4817/31250)⟩⟩,
   .regular ⟨.polynomial 76,[7, 234, 19, 239, 38],⟨areaIndex (1,2,7),true,(105419/1000000)⟩⟩, .regular ⟨.polynomial 60,[273, 241, 261, 40, 215],⟨areaIndex (0,2,5),true,(113263/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 243, 10, 8, 223],⟨areaIndex (1,3,9),true,(214507/1000000)⟩⟩, .regular ⟨.polynomial 19,[27, 60, 228, 17, 237, 263, 13],⟨areaIndex (2,5,8),true,(142199/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[249, 260, 235, 21, 244, 266, 169],⟨areaIndex (0,4,8),true,(13077/125000)⟩⟩, .regular ⟨.polynomial 20,[246, 17, 13, 12, 14, 256, 228],⟨areaIndex (1,4,9),true,(292753/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(292753/1000000)⟩, ⟨areaIndex (0,4,8),true,(13077/125000)⟩, ⟨areaIndex (2,5,8),true,(142199/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(214507/1000000)⟩, ⟨areaIndex (0,2,5),true,(113263/1000000)⟩, ⟨areaIndex (1,2,7),true,(105419/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(4817/31250)⟩, ⟨areaIndex (2,3,7),true,(607/6250)⟩, ⟨areaIndex (0,1,9),true,(52819/250000)⟩,
   ⟨areaIndex (2,5,9),true,(236159/500000)⟩, ⟨areaIndex (2,4,8),true,(367093/1000000)⟩, ⟨areaIndex (2,3,8),true,(199851/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[21, 252, 247, 36, 14, 5, 227],⟨areaIndex (1,3,7),true,(12211/62500)⟩⟩, .regular ⟨.polynomial 24,[246, 54, 241, 1, 11, 253, 223],⟨areaIndex (4,7,8),true,(189223/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[259, 32, 165, 47, 1, 248, 173],⟨areaIndex (1,4,7),true,(4441/20000)⟩⟩, .regular ⟨.polynomial 27,[260, 5, 239, 48, 256, 253, 221],⟨areaIndex (1,3,8),true,(139553/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[0, 13, 45, 49, 7, 6, 175],⟨areaIndex (1,8,9),true,(48919/250000)⟩⟩, .regular ⟨.polynomial 66,[251, 273, 271, 16, 9, 241, 233],⟨areaIndex (3,5,8),true,(63663/500000)⟩⟩,
   .regular ⟨.polynomial 74,[253, 7, 20, 16, 21, 242, 235],⟨areaIndex (4,8,9),true,(218041/1000000)⟩⟩, .regular ⟨.polynomial 30,[288, 49, 28, 259, 26, 246, 232],⟨areaIndex (0,7,9),true,(163767/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[258, 260, 264, 247, 53, 50, 233],⟨areaIndex (5,7,9),true,(49421/200000)⟩⟩, .regular ⟨.polynomial 32,[35, 277, 5],⟨areaIndex (0,1,3),true,(93537/250000)⟩⟩,
   .regular ⟨.polynomial 68,[36, 11, 263],⟨areaIndex (0,1,4),true,(339211/1000000)⟩⟩, .regular ⟨.polynomial 36,[12, 272, 4],⟨areaIndex (0,4,9),true,(415657/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(415657/1000000)⟩, ⟨areaIndex (0,1,4),true,(339211/1000000)⟩, ⟨areaIndex (0,1,3),true,(93537/250000)⟩,
   ⟨areaIndex (5,7,9),true,(49421/200000)⟩, ⟨areaIndex (0,7,9),true,(163767/1000000)⟩, ⟨areaIndex (4,8,9),true,(218041/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(63663/500000)⟩, ⟨areaIndex (1,8,9),true,(48919/250000)⟩, ⟨areaIndex (1,3,8),true,(139553/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(4441/20000)⟩, ⟨areaIndex (4,7,8),true,(189223/1000000)⟩, ⟨areaIndex (1,3,7),true,(12211/62500)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 37,[17, 11, 19],⟨areaIndex (1,2,3),true,(79583/200000)⟩⟩, .regular ⟨.polynomial 38,[18, 10, 258],⟨areaIndex (1,2,4),true,(420469/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 254, 52],⟨areaIndex (2,3,8),true,(400841/1000000)⟩⟩, .regular ⟨.polynomial 40,[260, 255, 13],⟨areaIndex (2,4,8),true,(375223/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[3],⟨areaIndex (1,2,5),true,(79583/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[246, 2, 285, 40, 246],⟨areaIndex (0,2,8),false,(79361/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[247, 3, 286, 41, 246, 269],⟨areaIndex (2,4,8),false,(111227/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[247, 264, 59, 25, 40, 270],⟨areaIndex (2,3,7),true,(97409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[248, 265, 60, 26, 34, 267, 255],⟨areaIndex (3,7,9),true,(62667/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,3, false⟩,[249, 5, 22, 44, 250, 291],⟨areaIndex (0,3,8),false,(275773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[250, 6, 23, 45, 36, 269, 257],⟨areaIndex (3,8,9),true,(223459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[245, 262, 275, 28, 12, 43, 11],⟨areaIndex (0,4,7),true,(445849/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(445849/1000000)⟩, ⟨areaIndex (3,8,9),true,(223459/1000000)⟩, ⟨areaIndex (0,3,8),false,(275773/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(62667/500000)⟩, ⟨areaIndex (2,3,7),true,(97409/1000000)⟩, ⟨areaIndex (2,4,8),false,(111227/200000)⟩,
   ⟨areaIndex (0,2,8),false,(79361/200000)⟩, ⟨areaIndex (1,2,5),true,(79583/200000)⟩, ⟨areaIndex (2,4,8),true,(375223/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(400841/1000000)⟩, ⟨areaIndex (1,2,4),true,(420469/1000000)⟩, ⟨areaIndex (1,2,3),true,(79583/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[246, 263, 276, 29, 50, 47, 285],⟨areaIndex (0,7,8),true,(129733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[247, 264, 277, 30, 21, 10, 2],⟨areaIndex (3,7,8),true,(109821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[197, 20, 28, 11, 13, 9],⟨areaIndex (1,2,8),true,(1489/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[44, 1, 267, 7, 308, 17, 53],⟨areaIndex (0,1,7),true,(145359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[246, 196, 30, 12, 246],⟨areaIndex (4,5,8),false,(72831/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[10, 27, 269, 274, 49, 52],⟨areaIndex (0,2,7),true,(156349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[11, 28, 270, 275, 259, 300, 8],⟨areaIndex (0,3,7),false,(310299/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[12, 29, 271, 276, 17, 4],⟨areaIndex (1,2,7),true,(13769/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[13, 30, 272, 277, 278, 34],⟨areaIndex (2,5,7),true,(139833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[14, 31, 273, 278, 202, 55],⟨areaIndex (3,4,7),false,(245157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[15, 32, 274, 279, 205, 271, 58],⟨areaIndex (3,5,7),false,(646687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[16, 33, 275, 280, 253, 6],⟨areaIndex (4,5,7),false,(647629/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(647629/1000000)⟩, ⟨areaIndex (3,5,7),false,(646687/1000000)⟩, ⟨areaIndex (3,4,7),false,(245157/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(139833/1000000)⟩, ⟨areaIndex (1,2,7),true,(13769/125000)⟩, ⟨areaIndex (0,3,7),false,(310299/500000)⟩,
   ⟨areaIndex (0,2,7),true,(156349/1000000)⟩, ⟨areaIndex (4,5,8),false,(72831/200000)⟩, ⟨areaIndex (0,1,7),true,(145359/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(1489/6250)⟩, ⟨areaIndex (3,7,8),true,(109821/500000)⟩, ⟨areaIndex (0,7,8),true,(129733/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 267, 10, 30, 26, 314, 8],⟨areaIndex (0,1,8),true,(7187/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 268, 11, 31, 24, 20, 5],⟨areaIndex (1,2,8),true,(249271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,5, true⟩,[3, 269, 12, 32, 3],⟨areaIndex (3,5,8),false,(66809/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 270, 37, 207, 59, 43, 9],⟨areaIndex (0,2,8),true,(52943/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 271, 38, 208, 210, 6],⟨areaIndex (3,4,8),false,(123713/500000)⟩⟩, .regular ⟨.polynomial 46,[16, 281],⟨areaIndex (0,2,3),true,(729583/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 282],⟨areaIndex (0,2,4),true,(729583/1000000)⟩⟩, .regular ⟨.polynomial 48,[6, 311, 39],⟨areaIndex (0,1,3),true,(376293/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[7, 45, 297],⟨areaIndex (0,1,4),true,(85339/250000)⟩⟩, .regular ⟨.polynomial 50,[274, 5, 313],⟨areaIndex (2,3,8),false,(292937/500000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 38, 285],⟨areaIndex (0,2,9),true,(103279/250000)⟩⟩, .regular ⟨.polynomial 52,[315, 308, 24],⟨areaIndex (0,3,9),true,(409459/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(409459/1000000)⟩, ⟨areaIndex (0,2,9),true,(103279/250000)⟩, ⟨areaIndex (2,3,8),false,(292937/500000)⟩,
   ⟨areaIndex (0,1,4),true,(85339/250000)⟩, ⟨areaIndex (0,1,3),true,(376293/1000000)⟩, ⟨areaIndex (0,2,4),true,(729583/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(729583/1000000)⟩, ⟨areaIndex (3,4,8),false,(123713/500000)⟩, ⟨areaIndex (0,2,8),true,(52943/250000)⟩,
   ⟨areaIndex (3,5,8),false,(66809/200000)⟩, ⟨areaIndex (1,2,8),true,(249271/1000000)⟩, ⟨areaIndex (0,1,8),true,(7187/50000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 71,[16, 45, 293],⟨areaIndex (1,2,4),true,(212601/500000)⟩⟩, .regular ⟨.polynomial 2,[17, 301, 288],⟨areaIndex (1,2,9),true,(37019/125000)⟩⟩,
   .regular ⟨.polynomial 53,[30, 290, 24],⟨areaIndex (2,3,8),true,(410051/1000000)⟩⟩, .regular ⟨.polynomial 56,[18, 290, 42],⟨areaIndex (2,5,9),true,(239969/500000)⟩⟩,
   .regular ⟨.polynomial 58,[333, 4, 8, 5, 281],⟨areaIndex (0,1,9),true,(108647/500000)⟩⟩, .regular ⟨.polynomial 72,[11, 298, 23, 304, 281],⟨areaIndex (2,3,7),true,(6123/62500)⟩⟩,
   .regular ⟨.polynomial 11,[11, 294, 14, 299, 35],⟨areaIndex (0,2,7),true,(78709/500000)⟩⟩, .regular ⟨.polynomial 76,[6, 295, 17, 300, 36],⟨areaIndex (1,2,7),true,(112789/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[334, 302, 322, 39, 276],⟨areaIndex (0,2,5),true,(115189/1000000)⟩⟩, .regular ⟨.polynomial 78,[325, 59, 319, 6, 39],⟨areaIndex (3,5,8),true,(129431/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 305, 10, 8, 285],⟨areaIndex (1,3,9),true,(224661/1000000)⟩⟩, .regular ⟨.polynomial 62,[26, 327, 290, 17, 299, 328, 28],⟨areaIndex (2,5,8),true,(144223/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(144223/1000000)⟩, ⟨areaIndex (1,3,9),true,(224661/1000000)⟩, ⟨areaIndex (3,5,8),true,(129431/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(115189/1000000)⟩, ⟨areaIndex (1,2,7),true,(112789/1000000)⟩, ⟨areaIndex (0,2,7),true,(78709/500000)⟩,
   ⟨areaIndex (2,3,7),true,(6123/62500)⟩, ⟨areaIndex (0,1,9),true,(108647/500000)⟩, ⟨areaIndex (2,5,9),true,(239969/500000)⟩,
   ⟨areaIndex (2,3,8),true,(410051/1000000)⟩, ⟨areaIndex (1,2,9),true,(37019/125000)⟩, ⟨areaIndex (1,2,4),true,(212601/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 63,[311, 322, 297, 20, 306, 328, 231],⟨areaIndex (0,4,8),true,(13127/125000)⟩⟩, .regular ⟨.polynomial 20,[308, 16, 13, 12, 14, 318, 290],⟨areaIndex (1,4,9),true,(306721/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[20, 314, 309, 34, 14, 6, 289],⟨areaIndex (1,3,7),true,(101279/500000)⟩⟩, .regular ⟨.polynomial 24,[308, 58, 303, 1, 47, 315, 285],⟨areaIndex (4,7,8),true,(98609/500000)⟩⟩,
   .regular ⟨.polynomial 64,[321, 31, 227, 47, 1, 310, 235],⟨areaIndex (1,4,7),true,(115161/500000)⟩⟩, .regular ⟨.polynomial 27,[322, 5, 301, 48, 318, 315, 283],⟨areaIndex (1,3,8),true,(35463/250000)⟩⟩,
   .regular ⟨.polynomial 77,[0, 14, 43, 49, 7, 6, 237],⟨areaIndex (1,8,9),true,(208819/1000000)⟩⟩, .regular ⟨.polynomial 74,[314, 6, 19, 51, 20, 303, 296],⟨areaIndex (4,8,9),true,(56651/250000)⟩⟩,
   .regular ⟨.polynomial 30,[349, 47, 26, 320, 24, 307, 293],⟨areaIndex (0,7,9),true,(164989/1000000)⟩⟩, .regular ⟨.polynomial 31,[319, 321, 325, 308, 52, 48, 294],⟨areaIndex (5,7,9),true,(12569/50000)⟩⟩,
   .regular ⟨.polynomial 32,[33, 338, 4],⟨areaIndex (0,1,3),true,(11831/31250)⟩⟩, .regular ⟨.polynomial 68,[34, 10, 324],⟨areaIndex (0,1,4),true,(85439/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(85439/250000)⟩, ⟨areaIndex (0,1,3),true,(11831/31250)⟩, ⟨areaIndex (5,7,9),true,(12569/50000)⟩,
   ⟨areaIndex (0,7,9),true,(164989/1000000)⟩, ⟨areaIndex (4,8,9),true,(56651/250000)⟩, ⟨areaIndex (1,8,9),true,(208819/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(35463/250000)⟩, ⟨areaIndex (1,4,7),true,(115161/500000)⟩, ⟨areaIndex (4,7,8),true,(98609/500000)⟩,
   ⟨areaIndex (1,3,7),true,(101279/500000)⟩, ⟨areaIndex (1,4,9),true,(306721/1000000)⟩, ⟨areaIndex (0,4,8),true,(13127/125000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 36,[11, 333, 4],⟨areaIndex (0,4,9),true,(21231/50000)⟩⟩, .regular ⟨.polynomial 37,[17, 10, 19],⟨areaIndex (1,2,3),true,(82663/200000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 9, 319],⟨areaIndex (1,2,4),true,(436111/1000000)⟩⟩, .regular ⟨.polynomial 39,[21, 315, 49],⟨areaIndex (2,3,8),true,(41061/100000)⟩⟩,
   .regular ⟨.polynomial 40,[321, 316, 12],⟨areaIndex (2,4,8),true,(191609/500000)⟩⟩, .regular ⟨.polynomial 43,[3],⟨areaIndex (1,2,5),true,(82663/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[307, 2, 346, 38, 307],⟨areaIndex (0,2,8),false,(96759/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[308, 3, 347, 39, 307, 330],⟨areaIndex (2,4,8),false,(551751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[308, 325, 56, 25, 38, 331],⟨areaIndex (2,3,7),true,(98111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[309, 326, 57, 26, 33, 328, 316],⟨areaIndex (3,7,9),true,(7899/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,3, false⟩,[310, 5, 21, 42, 311, 352],⟨areaIndex (0,3,8),false,(263267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[311, 6, 22, 43, 35, 330, 318],⟨areaIndex (3,8,9),true,(230563/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(230563/1000000)⟩, ⟨areaIndex (0,3,8),false,(263267/1000000)⟩, ⟨areaIndex (3,7,9),true,(7899/62500)⟩,
   ⟨areaIndex (2,3,7),true,(98111/1000000)⟩, ⟨areaIndex (2,4,8),false,(551751/1000000)⟩, ⟨areaIndex (0,2,8),false,(96759/250000)⟩,
   ⟨areaIndex (1,2,5),true,(82663/200000)⟩, ⟨areaIndex (2,4,8),true,(191609/500000)⟩, ⟨areaIndex (2,3,8),true,(41061/100000)⟩,
   ⟨areaIndex (1,2,4),true,(436111/1000000)⟩, ⟨areaIndex (1,2,3),true,(82663/200000)⟩, ⟨areaIndex (0,4,9),true,(21231/50000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[306, 323, 336, 28, 12, 41, 11],⟨areaIndex (0,4,7),true,(451491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[307, 324, 337, 29, 48, 45, 346],⟨areaIndex (0,7,8),true,(32773/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[308, 325, 338, 30, 20, 10, 2],⟨areaIndex (3,7,8),true,(28303/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[258, 29, 27, 11, 13, 9],⟨areaIndex (1,2,8),true,(126417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[42, 1, 328, 7, 369, 17, 51],⟨areaIndex (0,1,7),true,(146831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[307, 257, 29, 12, 307],⟨areaIndex (4,5,8),false,(44267/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[10, 26, 330, 335, 47, 50],⟨areaIndex (0,2,7),true,(158669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[11, 27, 331, 336, 320, 361, 8],⟨areaIndex (0,3,7),false,(123269/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[12, 28, 332, 337, 17, 4],⟨areaIndex (1,2,7),true,(29031/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[13, 29, 333, 338, 339, 33],⟨areaIndex (2,5,7),true,(70643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[14, 30, 334, 339, 263, 53],⟨areaIndex (3,4,7),false,(4891/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[15, 31, 335, 340, 266, 332, 56],⟨areaIndex (3,5,7),false,(40117/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(40117/62500)⟩, ⟨areaIndex (3,4,7),false,(4891/20000)⟩, ⟨areaIndex (2,5,7),true,(70643/500000)⟩,
   ⟨areaIndex (1,2,7),true,(29031/250000)⟩, ⟨areaIndex (0,3,7),false,(123269/200000)⟩, ⟨areaIndex (0,2,7),true,(158669/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(44267/125000)⟩, ⟨areaIndex (0,1,7),true,(146831/1000000)⟩, ⟨areaIndex (1,2,8),true,(126417/500000)⟩,
   ⟨areaIndex (3,7,8),true,(28303/125000)⟩, ⟨areaIndex (0,7,8),true,(32773/250000)⟩, ⟨areaIndex (0,4,7),true,(451491/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[16, 32, 336, 341, 314, 6],⟨areaIndex (4,5,7),false,(644081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 328, 10, 39, 26, 375, 8],⟨areaIndex (0,1,8),true,(145233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 329, 11, 40, 24, 20, 5],⟨areaIndex (1,2,8),true,(264019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,5, true⟩,[3, 330, 12, 41, 3],⟨areaIndex (3,5,8),false,(20153/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 331, 36, 268, 57, 43, 9],⟨areaIndex (0,2,8),true,(13401/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 332, 37, 269, 271, 6],⟨areaIndex (3,4,8),false,(61739/250000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 342],⟨areaIndex (0,2,3),true,(365471/500000)⟩⟩, .regular ⟨.polynomial 47,[17, 343],⟨areaIndex (0,2,4),true,(365471/500000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 372, 38],⟨areaIndex (0,1,3),true,(76017/200000)⟩⟩, .regular ⟨.polynomial 49,[7, 44, 358],⟨areaIndex (0,1,4),true,(343249/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[335, 5, 374],⟨areaIndex (2,3,8),false,(58323/100000)⟩⟩, .regular ⟨.polynomial 51,[16, 38, 346],⟨areaIndex (0,2,9),true,(208329/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(208329/500000)⟩, ⟨areaIndex (2,3,8),false,(58323/100000)⟩, ⟨areaIndex (0,1,4),true,(343249/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(76017/200000)⟩, ⟨areaIndex (0,2,4),true,(365471/500000)⟩, ⟨areaIndex (0,2,3),true,(365471/500000)⟩,
   ⟨areaIndex (3,4,8),false,(61739/250000)⟩, ⟨areaIndex (0,2,8),true,(13401/62500)⟩, ⟨areaIndex (3,5,8),false,(20153/62500)⟩,
   ⟨areaIndex (1,2,8),true,(264019/1000000)⟩, ⟨areaIndex (0,1,8),true,(145233/1000000)⟩, ⟨areaIndex (4,5,7),false,(644081/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 52,[376, 369, 24],⟨areaIndex (0,3,9),true,(416563/1000000)⟩⟩, .regular ⟨.polynomial 70,[16, 46, 28],⟨areaIndex (1,2,3),true,(416793/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[17, 45, 355],⟨areaIndex (1,2,4),true,(219723/500000)⟩⟩, .regular ⟨.polynomial 53,[30, 351, 24],⟨areaIndex (2,3,8),true,(83507/200000)⟩⟩,
   .regular ⟨.polynomial 56,[18, 351, 42],⟨areaIndex (2,5,9),true,(242833/500000)⟩⟩, .regular ⟨.polynomial 72,[10, 358, 22, 364, 341],⟨areaIndex (2,3,7),true,(98423/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[10, 354, 13, 359, 34],⟨areaIndex (0,2,7),true,(9959/62500)⟩⟩, .regular ⟨.polynomial 76,[4, 355, 16, 360, 35],⟨areaIndex (1,2,7),true,(29643/250000)⟩⟩,
   .regular ⟨.polynomial 79,[11, 363, 7, 6, 345],⟨areaIndex (1,3,9),true,(1877/8000)⟩⟩, .regular ⟨.polynomial 60,[395, 363, 383, 39, 337],⟨areaIndex (0,2,5),true,(116813/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[386, 58, 380, 6, 39],⟨areaIndex (3,5,8),true,(134983/1000000)⟩⟩, .regular ⟨.polynomial 62,[25, 387, 350, 16, 359, 388, 27],⟨areaIndex (2,5,8),true,(72821/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(72821/500000)⟩, ⟨areaIndex (3,5,8),true,(134983/1000000)⟩, ⟨areaIndex (0,2,5),true,(116813/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(1877/8000)⟩, ⟨areaIndex (1,2,7),true,(29643/250000)⟩, ⟨areaIndex (0,2,7),true,(9959/62500)⟩,
   ⟨areaIndex (2,3,7),true,(98423/1000000)⟩, ⟨areaIndex (2,5,9),true,(242833/500000)⟩, ⟨areaIndex (2,3,8),true,(83507/200000)⟩,
   ⟨areaIndex (1,2,4),true,(219723/500000)⟩, ⟨areaIndex (1,2,3),true,(416793/1000000)⟩, ⟨areaIndex (0,3,9),true,(416563/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 63,[371, 382, 357, 19, 366, 388, 291],⟨areaIndex (0,4,8),true,(105287/1000000)⟩⟩, .regular ⟨.polynomial 20,[368, 15, 12, 10, 13, 378, 350],⟨areaIndex (1,4,9),true,(317621/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[19, 374, 369, 33, 13, 6, 349],⟨areaIndex (1,3,7),true,(104037/500000)⟩⟩, .regular ⟨.polynomial 24,[368, 56, 363, 1, 46, 375, 345],⟨areaIndex (4,7,8),true,(204417/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[381, 30, 287, 46, 1, 370, 295],⟨areaIndex (1,4,7),true,(236747/1000000)⟩⟩, .regular ⟨.polynomial 27,[382, 5, 361, 47, 378, 375, 343],⟨areaIndex (1,3,8),true,(143739/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[0, 13, 42, 48, 9, 6, 297],⟨areaIndex (1,8,9),true,(54927/250000)⟩⟩, .regular ⟨.polynomial 74,[374, 6, 18, 50, 19, 363, 356],⟨areaIndex (4,8,9),true,(46747/200000)⟩⟩,
   .regular ⟨.polynomial 30,[409, 46, 25, 380, 23, 367, 353],⟨areaIndex (0,7,9),true,(8291/50000)⟩⟩, .regular ⟨.polynomial 31,[379, 381, 385, 368, 51, 47, 354],⟨areaIndex (5,7,9),true,(127393/500000)⟩⟩,
   .regular ⟨.polynomial 32,[32, 398, 4],⟨areaIndex (0,1,3),true,(95493/250000)⟩⟩, .regular ⟨.polynomial 68,[33, 10, 384],⟨areaIndex (0,1,4),true,(2147/6250)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(2147/6250)⟩, ⟨areaIndex (0,1,3),true,(95493/250000)⟩, ⟨areaIndex (5,7,9),true,(127393/500000)⟩,
   ⟨areaIndex (0,7,9),true,(8291/50000)⟩, ⟨areaIndex (4,8,9),true,(46747/200000)⟩, ⟨areaIndex (1,8,9),true,(54927/250000)⟩,
   ⟨areaIndex (1,3,8),true,(143739/1000000)⟩, ⟨areaIndex (1,4,7),true,(236747/1000000)⟩, ⟨areaIndex (4,7,8),true,(204417/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(104037/500000)⟩, ⟨areaIndex (1,4,9),true,(317621/1000000)⟩, ⟨areaIndex (0,4,8),true,(105287/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 36,[11, 393, 4],⟨areaIndex (0,4,9),true,(216011/500000)⟩⟩, .regular ⟨.polynomial 37,[17, 10, 19],⟨areaIndex (1,2,3),true,(425069/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 9, 379],⟨areaIndex (1,2,4),true,(448319/1000000)⟩⟩, .regular ⟨.polynomial 80,[23, 15, 16],⟨areaIndex (2,3,5),true,(8727/12500)⟩⟩,
   .regular ⟨.polynomial 39,[22, 376, 49],⟨areaIndex (2,3,8),true,(417847/1000000)⟩⟩, .regular ⟨.polynomial 40,[382, 377, 13],⟨areaIndex (2,4,8),true,(390417/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4],⟨areaIndex (1,2,5),true,(425069/1000000)⟩⟩, .regular ⟨.polynomial 44,[3],⟨areaIndex (3,4,5),false,(3773/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[369, 3, 408, 39, 369],⟨areaIndex (0,2,8),false,(379799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[370, 4, 409, 40, 369, 392],⟨areaIndex (2,4,8),false,(274391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[370, 387, 57, 27, 39, 393],⟨areaIndex (2,3,7),true,(98513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[371, 388, 58, 28, 34, 390, 378],⟨areaIndex (3,7,9),true,(127133/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(127133/1000000)⟩, ⟨areaIndex (2,3,7),true,(98513/1000000)⟩, ⟨areaIndex (2,4,8),false,(274391/500000)⟩,
   ⟨areaIndex (0,2,8),false,(379799/1000000)⟩, ⟨areaIndex (3,4,5),false,(3773/12500)⟩, ⟨areaIndex (1,2,5),true,(425069/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(390417/1000000)⟩, ⟨areaIndex (2,3,8),true,(417847/1000000)⟩, ⟨areaIndex (2,3,5),true,(8727/12500)⟩,
   ⟨areaIndex (1,2,4),true,(448319/1000000)⟩, ⟨areaIndex (1,2,3),true,(425069/1000000)⟩, ⟨areaIndex (0,4,9),true,(216011/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,3, false⟩,[372, 6, 23, 43, 373, 414],⟨areaIndex (0,3,8),false,(126497/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,5, false⟩,[373, 7, 24, 44, 423, 368, 365],⟨areaIndex (1,5,8),false,(437351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[374, 8, 25, 45, 37, 393, 381],⟨areaIndex (3,8,9),true,(236293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[369, 386, 399, 31, 16, 44, 38],⟨areaIndex (0,3,7),true,(470303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[370, 387, 400, 32, 16, 44, 15],⟨areaIndex (0,4,7),true,(455937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[371, 388, 401, 33, 51, 48, 410],⟨areaIndex (0,7,8),true,(66011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[372, 389, 402, 34, 24, 13, 3],⟨areaIndex (3,7,8),true,(115927/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[322, 32, 31, 14, 17, 12],⟨areaIndex (1,2,8),true,(264081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[45, 1, 392, 9, 433, 21, 54],⟨areaIndex (0,1,7),true,(147901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[371, 321, 33, 15, 371],⟨areaIndex (4,5,8),false,(172759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[12, 30, 394, 399, 50, 53],⟨areaIndex (0,2,7),true,(80103/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[13, 31, 395, 400, 384, 425, 10],⟨areaIndex (0,3,7),false,(1916/3125)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(1916/3125)⟩, ⟨areaIndex (0,2,7),true,(80103/500000)⟩, ⟨areaIndex (4,5,8),false,(172759/500000)⟩,
   ⟨areaIndex (0,1,7),true,(147901/1000000)⟩, ⟨areaIndex (1,2,8),true,(264081/1000000)⟩, ⟨areaIndex (3,7,8),true,(115927/500000)⟩,
   ⟨areaIndex (0,7,8),true,(66011/500000)⟩, ⟨areaIndex (0,4,7),true,(455937/1000000)⟩, ⟨areaIndex (0,3,7),true,(470303/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(236293/1000000)⟩, ⟨areaIndex (1,5,8),false,(437351/1000000)⟩, ⟨areaIndex (0,3,8),false,(126497/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[14, 32, 396, 401, 21, 4],⟨areaIndex (1,2,7),true,(120727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[15, 33, 397, 402, 403, 37],⟨areaIndex (2,5,7),true,(14229/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[16, 34, 398, 403, 327, 56],⟨areaIndex (3,4,7),false,(122069/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[17, 35, 399, 404, 330, 396, 59],⟨areaIndex (3,5,7),false,(79809/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[18, 36, 400, 405, 378, 6],⟨areaIndex (4,5,7),false,(80167/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 392, 10, 42, 30, 439, 8],⟨areaIndex (0,1,8),true,(73349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[2, 393, 11, 43, 28, 23, 5],⟨areaIndex (1,2,8),true,(11023/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,5, true⟩,[3, 394, 12, 44, 3],⟨areaIndex (3,5,8),false,(156809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 395, 40, 332, 60, 46, 9],⟨areaIndex (0,2,8),true,(108203/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 396, 41, 333, 25, 6],⟨areaIndex (3,4,8),false,(244057/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 406],⟨areaIndex (0,2,3),true,(22871/31250)⟩⟩, .regular ⟨.polynomial 47,[17, 407],⟨areaIndex (0,2,4),true,(22871/31250)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(22871/31250)⟩, ⟨areaIndex (0,2,3),true,(22871/31250)⟩, ⟨areaIndex (3,4,8),false,(244057/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(108203/500000)⟩, ⟨areaIndex (3,5,8),false,(156809/500000)⟩, ⟨areaIndex (1,2,8),true,(11023/40000)⟩,
   ⟨areaIndex (0,1,8),true,(73349/500000)⟩, ⟨areaIndex (4,5,7),false,(80167/125000)⟩, ⟨areaIndex (3,5,7),false,(79809/125000)⟩,
   ⟨areaIndex (3,4,7),false,(122069/500000)⟩, ⟨areaIndex (2,5,7),true,(14229/100000)⟩, ⟨areaIndex (1,2,7),true,(120727/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 48,[6, 436, 42],⟨areaIndex (0,1,3),true,(383437/1000000)⟩⟩, .regular ⟨.polynomial 49,[7, 48, 422],⟨areaIndex (0,1,4),true,(68997/200000)⟩⟩,
   .regular ⟨.polynomial 50,[399, 5, 438],⟨areaIndex (2,3,8),false,(14531/25000)⟩⟩, .regular ⟨.polynomial 0,[399, 16, 416],⟨areaIndex (0,4,7),false,(628371/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 43, 411],⟨areaIndex (0,2,9),true,(209513/500000)⟩⟩, .regular ⟨.polynomial 52,[441, 434, 26],⟨areaIndex (0,3,9),true,(422293/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[17, 51, 31],⟨areaIndex (1,2,3),true,(213657/500000)⟩⟩, .regular ⟨.polynomial 71,[18, 50, 420],⟨areaIndex (1,2,4),true,(225237/500000)⟩⟩,
   .regular ⟨.polynomial 81,[39, 56, 57],⟨areaIndex (2,3,5),true,(87309/125000)⟩⟩, .regular ⟨.polynomial 53,[34, 417, 26],⟨areaIndex (2,3,8),true,(423367/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[20, 417, 48],⟨areaIndex (2,5,9),true,(122519/250000)⟩⟩, .regular ⟨.polynomial 11,[11, 419, 14, 424, 37],⟨areaIndex (0,2,7),true,(160701/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(160701/1000000)⟩, ⟨areaIndex (2,5,9),true,(122519/250000)⟩, ⟨areaIndex (2,3,8),true,(423367/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(87309/125000)⟩, ⟨areaIndex (1,2,4),true,(225237/500000)⟩, ⟨areaIndex (1,2,3),true,(213657/500000)⟩,
   ⟨areaIndex (0,3,9),true,(422293/1000000)⟩, ⟨areaIndex (0,2,9),true,(209513/500000)⟩, ⟨areaIndex (0,4,7),false,(628371/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(14531/25000)⟩, ⟨areaIndex (0,1,4),true,(68997/200000)⟩, ⟨areaIndex (0,1,3),true,(383437/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 76,[4, 420, 17, 425, 38],⟨areaIndex (1,2,7),true,(769/6250)⟩⟩, .regular ⟨.polynomial 79,[12, 428, 7, 6, 410],⟨areaIndex (1,3,9),true,(48529/200000)⟩⟩,
   .regular ⟨.polynomial 82,[460, 62, 444, 43, 36],⟨areaIndex (0,2,5),true,(60679/500000)⟩⟩, .regular ⟨.polynomial 83,[3, 346, 35, 428, 11],⟨areaIndex (2,3,7),true,(12359/125000)⟩⟩,
   .regular ⟨.polynomial 78,[452, 64, 446, 6, 43],⟨areaIndex (3,5,8),true,(139331/1000000)⟩⟩, .regular ⟨.polynomial 62,[27, 453, 416, 18, 425, 454, 29],⟨areaIndex (2,5,8),true,(73351/500000)⟩⟩,
   .regular ⟨.polynomial 63,[437, 448, 423, 21, 432, 454, 357],⟨areaIndex (0,4,8),true,(105491/1000000)⟩⟩, .regular ⟨.polynomial 20,[434, 17, 13, 11, 14, 444, 416],⟨areaIndex (1,4,9),true,(326291/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[21, 440, 435, 35, 14, 7, 415],⟨areaIndex (1,3,7),true,(42489/200000)⟩⟩, .regular ⟨.polynomial 24,[434, 62, 429, 1, 51, 441, 411],⟨areaIndex (4,7,8),true,(21043/100000)⟩⟩,
   .regular ⟨.polynomial 64,[447, 32, 353, 51, 1, 436, 361],⟨areaIndex (1,4,7),true,(48351/200000)⟩⟩, .regular ⟨.polynomial 27,[448, 5, 427, 52, 444, 14, 409],⟨areaIndex (1,3,8),true,(145647/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(145647/1000000)⟩, ⟨areaIndex (1,4,7),true,(48351/200000)⟩, ⟨areaIndex (4,7,8),true,(21043/100000)⟩,
   ⟨areaIndex (1,3,7),true,(42489/200000)⟩, ⟨areaIndex (1,4,9),true,(326291/1000000)⟩, ⟨areaIndex (0,4,8),true,(105491/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(73351/500000)⟩, ⟨areaIndex (3,5,8),true,(139331/1000000)⟩, ⟨areaIndex (2,3,7),true,(12359/125000)⟩,
   ⟨areaIndex (0,2,5),true,(60679/500000)⟩, ⟨areaIndex (1,3,9),true,(48529/200000)⟩, ⟨areaIndex (1,2,7),true,(769/6250)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 77,[0, 13, 45, 53, 10, 6, 363],⟨areaIndex (1,8,9),true,(114341/500000)⟩⟩, .regular ⟨.polynomial 74,[440, 6, 19, 55, 20, 429, 422],⟨areaIndex (4,8,9),true,(119941/500000)⟩⟩,
   .regular ⟨.polynomial 30,[475, 50, 27, 446, 25, 433, 419],⟨areaIndex (0,7,9),true,(83247/500000)⟩⟩, .regular ⟨.polynomial 31,[18, 447, 451, 434, 56, 51, 420],⟨areaIndex (5,7,9),true,(51597/200000)⟩⟩,
   .regular ⟨.polynomial 32,[34, 464, 4],⟨areaIndex (0,1,3),true,(77069/200000)⟩⟩, .regular ⟨.polynomial 68,[35, 10, 450],⟨areaIndex (0,1,4),true,(345189/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[33, 466, 20],⟨areaIndex (0,2,3),true,(732773/1000000)⟩⟩, .regular ⟨.polynomial 36,[12, 460, 5],⟨areaIndex (0,4,9),true,(438373/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 11, 16],⟨areaIndex (1,2,3),true,(434357/1000000)⟩⟩, .regular ⟨.polynomial 38,[20, 10, 446],⟨areaIndex (1,2,4),true,(91559/200000)⟩⟩,
   .regular ⟨.polynomial 80,[24, 16, 17],⟨areaIndex (2,3,5),true,(3547/5000)⟩⟩, .regular ⟨.polynomial 39,[19, 443, 52],⟨areaIndex (2,3,8),true,(211863/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(211863/500000)⟩, ⟨areaIndex (2,3,5),true,(3547/5000)⟩, ⟨areaIndex (1,2,4),true,(91559/200000)⟩,
   ⟨areaIndex (1,2,3),true,(434357/1000000)⟩, ⟨areaIndex (0,4,9),true,(438373/1000000)⟩, ⟨areaIndex (0,2,3),true,(732773/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(345189/1000000)⟩, ⟨areaIndex (0,1,3),true,(77069/200000)⟩, ⟨areaIndex (5,7,9),true,(51597/200000)⟩,
   ⟨areaIndex (0,7,9),true,(83247/500000)⟩, ⟨areaIndex (4,8,9),true,(119941/500000)⟩, ⟨areaIndex (1,8,9),true,(114341/500000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 40,[449, 444, 14],⟨areaIndex (2,4,8),true,(39643/100000)⟩⟩, .regular ⟨.polynomial 84,[44, 15, 436],⟨areaIndex (4,5,8),false,(168953/500000)⟩⟩,
   .regular ⟨.polynomial 43,[5],⟨areaIndex (1,2,5),true,(434357/1000000)⟩⟩, .regular ⟨.polynomial 44,[4],⟨areaIndex (3,4,5),false,(1453/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[437, 4, 476, 43, 437],⟨areaIndex (0,2,8),false,(2337/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[438, 5, 477, 44, 437, 460],⟨areaIndex (2,4,8),false,(136637/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[438, 455, 61, 30, 11, 461],⟨areaIndex (2,3,7),true,(98889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[439, 456, 62, 31, 37, 458, 446],⟨areaIndex (3,7,9),true,(63869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,3, false⟩,[440, 7, 25, 47, 441, 482],⟨areaIndex (0,3,8),false,(122331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,5, false⟩,[441, 8, 26, 48, 491, 436, 433],⟨areaIndex (1,5,8),false,(430679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[442, 9, 27, 49, 40, 461, 449],⟨areaIndex (3,8,9),true,(241077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[437, 454, 467, 34, 18, 16, 41],⟨areaIndex (0,3,7),true,(474403/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(474403/1000000)⟩, ⟨areaIndex (3,8,9),true,(241077/1000000)⟩, ⟨areaIndex (1,5,8),false,(430679/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(122331/500000)⟩, ⟨areaIndex (3,7,9),true,(63869/500000)⟩, ⟨areaIndex (2,3,7),true,(98889/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(136637/250000)⟩, ⟨areaIndex (0,2,8),false,(2337/6250)⟩, ⟨areaIndex (3,4,5),false,(1453/5000)⟩,
   ⟨areaIndex (1,2,5),true,(434357/1000000)⟩, ⟨areaIndex (4,5,8),false,(168953/500000)⟩, ⟨areaIndex (2,4,8),true,(39643/100000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[438, 455, 468, 35, 18, 48, 16],⟨areaIndex (0,4,7),true,(114947/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[439, 456, 469, 36, 55, 52, 478],⟨areaIndex (0,7,8),true,(66399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[440, 457, 470, 37, 26, 14, 3],⟨areaIndex (3,7,8),true,(59127/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[48, 0, 459, 8, 500, 22, 57],⟨areaIndex (0,1,7),true,(148911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[10, 30, 460, 465, 52, 55],⟨areaIndex (0,2,7),true,(161357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[11, 31, 461, 466, 450, 491, 8],⟨areaIndex (0,3,7),false,(76321/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[12, 32, 462, 467, 20, 59],⟨areaIndex (1,2,7),true,(124789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[13, 33, 463, 468, 469, 37],⟨areaIndex (2,5,7),true,(35763/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[14, 34, 464, 469, 393, 58],⟨areaIndex (3,4,7),false,(3803/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[15, 35, 465, 470, 396, 462, 61],⟨areaIndex (3,5,7),false,(19871/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,8, true⟩,[16, 36, 466, 471, 55, 462],⟨areaIndex (3,7,8),false,(367609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[17, 37, 467, 472, 445, 21],⟨areaIndex (4,5,7),false,(639059/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(639059/1000000)⟩, ⟨areaIndex (3,7,8),false,(367609/1000000)⟩, ⟨areaIndex (3,5,7),false,(19871/31250)⟩,
   ⟨areaIndex (3,4,7),false,(3803/15625)⟩, ⟨areaIndex (2,5,7),true,(35763/250000)⟩, ⟨areaIndex (1,2,7),true,(124789/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(76321/125000)⟩, ⟨areaIndex (0,2,7),true,(161357/1000000)⟩, ⟨areaIndex (0,1,7),true,(148911/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(59127/250000)⟩, ⟨areaIndex (0,7,8),true,(66399/500000)⟩, ⟨areaIndex (0,4,7),true,(114947/250000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 459, 9, 43, 31, 506, 8],⟨areaIndex (0,1,8),true,(18501/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 460, 10, 44, 28, 22, 6],⟨areaIndex (1,2,8),true,(142603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,5, true⟩,[4, 461, 11, 45, 4],⟨areaIndex (3,5,8),false,(76591/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 462, 41, 399, 63, 48, 10],⟨areaIndex (0,2,8),true,(13747/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 463, 42, 400, 24, 7],⟨areaIndex (3,4,8),false,(47361/200000)⟩⟩, .regular ⟨.polynomial 47,[15, 473],⟨areaIndex (0,2,4),true,(91581/125000)⟩⟩,
   .regular ⟨.polynomial 48,[5, 502, 42],⟨areaIndex (0,1,3),true,(77331/200000)⟩⟩, .regular ⟨.polynomial 49,[6, 48, 488],⟨areaIndex (0,1,4),true,(346499/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 504, 32],⟨areaIndex (0,2,3),true,(368339/500000)⟩⟩, .regular ⟨.polynomial 50,[466, 5, 505],⟨areaIndex (2,3,8),false,(288847/500000)⟩⟩,
   .regular ⟨.polynomial 0,[466, 17, 483],⟨areaIndex (0,4,7),false,(31361/50000)⟩⟩, .regular ⟨.polynomial 51,[18, 44, 478],⟨areaIndex (0,2,9),true,(420851/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(420851/1000000)⟩, ⟨areaIndex (0,4,7),false,(31361/50000)⟩, ⟨areaIndex (2,3,8),false,(288847/500000)⟩,
   ⟨areaIndex (0,2,3),true,(368339/500000)⟩, ⟨areaIndex (0,1,4),true,(346499/1000000)⟩, ⟨areaIndex (0,1,3),true,(77331/200000)⟩,
   ⟨areaIndex (0,2,4),true,(91581/125000)⟩, ⟨areaIndex (3,4,8),false,(47361/200000)⟩, ⟨areaIndex (0,2,8),true,(13747/62500)⟩,
   ⟨areaIndex (3,5,8),false,(76591/250000)⟩, ⟨areaIndex (1,2,8),true,(142603/500000)⟩, ⟨areaIndex (0,1,8),true,(18501/125000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 52,[508, 501, 25],⟨areaIndex (0,3,9),true,(427077/1000000)⟩⟩, .regular ⟨.polynomial 70,[18, 52, 30],⟨areaIndex (1,2,3),true,(436123/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[19, 51, 487],⟨areaIndex (1,2,4),true,(57443/125000)⟩⟩, .regular ⟨.polynomial 81,[39, 57, 58],⟨areaIndex (2,3,5),true,(709759/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[33, 484, 25],⟨areaIndex (2,3,8),true,(428397/1000000)⟩⟩, .regular ⟨.polynomial 54,[40, 59, 413],⟨areaIndex (2,4,5),true,(698887/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[22, 485, 50],⟨areaIndex (2,5,9),true,(494037/1000000)⟩⟩, .regular ⟨.polynomial 85,[62, 28, 478],⟨areaIndex (3,5,7),true,(468839/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[14, 488, 16, 493, 38],⟨areaIndex (0,2,7),true,(162093/1000000)⟩⟩, .regular ⟨.polynomial 76,[6, 489, 19, 494, 39],⟨areaIndex (1,2,7),true,(5069/40000)⟩⟩,
   .regular ⟨.polynomial 79,[15, 497, 9, 8, 479],⟨areaIndex (1,3,9),true,(249501/1000000)⟩⟩, .regular ⟨.polynomial 82,[529, 65, 513, 44, 37],⟨areaIndex (0,2,5),true,(3921/31250)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(3921/31250)⟩, ⟨areaIndex (1,3,9),true,(249501/1000000)⟩, ⟨areaIndex (1,2,7),true,(5069/40000)⟩,
   ⟨areaIndex (0,2,7),true,(162093/1000000)⟩, ⟨areaIndex (3,5,7),true,(468839/1000000)⟩, ⟨areaIndex (2,5,9),true,(494037/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(698887/1000000)⟩, ⟨areaIndex (2,3,8),true,(428397/1000000)⟩, ⟨areaIndex (2,3,5),true,(709759/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(57443/125000)⟩, ⟨areaIndex (1,2,3),true,(436123/1000000)⟩, ⟨areaIndex (0,3,9),true,(427077/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 83,[3, 415, 36, 497, 13],⟨areaIndex (2,3,7),true,(19983/200000)⟩⟩, .regular ⟨.polynomial 86,[0, 484, 493, 5, 26],⟨areaIndex (2,5,7),true,(71943/500000)⟩⟩,
   .regular ⟨.polynomial 78,[522, 68, 516, 9, 45],⟨areaIndex (3,5,8),true,(35759/250000)⟩⟩, .regular ⟨.polynomial 62,[1, 523, 486, 18, 495, 524, 33],⟨areaIndex (2,5,8),true,(14829/100000)⟩⟩,
   .regular ⟨.polynomial 63,[507, 518, 493, 24, 10, 524, 427],⟨areaIndex (0,4,8),true,(26589/250000)⟩⟩, .regular ⟨.polynomial 20,[504, 21, 16, 14, 17, 514, 486],⟨areaIndex (1,4,9),true,(20847/62500)⟩⟩,
   .regular ⟨.polynomial 21,[21, 510, 505, 38, 17, 8, 485],⟨areaIndex (1,3,7),true,(108369/500000)⟩⟩, .regular ⟨.polynomial 24,[504, 66, 499, 1, 54, 511, 481],⟨areaIndex (4,7,8),true,(21543/100000)⟩⟩,
   .regular ⟨.polynomial 64,[517, 6, 423, 53, 1, 14, 431],⟨areaIndex (1,4,7),true,(123833/500000)⟩⟩, .regular ⟨.polynomial 27,[518, 5, 497, 54, 514, 17, 479],⟨areaIndex (1,3,8),true,(148111/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[50, 55, 514, 18, 11, 8, 479],⟨areaIndex (1,3,7),true,(108663/500000)⟩⟩, .regular ⟨.polynomial 77,[1, 16, 48, 56, 12, 7, 434],⟨areaIndex (1,8,9),true,(236917/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(236917/1000000)⟩, ⟨areaIndex (1,3,7),true,(108663/500000)⟩, ⟨areaIndex (1,3,8),true,(148111/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(123833/500000)⟩, ⟨areaIndex (4,7,8),true,(21543/100000)⟩, ⟨areaIndex (1,3,7),true,(108369/500000)⟩,
   ⟨areaIndex (1,4,9),true,(20847/62500)⟩, ⟨areaIndex (0,4,8),true,(26589/250000)⟩, ⟨areaIndex (2,5,8),true,(14829/100000)⟩,
   ⟨areaIndex (3,5,8),true,(35759/250000)⟩, ⟨areaIndex (2,5,7),true,(71943/500000)⟩, ⟨areaIndex (2,3,7),true,(19983/200000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 74,[511, 7, 23, 59, 24, 500, 493],⟨areaIndex (4,8,9),true,(245143/1000000)⟩⟩, .regular ⟨.polynomial 30,[546, 53, 28, 517, 30, 504, 490],⟨areaIndex (0,7,9),true,(3353/20000)⟩⟩,
   .regular ⟨.polynomial 31,[22, 518, 522, 505, 59, 54, 491],⟨areaIndex (5,7,9),true,(130789/500000)⟩⟩, .regular ⟨.polynomial 32,[38, 535, 5],⟨areaIndex (0,1,3),true,(389119/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[39, 11, 521],⟨areaIndex (0,1,4),true,(86841/250000)⟩⟩, .regular ⟨.polynomial 33,[37, 537, 24],⟨areaIndex (0,2,3),true,(741349/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 531, 5],⟨areaIndex (0,4,9),true,(444499/1000000)⟩⟩, .regular ⟨.polynomial 37,[21, 8, 18],⟨areaIndex (1,2,3),true,(221983/500000)⟩⟩,
   .regular ⟨.polynomial 38,[22, 11, 517],⟨areaIndex (1,2,4),true,(467391/1000000)⟩⟩, .regular ⟨.polynomial 80,[28, 17, 18],⟨areaIndex (2,3,5),true,(719723/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[21, 514, 55],⟨areaIndex (2,3,8),true,(429423/1000000)⟩⟩, .regular ⟨.polynomial 87,[70, 19, 443],⟨areaIndex (2,4,5),true,(28019/40000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(28019/40000)⟩, ⟨areaIndex (2,3,8),true,(429423/1000000)⟩, ⟨areaIndex (2,3,5),true,(719723/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(467391/1000000)⟩, ⟨areaIndex (1,2,3),true,(221983/500000)⟩, ⟨areaIndex (0,4,9),true,(444499/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(741349/1000000)⟩, ⟨areaIndex (0,1,4),true,(86841/250000)⟩, ⟨areaIndex (0,1,3),true,(389119/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(130789/500000)⟩, ⟨areaIndex (0,7,9),true,(3353/20000)⟩, ⟨areaIndex (4,8,9),true,(245143/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 40,[521, 516, 16],⟨areaIndex (2,4,8),true,(40143/100000)⟩⟩, .regular ⟨.polynomial 84,[49, 17, 508],⟨areaIndex (4,5,8),false,(330629/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[6],⟨areaIndex (1,2,5),true,(221983/500000)⟩⟩, .regular ⟨.polynomial 44,[5],⟨areaIndex (3,4,5),false,(280277/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[4],⟨areaIndex (2,3,4),false,(11981/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[510, 6, 549, 49, 510],⟨areaIndex (0,2,8),false,(368223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[511, 7, 550, 50, 510, 533],⟨areaIndex (2,4,8),false,(542567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[512, 8, 551, 51, 549, 7, 520],⟨areaIndex (4,5,8),true,(156431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[512, 529, 67, 35, 14, 535],⟨areaIndex (2,3,7),true,(99981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[513, 530, 68, 36, 44, 532, 520],⟨areaIndex (3,7,9),true,(64121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,3, false⟩,[514, 9, 29, 54, 515, 556],⟨areaIndex (0,3,8),false,(58897/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,4, false⟩,[515, 10, 30, 55, 515],⟨areaIndex (0,4,8),false,(52039/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(52039/200000)⟩, ⟨areaIndex (0,3,8),false,(58897/250000)⟩, ⟨areaIndex (3,7,9),true,(64121/500000)⟩,
   ⟨areaIndex (2,3,7),true,(99981/1000000)⟩, ⟨areaIndex (4,5,8),true,(156431/1000000)⟩, ⟨areaIndex (2,4,8),false,(542567/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(368223/1000000)⟩, ⟨areaIndex (2,3,4),false,(11981/40000)⟩, ⟨areaIndex (3,4,5),false,(280277/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(221983/500000)⟩, ⟨areaIndex (4,5,8),false,(330629/1000000)⟩, ⟨areaIndex (2,4,8),true,(40143/100000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,1,5, false⟩,[516, 11, 31, 56, 566, 511, 508],⟨areaIndex (1,5,8),false,(53131/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[517, 12, 32, 57, 48, 536, 524],⟨areaIndex (3,8,9),true,(245123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[512, 529, 542, 40, 22, 20, 49],⟨areaIndex (0,3,7),true,(95979/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[513, 530, 543, 41, 22, 57, 20],⟨areaIndex (0,4,7),true,(57961/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[514, 531, 544, 42, 63, 60, 553],⟨areaIndex (0,7,8),true,(133889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[515, 532, 545, 43, 31, 18, 3],⟨areaIndex (3,7,8),true,(241033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[56, 0, 534, 9, 575, 26, 65],⟨areaIndex (0,1,7),true,(15019/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[12, 35, 535, 540, 61, 63],⟨areaIndex (0,2,7),true,(81641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[13, 36, 536, 541, 525, 566, 9],⟨areaIndex (0,3,7),false,(606957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,4, false⟩,[14, 37, 537, 542, 525, 9],⟨areaIndex (0,4,7),false,(623959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[15, 38, 538, 543, 16, 41],⟨areaIndex (0,7,8),false,(223761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[16, 39, 539, 544, 26, 69],⟨areaIndex (1,2,7),true,(129/1000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(129/1000)⟩, ⟨areaIndex (0,7,8),false,(223761/1000000)⟩, ⟨areaIndex (0,4,7),false,(623959/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(606957/1000000)⟩, ⟨areaIndex (0,2,7),true,(81641/500000)⟩, ⟨areaIndex (0,1,7),true,(15019/100000)⟩,
   ⟨areaIndex (3,7,8),true,(241033/1000000)⟩, ⟨areaIndex (0,7,8),true,(133889/1000000)⟩, ⟨areaIndex (0,4,7),true,(57961/125000)⟩,
   ⟨areaIndex (0,3,7),true,(95979/200000)⟩, ⟨areaIndex (3,8,9),true,(245123/1000000)⟩, ⟨areaIndex (1,5,8),false,(53131/125000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[17, 40, 540, 545, 24, 44],⟨areaIndex (2,5,7),true,(36371/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[18, 41, 541, 546, 20, 68],⟨areaIndex (3,4,7),false,(118717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[19, 42, 542, 547, 473, 539, 71],⟨areaIndex (3,5,7),false,(1977/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,8, true⟩,[20, 43, 543, 548, 65, 539],⟨areaIndex (3,7,8),false,(5683/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[21, 44, 544, 549, 522, 26],⟨areaIndex (4,5,7),false,(9938/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 536, 11, 50, 37, 583, 10],⟨areaIndex (0,1,8),true,(7473/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 537, 12, 51, 36, 54, 10],⟨areaIndex (0,2,8),true,(56139/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 538, 13, 52, 35, 28, 7],⟨areaIndex (1,2,8),true,(295301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,5, true⟩,[5, 539, 14, 53, 5],⟨areaIndex (3,5,8),false,(298607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[4, 540, 49, 25, 29, 7],⟨areaIndex (3,4,8),false,(114379/500000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 550],⟨areaIndex (0,2,4),true,(733739/1000000)⟩⟩, .regular ⟨.polynomial 48,[5, 579, 49],⟨areaIndex (0,1,3),true,(390571/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(390571/1000000)⟩, ⟨areaIndex (0,2,4),true,(733739/1000000)⟩, ⟨areaIndex (3,4,8),false,(114379/500000)⟩,
   ⟨areaIndex (3,5,8),false,(298607/1000000)⟩, ⟨areaIndex (1,2,8),true,(295301/1000000)⟩, ⟨areaIndex (0,2,8),true,(56139/250000)⟩,
   ⟨areaIndex (0,1,8),true,(7473/50000)⟩, ⟨areaIndex (4,5,7),false,(9938/15625)⟩, ⟨areaIndex (3,7,8),false,(5683/15625)⟩,
   ⟨areaIndex (3,5,7),false,(1977/3125)⟩, ⟨areaIndex (3,4,7),false,(118717/500000)⟩, ⟨areaIndex (2,5,7),true,(36371/250000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 49,[6, 55, 565],⟨areaIndex (0,1,4),true,(21801/62500)⟩⟩, .regular ⟨.polynomial 50,[6, 581, 38],⟨areaIndex (0,2,3),true,(746979/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[543, 7, 582],⟨areaIndex (2,3,8),false,(57309/100000)⟩⟩, .regular ⟨.polynomial 51,[19, 49, 554],⟨areaIndex (0,2,9),true,(105983/250000)⟩⟩,
   .regular ⟨.polynomial 52,[584, 577, 26],⟨areaIndex (0,3,9),true,(431123/1000000)⟩⟩, .regular ⟨.polynomial 70,[17, 54, 32],⟨areaIndex (1,2,3),true,(446307/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[18, 57, 563],⟨areaIndex (1,2,4),true,(234833/500000)⟩⟩, .regular ⟨.polynomial 81,[44, 63, 64],⟨areaIndex (2,3,5),true,(720749/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[35, 560, 26],⟨areaIndex (2,3,8),true,(217007/500000)⟩⟩, .regular ⟨.polynomial 54,[44, 65, 37],⟨areaIndex (2,4,5),true,(706151/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 561, 55],⟨areaIndex (2,5,9),true,(250031/500000)⟩⟩, .regular ⟨.polynomial 85,[68, 29, 554],⟨areaIndex (3,5,7),true,(477069/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(477069/1000000)⟩, ⟨areaIndex (2,5,9),true,(250031/500000)⟩, ⟨areaIndex (2,4,5),true,(706151/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(217007/500000)⟩, ⟨areaIndex (2,3,5),true,(720749/1000000)⟩, ⟨areaIndex (1,2,4),true,(234833/500000)⟩,
   ⟨areaIndex (1,2,3),true,(446307/1000000)⟩, ⟨areaIndex (0,3,9),true,(431123/1000000)⟩, ⟨areaIndex (0,2,9),true,(105983/250000)⟩,
   ⟨areaIndex (2,3,8),false,(57309/100000)⟩, ⟨areaIndex (0,2,3),true,(746979/1000000)⟩, ⟨areaIndex (0,1,4),true,(21801/62500)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 88,[10, 590, 72, 594, 552],⟨areaIndex (0,3,5),true,(23591/250000)⟩⟩, .regular ⟨.polynomial 11,[14, 565, 18, 570, 42],⟨areaIndex (0,2,7),true,(82129/500000)⟩⟩,
   .regular ⟨.polynomial 76,[7, 566, 18, 571, 43],⟨areaIndex (1,2,7),true,(131121/1000000)⟩⟩, .regular ⟨.polynomial 79,[15, 574, 10, 9, 556],⟨areaIndex (1,3,9),true,(12841/50000)⟩⟩,
   .regular ⟨.polynomial 82,[606, 72, 590, 49, 39],⟨areaIndex (0,2,5),true,(8099/62500)⟩⟩, .regular ⟨.polynomial 83,[3, 492, 38, 574, 31],⟨areaIndex (2,3,7),true,(101653/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[0, 561, 570, 6, 26],⟨areaIndex (2,5,7),true,(147977/1000000)⟩⟩, .regular ⟨.polynomial 78,[599, 75, 593, 10, 49],⟨areaIndex (3,5,8),true,(147069/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[50, 23, 600, 76, 11],⟨areaIndex (0,5,8),false,(221567/1000000)⟩⟩, .regular ⟨.polynomial 62,[2, 601, 564, 19, 573, 8, 36],⟨areaIndex (2,5,8),true,(75793/500000)⟩⟩,
   .regular ⟨.polynomial 63,[585, 596, 571, 27, 12, 602, 505],⟨areaIndex (0,4,8),true,(107573/1000000)⟩⟩, .regular ⟨.polynomial 20,[582, 22, 18, 16, 19, 592, 564],⟨areaIndex (1,4,9),true,(68269/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(68269/200000)⟩, ⟨areaIndex (0,4,8),true,(107573/1000000)⟩, ⟨areaIndex (2,5,8),true,(75793/500000)⟩,
   ⟨areaIndex (0,5,8),false,(221567/1000000)⟩, ⟨areaIndex (3,5,8),true,(147069/1000000)⟩, ⟨areaIndex (2,5,7),true,(147977/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(101653/1000000)⟩, ⟨areaIndex (0,2,5),true,(8099/62500)⟩, ⟨areaIndex (1,3,9),true,(12841/50000)⟩,
   ⟨areaIndex (1,2,7),true,(131121/1000000)⟩, ⟨areaIndex (0,2,7),true,(82129/500000)⟩, ⟨areaIndex (0,3,5),true,(23591/250000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 21,[22, 588, 583, 41, 19, 9, 563],⟨areaIndex (1,3,7),true,(3473/15625)⟩⟩, .regular ⟨.polynomial 24,[582, 73, 577, 1, 60, 589, 559],⟨areaIndex (4,7,8),true,(44031/200000)⟩⟩,
   .regular ⟨.polynomial 64,[595, 7, 501, 59, 1, 16, 509],⟨areaIndex (1,4,7),true,(127829/500000)⟩⟩, .regular ⟨.polynomial 27,[596, 5, 575, 60, 592, 19, 557],⟨areaIndex (1,3,8),true,(150893/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[54, 61, 592, 20, 12, 9, 557],⟨areaIndex (1,3,7),true,(111823/500000)⟩⟩, .regular ⟨.polynomial 77,[1, 18, 51, 62, 13, 7, 512],⟨areaIndex (1,8,9),true,(246099/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[24, 573, 598, 582, 63, 48, 513],⟨areaIndex (1,7,8),true,(45989/200000)⟩⟩, .regular ⟨.polynomial 30,[624, 57, 29, 595, 31, 582, 568],⟨areaIndex (0,7,9),true,(169623/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[38, 612, 4],⟨areaIndex (0,1,3),true,(393353/1000000)⟩⟩, .regular ⟨.polynomial 90,[39, 46, 2],⟨areaIndex (0,1,7),true,(38911/250000)⟩⟩,
   .regular ⟨.polynomial 33,[39, 614, 25],⟨areaIndex (0,2,3),true,(75157/100000)⟩⟩, .regular ⟨.polynomial 33,[576, 615, 26],⟨areaIndex (0,2,8),false,(22727/62500)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(22727/62500)⟩, ⟨areaIndex (0,2,3),true,(75157/100000)⟩, ⟨areaIndex (0,1,7),true,(38911/250000)⟩,
   ⟨areaIndex (0,1,3),true,(393353/1000000)⟩, ⟨areaIndex (0,7,9),true,(169623/1000000)⟩, ⟨areaIndex (1,7,8),true,(45989/200000)⟩,
   ⟨areaIndex (1,8,9),true,(246099/1000000)⟩, ⟨areaIndex (1,3,7),true,(111823/500000)⟩, ⟨areaIndex (1,3,8),true,(150893/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(127829/500000)⟩, ⟨areaIndex (4,7,8),true,(44031/200000)⟩, ⟨areaIndex (1,3,7),true,(3473/15625)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 91,[0, 15, 14],⟨areaIndex (0,2,5),false,(433613/1000000)⟩⟩, .regular ⟨.polynomial 37,[22, 8, 19],⟨areaIndex (1,2,3),true,(22821/50000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 11, 595],⟨areaIndex (1,2,4),true,(479779/1000000)⟩⟩, .regular ⟨.polynomial 39,[21, 591, 57],⟨areaIndex (2,3,8),true,(217843/500000)⟩⟩,
   .regular ⟨.polynomial 87,[75, 18, 68],⟨areaIndex (2,4,5),true,(709447/1000000)⟩⟩, .regular ⟨.polynomial 40,[598, 593, 15],⟨areaIndex (2,4,8),true,(81231/200000)⟩⟩,
   .regular ⟨.polynomial 43,[4],⟨areaIndex (1,2,5),true,(22821/50000)⟩⟩, .regular ⟨.polynomial 45,[2],⟨areaIndex (2,3,4),false,(290553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[585, 4, 624, 49, 585],⟨areaIndex (0,2,8),false,(9049/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[586, 5, 625, 50, 585, 608],⟨areaIndex (2,4,8),false,(537397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[587, 6, 626, 51, 624, 5, 595],⟨areaIndex (4,5,8),true,(19671/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[587, 604, 67, 33, 42, 606, 594],⟨areaIndex (3,7,9),true,(128669/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(128669/1000000)⟩, ⟨areaIndex (4,5,8),true,(19671/125000)⟩, ⟨areaIndex (2,4,8),false,(537397/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(9049/25000)⟩, ⟨areaIndex (2,3,4),false,(290553/1000000)⟩, ⟨areaIndex (1,2,5),true,(22821/50000)⟩,
   ⟨areaIndex (2,4,8),true,(81231/200000)⟩, ⟨areaIndex (2,4,5),true,(709447/1000000)⟩, ⟨areaIndex (2,3,8),true,(217843/500000)⟩,
   ⟨areaIndex (1,2,4),true,(479779/1000000)⟩, ⟨areaIndex (1,2,3),true,(22821/50000)⟩, ⟨areaIndex (0,2,5),false,(433613/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,0,3, false⟩,[588, 6, 25, 53, 589, 630],⟨areaIndex (0,3,8),false,(28199/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,4, false⟩,[589, 7, 26, 54, 589],⟨areaIndex (0,4,8),false,(125433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[590, 8, 27, 55, 45, 609, 597],⟨areaIndex (3,8,9),true,(124389/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[585, 602, 615, 36, 18, 16, 46],⟨areaIndex (0,3,7),true,(242909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[586, 603, 616, 37, 58, 57, 625],⟨areaIndex (0,7,8),true,(541/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[587, 604, 617, 38, 25, 13, 2],⟨areaIndex (3,7,8),true,(15369/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[537, 34, 32, 14, 16, 11],⟨areaIndex (1,2,8),true,(147763/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[9, 29, 607, 612, 56, 60],⟨areaIndex (0,2,7),true,(165839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[10, 30, 608, 613, 597, 638, 7],⟨areaIndex (0,3,7),false,(301249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,4, false⟩,[11, 31, 609, 614, 597, 7],⟨areaIndex (0,4,7),false,(309933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,8, false⟩,[12, 32, 610, 615, 13, 35],⟨areaIndex (0,7,8),false,(43613/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[13, 33, 611, 616, 20, 4],⟨areaIndex (1,2,7),true,(134171/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(134171/1000000)⟩, ⟨areaIndex (0,7,8),false,(43613/200000)⟩, ⟨areaIndex (0,4,7),false,(309933/500000)⟩,
   ⟨areaIndex (0,3,7),false,(301249/500000)⟩, ⟨areaIndex (0,2,7),true,(165839/1000000)⟩, ⟨areaIndex (1,2,8),true,(147763/500000)⟩,
   ⟨areaIndex (3,7,8),true,(15369/62500)⟩, ⟨areaIndex (0,7,8),true,(541/4000)⟩, ⟨areaIndex (0,3,7),true,(242909/500000)⟩,
   ⟨areaIndex (3,8,9),true,(124389/500000)⟩, ⟨areaIndex (0,4,8),false,(125433/500000)⟩, ⟨areaIndex (0,3,8),false,(28199/125000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,1,4, false⟩,[14, 34, 612, 617, 596, 625],⟨areaIndex (1,4,7),false,(245623/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[15, 35, 613, 618, 17, 63],⟨areaIndex (3,4,7),false,(229577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[16, 36, 614, 619, 545, 611, 65],⟨areaIndex (3,5,7),false,(314329/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,8, true⟩,[17, 37, 615, 620, 60, 611],⟨areaIndex (3,7,8),false,(179321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 607, 10, 44, 31, 654, 30],⟨areaIndex (0,1,8),true,(152087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[2, 608, 11, 45, 30, 48, 9],⟨areaIndex (0,2,8),true,(115039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 609, 12, 46, 28, 23, 6],⟨areaIndex (1,2,8),true,(76973/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,5, true⟩,[4, 610, 13, 47, 4],⟨areaIndex (3,5,8),false,(144877/500000)⟩⟩,
   .regular ⟨.polynomial 48,[3, 648, 40],⟨areaIndex (0,1,3),true,(19799/50000)⟩⟩, .regular ⟨.polynomial 49,[4, 46, 634],⟨areaIndex (0,1,4),true,(17633/50000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 650, 30],⟨areaIndex (0,2,3),true,(189691/250000)⟩⟩, .regular ⟨.polynomial 50,[612, 5, 651],⟨areaIndex (2,3,8),false,(35473/62500)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(35473/62500)⟩, ⟨areaIndex (0,2,3),true,(189691/250000)⟩, ⟨areaIndex (0,1,4),true,(17633/50000)⟩,
   ⟨areaIndex (0,1,3),true,(19799/50000)⟩, ⟨areaIndex (3,5,8),false,(144877/500000)⟩, ⟨areaIndex (1,2,8),true,(76973/250000)⟩,
   ⟨areaIndex (0,2,8),true,(115039/500000)⟩, ⟨areaIndex (0,1,8),true,(152087/1000000)⟩, ⟨areaIndex (3,7,8),false,(179321/500000)⟩,
   ⟨areaIndex (3,5,7),false,(314329/500000)⟩, ⟨areaIndex (3,4,7),false,(229577/1000000)⟩, ⟨areaIndex (1,4,7),false,(245623/500000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 1,[6, 49, 30],⟨areaIndex (0,2,4),true,(371903/500000)⟩⟩, .regular ⟨.polynomial 51,[17, 41, 624],⟨areaIndex (0,2,9),true,(214231/500000)⟩⟩,
   .regular ⟨.polynomial 52,[654, 647, 23],⟨areaIndex (0,3,9),true,(217389/500000)⟩⟩, .regular ⟨.polynomial 70,[15, 46, 57],⟨areaIndex (1,2,3),true,(45947/100000)⟩⟩,
   .regular ⟨.polynomial 71,[16, 49, 633],⟨areaIndex (1,2,4),true,(482829/1000000)⟩⟩, .regular ⟨.polynomial 81,[37, 55, 57],⟨areaIndex (2,3,5),true,(734341/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[60, 630, 24],⟨areaIndex (2,3,8),true,(440557/1000000)⟩⟩, .regular ⟨.polynomial 54,[37, 57, 32],⟨areaIndex (2,4,5),true,(715109/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[60, 26, 623],⟨areaIndex (3,5,7),true,(485973/1000000)⟩⟩, .regular ⟨.polynomial 88,[10, 659, 64, 663, 621],⟨areaIndex (0,3,5),true,(48059/500000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 634, 16, 639, 36],⟨areaIndex (0,2,7),true,(21067/125000)⟩⟩, .regular ⟨.polynomial 76,[6, 635, 16, 640, 37],⟨areaIndex (1,2,7),true,(136839/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(136839/1000000)⟩, ⟨areaIndex (0,2,7),true,(21067/125000)⟩, ⟨areaIndex (0,3,5),true,(48059/500000)⟩,
   ⟨areaIndex (3,5,7),true,(485973/1000000)⟩, ⟨areaIndex (2,4,5),true,(715109/1000000)⟩, ⟨areaIndex (2,3,8),true,(440557/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(734341/1000000)⟩, ⟨areaIndex (1,2,4),true,(482829/1000000)⟩, ⟨areaIndex (1,2,3),true,(45947/100000)⟩,
   ⟨areaIndex (0,3,9),true,(217389/500000)⟩, ⟨areaIndex (0,2,9),true,(214231/500000)⟩, ⟨areaIndex (0,2,4),true,(371903/500000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 79,[15, 643, 9, 8, 625],⟨areaIndex (1,3,9),true,(132821/500000)⟩⟩, .regular ⟨.polynomial 83,[2, 560, 33, 642, 27],⟨areaIndex (2,3,7),true,(104003/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[0, 629, 638, 5, 22],⟨areaIndex (2,5,7),true,(152987/1000000)⟩⟩, .regular ⟨.polynomial 78,[667, 65, 661, 8, 42],⟨areaIndex (3,5,8),true,(152141/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[43, 20, 668, 66, 9],⟨areaIndex (0,5,8),false,(103031/500000)⟩⟩, .regular ⟨.polynomial 62,[2, 669, 632, 18, 641, 7, 32],⟨areaIndex (2,5,8),true,(155571/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[653, 664, 639, 24, 10, 670, 573],⟨areaIndex (0,4,8),true,(54529/500000)⟩⟩, .regular ⟨.polynomial 20,[650, 21, 16, 14, 17, 660, 632],⟨areaIndex (1,4,9),true,(350929/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[21, 656, 651, 58, 17, 8, 631],⟨areaIndex (1,3,7),true,(229527/1000000)⟩⟩, .regular ⟨.polynomial 24,[650, 63, 645, 1, 51, 657, 627],⟨areaIndex (4,7,8),true,(112717/500000)⟩⟩,
   .regular ⟨.polynomial 64,[663, 7, 569, 51, 1, 14, 577],⟨areaIndex (1,4,7),true,(53209/200000)⟩⟩, .regular ⟨.polynomial 27,[664, 5, 643, 52, 660, 17, 625],⟨areaIndex (1,3,8),true,(77189/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(77189/500000)⟩, ⟨areaIndex (1,4,7),true,(53209/200000)⟩, ⟨areaIndex (4,7,8),true,(112717/500000)⟩,
   ⟨areaIndex (1,3,7),true,(229527/1000000)⟩, ⟨areaIndex (1,4,9),true,(350929/1000000)⟩, ⟨areaIndex (0,4,8),true,(54529/500000)⟩,
   ⟨areaIndex (2,5,8),true,(155571/1000000)⟩, ⟨areaIndex (0,5,8),false,(103031/500000)⟩, ⟨areaIndex (3,5,8),true,(152141/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(152987/1000000)⟩, ⟨areaIndex (2,3,7),true,(104003/1000000)⟩, ⟨areaIndex (1,3,9),true,(132821/500000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 65,[48, 53, 660, 18, 11, 9, 625],⟨areaIndex (1,3,7),true,(115753/500000)⟩⟩, .regular ⟨.polynomial 89,[21, 640, 665, 649, 54, 43, 580],⟨areaIndex (1,7,8),true,(3704/15625)⟩⟩,
   .regular ⟨.polynomial 30,[691, 50, 27, 662, 29, 649, 635],⟨areaIndex (0,7,9),true,(10749/62500)⟩⟩, .regular ⟨.polynomial 31,[21, 663, 667, 650, 56, 51, 636],⟨areaIndex (5,7,9),true,(53909/200000)⟩⟩,
   .regular ⟨.polynomial 92,[21, 664, 4, 651, 33, 52, 637],⟨areaIndex (7,8,9),true,(17101/125000)⟩⟩, .regular ⟨.polynomial 93,[691, 64, 58],⟨areaIndex (0,1,2),true,(115807/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[37, 682, 6],⟨areaIndex (0,1,3),true,(79893/200000)⟩⟩, .regular ⟨.polynomial 90,[38, 44, 5],⟨areaIndex (0,1,7),true,(85539/500000)⟩⟩,
   .regular ⟨.polynomial 33,[38, 684, 25],⟨areaIndex (0,2,3),true,(152727/200000)⟩⟩, .regular ⟨.polynomial 94,[22, 6, 656],⟨areaIndex (0,2,9),true,(5419/12500)⟩⟩,
   .regular ⟨.polynomial 95,[686, 17, 38],⟨areaIndex (0,3,5),false,(6294/15625)⟩⟩, .regular ⟨.polynomial 35,[16, 54, 13],⟨areaIndex (0,4,7),true,(234871/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(234871/500000)⟩, ⟨areaIndex (0,3,5),false,(6294/15625)⟩, ⟨areaIndex (0,2,9),true,(5419/12500)⟩,
   ⟨areaIndex (0,2,3),true,(152727/200000)⟩, ⟨areaIndex (0,1,7),true,(85539/500000)⟩, ⟨areaIndex (0,1,3),true,(79893/200000)⟩,
   ⟨areaIndex (0,1,2),true,(115807/1000000)⟩, ⟨areaIndex (7,8,9),true,(17101/125000)⟩, ⟨areaIndex (5,7,9),true,(53909/200000)⟩,
   ⟨areaIndex (0,7,9),true,(10749/62500)⟩, ⟨areaIndex (1,7,8),true,(3704/15625)⟩, ⟨areaIndex (1,3,7),true,(115753/500000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 37,[24, 11, 22],⟨areaIndex (1,2,3),true,(118087/250000)⟩⟩, .regular ⟨.polynomial 38,[25, 14, 666],⟨areaIndex (1,2,4),true,(123971/250000)⟩⟩,
   .regular ⟨.polynomial 96,[26, 674, 661],⟨areaIndex (1,2,9),true,(322839/1000000)⟩⟩, .regular ⟨.polynomial 96,[27, 645, 675],⟨areaIndex (2,7,9),false,(184011/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[26, 664, 58],⟨areaIndex (2,3,8),true,(442907/1000000)⟩⟩, .regular ⟨.polynomial 87,[71, 23, 66],⟨areaIndex (2,4,5),true,(359547/500000)⟩⟩,
   .regular ⟨.polynomial 40,[671, 666, 20],⟨areaIndex (2,4,8),true,(205717/500000)⟩⟩, .regular ⟨.polynomial 97,[28, 666, 15],⟨areaIndex (2,5,9),true,(128883/250000)⟩⟩,
   .regular ⟨.polynomial 98,[668, 667, 15],⟨areaIndex (2,8,9),true,(40351/125000)⟩⟩, .support 99 ⟨areaIndex (1,3,4), areaIndex (1,4,7), areaIndex (3,4,7), (1023/1000)⟩ [55, 56] ⟨areaIndex (1,3,4),false,(220833/500000)⟩,
   .regular ⟨.polynomial 43,[9],⟨areaIndex (1,2,5),true,(118087/250000)⟩⟩, .regular ⟨.polynomial 45,[5],⟨areaIndex (2,3,4),false,(140453/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(140453/500000)⟩, ⟨areaIndex (1,2,5),true,(118087/250000)⟩, ⟨areaIndex (1,3,4),false,(220833/500000)⟩,
   ⟨areaIndex (2,8,9),true,(40351/125000)⟩, ⟨areaIndex (2,5,9),true,(128883/250000)⟩, ⟨areaIndex (2,4,8),true,(205717/500000)⟩,
   ⟨areaIndex (2,4,5),true,(359547/500000)⟩, ⟨areaIndex (2,3,8),true,(442907/1000000)⟩, ⟨areaIndex (2,7,9),false,(184011/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(322839/1000000)⟩, ⟨areaIndex (1,2,4),true,(123971/250000)⟩, ⟨areaIndex (1,2,3),true,(118087/250000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,2,4, true⟩,[661, 7, 700, 54, 660, 683],⟨areaIndex (2,4,8),false,(531197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[661, 678, 13, 38, 46, 680, 668],⟨areaIndex (3,7,9),true,(25811/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[662, 7, 31, 56, 47, 681, 669],⟨areaIndex (3,8,9),true,(63127/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[657, 674, 687, 39, 20, 18, 48],⟨areaIndex (0,3,7),true,(492977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[658, 675, 688, 40, 28, 11, 1],⟨areaIndex (3,7,8),true,(125831/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[608, 37, 35, 12, 16, 6],⟨areaIndex (1,2,8),true,(12467/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,3, true⟩,[54, 1, 678, 40, 54],⟨areaIndex (2,3,7),false,(111453/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[6, 33, 679, 684, 17, 1],⟨areaIndex (1,2,7),true,(17673/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[7, 34, 680, 685, 14, 38],⟨areaIndex (2,5,7),true,(153133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[8, 35, 681, 686, 612, 678, 61],⟨areaIndex (3,5,7),false,(623859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[0, 673, 5, 42, 27, 720, 26],⟨areaIndex (0,1,8),true,(78863/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 674, 6, 43, 22, 12, 3],⟨areaIndex (1,2,8),true,(32423/100000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(32423/100000)⟩, ⟨areaIndex (0,1,8),true,(78863/500000)⟩, ⟨areaIndex (3,5,7),false,(623859/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(153133/1000000)⟩, ⟨areaIndex (1,2,7),true,(17673/125000)⟩, ⟨areaIndex (2,3,7),false,(111453/500000)⟩,
   ⟨areaIndex (1,2,8),true,(12467/40000)⟩, ⟨areaIndex (3,7,8),true,(125831/500000)⟩, ⟨areaIndex (0,3,7),true,(492977/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(63127/250000)⟩, ⟨areaIndex (3,7,9),true,(25811/200000)⟩, ⟨areaIndex (2,4,8),false,(531197/1000000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(115807/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(78863/500000)⟩,
   ⟨areaIndex (0,2,3),true,(152727/200000)⟩, ⟨areaIndex (0,2,9),true,(5419/12500)⟩, ⟨areaIndex (0,3,5),false,(6294/15625)⟩,
   ⟨areaIndex (0,3,7),true,(492977/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(217389/500000)⟩,
   ⟨areaIndex (1,2,7),true,(17673/125000)⟩, ⟨areaIndex (1,2,7),false,(4557/20000)⟩, ⟨areaIndex (1,2,8),true,(32423/100000)⟩,
   ⟨areaIndex (1,2,9),true,(322839/1000000)⟩, ⟨areaIndex (1,3,4),false,(220833/500000)⟩, ⟨areaIndex (1,3,7),true,(115753/500000)⟩,
   ⟨areaIndex (1,3,9),true,(132821/500000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(140453/500000)⟩,
   ⟨areaIndex (2,3,7),false,(111453/500000)⟩, ⟨areaIndex (2,3,8),false,(35473/62500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(153133/1000000)⟩, ⟨areaIndex (2,5,8),true,(155571/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(128883/250000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),false,(184011/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(40351/125000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(25811/200000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hb55 := replayFast_sound hs hx hr hb54 steps54_checked
  have hsub : exported.all (state54.contains) = true := by decide +kernel
  intro e he
  exact hb55 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmppppStage0
