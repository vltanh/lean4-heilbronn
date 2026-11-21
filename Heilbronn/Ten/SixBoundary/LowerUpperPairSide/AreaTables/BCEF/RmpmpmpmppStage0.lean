module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(129833/200000)), ((21139/200000),(201211/500000)), ((126771/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(818837/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(387611/500000)), ((212863/1000000),(1797/3125)), ((1083/4000),(18121/20000)), ((466719/1000000),(440911/500000)), ((828413/1000000),(1)), ((119863/1000000),(108351/200000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(56077611013/100000000000)⟩, ⟨areaIndex (2,4,9),false,(142074099539/200000000000)⟩, ⟨areaIndex (2,4,5),false,(42177636643/50000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,9),false,(42033795291/100000000000)⟩,
   ⟨areaIndex (1,2,8),false,(171047454251/250000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(45800778329/125000000000)⟩, ⟨areaIndex (0,1,9),true,(99296067419/1000000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,7,9) true false
      [((1),[8, 13]), ((-1),[8]), ((-1),[4, 13]), ((-1),[9, 12]), ((1),[4, 9]), ((1),[12])] (56077611013/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (142074099539/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (42177636643/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (42033795291/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (171047454251/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (45800778329/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (99296067419/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 3 2 4 8 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 9 1 3 4 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 0 5 7 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 3 2 4 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 2 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 1 3 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 4 9 0 1 3 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 9 0 1 3 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 8 0 1 4 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,2,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,4,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,5,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,5,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,2,4) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,5,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,2,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,2,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,3,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,3,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,9) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 0 7 1 2 4 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 4 0 3 5 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 5 1 3 4 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,3,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,2,3) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (1,2,4,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 47, 16],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[44, 37, 42, 39, 5],⟨areaIndex (1,4,7),true,(64273/500000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 30, 36, 33, 4],⟨areaIndex (2,3,7),true,(107271/1000000)⟩⟩, .regular ⟨.polynomial 3,[58, 23, 55, 37, 14],⟨areaIndex (2,3,8),true,(7003/62500)⟩⟩,
   .regular ⟨.polynomial 4,[64, 20, 53, 2, 7],⟨areaIndex (0,4,7),true,(16591/125000)⟩⟩, .regular ⟨.polynomial 5,[0, 20, 54, 22, 5],⟨areaIndex (0,4,8),true,(27421/200000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 35, 55, 50, 9],⟨areaIndex (0,2,9),true,(103147/1000000)⟩⟩, .regular ⟨.polynomial 7,[63, 23, 54, 45, 16],⟨areaIndex (1,7,9),true,(13101/125000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 59, 23, 63, 37, 60, 20],⟨areaIndex (2,8,9),true,(51867/500000)⟩⟩, .regular ⟨.polynomial 9,[52, 56, 32, 65, 50, 58, 19],⟨areaIndex (1,4,7),true,(30031/200000)⟩⟩,
   .regular ⟨.polynomial 10,[24, 71, 57, 52, 58, 51, 14],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩, .regular ⟨.polynomial 11,[43, 52, 39, 54, 42, 53, 19],⟨areaIndex (4,5,7),true,(15599/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(15599/100000)⟩, ⟨areaIndex (0,5,7),true,(139553/1000000)⟩, ⟨areaIndex (1,4,7),true,(30031/200000)⟩,
   ⟨areaIndex (2,8,9),true,(51867/500000)⟩, ⟨areaIndex (1,7,9),true,(13101/125000)⟩, ⟨areaIndex (0,2,9),true,(103147/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(27421/200000)⟩, ⟨areaIndex (0,4,7),true,(16591/125000)⟩, ⟨areaIndex (2,3,8),true,(7003/62500)⟩,
   ⟨areaIndex (2,3,7),true,(107271/1000000)⟩, ⟨areaIndex (1,4,7),true,(64273/500000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 52, 38, 54, 39, 53, 20],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩, .regular ⟨.polynomial 13,[54, 42, 5, 48, 52, 44, 20],⟨areaIndex (3,7,9),true,(104571/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[75, 30, 55, 63, 72, 35, 17],⟨areaIndex (0,3,7),true,(135267/1000000)⟩⟩, .regular ⟨.polynomial 15,[76, 30, 67, 53, 72, 36, 24],⟨areaIndex (1,3,8),true,(50627/500000)⟩⟩,
   .regular ⟨.polynomial 16,[76, 29, 65, 53, 72, 33, 19],⟨areaIndex (0,7,8),true,(93487/1000000)⟩⟩, .regular ⟨.polynomial 17,[71, 0, 43],⟨areaIndex (0,2,8),true,(279487/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[70, 12, 40],⟨areaIndex (0,3,4),true,(64621/200000)⟩⟩, .regular ⟨.polynomial 19,[13, 28, 34],⟨areaIndex (0,8,9),false,(40627/62500)⟩⟩,
   .regular ⟨.polynomial 20,[9, 67, 34],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩, .regular ⟨.polynomial 21,[67, 62, 18],⟨areaIndex (1,2,3),true,(293271/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[63, 14, 8],⟨areaIndex (1,3,9),true,(302379/1000000)⟩⟩, .regular ⟨.polynomial 23,[19, 53, 45],⟨areaIndex (2,3,4),true,(4657/15625)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(4657/15625)⟩, ⟨areaIndex (1,3,9),true,(302379/1000000)⟩, ⟨areaIndex (1,2,3),true,(293271/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(325553/1000000)⟩, ⟨areaIndex (0,8,9),false,(40627/62500)⟩, ⟨areaIndex (0,3,4),true,(64621/200000)⟩,
   ⟨areaIndex (0,2,8),true,(279487/1000000)⟩, ⟨areaIndex (0,7,8),true,(93487/1000000)⟩, ⟨areaIndex (1,3,8),true,(50627/500000)⟩,
   ⟨areaIndex (0,3,7),true,(135267/1000000)⟩, ⟨areaIndex (3,7,9),true,(104571/1000000)⟩, ⟨areaIndex (5,7,8),true,(26213/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[55, 52, 12],⟨areaIndex (2,4,5),true,(34199/100000)⟩⟩, .regular ⟨.polynomial 25,[55, 16, 40],⟨areaIndex (2,4,9),true,(144867/500000)⟩⟩,
   .regular ⟨.polynomial 26,[54, 52, 13],⟨areaIndex (2,5,8),true,(63413/200000)⟩⟩, .regular ⟨.polynomial 27,[47, 46, 14],⟨areaIndex (3,5,7),true,(63413/200000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (1,2,5),true,(293271/1000000)⟩⟩, .regular ⟨.polynomial 29,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 29,[64],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (2,4,5),false,(10968/15625)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (2,3,4),false,(65801/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[45, 55, 27, 85, 91, 74, 23],⟨areaIndex (1,7,8),true,(99413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[46, 56, 28, 86, 27, 67, 8],⟨areaIndex (2,8,9),true,(23243/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[15, 48, 82, 18, 97, 80, 79],⟨areaIndex (1,2,7),true,(11961/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(11961/100000)⟩, ⟨areaIndex (2,8,9),true,(23243/200000)⟩, ⟨areaIndex (1,7,8),true,(99413/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(65801/100000)⟩, ⟨areaIndex (2,4,5),false,(10968/15625)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(293271/1000000)⟩, ⟨areaIndex (3,5,7),true,(63413/200000)⟩,
   ⟨areaIndex (2,5,8),true,(63413/200000)⟩, ⟨areaIndex (2,4,9),true,(144867/500000)⟩, ⟨areaIndex (2,4,5),true,(34199/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[44, 33, 77, 0, 93, 18, 88],⟨areaIndex (0,7,8),true,(11799/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[43, 63, 3, 1, 14, 70, 55],⟨areaIndex (3,7,9),true,(6073/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[42, 0, 30, 79, 98, 19, 87],⟨areaIndex (0,4,7),true,(215787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[43, 1, 31, 80, 98, 92, 18],⟨areaIndex (0,5,7),true,(18927/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 12, 68, 37, 102, 101, 99],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[11, 13, 69, 38, 12, 83],⟨areaIndex (1,5,7),true,(164663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 62, 15, 38, 104, 103, 101],⟨areaIndex (0,1,8),true,(60177/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 31, 71, 74, 19, 77],⟨areaIndex (2,3,7),true,(65717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 32, 72, 75, 11, 13],⟨areaIndex (3,4,7),false,(104839/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 33, 73, 76, 15, 69],⟨areaIndex (3,5,7),false,(327173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[47, 61, 11, 76, 53, 51],⟨areaIndex (1,2,8),false,(627759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 64, 66, 69, 80, 21, 72],⟨areaIndex (2,8,9),true,(127903/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(127903/1000000)⟩, ⟨areaIndex (1,2,8),false,(627759/1000000)⟩, ⟨areaIndex (3,5,7),false,(327173/500000)⟩,
   ⟨areaIndex (3,4,7),false,(104839/200000)⟩, ⟨areaIndex (2,3,7),true,(65717/500000)⟩, ⟨areaIndex (0,1,8),true,(60177/500000)⟩,
   ⟨areaIndex (1,5,7),true,(164663/1000000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩, ⟨areaIndex (0,5,7),true,(18927/125000)⟩,
   ⟨areaIndex (0,4,7),true,(215787/1000000)⟩, ⟨areaIndex (3,7,9),true,(6073/50000)⟩, ⟨areaIndex (0,7,8),true,(11799/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 35, 67, 68, 82, 4],⟨areaIndex (2,3,8),true,(29329/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[49, 62, 64, 66, 99, 9, 28],⟨areaIndex (0,5,8),true,(70627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[50, 63, 65, 67, 40, 88],⟨areaIndex (1,4,8),true,(34999/250000)⟩⟩, .regular ⟨.polynomial 31,[14, 68],⟨areaIndex (0,4,9),true,(8973/12500)⟩⟩,
   .regular ⟨.polynomial 32,[18, 69],⟨areaIndex (1,4,9),true,(699263/1000000)⟩⟩, .regular ⟨.polynomial 33,[107, 14, 84],⟨areaIndex (0,2,4),true,(401787/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[106, 4, 74],⟨areaIndex (0,3,5),true,(163627/500000)⟩⟩, .regular ⟨.polynomial 35,[15, 102, 69],⟨areaIndex (0,5,9),true,(42177/125000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 46, 87],⟨areaIndex (1,2,4),true,(72553/200000)⟩⟩, .regular ⟨.polynomial 37,[21, 23, 83],⟨areaIndex (1,2,8),true,(312023/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[42, 7, 80],⟨areaIndex (1,3,4),true,(1337/4000)⟩⟩, .regular ⟨.polynomial 39,[10, 89, 81],⟨areaIndex (2,3,4),true,(75829/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(75829/250000)⟩, ⟨areaIndex (1,3,4),true,(1337/4000)⟩, ⟨areaIndex (1,2,8),true,(312023/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(72553/200000)⟩, ⟨areaIndex (0,5,9),true,(42177/125000)⟩, ⟨areaIndex (0,3,5),true,(163627/500000)⟩,
   ⟨areaIndex (0,2,4),true,(401787/1000000)⟩, ⟨areaIndex (1,4,9),true,(699263/1000000)⟩, ⟨areaIndex (0,4,9),true,(8973/12500)⟩,
   ⟨areaIndex (1,4,8),true,(34999/250000)⟩, ⟨areaIndex (0,5,8),true,(70627/500000)⟩, ⟨areaIndex (2,3,8),true,(29329/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[90, 12, 75],⟨areaIndex (2,4,9),true,(313903/1000000)⟩⟩, .regular ⟨.polynomial 2,[1, 89, 95, 92, 29],⟨areaIndex (2,3,7),true,(33033/250000)⟩⟩,
   .regular ⟨.polynomial 41,[96, 81, 0, 82, 16],⟨areaIndex (2,3,8),true,(23483/200000)⟩⟩, .regular ⟨.polynomial 5,[24, 78, 11, 80, 63],⟨areaIndex (0,4,8),true,(77417/500000)⟩⟩,
   .regular ⟨.polynomial 42,[49, 80, 111, 87, 63],⟨areaIndex (3,7,9),true,(125333/1000000)⟩⟩, .regular ⟨.polynomial 7,[121, 81, 112, 12, 74],⟨areaIndex (1,7,9),true,(26341/250000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 113, 5, 25, 110, 27, 69],⟨areaIndex (0,2,7),true,(95623/1000000)⟩⟩, .regular ⟨.polynomial 11,[42, 108, 95, 8, 98, 109, 75],⟨areaIndex (4,5,7),true,(34367/200000)⟩⟩,
   .regular ⟨.polynomial 12,[96, 52, 94, 110, 41, 109, 76],⟨areaIndex (5,7,8),true,(17159/125000)⟩⟩, .regular ⟨.polynomial 44,[14, 99, 89, 15, 121, 44, 36],⟨areaIndex (0,5,8),true,(75687/500000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 98, 93, 41, 111, 45, 40],⟨areaIndex (1,4,7),true,(159551/1000000)⟩⟩, .regular ⟨.polynomial 15,[132, 86, 123, 18, 28, 92, 80],⟨areaIndex (1,3,8),true,(1047/10000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(1047/10000)⟩, ⟨areaIndex (1,4,7),true,(159551/1000000)⟩, ⟨areaIndex (0,5,8),true,(75687/500000)⟩,
   ⟨areaIndex (5,7,8),true,(17159/125000)⟩, ⟨areaIndex (4,5,7),true,(34367/200000)⟩, ⟨areaIndex (0,2,7),true,(95623/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(26341/250000)⟩, ⟨areaIndex (3,7,9),true,(125333/1000000)⟩, ⟨areaIndex (0,4,8),true,(77417/500000)⟩,
   ⟨areaIndex (2,3,8),true,(23483/200000)⟩, ⟨areaIndex (2,3,7),true,(33033/250000)⟩, ⟨areaIndex (2,4,9),true,(313903/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[5, 35, 98],⟨areaIndex (0,2,8),true,(306613/1000000)⟩⟩, .regular ⟨.polynomial 18,[125, 9, 95],⟨areaIndex (0,3,4),true,(170417/500000)⟩⟩,
   .regular ⟨.polynomial 46,[126, 4, 94],⟨areaIndex (0,3,5),true,(168687/500000)⟩⟩, .regular ⟨.polynomial 19,[11, 84, 90],⟨areaIndex (0,8,9),false,(632303/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[40, 117, 14],⟨areaIndex (1,2,3),true,(172371/500000)⟩⟩, .regular ⟨.polynomial 22,[118, 11, 12],⟨areaIndex (1,3,9),true,(323697/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 108, 100],⟨areaIndex (2,3,4),true,(60683/200000)⟩⟩, .regular ⟨.polynomial 24,[110, 107, 11],⟨areaIndex (2,4,5),true,(71567/200000)⟩⟩,
   .regular ⟨.polynomial 26,[108, 106, 11],⟨areaIndex (2,5,8),true,(40409/125000)⟩⟩, .regular ⟨.polynomial 27,[101, 100, 12],⟨areaIndex (3,5,7),true,(40409/125000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (1,2,5),true,(172371/500000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,4,5),false,(139317/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(139317/200000)⟩, ⟨areaIndex (1,2,5),true,(172371/500000)⟩, ⟨areaIndex (3,5,7),true,(40409/125000)⟩,
   ⟨areaIndex (2,5,8),true,(40409/125000)⟩, ⟨areaIndex (2,4,5),true,(71567/200000)⟩, ⟨areaIndex (2,3,4),true,(60683/200000)⟩,
   ⟨areaIndex (1,3,9),true,(323697/1000000)⟩, ⟨areaIndex (1,2,3),true,(172371/500000)⟩, ⟨areaIndex (0,8,9),false,(632303/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(168687/500000)⟩, ⟨areaIndex (0,3,4),true,(170417/500000)⟩, ⟨areaIndex (0,2,8),true,(306613/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(128433/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[96, 105, 15, 137, 44, 126, 43],⟨areaIndex (1,7,8),true,(5071/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[10, 99, 133, 49, 148, 28, 130],⟨areaIndex (1,2,7),true,(62607/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[95, 25, 128, 0, 44, 14, 139],⟨areaIndex (0,7,8),true,(126833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[41, 114, 2, 1, 10, 121, 106],⟨areaIndex (3,7,9),true,(15897/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[93, 0, 23, 130, 149, 15, 37],⟨areaIndex (0,4,7),true,(110881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[94, 1, 24, 131, 149, 15, 34],⟨areaIndex (0,5,7),true,(161867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[61, 9, 119, 29, 8, 133],⟨areaIndex (1,5,7),true,(37003/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[62, 112, 11, 29, 154, 153, 151],⟨areaIndex (0,1,8),true,(12089/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 25, 121, 124, 14, 127],⟨areaIndex (2,3,7),true,(133163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 26, 122, 125, 9, 63],⟨areaIndex (3,4,7),false,(10231/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 27, 123, 126, 65, 119],⟨areaIndex (3,5,7),false,(1631/2500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(1631/2500)⟩, ⟨areaIndex (3,4,7),false,(10231/20000)⟩, ⟨areaIndex (2,3,7),true,(133163/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(12089/100000)⟩, ⟨areaIndex (1,5,7),true,(37003/200000)⟩, ⟨areaIndex (0,5,7),true,(161867/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(110881/500000)⟩, ⟨areaIndex (3,7,9),true,(15897/125000)⟩, ⟨areaIndex (0,7,8),true,(126833/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(62607/500000)⟩, ⟨areaIndex (1,7,8),true,(5071/50000)⟩, ⟨areaIndex (2,3,4),false,(128433/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 113, 115, 118, 129, 35, 121],⟨areaIndex (2,8,9),true,(3329/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 28, 116, 117, 131, 3],⟨areaIndex (2,3,8),true,(14739/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[98, 111, 113, 115, 27, 45],⟨areaIndex (1,4,8),true,(142427/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 116],⟨areaIndex (0,4,9),true,(726683/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 117],⟨areaIndex (1,4,9),true,(70127/100000)⟩⟩, .regular ⟨.polynomial 33,[34, 11, 132],⟨areaIndex (0,2,4),true,(82077/200000)⟩⟩,
   .regular ⟨.polynomial 35,[11, 149, 116],⟨areaIndex (0,5,9),true,(347867/1000000)⟩⟩, .regular ⟨.polynomial 36,[16, 32, 134],⟨areaIndex (1,2,4),true,(75553/200000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 18, 130],⟨areaIndex (1,2,8),true,(159817/500000)⟩⟩, .regular ⟨.polynomial 38,[33, 6, 127],⟨areaIndex (1,3,4),true,(340127/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 136, 128],⟨areaIndex (2,3,4),true,(37989/125000)⟩⟩, .regular ⟨.polynomial 40,[137, 10, 122],⟨areaIndex (2,4,9),true,(7979/25000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(7979/25000)⟩, ⟨areaIndex (2,3,4),true,(37989/125000)⟩, ⟨areaIndex (1,3,4),true,(340127/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(159817/500000)⟩, ⟨areaIndex (1,2,4),true,(75553/200000)⟩, ⟨areaIndex (0,5,9),true,(347867/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(82077/200000)⟩, ⟨areaIndex (1,4,9),true,(70127/100000)⟩, ⟨areaIndex (0,4,9),true,(726683/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(142427/1000000)⟩, ⟨areaIndex (2,3,8),true,(14739/125000)⟩, ⟨areaIndex (2,8,9),true,(3329/25000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 2,[1, 136, 142, 139, 24],⟨areaIndex (2,3,7),true,(133229/1000000)⟩⟩, .regular ⟨.polynomial 41,[143, 128, 0, 129, 13],⟨areaIndex (2,3,8),true,(117921/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[20, 125, 10, 127, 110],⟨areaIndex (0,4,8),true,(157291/1000000)⟩⟩, .regular ⟨.polynomial 7,[167, 127, 158, 10, 120],⟨areaIndex (1,7,9),true,(13197/125000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 159, 4, 71, 156, 22, 115],⟨areaIndex (0,2,7),true,(49199/500000)⟩⟩, .regular ⟨.polynomial 11,[33, 154, 141, 7, 144, 155, 121],⟨areaIndex (4,5,7),true,(87373/500000)⟩⟩,
   .regular ⟨.polynomial 12,[142, 42, 140, 156, 33, 155, 122],⟨areaIndex (5,7,8),true,(69283/500000)⟩⟩, .regular ⟨.polynomial 44,[40, 145, 135, 13, 167, 35, 30],⟨areaIndex (0,5,8),true,(80057/500000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 144, 139, 33, 157, 36, 86],⟨areaIndex (1,4,7),true,(177611/1000000)⟩⟩, .regular ⟨.polynomial 14,[178, 133, 158, 17, 76, 138, 120],⟨areaIndex (0,3,7),true,(279/2000)⟩⟩,
   .regular ⟨.polynomial 15,[179, 133, 170, 17, 25, 139, 127],⟨areaIndex (1,3,8),true,(104969/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 31, 145],⟨areaIndex (0,2,8),true,(318231/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(318231/1000000)⟩, ⟨areaIndex (1,3,8),true,(104969/1000000)⟩, ⟨areaIndex (0,3,7),true,(279/2000)⟩,
   ⟨areaIndex (1,4,7),true,(177611/1000000)⟩, ⟨areaIndex (0,5,8),true,(80057/500000)⟩, ⟨areaIndex (5,7,8),true,(69283/500000)⟩,
   ⟨areaIndex (4,5,7),true,(87373/500000)⟩, ⟨areaIndex (0,2,7),true,(49199/500000)⟩, ⟨areaIndex (1,7,9),true,(13197/125000)⟩,
   ⟨areaIndex (0,4,8),true,(157291/1000000)⟩, ⟨areaIndex (2,3,8),true,(117921/1000000)⟩, ⟨areaIndex (2,3,7),true,(133229/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 18,[172, 9, 142],⟨areaIndex (0,3,4),true,(343291/1000000)⟩⟩, .regular ⟨.polynomial 46,[173, 5, 141],⟨areaIndex (0,3,5),true,(173057/500000)⟩⟩,
   .regular ⟨.polynomial 19,[11, 131, 137],⟨areaIndex (0,8,9),false,(314923/500000)⟩⟩, .regular ⟨.polynomial 21,[36, 164, 14],⟨areaIndex (1,2,3),true,(351443/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[165, 12, 35],⟨areaIndex (1,3,9),true,(40719/125000)⟩⟩, .regular ⟨.polynomial 23,[15, 155, 147],⟨areaIndex (2,3,4),true,(303921/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[157, 154, 12],⟨areaIndex (2,4,5),true,(180373/500000)⟩⟩, .regular ⟨.polynomial 26,[155, 153, 12],⟨areaIndex (2,5,8),true,(162283/500000)⟩⟩,
   .regular ⟨.polynomial 27,[148, 147, 13],⟨areaIndex (3,5,7),true,(162283/500000)⟩⟩, .regular ⟨.polynomial 28,[5],⟨areaIndex (1,2,5),true,(351443/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4],⟨areaIndex (2,4,5),false,(696079/1000000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(319627/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(319627/500000)⟩, ⟨areaIndex (2,4,5),false,(696079/1000000)⟩, ⟨areaIndex (1,2,5),true,(351443/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(162283/500000)⟩, ⟨areaIndex (2,5,8),true,(162283/500000)⟩, ⟨areaIndex (2,4,5),true,(180373/500000)⟩,
   ⟨areaIndex (2,3,4),true,(303921/1000000)⟩, ⟨areaIndex (1,3,9),true,(40719/125000)⟩, ⟨areaIndex (1,2,3),true,(351443/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(314923/500000)⟩, ⟨areaIndex (0,3,5),true,(173057/500000)⟩, ⟨areaIndex (0,3,4),true,(343291/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[143, 152, 16, 184, 91, 173, 40],⟨areaIndex (1,7,8),true,(10357/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[10, 146, 180, 45, 195, 28, 177],⟨areaIndex (1,2,7),true,(126463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[142, 25, 175, 0, 41, 14, 186],⟨areaIndex (0,7,8),true,(16067/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[88, 161, 2, 1, 10, 168, 153],⟨areaIndex (3,7,9),true,(127481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[140, 0, 24, 177, 196, 15, 36],⟨areaIndex (0,4,7),true,(22337/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[141, 1, 25, 178, 196, 15, 34],⟨areaIndex (0,5,7),true,(164633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[108, 9, 166, 29, 8, 180],⟨areaIndex (1,5,7),true,(37581/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[109, 159, 11, 29, 201, 200, 198],⟨areaIndex (0,1,8),true,(60501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 26, 168, 171, 14, 174],⟨areaIndex (2,3,7),true,(133327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 27, 169, 172, 9, 110],⟨areaIndex (3,4,7),false,(254661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 28, 170, 173, 112, 166],⟨areaIndex (3,5,7),false,(130443/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 160, 162, 165, 176, 35, 168],⟨areaIndex (2,8,9),true,(26859/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(26859/200000)⟩, ⟨areaIndex (3,5,7),false,(130443/200000)⟩, ⟨areaIndex (3,4,7),false,(254661/500000)⟩,
   ⟨areaIndex (2,3,7),true,(133327/1000000)⟩, ⟨areaIndex (0,1,8),true,(60501/500000)⟩, ⟨areaIndex (1,5,7),true,(37581/200000)⟩,
   ⟨areaIndex (0,5,7),true,(164633/1000000)⟩, ⟨areaIndex (0,4,7),true,(22337/100000)⟩, ⟨areaIndex (3,7,9),true,(127481/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(16067/125000)⟩, ⟨areaIndex (1,2,7),true,(126463/1000000)⟩, ⟨areaIndex (1,7,8),true,(10357/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 29, 163, 164, 178, 3],⟨areaIndex (2,3,8),true,(117969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[145, 158, 160, 162, 28, 44],⟨areaIndex (1,4,8),true,(29151/200000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 163],⟨areaIndex (0,4,9),true,(364193/500000)⟩⟩, .regular ⟨.polynomial 32,[14, 164],⟨areaIndex (1,4,9),true,(35171/50000)⟩⟩,
   .regular ⟨.polynomial 33,[35, 11, 179],⟨areaIndex (0,2,4),true,(25923/62500)⟩⟩, .regular ⟨.polynomial 35,[11, 196, 163],⟨areaIndex (0,5,9),true,(350633/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 33, 181],⟨areaIndex (1,2,4),true,(198537/500000)⟩⟩, .regular ⟨.polynomial 37,[17, 18, 177],⟨areaIndex (1,2,8),true,(323033/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[33, 6, 174],⟨areaIndex (1,3,4),true,(85931/250000)⟩⟩, .regular ⟨.polynomial 39,[8, 183, 175],⟨areaIndex (2,3,4),true,(303969/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[184, 10, 169],⟨areaIndex (2,4,9),true,(64059/200000)⟩⟩, .regular ⟨.polynomial 2,[1, 183, 189, 186, 24],⟨areaIndex (2,3,7),true,(66667/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(66667/500000)⟩, ⟨areaIndex (2,4,9),true,(64059/200000)⟩, ⟨areaIndex (2,3,4),true,(303969/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(85931/250000)⟩, ⟨areaIndex (1,2,8),true,(323033/1000000)⟩, ⟨areaIndex (1,2,4),true,(198537/500000)⟩,
   ⟨areaIndex (0,5,9),true,(350633/1000000)⟩, ⟨areaIndex (0,2,4),true,(25923/62500)⟩, ⟨areaIndex (1,4,9),true,(35171/50000)⟩,
   ⟨areaIndex (0,4,9),true,(364193/500000)⟩, ⟨areaIndex (1,4,8),true,(29151/200000)⟩, ⟨areaIndex (2,3,8),true,(117969/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 41,[190, 175, 0, 176, 13],⟨areaIndex (2,3,8),true,(11797/100000)⟩⟩, .regular ⟨.polynomial 5,[20, 172, 10, 174, 157],⟨areaIndex (0,4,8),true,(1973/12500)⟩⟩,
   .regular ⟨.polynomial 42,[40, 174, 205, 181, 157],⟨areaIndex (3,7,9),true,(127657/1000000)⟩⟩, .regular ⟨.polynomial 7,[215, 175, 206, 11, 168],⟨areaIndex (1,7,9),true,(105803/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 207, 5, 119, 204, 23, 163],⟨areaIndex (0,2,7),true,(50351/500000)⟩⟩, .regular ⟨.polynomial 11,[34, 202, 189, 8, 192, 203, 169],⟨areaIndex (4,5,7),true,(87809/500000)⟩⟩,
   .regular ⟨.polynomial 12,[190, 43, 188, 204, 34, 203, 170],⟨areaIndex (5,7,8),true,(5551/40000)⟩⟩, .regular ⟨.polynomial 44,[41, 193, 183, 14, 215, 36, 31],⟨areaIndex (0,5,8),true,(20397/125000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 192, 187, 34, 205, 37, 134],⟨areaIndex (1,4,7),true,(180339/1000000)⟩⟩, .regular ⟨.polynomial 14,[226, 181, 206, 18, 124, 186, 168],⟨areaIndex (0,3,7),true,(139677/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[227, 181, 218, 18, 26, 187, 175],⟨areaIndex (1,3,8),true,(13151/125000)⟩⟩, .regular ⟨.polynomial 17,[6, 32, 193],⟨areaIndex (0,2,8),true,(161119/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(161119/500000)⟩, ⟨areaIndex (1,3,8),true,(13151/125000)⟩, ⟨areaIndex (0,3,7),true,(139677/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(180339/1000000)⟩, ⟨areaIndex (0,5,8),true,(20397/125000)⟩, ⟨areaIndex (5,7,8),true,(5551/40000)⟩,
   ⟨areaIndex (4,5,7),true,(87809/500000)⟩, ⟨areaIndex (0,2,7),true,(50351/500000)⟩, ⟨areaIndex (1,7,9),true,(105803/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(127657/1000000)⟩, ⟨areaIndex (0,4,8),true,(1973/12500)⟩, ⟨areaIndex (2,3,8),true,(11797/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 18,[220, 10, 190],⟨areaIndex (0,3,4),true,(2149/6250)⟩⟩, .regular ⟨.polynomial 46,[221, 5, 189],⟨areaIndex (0,3,5),true,(43647/125000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 179, 185],⟨areaIndex (0,8,9),false,(629297/1000000)⟩⟩, .regular ⟨.polynomial 21,[37, 212, 15],⟨areaIndex (1,2,3),true,(352797/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 202, 194],⟨areaIndex (2,3,4),true,(30397/100000)⟩⟩, .regular ⟨.polynomial 24,[204, 201, 11],⟨areaIndex (2,4,5),true,(180809/500000)⟩⟩,
   .regular ⟨.polynomial 26,[202, 200, 11],⟨areaIndex (2,5,8),true,(12991/40000)⟩⟩, .regular ⟨.polynomial 27,[195, 194, 12],⟨areaIndex (3,5,7),true,(12991/40000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (1,2,5),true,(352797/1000000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,4,5),false,(69603/100000)⟩⟩,
   .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(319191/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[190, 199, 15, 231, 138, 220, 40],⟨areaIndex (1,7,8),true,(831/8000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(831/8000)⟩, ⟨areaIndex (2,3,4),false,(319191/500000)⟩, ⟨areaIndex (2,4,5),false,(69603/100000)⟩,
   ⟨areaIndex (1,2,5),true,(352797/1000000)⟩, ⟨areaIndex (3,5,7),true,(12991/40000)⟩, ⟨areaIndex (2,5,8),true,(12991/40000)⟩,
   ⟨areaIndex (2,4,5),true,(180809/500000)⟩, ⟨areaIndex (2,3,4),true,(30397/100000)⟩, ⟨areaIndex (1,2,3),true,(352797/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(629297/1000000)⟩, ⟨areaIndex (0,3,5),true,(43647/125000)⟩, ⟨areaIndex (0,3,4),true,(2149/6250)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 193, 227, 45, 242, 28, 224],⟨areaIndex (1,2,7),true,(25399/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[189, 25, 222, 0, 41, 13, 233],⟨areaIndex (0,7,8),true,(129099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[186, 23, 22, 223, 242, 13, 35],⟨areaIndex (0,4,7),true,(111877/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[187, 24, 23, 224, 242, 13, 33],⟨areaIndex (0,5,7),true,(8277/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[154, 8, 212, 28, 7, 226],⟨areaIndex (1,5,7),true,(188471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[155, 205, 10, 28, 247, 246, 244],⟨areaIndex (0,1,8),true,(6051/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 24, 214, 217, 13, 220],⟨areaIndex (2,3,7),true,(133343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 25, 215, 218, 8, 156],⟨areaIndex (3,4,7),false,(254337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 26, 216, 219, 158, 212],⟨areaIndex (3,5,7),false,(652197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 206, 208, 211, 222, 34, 214],⟨areaIndex (2,8,9),true,(26911/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 27, 209, 210, 224, 3],⟨areaIndex (2,3,8),true,(58987/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[191, 204, 206, 208, 26, 43],⟨areaIndex (1,4,8),true,(146563/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(146563/1000000)⟩, ⟨areaIndex (2,3,8),true,(58987/500000)⟩, ⟨areaIndex (2,8,9),true,(26911/200000)⟩,
   ⟨areaIndex (3,5,7),false,(652197/1000000)⟩, ⟨areaIndex (3,4,7),false,(254337/500000)⟩, ⟨areaIndex (2,3,7),true,(133343/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(6051/50000)⟩, ⟨areaIndex (1,5,7),true,(188471/1000000)⟩, ⟨areaIndex (0,5,7),true,(8277/50000)⟩,
   ⟨areaIndex (0,4,7),true,(111877/500000)⟩, ⟨areaIndex (0,7,8),true,(129099/1000000)⟩, ⟨areaIndex (1,2,7),true,(25399/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 31,[10, 209],⟨areaIndex (0,4,9),true,(728949/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 210],⟨areaIndex (1,4,9),true,(28149/40000)⟩⟩,
   .regular ⟨.polynomial 33,[33, 11, 225],⟨areaIndex (0,2,4),true,(26091/62500)⟩⟩, .regular ⟨.polynomial 35,[11, 242, 209],⟨areaIndex (0,5,9),true,(17577/50000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 31, 227],⟨areaIndex (1,2,4),true,(200167/500000)⟩⟩, .regular ⟨.polynomial 37,[16, 17, 223],⟨areaIndex (1,2,8),true,(32387/100000)⟩⟩,
   .regular ⟨.polynomial 38,[31, 6, 220],⟨areaIndex (1,3,4),true,(344771/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 229, 221],⟨areaIndex (2,3,4),true,(151987/500000)⟩⟩,
   .regular ⟨.polynomial 40,[230, 10, 215],⟨areaIndex (2,4,9),true,(64111/200000)⟩⟩, .regular ⟨.polynomial 2,[1, 229, 235, 232, 23],⟨areaIndex (2,3,7),true,(4167/31250)⟩⟩,
   .regular ⟨.polynomial 41,[236, 221, 0, 222, 13],⟨areaIndex (2,3,8),true,(4719/40000)⟩⟩, .regular ⟨.polynomial 5,[20, 218, 10, 220, 203],⟨areaIndex (0,4,8),true,(157997/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(157997/1000000)⟩, ⟨areaIndex (2,3,8),true,(4719/40000)⟩, ⟨areaIndex (2,3,7),true,(4167/31250)⟩,
   ⟨areaIndex (2,4,9),true,(64111/200000)⟩, ⟨areaIndex (2,3,4),true,(151987/500000)⟩, ⟨areaIndex (1,3,4),true,(344771/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(32387/100000)⟩, ⟨areaIndex (1,2,4),true,(200167/500000)⟩, ⟨areaIndex (0,5,9),true,(17577/50000)⟩,
   ⟨areaIndex (0,2,4),true,(26091/62500)⟩, ⟨areaIndex (1,4,9),true,(28149/40000)⟩, ⟨areaIndex (0,4,9),true,(728949/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 42,[38, 220, 251, 227, 203],⟨areaIndex (3,7,9),true,(63877/500000)⟩⟩, .regular ⟨.polynomial 7,[261, 221, 252, 11, 214],⟨areaIndex (1,7,9),true,(21167/200000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 253, 5, 165, 250, 23, 209],⟨areaIndex (0,2,7),true,(10111/100000)⟩⟩, .regular ⟨.polynomial 11,[33, 248, 235, 8, 238, 249, 215],⟨areaIndex (4,5,7),true,(1407/8000)⟩⟩,
   .regular ⟨.polynomial 12,[236, 41, 234, 250, 33, 249, 216],⟨areaIndex (5,7,8),true,(27767/200000)⟩⟩, .regular ⟨.polynomial 44,[39, 239, 229, 14, 261, 35, 30],⟨areaIndex (0,5,8),true,(41091/250000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 238, 233, 33, 251, 36, 180],⟨areaIndex (1,4,7),true,(180953/1000000)⟩⟩, .regular ⟨.polynomial 14,[272, 227, 252, 18, 170, 232, 214],⟨areaIndex (0,3,7),true,(17467/125000)⟩⟩,
   .regular ⟨.polynomial 15,[273, 227, 264, 18, 26, 233, 221],⟨areaIndex (1,3,8),true,(52621/500000)⟩⟩, .regular ⟨.polynomial 17,[6, 31, 239],⟨areaIndex (0,2,8),true,(323209/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[266, 10, 236],⟨areaIndex (0,3,4),true,(343997/1000000)⟩⟩, .regular ⟨.polynomial 46,[267, 5, 235],⟨areaIndex (0,3,5),true,(87591/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(87591/250000)⟩, ⟨areaIndex (0,3,4),true,(343997/1000000)⟩, ⟨areaIndex (0,2,8),true,(323209/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(52621/500000)⟩, ⟨areaIndex (0,3,7),true,(17467/125000)⟩, ⟨areaIndex (1,4,7),true,(180953/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(41091/250000)⟩, ⟨areaIndex (5,7,8),true,(27767/200000)⟩, ⟨areaIndex (4,5,7),true,(1407/8000)⟩,
   ⟨areaIndex (0,2,7),true,(10111/100000)⟩, ⟨areaIndex (1,7,9),true,(21167/200000)⟩, ⟨areaIndex (3,7,9),true,(63877/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 19,[12, 225, 231],⟨areaIndex (0,8,9),false,(31457/50000)⟩⟩, .regular ⟨.polynomial 21,[36, 258, 15],⟨areaIndex (1,2,3),true,(353339/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 248, 240],⟨areaIndex (2,3,4),true,(12159/40000)⟩⟩, .regular ⟨.polynomial 24,[250, 247, 11],⟨areaIndex (2,4,5),true,(579/1600)⟩⟩,
   .regular ⟨.polynomial 26,[248, 246, 11],⟨areaIndex (2,5,8),true,(64967/200000)⟩⟩, .regular ⟨.polynomial 27,[241, 240, 12],⟨areaIndex (3,5,7),true,(64967/200000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (1,2,5),true,(353339/1000000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,4,5),false,(27841/40000)⟩⟩,
   .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(1021/1600)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[236, 245, 15, 277, 184, 266, 40],⟨areaIndex (1,7,8),true,(20787/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 239, 273, 44, 288, 28, 270],⟨areaIndex (1,2,7),true,(127127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[235, 25, 268, 0, 41, 13, 279],⟨areaIndex (0,7,8),true,(129233/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(129233/1000000)⟩, ⟨areaIndex (1,2,7),true,(127127/1000000)⟩, ⟨areaIndex (1,7,8),true,(20787/200000)⟩,
   ⟨areaIndex (2,3,4),false,(1021/1600)⟩, ⟨areaIndex (2,4,5),false,(27841/40000)⟩, ⟨areaIndex (1,2,5),true,(353339/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(64967/200000)⟩, ⟨areaIndex (2,5,8),true,(64967/200000)⟩, ⟨areaIndex (2,4,5),true,(579/1600)⟩,
   ⟨areaIndex (2,3,4),true,(12159/40000)⟩, ⟨areaIndex (1,2,3),true,(353339/1000000)⟩, ⟨areaIndex (0,8,9),false,(31457/50000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[232, 23, 22, 269, 288, 13, 35],⟨areaIndex (0,4,7),true,(223863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[233, 24, 23, 270, 288, 13, 33],⟨areaIndex (0,5,7),true,(3317/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[200, 8, 258, 28, 7, 272],⟨areaIndex (1,5,7),true,(11793/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[201, 251, 10, 28, 293, 292, 290],⟨areaIndex (0,1,8),true,(4841/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 24, 260, 263, 13, 266],⟨areaIndex (2,3,7),true,(26669/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 25, 261, 264, 8, 202],⟨areaIndex (3,4,7),false,(101697/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[0, 251, 253, 256, 267, 33, 259],⟨areaIndex (2,8,9),true,(67309/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[235, 248, 250, 252, 24, 41],⟨areaIndex (1,4,8),true,(36679/250000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 253],⟨areaIndex (0,4,9),true,(729083/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 254],⟨areaIndex (1,4,9),true,(140757/200000)⟩⟩,
   .regular ⟨.polynomial 33,[31, 9, 269],⟨areaIndex (0,2,4),true,(417973/1000000)⟩⟩, .regular ⟨.polynomial 35,[9, 286, 253],⟨areaIndex (0,5,9),true,(7037/20000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(7037/20000)⟩, ⟨areaIndex (0,2,4),true,(417973/1000000)⟩, ⟨areaIndex (1,4,9),true,(140757/200000)⟩,
   ⟨areaIndex (0,4,9),true,(729083/1000000)⟩, ⟨areaIndex (1,4,8),true,(36679/250000)⟩, ⟨areaIndex (2,8,9),true,(67309/500000)⟩,
   ⟨areaIndex (3,4,7),false,(101697/200000)⟩, ⟨areaIndex (2,3,7),true,(26669/200000)⟩, ⟨areaIndex (0,1,8),true,(4841/40000)⟩,
   ⟨areaIndex (1,5,7),true,(11793/62500)⟩, ⟨areaIndex (0,5,7),true,(3317/20000)⟩, ⟨areaIndex (0,4,7),true,(223863/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 47,[13, 281, 7],⟨areaIndex (1,2,3),true,(5523/15625)⟩⟩, .regular ⟨.polynomial 36,[14, 30, 272],⟨areaIndex (1,2,4),true,(10027/25000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 16, 268],⟨areaIndex (1,2,8),true,(162031/500000)⟩⟩, .regular ⟨.polynomial 38,[30, 7, 265],⟨areaIndex (1,3,4),true,(172479/500000)⟩⟩,
   .regular ⟨.polynomial 40,[274, 9, 259],⟨areaIndex (2,4,9),true,(160309/500000)⟩⟩, .regular ⟨.polynomial 5,[16, 260, 8, 262, 245],⟨areaIndex (0,4,8),true,(79019/500000)⟩⟩,
   .regular ⟨.polynomial 42,[34, 262, 293, 269, 245],⟨areaIndex (3,7,9),true,(127787/1000000)⟩⟩, .regular ⟨.polynomial 7,[303, 263, 294, 9, 256],⟨areaIndex (1,7,9),true,(52921/500000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 295, 3, 207, 292, 19, 251],⟨areaIndex (0,2,7),true,(50603/500000)⟩⟩, .regular ⟨.polynomial 11,[29, 290, 277, 5, 280, 291, 257],⟨areaIndex (4,5,7),true,(35187/200000)⟩⟩,
   .regular ⟨.polynomial 12,[278, 37, 276, 292, 29, 291, 258],⟨areaIndex (5,7,8),true,(4339/31250)⟩⟩, .regular ⟨.polynomial 44,[35, 281, 271, 12, 303, 31, 26],⟨areaIndex (0,5,8),true,(41179/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(41179/250000)⟩, ⟨areaIndex (5,7,8),true,(4339/31250)⟩, ⟨areaIndex (4,5,7),true,(35187/200000)⟩,
   ⟨areaIndex (0,2,7),true,(50603/500000)⟩, ⟨areaIndex (1,7,9),true,(52921/500000)⟩, ⟨areaIndex (3,7,9),true,(127787/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(79019/500000)⟩, ⟨areaIndex (2,4,9),true,(160309/500000)⟩, ⟨areaIndex (1,3,4),true,(172479/500000)⟩,
   ⟨areaIndex (1,2,8),true,(162031/500000)⟩, ⟨areaIndex (1,2,4),true,(10027/25000)⟩, ⟨areaIndex (1,2,3),true,(5523/15625)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 45,[8, 280, 275, 29, 293, 32, 222],⟨areaIndex (1,4,7),true,(36233/200000)⟩⟩, .regular ⟨.polynomial 14,[314, 269, 294, 16, 212, 274, 256],⟨areaIndex (0,3,7),true,(139749/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[315, 269, 306, 16, 22, 275, 263],⟨areaIndex (1,3,8),true,(105249/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 27, 281],⟨areaIndex (0,2,8),true,(323439/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[308, 10, 278],⟨areaIndex (0,3,4),true,(172019/500000)⟩⟩, .regular ⟨.polynomial 46,[309, 5, 277],⟨areaIndex (0,3,5),true,(87679/250000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 267, 273],⟨areaIndex (0,8,9),false,(629099/1000000)⟩⟩, .regular ⟨.polynomial 24,[290, 287, 9],⟨areaIndex (2,4,5),true,(72387/200000)⟩⟩,
   .regular ⟨.polynomial 26,[288, 286, 9],⟨areaIndex (2,5,8),true,(20303/62500)⟩⟩, .regular ⟨.polynomial 27,[281, 280, 10],⟨areaIndex (3,5,7),true,(20303/62500)⟩⟩,
   .regular ⟨.polynomial 28,[21],⟨areaIndex (1,2,5),true,(5523/15625)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (2,3,4),false,(127613/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(127613/200000)⟩, ⟨areaIndex (1,2,5),true,(5523/15625)⟩, ⟨areaIndex (3,5,7),true,(20303/62500)⟩,
   ⟨areaIndex (2,5,8),true,(20303/62500)⟩, ⟨areaIndex (2,4,5),true,(72387/200000)⟩, ⟨areaIndex (0,8,9),false,(629099/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(87679/250000)⟩, ⟨areaIndex (0,3,4),true,(172019/500000)⟩, ⟨areaIndex (0,2,8),true,(323439/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(105249/1000000)⟩, ⟨areaIndex (0,3,7),true,(139749/1000000)⟩, ⟨areaIndex (1,4,7),true,(36233/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[275, 284, 12, 316, 223, 305, 33],⟨areaIndex (1,7,8),true,(51979/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 278, 312, 37, 327, 22, 309],⟨areaIndex (1,2,7),true,(63579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[274, 33, 307, 0, 34, 10, 318],⟨areaIndex (0,7,8),true,(8079/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[271, 20, 19, 308, 327, 10, 30],⟨areaIndex (0,4,7),true,(223889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[272, 21, 20, 309, 327, 10, 28],⟨areaIndex (0,5,7),true,(82973/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[239, 7, 297, 36, 6, 311],⟨areaIndex (1,5,7),true,(188741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[240, 290, 9, 67, 332, 331, 329],⟨areaIndex (0,1,8),true,(60513/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[47, 21, 299, 302, 7, 240],⟨areaIndex (3,4,7),false,(508441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[0, 289, 291, 294, 305, 27, 297],⟨areaIndex (2,8,9),true,(67317/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[273, 286, 288, 290, 20, 35],⟨areaIndex (1,4,8),true,(146761/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 291],⟨areaIndex (0,4,9),true,(364557/500000)⟩⟩, .regular ⟨.polynomial 32,[10, 292],⟨areaIndex (1,4,9),true,(10997/15625)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(10997/15625)⟩, ⟨areaIndex (0,4,9),true,(364557/500000)⟩, ⟨areaIndex (1,4,8),true,(146761/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(67317/500000)⟩, ⟨areaIndex (3,4,7),false,(508441/1000000)⟩, ⟨areaIndex (0,1,8),true,(60513/500000)⟩,
   ⟨areaIndex (1,5,7),true,(188741/1000000)⟩, ⟨areaIndex (0,5,7),true,(82973/500000)⟩, ⟨areaIndex (0,4,7),true,(223889/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(8079/62500)⟩, ⟨areaIndex (1,2,7),true,(63579/500000)⟩, ⟨areaIndex (1,7,8),true,(51979/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 33,[27, 8, 307],⟨areaIndex (0,2,4),true,(83619/200000)⟩⟩, .regular ⟨.polynomial 35,[8, 324, 291],⟨areaIndex (0,5,9),true,(175973/500000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 319, 45],⟨areaIndex (1,2,3),true,(353503/1000000)⟩⟩, .regular ⟨.polynomial 36,[13, 26, 310],⟨areaIndex (1,2,4),true,(401323/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 15, 306],⟨areaIndex (1,2,8),true,(81029/250000)⟩⟩, .regular ⟨.polynomial 38,[26, 7, 303],⟨areaIndex (1,3,4),true,(34501/100000)⟩⟩,
   .regular ⟨.polynomial 40,[312, 9, 297],⟨areaIndex (2,4,9),true,(160317/500000)⟩⟩, .regular ⟨.polynomial 5,[15, 298, 8, 300, 283],⟨areaIndex (0,4,8),true,(158047/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[30, 300, 331, 307, 283],⟨areaIndex (3,7,9),true,(63897/500000)⟩⟩, .regular ⟨.polynomial 7,[341, 301, 332, 9, 294],⟨areaIndex (1,7,9),true,(26461/250000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 333, 3, 245, 330, 18, 289],⟨areaIndex (0,2,7),true,(25309/250000)⟩⟩, .regular ⟨.polynomial 11,[27, 328, 315, 5, 318, 329, 295],⟨areaIndex (4,5,7),true,(3519/20000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(3519/20000)⟩, ⟨areaIndex (0,2,7),true,(25309/250000)⟩, ⟨areaIndex (1,7,9),true,(26461/250000)⟩,
   ⟨areaIndex (3,7,9),true,(63897/500000)⟩, ⟨areaIndex (0,4,8),true,(158047/1000000)⟩, ⟨areaIndex (2,4,9),true,(160317/500000)⟩,
   ⟨areaIndex (1,3,4),true,(34501/100000)⟩, ⟨areaIndex (1,2,8),true,(81029/250000)⟩, ⟨areaIndex (1,2,4),true,(401323/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(353503/1000000)⟩, ⟨areaIndex (0,5,9),true,(175973/500000)⟩, ⟨areaIndex (0,2,4),true,(83619/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 12,[316, 33, 314, 330, 27, 329, 296],⟨areaIndex (5,7,8),true,(138851/1000000)⟩⟩, .regular ⟨.polynomial 44,[31, 319, 309, 12, 341, 29, 25],⟨areaIndex (0,5,8),true,(164809/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 318, 313, 27, 331, 30, 260],⟨areaIndex (1,4,7),true,(181217/1000000)⟩⟩, .regular ⟨.polynomial 14,[352, 307, 332, 16, 250, 312, 294],⟨areaIndex (0,3,7),true,(139753/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[353, 307, 344, 16, 21, 313, 301],⟨areaIndex (1,3,8),true,(105251/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 26, 319],⟨areaIndex (0,2,8),true,(647/2000)⟩⟩,
   .regular ⟨.polynomial 18,[346, 10, 316],⟨areaIndex (0,3,4),true,(344047/1000000)⟩⟩, .regular ⟨.polynomial 46,[347, 5, 315],⟨areaIndex (0,3,5),true,(350809/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[12, 305, 311],⟨areaIndex (0,8,9),false,(62909/100000)⟩⟩, .regular ⟨.polynomial 24,[328, 325, 9],⟨areaIndex (2,4,5),true,(7239/20000)⟩⟩,
   .regular ⟨.polynomial 27,[318, 317, 9],⟨areaIndex (3,5,7),true,(324851/1000000)⟩⟩, .regular ⟨.polynomial 28,[20],⟨areaIndex (1,2,5),true,(353503/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(353503/1000000)⟩, ⟨areaIndex (3,5,7),true,(324851/1000000)⟩, ⟨areaIndex (2,4,5),true,(7239/20000)⟩,
   ⟨areaIndex (0,8,9),false,(62909/100000)⟩, ⟨areaIndex (0,3,5),true,(350809/1000000)⟩, ⟨areaIndex (0,3,4),true,(344047/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(647/2000)⟩, ⟨areaIndex (1,3,8),true,(105251/1000000)⟩, ⟨areaIndex (0,3,7),true,(139753/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(181217/1000000)⟩, ⟨areaIndex (0,5,8),true,(164809/1000000)⟩, ⟨areaIndex (5,7,8),true,(138851/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 30,[2],⟨areaIndex (2,3,4),false,(12761/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[312, 321, 11, 353, 260, 342, 31],⟨areaIndex (1,7,8),true,(25991/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[5, 315, 349, 35, 364, 21, 346],⟨areaIndex (1,2,7),true,(63583/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[311, 70, 344, 0, 32, 9, 355],⟨areaIndex (0,7,8),true,(129273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[308, 19, 18, 345, 364, 9, 29],⟨areaIndex (0,4,7),true,(44779/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[309, 20, 19, 346, 364, 9, 27],⟨areaIndex (0,5,7),true,(82987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[276, 7, 334, 73, 6, 348],⟨areaIndex (1,5,7),true,(188753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[83, 19, 335, 338, 6, 276],⟨areaIndex (3,4,7),false,(50843/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[0, 325, 327, 330, 341, 25, 333],⟨areaIndex (2,8,9),true,(134637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[309, 322, 324, 326, 18, 33],⟨areaIndex (1,4,8),true,(146773/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 327],⟨areaIndex (0,4,9),true,(729123/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 328],⟨areaIndex (1,4,9),true,(351907/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(351907/500000)⟩, ⟨areaIndex (0,4,9),true,(729123/1000000)⟩, ⟨areaIndex (1,4,8),true,(146773/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(134637/1000000)⟩, ⟨areaIndex (3,4,7),false,(50843/100000)⟩, ⟨areaIndex (1,5,7),true,(188753/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(82987/500000)⟩, ⟨areaIndex (0,4,7),true,(44779/200000)⟩, ⟨areaIndex (0,7,8),true,(129273/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(63583/500000)⟩, ⟨areaIndex (1,7,8),true,(25991/250000)⟩, ⟨areaIndex (2,3,4),false,(12761/20000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 33,[25, 7, 343],⟨areaIndex (0,2,4),true,(418131/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 360, 327],⟨areaIndex (0,5,9),true,(175987/500000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 23, 345],⟨areaIndex (1,2,4),true,(401383/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 13, 341],⟨areaIndex (1,2,8),true,(32413/100000)⟩⟩,
   .regular ⟨.polynomial 38,[23, 6, 338],⟨areaIndex (1,3,4),true,(5391/15625)⟩⟩, .regular ⟨.polynomial 40,[347, 8, 332],⟨areaIndex (2,4,9),true,(320637/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 333, 7, 335, 318],⟨areaIndex (0,4,8),true,(3161/20000)⟩⟩, .regular ⟨.polynomial 42,[27, 335, 366, 342, 318],⟨areaIndex (3,7,9),true,(31949/250000)⟩⟩,
   .regular ⟨.polynomial 7,[376, 336, 367, 8, 329],⟨areaIndex (1,7,9),true,(21169/200000)⟩⟩, .regular ⟨.polynomial 43,[6, 368, 3, 280, 365, 16, 324],⟨areaIndex (0,2,7),true,(101243/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[24, 363, 350, 5, 353, 364, 330],⟨areaIndex (4,5,7),true,(87977/500000)⟩⟩, .regular ⟨.polynomial 44,[27, 353, 343, 10, 375, 25, 22],⟨areaIndex (0,5,8),true,(82417/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(82417/500000)⟩, ⟨areaIndex (4,5,7),true,(87977/500000)⟩, ⟨areaIndex (0,2,7),true,(101243/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(21169/200000)⟩, ⟨areaIndex (3,7,9),true,(31949/250000)⟩, ⟨areaIndex (0,4,8),true,(3161/20000)⟩,
   ⟨areaIndex (2,4,9),true,(320637/1000000)⟩, ⟨areaIndex (1,3,4),true,(5391/15625)⟩, ⟨areaIndex (1,2,8),true,(32413/100000)⟩,
   ⟨areaIndex (1,2,4),true,(401383/1000000)⟩, ⟨areaIndex (0,5,9),true,(175987/500000)⟩, ⟨areaIndex (0,2,4),true,(418131/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 45,[7, 352, 347, 24, 365, 26, 294],⟨areaIndex (1,4,7),true,(18123/100000)⟩⟩, .regular ⟨.polynomial 15,[386, 340, 377, 13, 54, 346, 334],⟨areaIndex (1,3,8),true,(26313/250000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 22, 352],⟨areaIndex (0,2,8),true,(80879/250000)⟩⟩, .regular ⟨.polynomial 18,[379, 8, 349],⟨areaIndex (0,3,4),true,(6881/20000)⟩⟩,
   .regular ⟨.polynomial 46,[380, 4, 348],⟨areaIndex (0,3,5),true,(175417/500000)⟩⟩, .regular ⟨.polynomial 19,[10, 338, 344],⟨areaIndex (0,8,9),false,(629087/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[361, 358, 7],⟨areaIndex (2,4,5),true,(180977/500000)⟩⟩, .regular ⟨.polynomial 30,[0],⟨areaIndex (2,3,4),false,(319023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[343, 352, 8, 384, 291, 373, 25],⟨areaIndex (1,7,8),true,(20793/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[3, 346, 380, 29, 395, 17, 377],⟨areaIndex (1,2,7),true,(1987/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[342, 101, 375, 0, 63, 7, 386],⟨areaIndex (0,7,8),true,(5171/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[339, 15, 14, 376, 395, 7, 24],⟨areaIndex (0,4,7),true,(223897/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(223897/1000000)⟩, ⟨areaIndex (0,7,8),true,(5171/40000)⟩, ⟨areaIndex (1,2,7),true,(1987/15625)⟩,
   ⟨areaIndex (1,7,8),true,(20793/200000)⟩, ⟨areaIndex (2,3,4),false,(319023/500000)⟩, ⟨areaIndex (2,4,5),true,(180977/500000)⟩,
   ⟨areaIndex (0,8,9),false,(629087/1000000)⟩, ⟨areaIndex (0,3,5),true,(175417/500000)⟩, ⟨areaIndex (0,3,4),true,(6881/20000)⟩,
   ⟨areaIndex (0,2,8),true,(80879/250000)⟩, ⟨areaIndex (1,3,8),true,(26313/250000)⟩, ⟨areaIndex (1,4,7),true,(18123/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[340, 16, 15, 377, 395, 7, 22],⟨areaIndex (0,5,7),true,(82991/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[337, 350, 352, 354, 12, 25],⟨areaIndex (1,4,8),true,(146777/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 2, 369],⟨areaIndex (0,2,4),true,(20907/50000)⟩⟩, .regular ⟨.polynomial 35,[2, 386, 353],⟨areaIndex (0,5,9),true,(175991/500000)⟩⟩,
   .regular ⟨.polynomial 47,[6, 381, 107],⟨areaIndex (1,2,3),true,(353513/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 8, 367],⟨areaIndex (1,2,8),true,(324133/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 4, 364],⟨areaIndex (1,3,4),true,(345029/1000000)⟩⟩, .regular ⟨.polynomial 11,[12, 384, 371, 0, 374, 385, 351],⟨areaIndex (4,5,7),true,(35191/200000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 374, 364, 5, 396, 13, 12],⟨areaIndex (0,5,8),true,(164841/1000000)⟩⟩, .regular ⟨.polynomial 46,[397, 0, 365],⟨areaIndex (0,3,5),true,(350841/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[377, 374, 2],⟨areaIndex (2,4,5),true,(72391/200000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (1,2,5),true,(353513/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(353513/1000000)⟩, ⟨areaIndex (2,4,5),true,(72391/200000)⟩, ⟨areaIndex (0,3,5),true,(350841/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(164841/1000000)⟩, ⟨areaIndex (4,5,7),true,(35191/200000)⟩, ⟨areaIndex (1,3,4),true,(345029/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(324133/1000000)⟩, ⟨areaIndex (1,2,3),true,(353513/1000000)⟩, ⟨areaIndex (0,5,9),true,(175991/500000)⟩,
   ⟨areaIndex (0,2,4),true,(20907/50000)⟩, ⟨areaIndex (1,4,8),true,(146777/1000000)⟩, ⟨areaIndex (0,5,7),true,(82991/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[18, 361, 395, 13, 410, 6, 392],⟨areaIndex (1,2,7),true,(127169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[353, 29, 28, 390, 408, 3, 9],⟨areaIndex (0,5,7),true,(5187/31250)⟩⟩,
   .regular ⟨.polynomial 35,[0, 397, 364],⟨areaIndex (0,5,9),true,(21999/62500)⟩⟩, .regular ⟨.polynomial 45,[8, 379, 374, 3, 392, 4, 321],⟨areaIndex (1,4,7),true,(90617/500000)⟩⟩,
   .regular ⟨.polynomial 48,[3, 0, 383],⟨areaIndex (1,2,4),true,(401403/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(401403/1000000)⟩, ⟨areaIndex (1,4,7),true,(90617/500000)⟩, ⟨areaIndex (0,5,9),true,(21999/62500)⟩,
   ⟨areaIndex (0,5,7),true,(5187/31250)⟩, ⟨areaIndex (1,2,7),true,(127169/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(21999/62500)⟩, ⟨areaIndex (1,2,4),true,(401403/1000000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  have hb6 := replay_sound hs hx hr hb5 steps5_checked
  have hb7 := replay_sound hs hx hr hb6 steps6_checked
  have hb8 := replay_sound hs hx hr hb7 steps7_checked
  have hb9 := replay_sound hs hx hr hb8 steps8_checked
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmppStage0
