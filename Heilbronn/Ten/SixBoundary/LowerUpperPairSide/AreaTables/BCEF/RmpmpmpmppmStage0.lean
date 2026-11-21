module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(40501/62500)), ((21139/200000),(201211/500000)), ((253549/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(818837/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(387611/500000)), ((212863/1000000),(1797/3125)), ((1083/4000),(18121/20000)), ((466719/1000000),(440911/500000)), ((828413/1000000),(1)), ((119863/1000000),(108351/200000))]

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
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (0,8,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(56077611013/100000000000)⟩, ⟨areaIndex (2,4,5),false,(42177636643/50000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,9),false,(42033795291/100000000000)⟩, ⟨areaIndex (1,2,8),false,(171047454251/250000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(91603258351/250000000000)⟩, ⟨areaIndex (0,1,9),true,(99296067419/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (91603258351/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation21 : Relation := .affine (1,2,4,7)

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

def terms28 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def relation42 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 0 7 1 2 4 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 4 0 3 5 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,3,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (1,2,3,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .six 2 5 1 3 4 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (1,2,3) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (1,3,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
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
   clause28_holds S hbox hs,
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
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 46, 15],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[43, 36, 41, 38, 4],⟨areaIndex (1,4,7),true,(64273/500000)⟩⟩,
   .regular ⟨.polynomial 2,[36, 29, 35, 32, 3],⟨areaIndex (2,3,7),true,(107271/1000000)⟩⟩, .regular ⟨.polynomial 3,[57, 22, 54, 36, 13],⟨areaIndex (2,3,8),true,(7003/62500)⟩⟩,
   .regular ⟨.polynomial 4,[63, 19, 52, 2, 6],⟨areaIndex (0,4,7),true,(16591/125000)⟩⟩, .regular ⟨.polynomial 5,[0, 19, 53, 21, 5],⟨areaIndex (0,4,8),true,(27421/200000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 34, 54, 49, 8],⟨areaIndex (0,2,9),true,(103147/1000000)⟩⟩, .regular ⟨.polynomial 7,[62, 22, 53, 44, 15],⟨areaIndex (1,7,9),true,(13101/125000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 58, 22, 62, 36, 59, 19],⟨areaIndex (2,8,9),true,(20747/200000)⟩⟩, .regular ⟨.polynomial 9,[51, 55, 31, 64, 49, 57, 18],⟨areaIndex (1,4,7),true,(30031/200000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 70, 56, 51, 57, 50, 13],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩, .regular ⟨.polynomial 11,[42, 51, 38, 53, 41, 52, 18],⟨areaIndex (4,5,7),true,(15599/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(15599/100000)⟩, ⟨areaIndex (0,5,7),true,(139553/1000000)⟩, ⟨areaIndex (1,4,7),true,(30031/200000)⟩,
   ⟨areaIndex (2,8,9),true,(20747/200000)⟩, ⟨areaIndex (1,7,9),true,(13101/125000)⟩, ⟨areaIndex (0,2,9),true,(103147/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(27421/200000)⟩, ⟨areaIndex (0,4,7),true,(16591/125000)⟩, ⟨areaIndex (2,3,8),true,(7003/62500)⟩,
   ⟨areaIndex (2,3,7),true,(107271/1000000)⟩, ⟨areaIndex (1,4,7),true,(64273/500000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[39, 51, 37, 53, 38, 52, 19],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩, .regular ⟨.polynomial 13,[53, 41, 5, 47, 51, 43, 19],⟨areaIndex (3,7,9),true,(104571/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[74, 29, 54, 62, 71, 34, 16],⟨areaIndex (0,3,7),true,(135267/1000000)⟩⟩, .regular ⟨.polynomial 15,[75, 29, 66, 52, 71, 35, 23],⟨areaIndex (1,3,8),true,(50627/500000)⟩⟩,
   .regular ⟨.polynomial 16,[75, 28, 64, 52, 71, 32, 18],⟨areaIndex (0,7,8),true,(93487/1000000)⟩⟩, .regular ⟨.polynomial 17,[70, 0, 42],⟨areaIndex (0,2,8),true,(279487/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[69, 12, 39],⟨areaIndex (0,3,4),true,(64621/200000)⟩⟩, .regular ⟨.polynomial 19,[13, 27, 33],⟨areaIndex (0,8,9),false,(40627/62500)⟩⟩,
   .regular ⟨.polynomial 20,[9, 66, 33],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩, .regular ⟨.polynomial 21,[66, 11, 51],⟨areaIndex (1,2,4),true,(67231/200000)⟩⟩,
   .regular ⟨.polynomial 22,[62, 14, 8],⟨areaIndex (1,3,9),true,(302379/1000000)⟩⟩, .regular ⟨.polynomial 23,[19, 52, 44],⟨areaIndex (2,3,4),true,(4657/15625)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(4657/15625)⟩, ⟨areaIndex (1,3,9),true,(302379/1000000)⟩, ⟨areaIndex (1,2,4),true,(67231/200000)⟩,
   ⟨areaIndex (0,5,9),true,(325553/1000000)⟩, ⟨areaIndex (0,8,9),false,(40627/62500)⟩, ⟨areaIndex (0,3,4),true,(64621/200000)⟩,
   ⟨areaIndex (0,2,8),true,(279487/1000000)⟩, ⟨areaIndex (0,7,8),true,(93487/1000000)⟩, ⟨areaIndex (1,3,8),true,(50627/500000)⟩,
   ⟨areaIndex (0,3,7),true,(135267/1000000)⟩, ⟨areaIndex (3,7,9),true,(104571/1000000)⟩, ⟨areaIndex (5,7,8),true,(26213/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[54, 51, 12],⟨areaIndex (2,4,5),true,(34199/100000)⟩⟩, .regular ⟨.polynomial 25,[54, 16, 39],⟨areaIndex (2,4,9),true,(57947/200000)⟩⟩,
   .regular ⟨.polynomial 26,[53, 51, 13],⟨areaIndex (2,5,8),true,(63413/200000)⟩⟩, .regular ⟨.polynomial 27,[46, 45, 14],⟨areaIndex (3,5,7),true,(63413/200000)⟩⟩,
   .regular ⟨.polynomial 28,[3],⟨areaIndex (2,4,9),false,(65801/100000)⟩⟩, .regular ⟨.polynomial 29,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 29,[63],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (2,4,5),false,(10968/15625)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (2,3,4),false,(65801/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[44, 54, 27, 84, 90, 73, 23],⟨areaIndex (1,7,8),true,(99413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[45, 55, 28, 85, 27, 66, 8],⟨areaIndex (2,8,9),true,(23243/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[15, 47, 81, 18, 96, 79, 78],⟨areaIndex (1,2,7),true,(11961/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(11961/100000)⟩, ⟨areaIndex (2,8,9),true,(23243/200000)⟩, ⟨areaIndex (1,7,8),true,(99413/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(65801/100000)⟩, ⟨areaIndex (2,4,5),false,(10968/15625)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,4,9),false,(65801/100000)⟩, ⟨areaIndex (3,5,7),true,(63413/200000)⟩,
   ⟨areaIndex (2,5,8),true,(63413/200000)⟩, ⟨areaIndex (2,4,9),true,(57947/200000)⟩, ⟨areaIndex (2,4,5),true,(34199/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[43, 33, 76, 0, 92, 18, 87],⟨areaIndex (0,7,8),true,(11799/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[42, 62, 3, 1, 14, 69, 54],⟨areaIndex (3,7,9),true,(6073/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[41, 0, 30, 78, 97, 19, 86],⟨areaIndex (0,4,7),true,(215787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[42, 1, 31, 79, 97, 91, 18],⟨areaIndex (0,5,7),true,(18927/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 12, 67, 37, 101, 100, 98],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 60, 14, 37, 102, 101, 99],⟨areaIndex (0,1,8),true,(60177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 30, 69, 72, 18, 75],⟨areaIndex (2,3,7),true,(65717/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 31, 70, 73, 10, 12],⟨areaIndex (3,4,7),false,(104839/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 32, 71, 74, 14, 67],⟨areaIndex (3,5,7),false,(327173/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[16, 59, 10, 74, 38, 53],⟨areaIndex (0,8,9),false,(61677/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[17, 60, 11, 75, 52, 50],⟨areaIndex (1,2,8),false,(153993/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[18, 61, 12, 76, 25, 84],⟨areaIndex (1,4,8),true,(145597/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(145597/1000000)⟩, ⟨areaIndex (1,2,8),false,(153993/250000)⟩, ⟨areaIndex (0,8,9),false,(61677/100000)⟩,
   ⟨areaIndex (3,5,7),false,(327173/500000)⟩, ⟨areaIndex (3,4,7),false,(104839/200000)⟩, ⟨areaIndex (2,3,7),true,(65717/500000)⟩,
   ⟨areaIndex (0,1,8),true,(60177/500000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩, ⟨areaIndex (0,5,7),true,(18927/125000)⟩,
   ⟨areaIndex (0,4,7),true,(215787/1000000)⟩, ⟨areaIndex (3,7,9),true,(6073/50000)⟩, ⟨areaIndex (0,7,8),true,(11799/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[4, 64, 66, 69, 80, 22, 72],⟨areaIndex (2,8,9),true,(127903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 36, 67, 68, 82, 6],⟨areaIndex (2,3,8),true,(29329/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[50, 62, 64, 66, 99, 10, 29],⟨areaIndex (0,5,8),true,(70627/500000)⟩⟩, .regular ⟨.polynomial 31,[14, 67],⟨areaIndex (0,4,9),true,(8973/12500)⟩⟩,
   .regular ⟨.polynomial 32,[18, 68],⟨areaIndex (1,4,9),true,(699263/1000000)⟩⟩, .regular ⟨.polynomial 33,[106, 14, 83],⟨areaIndex (0,2,4),true,(401787/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[105, 3, 73],⟨areaIndex (0,3,5),true,(163627/500000)⟩⟩, .regular ⟨.polynomial 35,[15, 101, 68],⟨areaIndex (0,5,9),true,(42177/125000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 46, 86],⟨areaIndex (1,2,4),true,(72553/200000)⟩⟩, .regular ⟨.polynomial 37,[21, 23, 82],⟨areaIndex (1,2,8),true,(312023/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[42, 10, 79],⟨areaIndex (1,3,4),true,(339851/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 88, 80],⟨areaIndex (2,3,4),true,(75829/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(75829/250000)⟩, ⟨areaIndex (1,3,4),true,(339851/1000000)⟩, ⟨areaIndex (1,2,8),true,(312023/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(72553/200000)⟩, ⟨areaIndex (0,5,9),true,(42177/125000)⟩, ⟨areaIndex (0,3,5),true,(163627/500000)⟩,
   ⟨areaIndex (0,2,4),true,(401787/1000000)⟩, ⟨areaIndex (1,4,9),true,(699263/1000000)⟩, ⟨areaIndex (0,4,9),true,(8973/12500)⟩,
   ⟨areaIndex (0,5,8),true,(70627/500000)⟩, ⟨areaIndex (2,3,8),true,(29329/250000)⟩, ⟨areaIndex (2,8,9),true,(127903/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[89, 11, 74],⟨areaIndex (2,4,9),true,(313903/1000000)⟩⟩, .regular ⟨.polynomial 2,[1, 88, 94, 91, 29],⟨areaIndex (2,3,7),true,(33033/250000)⟩⟩,
   .regular ⟨.polynomial 41,[95, 80, 0, 81, 17],⟨areaIndex (2,3,8),true,(23483/200000)⟩⟩, .regular ⟨.polynomial 42,[9, 77, 11, 92, 34],⟨areaIndex (0,4,8),true,(79121/500000)⟩⟩,
   .regular ⟨.polynomial 43,[49, 79, 110, 86, 63],⟨areaIndex (3,7,9),true,(125333/1000000)⟩⟩, .regular ⟨.polynomial 6,[120, 4, 13, 108, 67],⟨areaIndex (0,2,9),true,(54751/500000)⟩⟩,
   .regular ⟨.polynomial 7,[121, 81, 112, 13, 74],⟨areaIndex (1,7,9),true,(26341/250000)⟩⟩, .regular ⟨.polynomial 44,[10, 113, 6, 26, 110, 28, 69],⟨areaIndex (0,2,7),true,(95623/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 114, 90, 123, 108, 16, 77],⟨areaIndex (1,4,7),true,(160161/1000000)⟩⟩, .regular ⟨.polynomial 11,[44, 109, 96, 10, 99, 110, 76],⟨areaIndex (4,5,7),true,(86293/500000)⟩⟩,
   .regular ⟨.polynomial 12,[97, 54, 95, 111, 43, 110, 77],⟨areaIndex (5,7,8),true,(17159/125000)⟩⟩, .regular ⟨.polynomial 45,[16, 100, 90, 17, 122, 46, 38],⟨areaIndex (0,5,8),true,(75687/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(75687/500000)⟩, ⟨areaIndex (5,7,8),true,(17159/125000)⟩, ⟨areaIndex (4,5,7),true,(86293/500000)⟩,
   ⟨areaIndex (1,4,7),true,(160161/1000000)⟩, ⟨areaIndex (0,2,7),true,(95623/1000000)⟩, ⟨areaIndex (1,7,9),true,(26341/250000)⟩,
   ⟨areaIndex (0,2,9),true,(54751/500000)⟩, ⟨areaIndex (3,7,9),true,(125333/1000000)⟩, ⟨areaIndex (0,4,8),true,(79121/500000)⟩,
   ⟨areaIndex (2,3,8),true,(23483/200000)⟩, ⟨areaIndex (2,3,7),true,(33033/250000)⟩, ⟨areaIndex (2,4,9),true,(313903/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[132, 86, 123, 19, 30, 92, 80],⟨areaIndex (1,3,8),true,(1047/10000)⟩⟩, .regular ⟨.polynomial 17,[5, 36, 98],⟨areaIndex (0,2,8),true,(306613/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[125, 10, 95],⟨areaIndex (0,3,4),true,(172121/500000)⟩⟩, .regular ⟨.polynomial 46,[126, 3, 94],⟨areaIndex (0,3,5),true,(168687/500000)⟩⟩,
   .regular ⟨.polynomial 47,[40, 116, 14],⟨areaIndex (1,2,3),true,(172371/500000)⟩⟩, .regular ⟨.polynomial 21,[41, 8, 107],⟨areaIndex (1,2,4),true,(372771/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[118, 11, 13],⟨areaIndex (1,3,9),true,(323697/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 108, 100],⟨areaIndex (2,3,4),true,(60683/200000)⟩⟩,
   .regular ⟨.polynomial 24,[110, 107, 10],⟨areaIndex (2,4,5),true,(179293/500000)⟩⟩, .regular ⟨.polynomial 26,[108, 106, 10],⟨areaIndex (2,5,8),true,(40409/125000)⟩⟩,
   .regular ⟨.polynomial 27,[101, 100, 11],⟨areaIndex (3,5,7),true,(40409/125000)⟩⟩, .regular ⟨.polynomial 28,[2],⟨areaIndex (2,4,9),false,(320707/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(320707/500000)⟩, ⟨areaIndex (3,5,7),true,(40409/125000)⟩, ⟨areaIndex (2,5,8),true,(40409/125000)⟩,
   ⟨areaIndex (2,4,5),true,(179293/500000)⟩, ⟨areaIndex (2,3,4),true,(60683/200000)⟩, ⟨areaIndex (1,3,9),true,(323697/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(372771/1000000)⟩, ⟨areaIndex (1,2,3),true,(172371/500000)⟩, ⟨areaIndex (0,3,5),true,(168687/500000)⟩,
   ⟨areaIndex (0,3,4),true,(172121/500000)⟩, ⟨areaIndex (0,2,8),true,(306613/1000000)⟩, ⟨areaIndex (1,3,8),true,(1047/10000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[23],⟨areaIndex (2,4,5),false,(686097/1000000)⟩⟩, .regular ⟨.polynomial 48,[8],⟨areaIndex (1,2,5),true,(172371/500000)⟩⟩,
   .regular ⟨.polynomial 30,[5],⟨areaIndex (2,3,4),false,(320707/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[98, 108, 23, 138, 46, 127, 18],⟨areaIndex (1,7,8),true,(25359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[42, 100, 134, 51, 149, 30, 131],⟨areaIndex (1,2,7),true,(5041/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[96, 27, 129, 0, 47, 15, 140],⟨areaIndex (0,7,8),true,(126833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[43, 115, 2, 1, 11, 122, 107],⟨areaIndex (3,7,9),true,(12783/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[94, 0, 24, 131, 150, 16, 39],⟨areaIndex (0,4,7),true,(3473/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[95, 1, 25, 132, 150, 16, 36],⟨areaIndex (0,5,7),true,(161867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[63, 10, 120, 31, 7, 134],⟨areaIndex (1,5,7),true,(37003/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[64, 113, 12, 31, 155, 154, 152],⟨areaIndex (0,1,8),true,(12089/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 25, 122, 125, 15, 128],⟨areaIndex (2,3,7),true,(67599/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(67599/500000)⟩, ⟨areaIndex (0,1,8),true,(12089/100000)⟩, ⟨areaIndex (1,5,7),true,(37003/200000)⟩,
   ⟨areaIndex (0,5,7),true,(161867/1000000)⟩, ⟨areaIndex (0,4,7),true,(3473/15625)⟩, ⟨areaIndex (3,7,9),true,(12783/100000)⟩,
   ⟨areaIndex (0,7,8),true,(126833/1000000)⟩, ⟨areaIndex (1,2,7),true,(5041/40000)⟩, ⟨areaIndex (1,7,8),true,(25359/250000)⟩,
   ⟨areaIndex (2,3,4),false,(320707/500000)⟩, ⟨areaIndex (1,2,5),true,(172371/500000)⟩, ⟨areaIndex (2,4,5),false,(686097/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 26, 123, 126, 9, 65],⟨areaIndex (3,4,7),false,(254503/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 27, 124, 127, 67, 120],⟨areaIndex (3,5,7),false,(162127/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[14, 112, 49, 127, 32, 106],⟨areaIndex (0,8,9),false,(121807/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[15, 113, 50, 128, 105, 103],⟨areaIndex (1,2,8),false,(122367/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[16, 114, 51, 129, 22, 47],⟨areaIndex (1,4,8),true,(38859/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[4, 117, 119, 122, 133, 40, 125],⟨areaIndex (2,8,9),true,(1667/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 31, 120, 121, 135, 6],⟨areaIndex (2,3,8),true,(1858/15625)⟩⟩, .regular ⟨.polynomial 31,[13, 119],⟨areaIndex (0,4,9),true,(726683/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 120],⟨areaIndex (1,4,9),true,(350643/500000)⟩⟩, .regular ⟨.polynomial 33,[37, 13, 135],⟨areaIndex (0,2,4),true,(82179/200000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 152, 119],⟨areaIndex (0,5,9),true,(347867/1000000)⟩⟩, .regular ⟨.polynomial 36,[18, 38, 137],⟨areaIndex (1,2,4),true,(189593/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(189593/500000)⟩, ⟨areaIndex (0,5,9),true,(347867/1000000)⟩, ⟨areaIndex (0,2,4),true,(82179/200000)⟩,
   ⟨areaIndex (1,4,9),true,(350643/500000)⟩, ⟨areaIndex (0,4,9),true,(726683/1000000)⟩, ⟨areaIndex (2,3,8),true,(1858/15625)⟩,
   ⟨areaIndex (2,8,9),true,(1667/12500)⟩, ⟨areaIndex (1,4,8),true,(38859/250000)⟩, ⟨areaIndex (1,2,8),false,(122367/200000)⟩,
   ⟨areaIndex (0,8,9),false,(121807/200000)⟩, ⟨areaIndex (3,5,7),false,(162127/250000)⟩, ⟨areaIndex (3,4,7),false,(254503/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[19, 20, 133],⟨areaIndex (1,2,8),true,(320461/1000000)⟩⟩, .regular ⟨.polynomial 38,[36, 8, 130],⟨areaIndex (1,3,4),true,(22071/62500)⟩⟩,
   .regular ⟨.polynomial 39,[7, 139, 131],⟨areaIndex (2,3,4),true,(19057/62500)⟩⟩, .regular ⟨.polynomial 40,[140, 9, 125],⟨areaIndex (2,4,9),true,(998/3125)⟩⟩,
   .regular ⟨.polynomial 2,[1, 139, 145, 142, 27],⟨areaIndex (2,3,7),true,(135401/1000000)⟩⟩, .regular ⟨.polynomial 41,[146, 131, 0, 132, 15],⟨areaIndex (2,3,8),true,(118941/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 128, 10, 143, 30],⟨areaIndex (0,4,8),true,(164939/1000000)⟩⟩, .regular ⟨.polynomial 6,[170, 3, 11, 158, 117],⟨areaIndex (0,2,9),true,(111027/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[171, 131, 162, 11, 124],⟨areaIndex (1,7,9),true,(52789/500000)⟩⟩, .regular ⟨.polynomial 44,[9, 163, 5, 76, 160, 25, 119],⟨areaIndex (0,2,7),true,(49311/500000)⟩⟩,
   .regular ⟨.polynomial 11,[37, 158, 145, 8, 148, 159, 125],⟨areaIndex (4,5,7),true,(17659/100000)⟩⟩, .regular ⟨.polynomial 12,[146, 46, 144, 160, 37, 159, 126],⟨areaIndex (5,7,8),true,(69283/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(69283/500000)⟩, ⟨areaIndex (4,5,7),true,(17659/100000)⟩, ⟨areaIndex (0,2,7),true,(49311/500000)⟩,
   ⟨areaIndex (1,7,9),true,(52789/500000)⟩, ⟨areaIndex (0,2,9),true,(111027/1000000)⟩, ⟨areaIndex (0,4,8),true,(164939/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(118941/1000000)⟩, ⟨areaIndex (2,3,7),true,(135401/1000000)⟩, ⟨areaIndex (2,4,9),true,(998/3125)⟩,
   ⟨areaIndex (2,3,4),true,(19057/62500)⟩, ⟨areaIndex (1,3,4),true,(22071/62500)⟩, ⟨areaIndex (1,2,8),true,(320461/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 45,[44, 149, 139, 14, 171, 39, 33],⟨areaIndex (0,5,8),true,(32097/200000)⟩⟩, .regular ⟨.polynomial 49,[11, 148, 143, 35, 161, 40, 91],⟨areaIndex (1,4,7),true,(89511/500000)⟩⟩,
   .regular ⟨.polynomial 15,[182, 136, 173, 17, 27, 142, 130],⟨areaIndex (1,3,8),true,(10497/100000)⟩⟩, .regular ⟨.polynomial 17,[5, 33, 148],⟨areaIndex (0,2,8),true,(63691/200000)⟩⟩,
   .regular ⟨.polynomial 18,[175, 9, 145],⟨areaIndex (0,3,4),true,(350939/1000000)⟩⟩, .regular ⟨.polynomial 46,[176, 4, 144],⟨areaIndex (0,3,5),true,(69297/200000)⟩⟩,
   .regular ⟨.polynomial 47,[37, 166, 13],⟨areaIndex (1,2,3),true,(177213/500000)⟩⟩, .regular ⟨.polynomial 21,[38, 5, 157],⟨areaIndex (1,2,4),true,(398047/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[168, 11, 37],⟨areaIndex (1,3,9),true,(40801/125000)⟩⟩, .regular ⟨.polynomial 23,[15, 158, 150],⟨areaIndex (2,3,4),true,(304941/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[160, 157, 11],⟨areaIndex (2,4,5),true,(36259/100000)⟩⟩, .regular ⟨.polynomial 26,[158, 156, 11],⟨areaIndex (2,5,8),true,(162283/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(162283/500000)⟩, ⟨areaIndex (2,4,5),true,(36259/100000)⟩, ⟨areaIndex (2,3,4),true,(304941/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(40801/125000)⟩, ⟨areaIndex (1,2,4),true,(398047/1000000)⟩, ⟨areaIndex (1,2,3),true,(177213/500000)⟩,
   ⟨areaIndex (0,3,5),true,(69297/200000)⟩, ⟨areaIndex (0,3,4),true,(350939/1000000)⟩, ⟨areaIndex (0,2,8),true,(63691/200000)⟩,
   ⟨areaIndex (1,3,8),true,(10497/100000)⟩, ⟨areaIndex (1,4,7),true,(89511/500000)⟩, ⟨areaIndex (0,5,8),true,(32097/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,9),false,(63741/100000)⟩⟩, .regular ⟨.polynomial 28,[21],⟨areaIndex (2,4,5),false,(2127/3125)⟩⟩,
   .regular ⟨.polynomial 48,[7],⟨areaIndex (1,2,5),true,(177213/500000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(63741/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[146, 155, 15, 187, 95, 176, 42],⟨areaIndex (1,7,8),true,(10357/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[38, 149, 183, 47, 198, 28, 180],⟨areaIndex (1,2,7),true,(127733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[145, 25, 178, 0, 43, 14, 189],⟨areaIndex (0,7,8),true,(128653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[39, 164, 2, 1, 10, 171, 156],⟨areaIndex (3,7,9),true,(64239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[143, 0, 23, 180, 199, 15, 36],⟨areaIndex (0,4,7),true,(224517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[144, 1, 24, 181, 199, 15, 34],⟨areaIndex (0,5,7),true,(164689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[112, 161, 10, 28, 203, 202, 200],⟨areaIndex (0,1,8),true,(60501/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 24, 170, 173, 13, 176],⟨areaIndex (2,3,7),true,(136491/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(136491/1000000)⟩, ⟨areaIndex (0,1,8),true,(60501/500000)⟩, ⟨areaIndex (0,5,7),true,(164689/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(224517/1000000)⟩, ⟨areaIndex (3,7,9),true,(64239/500000)⟩, ⟨areaIndex (0,7,8),true,(128653/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(127733/1000000)⟩, ⟨areaIndex (1,7,8),true,(10357/100000)⟩, ⟨areaIndex (2,3,4),false,(63741/100000)⟩,
   ⟨areaIndex (1,2,5),true,(177213/500000)⟩, ⟨areaIndex (2,4,5),false,(2127/3125)⟩, ⟨areaIndex (2,4,9),false,(63741/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 25, 171, 174, 8, 113],⟨areaIndex (3,4,7),false,(101007/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 26, 172, 175, 115, 168],⟨areaIndex (3,5,7),false,(129287/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[13, 160, 44, 175, 30, 154],⟨areaIndex (0,8,9),false,(607109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[14, 161, 45, 176, 153, 151],⟨areaIndex (1,2,8),false,(152701/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[15, 162, 46, 177, 20, 43],⟨areaIndex (1,4,8),true,(32079/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[4, 165, 167, 170, 181, 37, 173],⟨areaIndex (2,8,9),true,(134683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 30, 168, 169, 183, 6],⟨areaIndex (2,3,8),true,(119479/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 167],⟨areaIndex (0,4,9),true,(728503/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 168],⟨areaIndex (1,4,9),true,(35171/50000)⟩⟩, .regular ⟨.polynomial 33,[35, 12, 183],⟨areaIndex (0,2,4),true,(416139/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 200, 167],⟨areaIndex (0,5,9),true,(350689/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 33, 185],⟨areaIndex (1,2,4),true,(79951/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(79951/200000)⟩, ⟨areaIndex (0,5,9),true,(350689/1000000)⟩, ⟨areaIndex (0,2,4),true,(416139/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(35171/50000)⟩, ⟨areaIndex (0,4,9),true,(728503/1000000)⟩, ⟨areaIndex (2,3,8),true,(119479/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(134683/1000000)⟩, ⟨areaIndex (1,4,8),true,(32079/200000)⟩, ⟨areaIndex (1,2,8),false,(152701/250000)⟩,
   ⟨areaIndex (0,8,9),false,(607109/1000000)⟩, ⟨areaIndex (3,5,7),false,(129287/200000)⟩, ⟨areaIndex (3,4,7),false,(101007/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[18, 19, 181],⟨areaIndex (1,2,8),true,(324303/1000000)⟩⟩, .regular ⟨.polynomial 38,[34, 8, 178],⟨areaIndex (1,3,4),true,(71673/200000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 187, 179],⟨areaIndex (2,3,4),true,(305479/1000000)⟩⟩, .regular ⟨.polynomial 40,[188, 9, 173],⟨areaIndex (2,4,9),true,(320683/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 187, 193, 190, 26],⟨areaIndex (2,3,7),true,(34141/250000)⟩⟩, .regular ⟨.polynomial 41,[194, 179, 0, 180, 15],⟨areaIndex (2,3,8),true,(119489/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 176, 10, 191, 29],⟨areaIndex (0,4,8),true,(83503/500000)⟩⟩, .regular ⟨.polynomial 6,[218, 3, 11, 206, 165],⟨areaIndex (0,2,9),true,(111363/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[219, 179, 210, 11, 172],⟨areaIndex (1,7,9),true,(105803/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 211, 5, 124, 208, 24, 167],⟨areaIndex (0,2,7),true,(12643/125000)⟩⟩,
   .regular ⟨.polynomial 11,[35, 206, 193, 8, 196, 207, 173],⟨areaIndex (4,5,7),true,(177827/1000000)⟩⟩, .regular ⟨.polynomial 12,[194, 44, 192, 208, 35, 207, 174],⟨areaIndex (5,7,8),true,(5551/40000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(5551/40000)⟩, ⟨areaIndex (4,5,7),true,(177827/1000000)⟩, ⟨areaIndex (0,2,7),true,(12643/125000)⟩,
   ⟨areaIndex (1,7,9),true,(105803/1000000)⟩, ⟨areaIndex (0,2,9),true,(111363/1000000)⟩, ⟨areaIndex (0,4,8),true,(83503/500000)⟩,
   ⟨areaIndex (2,3,8),true,(119489/1000000)⟩, ⟨areaIndex (2,3,7),true,(34141/250000)⟩, ⟨areaIndex (2,4,9),true,(320683/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(305479/1000000)⟩, ⟨areaIndex (1,3,4),true,(71673/200000)⟩, ⟨areaIndex (1,2,8),true,(324303/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 45,[42, 197, 187, 14, 219, 37, 32],⟨areaIndex (0,5,8),true,(41043/250000)⟩⟩, .regular ⟨.polynomial 49,[11, 196, 191, 34, 209, 38, 139],⟨areaIndex (1,4,7),true,(182947/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[230, 184, 221, 17, 27, 190, 178],⟨areaIndex (1,3,8),true,(13151/125000)⟩⟩, .regular ⟨.polynomial 17,[5, 32, 196],⟨areaIndex (0,2,8),true,(322797/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[223, 9, 193],⟨areaIndex (0,3,4),true,(176503/500000)⟩⟩, .regular ⟨.polynomial 46,[224, 4, 192],⟨areaIndex (0,3,5),true,(87543/250000)⟩⟩,
   .regular ⟨.polynomial 47,[36, 214, 13],⟨areaIndex (1,2,3),true,(357297/1000000)⟩⟩, .regular ⟨.polynomial 21,[37, 5, 205],⟨areaIndex (1,2,4),true,(2523/6250)⟩⟩,
   .regular ⟨.polynomial 22,[216, 11, 36],⟨areaIndex (1,3,9),true,(327281/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 206, 198],⟨areaIndex (2,3,4),true,(305489/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[208, 205, 11],⟨areaIndex (2,4,5),true,(363827/1000000)⟩⟩, .regular ⟨.polynomial 26,[206, 204, 11],⟨areaIndex (2,5,8),true,(12991/40000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(12991/40000)⟩, ⟨areaIndex (2,4,5),true,(363827/1000000)⟩, ⟨areaIndex (2,3,4),true,(305489/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(327281/1000000)⟩, ⟨areaIndex (1,2,4),true,(2523/6250)⟩, ⟨areaIndex (1,2,3),true,(357297/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(87543/250000)⟩, ⟨areaIndex (0,3,4),true,(176503/500000)⟩, ⟨areaIndex (0,2,8),true,(322797/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(13151/125000)⟩, ⟨areaIndex (1,4,7),true,(182947/1000000)⟩, ⟨areaIndex (0,5,8),true,(41043/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,9),false,(636173/1000000)⟩⟩, .regular ⟨.polynomial 28,[21],⟨areaIndex (2,4,5),false,(679317/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7],⟨areaIndex (1,2,5),true,(357297/1000000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(636173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[195, 205, 21, 235, 143, 224, 14],⟨areaIndex (1,7,8),true,(103993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[38, 197, 231, 46, 246, 28, 228],⟨areaIndex (1,2,7),true,(8027/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[193, 25, 226, 0, 43, 14, 237],⟨areaIndex (0,7,8),true,(16163/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[39, 212, 2, 1, 10, 219, 204],⟨areaIndex (3,7,9),true,(128671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[191, 0, 23, 228, 247, 15, 36],⟨areaIndex (0,4,7),true,(225147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[192, 1, 24, 229, 247, 15, 34],⟨areaIndex (0,5,7),true,(165697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[160, 209, 10, 28, 251, 250, 248],⟨areaIndex (0,1,8),true,(6051/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 24, 218, 221, 13, 224],⟨areaIndex (2,3,7),true,(2138/15625)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(2138/15625)⟩, ⟨areaIndex (0,1,8),true,(6051/50000)⟩, ⟨areaIndex (0,5,7),true,(165697/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(225147/1000000)⟩, ⟨areaIndex (3,7,9),true,(128671/1000000)⟩, ⟨areaIndex (0,7,8),true,(16163/125000)⟩,
   ⟨areaIndex (1,2,7),true,(8027/62500)⟩, ⟨areaIndex (1,7,8),true,(103993/1000000)⟩, ⟨areaIndex (2,3,4),false,(636173/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(357297/1000000)⟩, ⟨areaIndex (2,4,5),false,(679317/1000000)⟩, ⟨areaIndex (2,4,9),false,(636173/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 25, 219, 222, 8, 161],⟨areaIndex (3,4,7),false,(503879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 26, 220, 223, 163, 216],⟨areaIndex (3,5,7),false,(80741/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[13, 208, 44, 223, 30, 202],⟨areaIndex (0,8,9),false,(606529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[14, 209, 45, 224, 201, 199],⟨areaIndex (1,2,8),false,(610483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[15, 210, 46, 225, 20, 43],⟨areaIndex (1,4,8),true,(161843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[4, 213, 215, 218, 229, 37, 221],⟨areaIndex (2,8,9),true,(135023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 30, 216, 217, 231, 6],⟨areaIndex (2,3,8),true,(59811/500000)⟩⟩, .regular ⟨.polynomial 31,[12, 215],⟨areaIndex (0,4,9),true,(364577/500000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 216],⟨areaIndex (1,4,9),true,(703843/1000000)⟩⟩, .regular ⟨.polynomial 33,[35, 12, 231],⟨areaIndex (0,2,4),true,(419291/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 248, 215],⟨areaIndex (0,5,9),true,(351697/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 33, 233],⟨areaIndex (1,2,4),true,(404379/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(404379/1000000)⟩, ⟨areaIndex (0,5,9),true,(351697/1000000)⟩, ⟨areaIndex (0,2,4),true,(419291/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(703843/1000000)⟩, ⟨areaIndex (0,4,9),true,(364577/500000)⟩, ⟨areaIndex (2,3,8),true,(59811/500000)⟩,
   ⟨areaIndex (2,8,9),true,(135023/1000000)⟩, ⟨areaIndex (1,4,8),true,(161843/1000000)⟩, ⟨areaIndex (1,2,8),false,(610483/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(606529/1000000)⟩, ⟨areaIndex (3,5,7),false,(80741/125000)⟩, ⟨areaIndex (3,4,7),false,(503879/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 37,[18, 19, 229],⟨areaIndex (1,2,8),true,(13017/40000)⟩⟩, .regular ⟨.polynomial 38,[34, 8, 226],⟨areaIndex (1,3,4),true,(360051/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 235, 227],⟨areaIndex (2,3,4),true,(152811/500000)⟩⟩, .regular ⟨.polynomial 40,[236, 9, 221],⟨areaIndex (2,4,9),true,(321023/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 235, 241, 238, 26],⟨areaIndex (2,3,7),true,(2737/20000)⟩⟩, .regular ⟨.polynomial 41,[242, 227, 0, 228, 15],⟨areaIndex (2,3,8),true,(14953/125000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 224, 10, 239, 29],⟨areaIndex (0,4,8),true,(167887/1000000)⟩⟩, .regular ⟨.polynomial 6,[266, 3, 11, 254, 213],⟨areaIndex (0,2,9),true,(111469/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[267, 227, 258, 11, 220],⟨areaIndex (1,7,9),true,(13231/125000)⟩⟩, .regular ⟨.polynomial 44,[9, 259, 5, 172, 256, 24, 215],⟨areaIndex (0,2,7),true,(3179/31250)⟩⟩,
   .regular ⟨.polynomial 11,[35, 254, 241, 8, 244, 255, 221],⟨areaIndex (4,5,7),true,(178219/1000000)⟩⟩, .regular ⟨.polynomial 12,[242, 44, 240, 256, 35, 255, 222],⟨areaIndex (5,7,8),true,(27767/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(27767/200000)⟩, ⟨areaIndex (4,5,7),true,(178219/1000000)⟩, ⟨areaIndex (0,2,7),true,(3179/31250)⟩,
   ⟨areaIndex (1,7,9),true,(13231/125000)⟩, ⟨areaIndex (0,2,9),true,(111469/1000000)⟩, ⟨areaIndex (0,4,8),true,(167887/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(14953/125000)⟩, ⟨areaIndex (2,3,7),true,(2737/20000)⟩, ⟨areaIndex (2,4,9),true,(321023/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(152811/500000)⟩, ⟨areaIndex (1,3,4),true,(360051/1000000)⟩, ⟨areaIndex (1,2,8),true,(13017/40000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 45,[42, 245, 235, 14, 267, 37, 32],⟨areaIndex (0,5,8),true,(165671/1000000)⟩⟩, .regular ⟨.polynomial 49,[11, 244, 239, 34, 257, 38, 187],⟨areaIndex (1,4,7),true,(18413/100000)⟩⟩,
   .regular ⟨.polynomial 15,[278, 232, 269, 17, 27, 238, 226],⟨areaIndex (1,3,8),true,(52627/500000)⟩⟩, .regular ⟨.polynomial 17,[5, 32, 244],⟨areaIndex (0,2,8),true,(5063/15625)⟩⟩,
   .regular ⟨.polynomial 18,[271, 9, 241],⟨areaIndex (0,3,4),true,(353887/1000000)⟩⟩, .regular ⟨.polynomial 46,[272, 4, 240],⟨areaIndex (0,3,5),true,(351671/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[36, 262, 13],⟨areaIndex (1,2,3),true,(179141/500000)⟩⟩, .regular ⟨.polynomial 21,[37, 5, 253],⟨areaIndex (1,2,4),true,(202781/500000)⟩⟩,
   .regular ⟨.polynomial 22,[264, 11, 36],⟨areaIndex (1,3,9),true,(327519/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 254, 246],⟨areaIndex (2,3,4),true,(38203/125000)⟩⟩,
   .regular ⟨.polynomial 24,[256, 253, 11],⟨areaIndex (2,4,5),true,(364219/1000000)⟩⟩, .regular ⟨.polynomial 26,[254, 252, 11],⟨areaIndex (2,5,8),true,(64967/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(64967/200000)⟩, ⟨areaIndex (2,4,5),true,(364219/1000000)⟩, ⟨areaIndex (2,3,4),true,(38203/125000)⟩,
   ⟨areaIndex (1,3,9),true,(327519/1000000)⟩, ⟨areaIndex (1,2,4),true,(202781/500000)⟩, ⟨areaIndex (1,2,3),true,(179141/500000)⟩,
   ⟨areaIndex (0,3,5),true,(351671/1000000)⟩, ⟨areaIndex (0,3,4),true,(353887/1000000)⟩, ⟨areaIndex (0,2,8),true,(5063/15625)⟩,
   ⟨areaIndex (1,3,8),true,(52627/500000)⟩, ⟨areaIndex (1,4,7),true,(18413/100000)⟩, ⟨areaIndex (0,5,8),true,(165671/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,9),false,(635781/1000000)⟩⟩, .regular ⟨.polynomial 28,[21],⟨areaIndex (2,4,5),false,(678977/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7],⟨areaIndex (1,2,5),true,(179141/500000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(635781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[243, 253, 21, 283, 191, 272, 14],⟨areaIndex (1,7,8),true,(52063/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[38, 245, 279, 46, 294, 28, 276],⟨areaIndex (1,2,7),true,(64319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[241, 25, 274, 0, 43, 14, 285],⟨areaIndex (0,7,8),true,(32371/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[39, 260, 2, 1, 10, 267, 252],⟨areaIndex (3,7,9),true,(64363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[239, 0, 23, 276, 295, 15, 36],⟨areaIndex (0,4,7),true,(225381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[240, 1, 24, 277, 295, 15, 34],⟨areaIndex (0,5,7),true,(20759/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[208, 257, 10, 28, 299, 298, 296],⟨areaIndex (0,1,8),true,(4841/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 24, 266, 269, 13, 272],⟨areaIndex (2,3,7),true,(136919/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(136919/1000000)⟩, ⟨areaIndex (0,1,8),true,(4841/40000)⟩, ⟨areaIndex (0,5,7),true,(20759/125000)⟩,
   ⟨areaIndex (0,4,7),true,(225381/1000000)⟩, ⟨areaIndex (3,7,9),true,(64363/500000)⟩, ⟨areaIndex (0,7,8),true,(32371/250000)⟩,
   ⟨areaIndex (1,2,7),true,(64319/500000)⟩, ⟨areaIndex (1,7,8),true,(52063/500000)⟩, ⟨areaIndex (2,3,4),false,(635781/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(179141/500000)⟩, ⟨areaIndex (2,4,5),false,(678977/1000000)⟩, ⟨areaIndex (2,4,9),false,(635781/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 25, 267, 270, 8, 209],⟨areaIndex (3,4,7),false,(62941/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 26, 268, 271, 211, 264],⟨areaIndex (3,5,7),false,(645797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[13, 256, 44, 271, 30, 250],⟨areaIndex (0,8,9),false,(121269/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[14, 257, 45, 272, 249, 247],⟨areaIndex (1,2,8),false,(610381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[15, 258, 46, 273, 20, 43],⟨areaIndex (1,4,8),true,(4057/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[4, 261, 263, 266, 277, 37, 269],⟨areaIndex (2,8,9),true,(27023/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 30, 264, 265, 279, 6],⟨areaIndex (2,3,8),true,(119659/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 263],⟨areaIndex (0,4,9),true,(364667/500000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 264],⟨areaIndex (1,4,9),true,(87997/125000)⟩⟩, .regular ⟨.polynomial 33,[35, 12, 279],⟨areaIndex (0,2,4),true,(420109/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 296, 263],⟨areaIndex (0,5,9),true,(44009/125000)⟩⟩, .regular ⟨.polynomial 36,[17, 33, 281],⟨areaIndex (1,2,4),true,(50721/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(50721/125000)⟩, ⟨areaIndex (0,5,9),true,(44009/125000)⟩, ⟨areaIndex (0,2,4),true,(420109/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(87997/125000)⟩, ⟨areaIndex (0,4,9),true,(364667/500000)⟩, ⟨areaIndex (2,3,8),true,(119659/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(27023/200000)⟩, ⟨areaIndex (1,4,8),true,(4057/25000)⟩, ⟨areaIndex (1,2,8),false,(610381/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(121269/200000)⟩, ⟨areaIndex (3,5,7),false,(645797/1000000)⟩, ⟨areaIndex (3,4,7),false,(62941/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 37,[18, 19, 277],⟨areaIndex (1,2,8),true,(81441/250000)⟩⟩, .regular ⟨.polynomial 38,[34, 8, 274],⟨areaIndex (1,3,4),true,(180267/500000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 283, 275],⟨areaIndex (2,3,4),true,(305659/1000000)⟩⟩, .regular ⟨.polynomial 40,[284, 9, 269],⟨areaIndex (2,4,9),true,(64223/200000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 283, 289, 286, 26],⟨areaIndex (2,3,7),true,(34231/250000)⟩⟩, .regular ⟨.polynomial 42,[7, 271, 9, 286, 28],⟨areaIndex (0,4,8),true,(21017/125000)⟩⟩,
   .regular ⟨.polynomial 6,[313, 2, 10, 301, 260],⟨areaIndex (0,2,9),true,(55749/500000)⟩⟩, .regular ⟨.polynomial 7,[314, 274, 305, 10, 267],⟨areaIndex (1,7,9),true,(52931/500000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 306, 4, 219, 303, 23, 262],⟨areaIndex (0,2,7),true,(25477/250000)⟩⟩, .regular ⟨.polynomial 11,[34, 301, 288, 7, 291, 302, 268],⟨areaIndex (4,5,7),true,(5573/31250)⟩⟩,
   .regular ⟨.polynomial 12,[289, 43, 287, 303, 34, 302, 269],⟨areaIndex (5,7,8),true,(2777/20000)⟩⟩, .regular ⟨.polynomial 45,[41, 292, 282, 13, 314, 36, 31],⟨areaIndex (0,5,8),true,(16617/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(16617/100000)⟩, ⟨areaIndex (5,7,8),true,(2777/20000)⟩, ⟨areaIndex (4,5,7),true,(5573/31250)⟩,
   ⟨areaIndex (0,2,7),true,(25477/250000)⟩, ⟨areaIndex (1,7,9),true,(52931/500000)⟩, ⟨areaIndex (0,2,9),true,(55749/500000)⟩,
   ⟨areaIndex (0,4,8),true,(21017/125000)⟩, ⟨areaIndex (2,3,7),true,(34231/250000)⟩, ⟨areaIndex (2,4,9),true,(64223/200000)⟩,
   ⟨areaIndex (2,3,4),true,(305659/1000000)⟩, ⟨areaIndex (1,3,4),true,(180267/500000)⟩, ⟨areaIndex (1,2,8),true,(81441/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 49,[10, 291, 286, 33, 304, 37, 234],⟨areaIndex (1,4,7),true,(184523/1000000)⟩⟩, .regular ⟨.polynomial 15,[325, 279, 316, 16, 26, 285, 273],⟨areaIndex (1,3,8),true,(105269/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 31, 291],⟨areaIndex (0,2,8),true,(40549/125000)⟩⟩, .regular ⟨.polynomial 18,[318, 9, 288],⟨areaIndex (0,3,4),true,(44267/125000)⟩⟩,
   .regular ⟨.polynomial 46,[319, 4, 287],⟨areaIndex (0,3,5),true,(35217/100000)⟩⟩, .regular ⟨.polynomial 47,[35, 309, 12],⟨areaIndex (1,2,3),true,(179281/500000)⟩⟩,
   .regular ⟨.polynomial 21,[36, 5, 300],⟨areaIndex (1,2,4),true,(406161/1000000)⟩⟩, .regular ⟨.polynomial 22,[311, 11, 35],⟨areaIndex (1,3,9),true,(81897/250000)⟩⟩,
   .regular ⟨.polynomial 24,[302, 299, 10],⟨areaIndex (2,4,5),true,(22771/62500)⟩⟩, .regular ⟨.polynomial 26,[300, 298, 10],⟨areaIndex (2,5,8),true,(6497/20000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,9),false,(39729/62500)⟩⟩, .regular ⟨.polynomial 28,[19],⟨areaIndex (2,4,5),false,(135777/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(135777/200000)⟩, ⟨areaIndex (2,4,9),false,(39729/62500)⟩, ⟨areaIndex (2,5,8),true,(6497/20000)⟩,
   ⟨areaIndex (2,4,5),true,(22771/62500)⟩, ⟨areaIndex (1,3,9),true,(81897/250000)⟩, ⟨areaIndex (1,2,4),true,(406161/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(179281/500000)⟩, ⟨areaIndex (0,3,5),true,(35217/100000)⟩, ⟨areaIndex (0,3,4),true,(44267/125000)⟩,
   ⟨areaIndex (0,2,8),true,(40549/125000)⟩, ⟨areaIndex (1,3,8),true,(105269/1000000)⟩, ⟨areaIndex (1,4,7),true,(184523/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 48,[6],⟨areaIndex (1,2,5),true,(179281/500000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(39729/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[289, 299, 20, 329, 237, 318, 13],⟨areaIndex (1,7,8),true,(10417/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[36, 291, 325, 44, 340, 26, 322],⟨areaIndex (1,2,7),true,(1287/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[287, 23, 320, 0, 41, 13, 331],⟨areaIndex (0,7,8),true,(129537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[37, 306, 2, 1, 9, 313, 298],⟨areaIndex (3,7,9),true,(64371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[285, 0, 22, 322, 341, 14, 34],⟨areaIndex (0,4,7),true,(225447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[286, 1, 23, 323, 341, 14, 32],⟨areaIndex (0,5,7),true,(83101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[254, 303, 10, 37, 345, 344, 342],⟨areaIndex (0,1,8),true,(60513/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 23, 312, 315, 30, 318],⟨areaIndex (2,3,7),true,(68471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 24, 313, 316, 8, 255],⟨areaIndex (3,4,7),false,(20137/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 25, 314, 317, 257, 310],⟨areaIndex (3,5,7),false,(322881/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(322881/500000)⟩, ⟨areaIndex (3,4,7),false,(20137/40000)⟩, ⟨areaIndex (2,3,7),true,(68471/500000)⟩,
   ⟨areaIndex (0,1,8),true,(60513/500000)⟩, ⟨areaIndex (0,5,7),true,(83101/500000)⟩, ⟨areaIndex (0,4,7),true,(225447/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(64371/500000)⟩, ⟨areaIndex (0,7,8),true,(129537/1000000)⟩, ⟨areaIndex (1,2,7),true,(1287/10000)⟩,
   ⟨areaIndex (1,7,8),true,(10417/100000)⟩, ⟨areaIndex (2,3,4),false,(39729/62500)⟩, ⟨areaIndex (1,2,5),true,(179281/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[13, 302, 42, 317, 29, 296],⟨areaIndex (0,8,9),false,(60629/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[14, 303, 43, 318, 295, 293],⟨areaIndex (1,2,8),false,(610351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[15, 304, 44, 319, 19, 41],⟨areaIndex (1,4,8),true,(162417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[4, 307, 309, 312, 323, 35, 315],⟨areaIndex (2,8,9),true,(6757/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 29, 310, 311, 325, 6],⟨areaIndex (2,3,8),true,(29917/250000)⟩⟩, .regular ⟨.polynomial 31,[12, 309],⟨areaIndex (0,4,9),true,(729387/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 310],⟨areaIndex (1,4,9),true,(35201/50000)⟩⟩, .regular ⟨.polynomial 33,[34, 12, 325],⟨areaIndex (0,2,4),true,(84071/200000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 342, 309],⟨areaIndex (0,5,9),true,(176101/500000)⟩⟩, .regular ⟨.polynomial 36,[17, 32, 327],⟨areaIndex (1,2,4),true,(406223/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[18, 19, 323],⟨areaIndex (1,2,8),true,(32587/100000)⟩⟩, .regular ⟨.polynomial 38,[33, 8, 320],⟨areaIndex (1,3,4),true,(180343/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(180343/500000)⟩, ⟨areaIndex (1,2,8),true,(32587/100000)⟩, ⟨areaIndex (1,2,4),true,(406223/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(176101/500000)⟩, ⟨areaIndex (0,2,4),true,(84071/200000)⟩, ⟨areaIndex (1,4,9),true,(35201/50000)⟩,
   ⟨areaIndex (0,4,9),true,(729387/1000000)⟩, ⟨areaIndex (2,3,8),true,(29917/250000)⟩, ⟨areaIndex (2,8,9),true,(6757/50000)⟩,
   ⟨areaIndex (1,4,8),true,(162417/1000000)⟩, ⟨areaIndex (1,2,8),false,(610351/1000000)⟩, ⟨areaIndex (0,8,9),false,(60629/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 39,[7, 329, 321],⟨areaIndex (2,3,4),true,(76417/250000)⟩⟩, .regular ⟨.polynomial 40,[330, 9, 315],⟨areaIndex (2,4,9),true,(16057/50000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 329, 335, 332, 26],⟨areaIndex (2,3,7),true,(136943/1000000)⟩⟩, .regular ⟨.polynomial 41,[336, 321, 0, 322, 15],⟨areaIndex (2,3,8),true,(119669/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 318, 10, 333, 29],⟨areaIndex (0,4,8),true,(168211/1000000)⟩⟩, .regular ⟨.polynomial 6,[360, 3, 11, 348, 307],⟨areaIndex (0,2,9),true,(55753/500000)⟩⟩,
   .regular ⟨.polynomial 7,[361, 321, 352, 11, 314],⟨areaIndex (1,7,9),true,(52933/500000)⟩⟩, .regular ⟨.polynomial 44,[9, 353, 5, 266, 350, 24, 309],⟨areaIndex (0,2,7),true,(20393/200000)⟩⟩,
   .regular ⟨.polynomial 11,[35, 348, 335, 8, 338, 349, 315],⟨areaIndex (4,5,7),true,(44593/250000)⟩⟩, .regular ⟨.polynomial 12,[336, 43, 334, 350, 35, 349, 316],⟨areaIndex (5,7,8),true,(69427/500000)⟩⟩,
   .regular ⟨.polynomial 45,[41, 339, 329, 14, 361, 37, 32],⟨areaIndex (0,5,8),true,(83163/500000)⟩⟩, .regular ⟨.polynomial 49,[11, 338, 333, 34, 351, 38, 281],⟨areaIndex (1,4,7),true,(184637/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(184637/1000000)⟩, ⟨areaIndex (0,5,8),true,(83163/500000)⟩, ⟨areaIndex (5,7,8),true,(69427/500000)⟩,
   ⟨areaIndex (4,5,7),true,(44593/250000)⟩, ⟨areaIndex (0,2,7),true,(20393/200000)⟩, ⟨areaIndex (1,7,9),true,(52933/500000)⟩,
   ⟨areaIndex (0,2,9),true,(55753/500000)⟩, ⟨areaIndex (0,4,8),true,(168211/1000000)⟩, ⟨areaIndex (2,3,8),true,(119669/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(136943/1000000)⟩, ⟨areaIndex (2,4,9),true,(16057/50000)⟩, ⟨areaIndex (2,3,4),true,(76417/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 15,[372, 326, 363, 17, 27, 332, 320],⟨areaIndex (1,3,8),true,(52637/500000)⟩⟩, .regular ⟨.polynomial 17,[5, 32, 338],⟨areaIndex (0,2,8),true,(162251/500000)⟩⟩,
   .regular ⟨.polynomial 18,[365, 9, 335],⟨areaIndex (0,3,4),true,(354211/1000000)⟩⟩, .regular ⟨.polynomial 46,[366, 4, 334],⟨areaIndex (0,3,5),true,(176163/500000)⟩⟩,
   .regular ⟨.polynomial 47,[36, 356, 13],⟨areaIndex (1,2,3),true,(358643/1000000)⟩⟩, .regular ⟨.polynomial 21,[37, 5, 347],⟨areaIndex (1,2,4),true,(406337/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[358, 11, 36],⟨areaIndex (1,3,9),true,(40951/125000)⟩⟩, .regular ⟨.polynomial 23,[15, 348, 340],⟨areaIndex (2,3,4),true,(305669/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[350, 347, 11],⟨areaIndex (2,4,5),true,(91093/250000)⟩⟩, .regular ⟨.polynomial 26,[348, 346, 11],⟨areaIndex (2,5,8),true,(162427/500000)⟩⟩,
   .regular ⟨.polynomial 28,[1],⟨areaIndex (2,4,9),false,(158907/250000)⟩⟩, .regular ⟨.polynomial 28,[21],⟨areaIndex (2,4,5),false,(33943/50000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(33943/50000)⟩, ⟨areaIndex (2,4,9),false,(158907/250000)⟩, ⟨areaIndex (2,5,8),true,(162427/500000)⟩,
   ⟨areaIndex (2,4,5),true,(91093/250000)⟩, ⟨areaIndex (2,3,4),true,(305669/1000000)⟩, ⟨areaIndex (1,3,9),true,(40951/125000)⟩,
   ⟨areaIndex (1,2,4),true,(406337/1000000)⟩, ⟨areaIndex (1,2,3),true,(358643/1000000)⟩, ⟨areaIndex (0,3,5),true,(176163/500000)⟩,
   ⟨areaIndex (0,3,4),true,(354211/1000000)⟩, ⟨areaIndex (0,2,8),true,(162251/500000)⟩, ⟨areaIndex (1,3,8),true,(52637/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 48,[7],⟨areaIndex (1,2,5),true,(358643/1000000)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (2,3,4),false,(158907/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[337, 347, 21, 377, 285, 366, 14],⟨areaIndex (1,7,8),true,(104183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[38, 339, 373, 46, 388, 28, 370],⟨areaIndex (1,2,7),true,(1609/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[335, 25, 368, 0, 43, 14, 379],⟨areaIndex (0,7,8),true,(8097/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[39, 354, 2, 1, 10, 361, 346],⟨areaIndex (3,7,9),true,(128747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[333, 0, 23, 370, 389, 15, 36],⟨areaIndex (0,4,7),true,(225467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[334, 1, 24, 371, 389, 15, 34],⟨areaIndex (0,5,7),true,(41561/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 23, 359, 362, 12, 365],⟨areaIndex (2,3,7),true,(136949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 24, 360, 363, 7, 302],⟨areaIndex (3,4,7),false,(251697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 25, 361, 364, 304, 357],⟨areaIndex (3,5,7),false,(80719/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[12, 349, 43, 364, 29, 343],⟨areaIndex (0,8,9),false,(303137/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(303137/500000)⟩, ⟨areaIndex (3,5,7),false,(80719/125000)⟩, ⟨areaIndex (3,4,7),false,(251697/500000)⟩,
   ⟨areaIndex (2,3,7),true,(136949/1000000)⟩, ⟨areaIndex (0,5,7),true,(41561/250000)⟩, ⟨areaIndex (0,4,7),true,(225467/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(128747/1000000)⟩, ⟨areaIndex (0,7,8),true,(8097/62500)⟩, ⟨areaIndex (1,2,7),true,(1609/12500)⟩,
   ⟨areaIndex (1,7,8),true,(104183/1000000)⟩, ⟨areaIndex (2,3,4),false,(158907/250000)⟩, ⟨areaIndex (1,2,5),true,(358643/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[13, 350, 44, 365, 342, 340],⟨areaIndex (1,2,8),false,(610341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[14, 351, 45, 366, 19, 42],⟨areaIndex (1,4,8),true,(81229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[4, 354, 356, 359, 370, 36, 362],⟨areaIndex (2,8,9),true,(135147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 29, 357, 358, 372, 6],⟨areaIndex (2,3,8),true,(119671/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 356],⟨areaIndex (0,4,9),true,(364701/500000)⟩⟩, .regular ⟨.polynomial 32,[14, 357],⟨areaIndex (1,4,9),true,(704033/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[34, 11, 372],⟨areaIndex (0,2,4),true,(26277/62500)⟩⟩, .regular ⟨.polynomial 35,[11, 389, 356],⟨areaIndex (0,5,9),true,(88061/250000)⟩⟩,
   .regular ⟨.polynomial 50,[16, 384, 11],⟨areaIndex (1,2,3),true,(358669/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 33, 375],⟨areaIndex (1,2,4),true,(406357/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[18, 19, 371],⟨areaIndex (1,2,8),true,(325903/1000000)⟩⟩, .regular ⟨.polynomial 38,[34, 9, 368],⟨areaIndex (1,3,4),true,(90183/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(90183/250000)⟩, ⟨areaIndex (1,2,8),true,(325903/1000000)⟩, ⟨areaIndex (1,2,4),true,(406357/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(358669/1000000)⟩, ⟨areaIndex (0,5,9),true,(88061/250000)⟩, ⟨areaIndex (0,2,4),true,(26277/62500)⟩,
   ⟨areaIndex (1,4,9),true,(704033/1000000)⟩, ⟨areaIndex (0,4,9),true,(364701/500000)⟩, ⟨areaIndex (2,3,8),true,(119671/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(135147/1000000)⟩, ⟨areaIndex (1,4,8),true,(81229/500000)⟩, ⟨areaIndex (1,2,8),false,(610341/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 39,[8, 377, 369],⟨areaIndex (2,3,4),true,(305671/1000000)⟩⟩, .regular ⟨.polynomial 40,[378, 10, 363],⟨areaIndex (2,4,9),true,(321147/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 364, 9, 379, 27],⟨areaIndex (0,4,8),true,(84117/500000)⟩⟩, .regular ⟨.polynomial 6,[406, 1, 10, 394, 353],⟨areaIndex (0,2,9),true,(27877/250000)⟩⟩,
   .regular ⟨.polynomial 7,[407, 367, 398, 10, 360],⟨areaIndex (1,7,9),true,(26467/250000)⟩⟩, .regular ⟨.polynomial 44,[7, 399, 3, 312, 396, 22, 355],⟨areaIndex (0,2,7),true,(101981/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[33, 394, 381, 6, 384, 395, 361],⟨areaIndex (4,5,7),true,(178383/1000000)⟩⟩, .regular ⟨.polynomial 12,[382, 42, 380, 396, 33, 395, 362],⟨areaIndex (5,7,8),true,(27771/200000)⟩⟩,
   .regular ⟨.polynomial 45,[40, 385, 375, 13, 407, 35, 30],⟨areaIndex (0,5,8),true,(1331/8000)⟩⟩, .regular ⟨.polynomial 49,[9, 384, 379, 32, 397, 36, 327],⟨areaIndex (1,4,7),true,(18467/100000)⟩⟩,
   .regular ⟨.polynomial 15,[418, 372, 409, 16, 73, 378, 366],⟨areaIndex (1,3,8),true,(4211/40000)⟩⟩, .regular ⟨.polynomial 17,[5, 30, 384],⟨areaIndex (0,2,8),true,(324533/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(324533/1000000)⟩, ⟨areaIndex (1,3,8),true,(4211/40000)⟩, ⟨areaIndex (1,4,7),true,(18467/100000)⟩,
   ⟨areaIndex (0,5,8),true,(1331/8000)⟩, ⟨areaIndex (5,7,8),true,(27771/200000)⟩, ⟨areaIndex (4,5,7),true,(178383/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(101981/1000000)⟩, ⟨areaIndex (1,7,9),true,(26467/250000)⟩, ⟨areaIndex (0,2,9),true,(27877/250000)⟩,
   ⟨areaIndex (0,4,8),true,(84117/500000)⟩, ⟨areaIndex (2,4,9),true,(321147/1000000)⟩, ⟨areaIndex (2,3,4),true,(305671/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 18,[411, 9, 381],⟨areaIndex (0,3,4),true,(177117/500000)⟩⟩, .regular ⟨.polynomial 46,[412, 4, 380],⟨areaIndex (0,3,5),true,(2819/8000)⟩⟩,
   .regular ⟨.polynomial 21,[34, 4, 392],⟨areaIndex (1,2,4),true,(40639/100000)⟩⟩, .regular ⟨.polynomial 22,[403, 10, 33],⟨areaIndex (1,3,9),true,(65523/200000)⟩⟩,
   .regular ⟨.polynomial 24,[394, 391, 9],⟨areaIndex (2,4,5),true,(364383/1000000)⟩⟩, .regular ⟨.polynomial 28,[0],⟨areaIndex (2,4,9),false,(635617/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[16],⟨areaIndex (2,4,5),false,(678853/1000000)⟩⟩, .regular ⟨.polynomial 48,[22],⟨areaIndex (1,2,5),true,(358669/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (2,3,4),false,(635617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[380, 390, 18, 420, 328, 409, 11],⟨areaIndex (1,7,8),true,(104187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[34, 382, 416, 41, 431, 23, 413],⟨areaIndex (1,2,7),true,(64363/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[378, 38, 411, 0, 86, 11, 422],⟨areaIndex (0,7,8),true,(129557/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(129557/1000000)⟩, ⟨areaIndex (1,2,7),true,(64363/500000)⟩, ⟨areaIndex (1,7,8),true,(104187/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(635617/1000000)⟩, ⟨areaIndex (1,2,5),true,(358669/1000000)⟩, ⟨areaIndex (2,4,5),false,(678853/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(635617/1000000)⟩, ⟨areaIndex (2,4,5),true,(364383/1000000)⟩, ⟨areaIndex (1,3,9),true,(65523/200000)⟩,
   ⟨areaIndex (1,2,4),true,(40639/100000)⟩, ⟨areaIndex (0,3,5),true,(2819/8000)⟩, ⟨areaIndex (0,3,4),true,(177117/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[35, 397, 2, 1, 8, 404, 389],⟨areaIndex (3,7,9),true,(128749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[376, 0, 20, 413, 432, 12, 32],⟨areaIndex (0,4,7),true,(225473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[377, 1, 21, 414, 432, 12, 30],⟨areaIndex (0,5,7),true,(166257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 20, 402, 405, 26, 408],⟨areaIndex (2,3,7),true,(2739/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 21, 403, 406, 7, 345],⟨areaIndex (3,4,7),false,(100677/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 22, 404, 407, 347, 400],⟨areaIndex (3,5,7),false,(2583/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[12, 392, 39, 407, 26, 386],⟨areaIndex (0,8,9),false,(606269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[13, 393, 40, 408, 16, 37],⟨areaIndex (1,4,8),true,(162471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 396, 398, 401, 412, 30, 404],⟨areaIndex (2,8,9),true,(135149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 25, 399, 400, 414, 5],⟨areaIndex (2,3,8),true,(14959/125000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 398],⟨areaIndex (0,4,9),true,(729407/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 399],⟨areaIndex (1,4,9),true,(704037/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(704037/1000000)⟩, ⟨areaIndex (0,4,9),true,(729407/1000000)⟩, ⟨areaIndex (2,3,8),true,(14959/125000)⟩,
   ⟨areaIndex (2,8,9),true,(135149/1000000)⟩, ⟨areaIndex (1,4,8),true,(162471/1000000)⟩, ⟨areaIndex (0,8,9),false,(606269/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(2583/4000)⟩, ⟨areaIndex (3,4,7),false,(100677/200000)⟩, ⟨areaIndex (2,3,7),true,(2739/20000)⟩,
   ⟨areaIndex (0,5,7),true,(166257/1000000)⟩, ⟨areaIndex (0,4,7),true,(225473/1000000)⟩, ⟨areaIndex (3,7,9),true,(128749/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 33,[30, 10, 414],⟨areaIndex (0,2,4),true,(210227/500000)⟩⟩, .regular ⟨.polynomial 35,[10, 431, 398],⟨areaIndex (0,5,9),true,(352257/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[15, 426, 10],⟨areaIndex (1,2,3),true,(89669/250000)⟩⟩, .regular ⟨.polynomial 36,[16, 29, 417],⟨areaIndex (1,2,4),true,(101599/250000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 18, 413],⟨areaIndex (1,2,8),true,(325913/1000000)⟩⟩, .regular ⟨.polynomial 38,[30, 9, 410],⟨areaIndex (1,3,4),true,(180373/500000)⟩⟩,
   .regular ⟨.polynomial 51,[430, 37, 17],⟨areaIndex (1,3,9),true,(327617/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 420, 412],⟨areaIndex (2,3,4),true,(38209/125000)⟩⟩,
   .regular ⟨.polynomial 40,[421, 11, 406],⟨areaIndex (2,4,9),true,(321149/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 407, 10, 422, 27],⟨areaIndex (0,4,8),true,(168241/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 440, 1, 353, 437, 20, 396],⟨areaIndex (0,2,7),true,(50993/500000)⟩⟩, .regular ⟨.polynomial 11,[30, 435, 422, 5, 425, 436, 402],⟨areaIndex (4,5,7),true,(178387/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(178387/1000000)⟩, ⟨areaIndex (0,2,7),true,(50993/500000)⟩, ⟨areaIndex (0,4,8),true,(168241/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(321149/1000000)⟩, ⟨areaIndex (2,3,4),true,(38209/125000)⟩, ⟨areaIndex (1,3,9),true,(327617/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(180373/500000)⟩, ⟨areaIndex (1,2,8),true,(325913/1000000)⟩, ⟨areaIndex (1,2,4),true,(101599/250000)⟩,
   ⟨areaIndex (1,2,3),true,(89669/250000)⟩, ⟨areaIndex (0,5,9),true,(352257/1000000)⟩, ⟨areaIndex (0,2,4),true,(210227/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 45,[34, 425, 415, 11, 447, 31, 27],⟨areaIndex (0,5,8),true,(16639/100000)⟩⟩, .regular ⟨.polynomial 49,[7, 424, 419, 29, 437, 32, 367],⟨areaIndex (1,4,7),true,(4617/25000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 26, 423],⟨areaIndex (0,2,8),true,(324543/1000000)⟩⟩, .regular ⟨.polynomial 18,[450, 5, 420],⟨areaIndex (0,3,4),true,(354241/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[451, 3, 419],⟨areaIndex (0,3,5),true,(35239/100000)⟩⟩, .regular ⟨.polynomial 21,[30, 3, 431],⟨areaIndex (1,2,4),true,(203203/500000)⟩⟩,
   .regular ⟨.polynomial 24,[432, 429, 6],⟨areaIndex (2,4,5),true,(364387/1000000)⟩⟩, .regular ⟨.polynomial 28,[0],⟨areaIndex (2,4,9),false,(635613/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[11],⟨areaIndex (2,4,5),false,(678851/1000000)⟩⟩, .regular ⟨.polynomial 48,[18],⟨areaIndex (1,2,5),true,(89669/250000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (2,3,4),false,(635613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[418, 428, 13, 458, 366, 447, 9],⟨areaIndex (1,7,8),true,(26047/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(26047/250000)⟩, ⟨areaIndex (2,3,4),false,(635613/1000000)⟩, ⟨areaIndex (1,2,5),true,(89669/250000)⟩,
   ⟨areaIndex (2,4,5),false,(678851/1000000)⟩, ⟨areaIndex (2,4,9),false,(635613/1000000)⟩, ⟨areaIndex (2,4,5),true,(364387/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(203203/500000)⟩, ⟨areaIndex (0,3,5),true,(35239/100000)⟩, ⟨areaIndex (0,3,4),true,(354241/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(324543/1000000)⟩, ⟨areaIndex (1,4,7),true,(4617/25000)⟩, ⟨areaIndex (0,5,8),true,(16639/100000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[29, 420, 454, 36, 469, 19, 451],⟨areaIndex (1,2,7),true,(16091/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[416, 33, 449, 0, 124, 10, 460],⟨areaIndex (0,7,8),true,(64779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[413, 37, 57, 450, 469, 10, 27],⟨areaIndex (0,4,7),true,(9019/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[414, 38, 58, 451, 469, 10, 25],⟨areaIndex (0,5,7),true,(166261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 16, 439, 442, 5, 381],⟨areaIndex (3,4,7),false,(503381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[9, 427, 32, 442, 11, 29],⟨areaIndex (1,4,8),true,(81237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 430, 432, 435, 446, 21, 438],⟨areaIndex (2,8,9),true,(2703/20000)⟩⟩, .regular ⟨.polynomial 31,[5, 431],⟨areaIndex (0,4,9),true,(11397/15625)⟩⟩,
   .regular ⟨.polynomial 33,[21, 5, 446],⟨areaIndex (0,2,4),true,(420461/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 463, 430],⟨areaIndex (0,5,9),true,(352261/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[59, 4, 439],⟨areaIndex (1,3,4),true,(360749/1000000)⟩⟩, .regular ⟨.polynomial 40,[448, 4, 433],⟨areaIndex (2,4,9),true,(6423/20000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(6423/20000)⟩, ⟨areaIndex (1,3,4),true,(360749/1000000)⟩, ⟨areaIndex (0,5,9),true,(352261/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(420461/1000000)⟩, ⟨areaIndex (0,4,9),true,(11397/15625)⟩, ⟨areaIndex (2,8,9),true,(2703/20000)⟩,
   ⟨areaIndex (1,4,8),true,(81237/500000)⟩, ⟨areaIndex (3,4,7),false,(503381/1000000)⟩, ⟨areaIndex (0,5,7),true,(166261/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(9019/40000)⟩, ⟨areaIndex (0,7,8),true,(64779/500000)⟩, ⟨areaIndex (1,2,7),true,(16091/125000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 45,[19, 449, 439, 3, 471, 17, 13],⟨areaIndex (0,5,8),true,(33279/200000)⟩⟩, .regular ⟨.polynomial 49,[2, 448, 443, 15, 461, 18, 391],⟨areaIndex (1,4,7),true,(184683/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[473, 1, 441],⟨areaIndex (0,3,5),true,(70479/200000)⟩⟩, .regular ⟨.polynomial 21,[14, 1, 453],⟨areaIndex (1,2,4),true,(406411/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (2,4,5),false,(13577/20000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(13577/20000)⟩, ⟨areaIndex (1,2,4),true,(406411/1000000)⟩, ⟨areaIndex (0,3,5),true,(70479/200000)⟩,
   ⟨areaIndex (1,4,7),true,(184683/1000000)⟩, ⟨areaIndex (0,5,8),true,(33279/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(70479/200000)⟩, ⟨areaIndex (0,4,9),true,(11397/15625)⟩, ⟨areaIndex (0,5,9),true,(352261/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(406411/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(327617/1000000)⟩, ⟨areaIndex (1,7,8),true,(26047/250000)⟩, ⟨areaIndex (2,3,4),true,(38209/125000)⟩,
   ⟨areaIndex (2,4,5),false,(13577/20000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hsub : exported.all (state35.contains) = true := by decide +kernel
  intro e he
  exact hb36 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmppmStage0
