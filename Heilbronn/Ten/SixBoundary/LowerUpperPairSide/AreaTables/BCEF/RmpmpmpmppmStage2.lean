module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmpmppm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmppmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(129521/200000)), ((21139/200000),(201211/500000)), ((256053/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(393617/500000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(153699/200000)), ((212863/1000000),(284109/500000)), ((1083/4000),(452927/500000)), ((467009/1000000),(440911/500000)), ((828743/1000000),(1)), ((119863/1000000),(540637/1000000))]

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
  [⟨areaIndex (4,7,9),false,(70053353211/125000000000)⟩, ⟨areaIndex (2,4,5),false,(824399387077/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,9),false,(209735258417/500000000000)⟩, ⟨areaIndex (1,2,8),false,(171047454251/250000000000)⟩,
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
   ⟨areaIndex (0,2,3),true,(92211978247/250000000000)⟩, ⟨areaIndex (0,1,9),true,(99335622209/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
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
      [((1),[8, 13]), ((-1),[8]), ((-1),[4, 13]), ((-1),[9, 12]), ((1),[4, 9]), ((1),[12])] (70053353211/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (824399387077/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[1, 13])] (209735258417/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (92211978247/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (99335622209/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation22 : Relation := .affine (1,2,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,5,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,2,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,2,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,2,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,3,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,3,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,9) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 7 1 2 4 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 4 0 3 5 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 5 1 3 4 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,3,5,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,2,3) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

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
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 46, 15],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[43, 36, 41, 38, 4],⟨areaIndex (1,4,7),true,(64273/500000)⟩⟩,
   .regular ⟨.polynomial 2,[36, 29, 35, 32, 3],⟨areaIndex (2,3,7),true,(109763/1000000)⟩⟩, .regular ⟨.polynomial 3,[57, 22, 54, 36, 13],⟨areaIndex (2,3,8),true,(56153/500000)⟩⟩,
   .regular ⟨.polynomial 4,[63, 19, 52, 2, 6],⟨areaIndex (0,4,7),true,(16591/125000)⟩⟩, .regular ⟨.polynomial 5,[0, 19, 53, 21, 5],⟨areaIndex (0,4,8),true,(137191/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 34, 54, 49, 8],⟨areaIndex (0,2,9),true,(2579/25000)⟩⟩, .regular ⟨.polynomial 7,[62, 22, 53, 44, 15],⟨areaIndex (1,7,9),true,(5241/50000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 58, 22, 62, 36, 59, 19],⟨areaIndex (2,8,9),true,(13001/125000)⟩⟩, .regular ⟨.polynomial 9,[51, 55, 31, 64, 49, 57, 18],⟨areaIndex (1,4,7),true,(150169/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 70, 56, 51, 57, 50, 13],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩, .regular ⟨.polynomial 11,[42, 51, 38, 53, 41, 52, 18],⟨areaIndex (4,5,7),true,(15599/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(15599/100000)⟩, ⟨areaIndex (0,5,7),true,(139553/1000000)⟩, ⟨areaIndex (1,4,7),true,(150169/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(13001/125000)⟩, ⟨areaIndex (1,7,9),true,(5241/50000)⟩, ⟨areaIndex (0,2,9),true,(2579/25000)⟩,
   ⟨areaIndex (0,4,8),true,(137191/1000000)⟩, ⟨areaIndex (0,4,7),true,(16591/125000)⟩, ⟨areaIndex (2,3,8),true,(56153/500000)⟩,
   ⟨areaIndex (2,3,7),true,(109763/1000000)⟩, ⟨areaIndex (1,4,7),true,(64273/500000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[39, 51, 37, 53, 38, 52, 19],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩, .regular ⟨.polynomial 13,[53, 41, 5, 47, 51, 43, 19],⟨areaIndex (3,7,9),true,(1634/15625)⟩⟩,
   .regular ⟨.polynomial 14,[74, 29, 54, 62, 71, 34, 16],⟨areaIndex (0,3,7),true,(135267/1000000)⟩⟩, .regular ⟨.polynomial 15,[75, 29, 66, 52, 71, 35, 23],⟨areaIndex (1,3,8),true,(50627/500000)⟩⟩,
   .regular ⟨.polynomial 16,[75, 28, 64, 52, 71, 32, 18],⟨areaIndex (0,7,8),true,(93491/1000000)⟩⟩, .regular ⟨.polynomial 17,[70, 0, 42],⟨areaIndex (0,2,8),true,(279491/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[69, 12, 39],⟨areaIndex (0,3,4),true,(323191/1000000)⟩⟩, .regular ⟨.polynomial 19,[13, 27, 33],⟨areaIndex (0,8,9),false,(324973/500000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 66, 33],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩, .regular ⟨.polynomial 21,[66, 61, 18],⟨areaIndex (1,2,3),true,(295763/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[67, 12, 52],⟨areaIndex (1,2,4),true,(336169/1000000)⟩⟩, .regular ⟨.polynomial 23,[63, 15, 9],⟨areaIndex (1,3,9),true,(75599/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(75599/250000)⟩, ⟨areaIndex (1,2,4),true,(336169/1000000)⟩, ⟨areaIndex (1,2,3),true,(295763/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(325553/1000000)⟩, ⟨areaIndex (0,8,9),false,(324973/500000)⟩, ⟨areaIndex (0,3,4),true,(323191/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(279491/1000000)⟩, ⟨areaIndex (0,7,8),true,(93491/1000000)⟩, ⟨areaIndex (1,3,8),true,(50627/500000)⟩,
   ⟨areaIndex (0,3,7),true,(135267/1000000)⟩, ⟨areaIndex (3,7,9),true,(1634/15625)⟩, ⟨areaIndex (5,7,8),true,(26213/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[20, 53, 45],⟨areaIndex (2,3,4),true,(149153/500000)⟩⟩, .regular ⟨.polynomial 25,[55, 52, 13],⟨areaIndex (2,4,5),true,(34199/100000)⟩⟩,
   .regular ⟨.polynomial 26,[55, 17, 40],⟨areaIndex (2,4,9),true,(36251/125000)⟩⟩, .regular ⟨.polynomial 27,[54, 52, 14],⟨areaIndex (2,5,8),true,(63413/200000)⟩⟩,
   .regular ⟨.polynomial 28,[47, 46, 15],⟨areaIndex (3,5,7),true,(63413/200000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (2,4,9),false,(65801/100000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (1,2,5),true,(295763/1000000)⟩⟩, .regular ⟨.polynomial 31,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 31,[65],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 32,[8],⟨areaIndex (2,4,5),false,(350847/500000)⟩⟩,
   .regular ⟨.polynomial 32,[8],⟨areaIndex (2,3,4),false,(65801/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[46, 56, 29, 86, 92, 75, 25],⟨areaIndex (1,7,8),true,(19883/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(19883/200000)⟩, ⟨areaIndex (2,3,4),false,(65801/100000)⟩, ⟨areaIndex (2,4,5),false,(350847/500000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(295763/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(65801/100000)⟩, ⟨areaIndex (3,5,7),true,(63413/200000)⟩, ⟨areaIndex (2,5,8),true,(63413/200000)⟩,
   ⟨areaIndex (2,4,9),true,(36251/125000)⟩, ⟨areaIndex (2,4,5),true,(34199/100000)⟩, ⟨areaIndex (2,3,4),true,(149153/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[47, 57, 30, 87, 29, 68, 9],⟨areaIndex (2,8,9),true,(116247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[17, 49, 83, 20, 98, 81, 80],⟨areaIndex (1,2,7),true,(59807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[45, 35, 78, 0, 94, 20, 89],⟨areaIndex (0,7,8),true,(11799/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[44, 64, 3, 1, 15, 71, 56],⟨areaIndex (3,7,9),true,(60731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[43, 0, 32, 80, 99, 21, 88],⟨areaIndex (0,4,7),true,(53951/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[44, 1, 33, 81, 99, 93, 20],⟨areaIndex (0,5,7),true,(151419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 13, 69, 39, 103, 102, 100],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 62, 15, 39, 104, 103, 101],⟨areaIndex (0,1,8),true,(60177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 32, 71, 74, 19, 77],⟨areaIndex (2,3,7),true,(32879/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 33, 72, 75, 10, 12],⟨areaIndex (3,4,7),false,(262073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 34, 73, 76, 14, 69],⟨areaIndex (3,5,7),false,(327127/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[17, 61, 10, 76, 40, 55],⟨areaIndex (0,8,9),false,(616769/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(616769/1000000)⟩, ⟨areaIndex (3,5,7),false,(327127/500000)⟩, ⟨areaIndex (3,4,7),false,(262073/500000)⟩,
   ⟨areaIndex (2,3,7),true,(32879/250000)⟩, ⟨areaIndex (0,1,8),true,(60177/500000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(151419/1000000)⟩, ⟨areaIndex (0,4,7),true,(53951/250000)⟩, ⟨areaIndex (3,7,9),true,(60731/500000)⟩,
   ⟨areaIndex (0,7,8),true,(11799/100000)⟩, ⟨areaIndex (1,2,7),true,(59807/500000)⟩, ⟨areaIndex (2,8,9),true,(116247/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[18, 62, 11, 77, 54, 52],⟨areaIndex (1,2,8),false,(12317/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[19, 63, 12, 78, 26, 86],⟨areaIndex (1,4,8),true,(145599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[4, 66, 68, 71, 82, 23, 74],⟨areaIndex (2,8,9),true,(25591/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 38, 69, 70, 84, 6],⟨areaIndex (2,3,8),true,(3667/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[52, 64, 66, 68, 101, 10, 31],⟨areaIndex (0,5,8),true,(28257/200000)⟩⟩, .regular ⟨.polynomial 33,[14, 69],⟨areaIndex (0,4,9),true,(8973/12500)⟩⟩,
   .regular ⟨.polynomial 34,[18, 70],⟨areaIndex (1,4,9),true,(139853/200000)⟩⟩, .regular ⟨.polynomial 35,[108, 14, 85],⟨areaIndex (0,2,4),true,(100451/250000)⟩⟩,
   .regular ⟨.polynomial 36,[107, 3, 75],⟨areaIndex (0,3,5),true,(65457/200000)⟩⟩, .regular ⟨.polynomial 37,[19, 47, 87],⟨areaIndex (1,2,4),true,(362783/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 22, 83],⟨areaIndex (1,2,8),true,(312029/1000000)⟩⟩, .regular ⟨.polynomial 39,[43, 9, 80],⟨areaIndex (1,3,4),true,(339853/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(339853/1000000)⟩, ⟨areaIndex (1,2,8),true,(312029/1000000)⟩, ⟨areaIndex (1,2,4),true,(362783/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(65457/200000)⟩, ⟨areaIndex (0,2,4),true,(100451/250000)⟩, ⟨areaIndex (1,4,9),true,(139853/200000)⟩,
   ⟨areaIndex (0,4,9),true,(8973/12500)⟩, ⟨areaIndex (0,5,8),true,(28257/200000)⟩, ⟨areaIndex (2,3,8),true,(3667/31250)⟩,
   ⟨areaIndex (2,8,9),true,(25591/200000)⟩, ⟨areaIndex (1,4,8),true,(145599/1000000)⟩, ⟨areaIndex (1,2,8),false,(12317/20000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[8, 89, 81],⟨areaIndex (2,3,4),true,(18959/62500)⟩⟩, .regular ⟨.polynomial 41,[90, 10, 75],⟨areaIndex (2,4,9),true,(62791/200000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 89, 95, 92, 28],⟨areaIndex (2,3,7),true,(16523/125000)⟩⟩, .regular ⟨.polynomial 42,[96, 81, 0, 82, 16],⟨areaIndex (2,3,8),true,(117439/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 78, 10, 93, 34],⟨areaIndex (0,4,8),true,(31649/200000)⟩⟩, .regular ⟨.polynomial 44,[50, 80, 111, 87, 64],⟨areaIndex (3,7,9),true,(125333/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[121, 4, 12, 109, 68],⟨areaIndex (0,2,9),true,(109521/1000000)⟩⟩, .regular ⟨.polynomial 7,[122, 82, 113, 12, 75],⟨areaIndex (1,7,9),true,(105377/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 114, 6, 25, 111, 27, 70],⟨areaIndex (0,2,7),true,(95633/1000000)⟩⟩, .regular ⟨.polynomial 11,[43, 109, 96, 9, 99, 110, 76],⟨areaIndex (4,5,7),true,(86293/500000)⟩⟩,
   .regular ⟨.polynomial 12,[97, 54, 95, 111, 42, 110, 77],⟨areaIndex (5,7,8),true,(17159/125000)⟩⟩, .regular ⟨.polynomial 46,[14, 100, 90, 15, 122, 45, 36],⟨areaIndex (0,5,8),true,(151381/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(151381/1000000)⟩, ⟨areaIndex (5,7,8),true,(17159/125000)⟩, ⟨areaIndex (4,5,7),true,(86293/500000)⟩,
   ⟨areaIndex (0,2,7),true,(95633/1000000)⟩, ⟨areaIndex (1,7,9),true,(105377/1000000)⟩, ⟨areaIndex (0,2,9),true,(109521/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(125333/1000000)⟩, ⟨areaIndex (0,4,8),true,(31649/200000)⟩, ⟨areaIndex (2,3,8),true,(117439/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(16523/125000)⟩, ⟨areaIndex (2,4,9),true,(62791/200000)⟩, ⟨areaIndex (2,3,4),true,(18959/62500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[12, 99, 94, 41, 112, 46, 40],⟨areaIndex (1,4,7),true,(40223/250000)⟩⟩, .regular ⟨.polynomial 15,[133, 87, 124, 18, 29, 93, 81],⟨areaIndex (1,3,8),true,(1047/10000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 35, 99],⟨areaIndex (0,2,8),true,(306623/1000000)⟩⟩, .regular ⟨.polynomial 18,[126, 10, 96],⟨areaIndex (0,3,4),true,(68849/200000)⟩⟩,
   .regular ⟨.polynomial 48,[127, 4, 95],⟨areaIndex (0,3,5),true,(337381/1000000)⟩⟩, .regular ⟨.polynomial 21,[39, 117, 14],⟨areaIndex (1,2,3),true,(172399/500000)⟩⟩,
   .regular ⟨.polynomial 22,[40, 5, 108],⟨areaIndex (1,2,4),true,(186753/500000)⟩⟩, .regular ⟨.polynomial 23,[119, 11, 13],⟨areaIndex (1,3,9),true,(32371/100000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 109, 101],⟨areaIndex (2,3,4),true,(303439/1000000)⟩⟩, .regular ⟨.polynomial 25,[111, 108, 11],⟨areaIndex (2,4,5),true,(179293/500000)⟩⟩,
   .regular ⟨.polynomial 27,[109, 107, 11],⟨areaIndex (2,5,8),true,(40409/125000)⟩⟩, .regular ⟨.polynomial 28,[102, 101, 12],⟨areaIndex (3,5,7),true,(40409/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(40409/125000)⟩, ⟨areaIndex (2,5,8),true,(40409/125000)⟩, ⟨areaIndex (2,4,5),true,(179293/500000)⟩,
   ⟨areaIndex (2,3,4),true,(303439/1000000)⟩, ⟨areaIndex (1,3,9),true,(32371/100000)⟩, ⟨areaIndex (1,2,4),true,(186753/500000)⟩,
   ⟨areaIndex (1,2,3),true,(172399/500000)⟩, ⟨areaIndex (0,3,5),true,(337381/1000000)⟩, ⟨areaIndex (0,3,4),true,(68849/200000)⟩,
   ⟨areaIndex (0,2,8),true,(306623/1000000)⟩, ⟨areaIndex (1,3,8),true,(1047/10000)⟩, ⟨areaIndex (1,4,7),true,(40223/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[2],⟨areaIndex (2,4,9),false,(320707/500000)⟩⟩, .regular ⟨.polynomial 29,[23],⟨areaIndex (2,4,5),false,(137209/200000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (1,2,5),true,(172399/500000)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (2,3,4),false,(320707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[99, 109, 23, 139, 45, 128, 15],⟨areaIndex (1,7,8),true,(50759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[41, 101, 135, 50, 150, 30, 132],⟨areaIndex (1,2,7),true,(63013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[97, 27, 130, 0, 46, 15, 141],⟨areaIndex (0,7,8),true,(31709/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[42, 116, 2, 1, 11, 123, 108],⟨areaIndex (3,7,9),true,(127839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[95, 0, 24, 132, 151, 16, 38],⟨areaIndex (0,4,7),true,(222277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[61, 9, 120, 30, 6, 134],⟨areaIndex (1,5,7),true,(37007/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[62, 113, 11, 30, 155, 154, 152],⟨areaIndex (0,1,8),true,(12089/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 25, 122, 125, 14, 128],⟨areaIndex (2,3,7),true,(33803/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(33803/250000)⟩, ⟨areaIndex (0,1,8),true,(12089/100000)⟩, ⟨areaIndex (1,5,7),true,(37007/200000)⟩,
   ⟨areaIndex (0,4,7),true,(222277/1000000)⟩, ⟨areaIndex (3,7,9),true,(127839/1000000)⟩, ⟨areaIndex (0,7,8),true,(31709/250000)⟩,
   ⟨areaIndex (1,2,7),true,(63013/500000)⟩, ⟨areaIndex (1,7,8),true,(50759/500000)⟩, ⟨areaIndex (2,3,4),false,(320707/500000)⟩,
   ⟨areaIndex (1,2,5),true,(172399/500000)⟩, ⟨areaIndex (2,4,5),false,(137209/200000)⟩, ⟨areaIndex (2,4,9),false,(320707/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 26, 123, 126, 8, 63],⟨areaIndex (3,4,7),false,(127249/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 27, 124, 127, 65, 120],⟨areaIndex (3,5,7),false,(81061/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[13, 112, 47, 127, 31, 106],⟨areaIndex (0,8,9),false,(76129/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[14, 113, 48, 128, 105, 103],⟨areaIndex (1,2,8),false,(611709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[15, 114, 49, 129, 21, 45],⟨areaIndex (1,4,8),true,(155543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[4, 117, 119, 122, 133, 39, 125],⟨areaIndex (2,8,9),true,(133371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 31, 120, 121, 135, 6],⟨areaIndex (2,3,8),true,(118917/1000000)⟩⟩, .regular ⟨.polynomial 33,[12, 119],⟨areaIndex (0,4,9),true,(363343/500000)⟩⟩,
   .regular ⟨.polynomial 34,[15, 120],⟨areaIndex (1,4,9),true,(87671/125000)⟩⟩, .regular ⟨.polynomial 35,[36, 12, 135],⟨areaIndex (0,2,4),true,(41091/100000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 33, 136],⟨areaIndex (1,2,4),true,(189959/500000)⟩⟩, .regular ⟨.polynomial 38,[17, 18, 132],⟨areaIndex (1,2,8),true,(10017/31250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(10017/31250)⟩, ⟨areaIndex (1,2,4),true,(189959/500000)⟩, ⟨areaIndex (0,2,4),true,(41091/100000)⟩,
   ⟨areaIndex (1,4,9),true,(87671/125000)⟩, ⟨areaIndex (0,4,9),true,(363343/500000)⟩, ⟨areaIndex (2,3,8),true,(118917/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(133371/1000000)⟩, ⟨areaIndex (1,4,8),true,(155543/1000000)⟩, ⟨areaIndex (1,2,8),false,(611709/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(76129/125000)⟩, ⟨areaIndex (3,5,7),false,(81061/125000)⟩, ⟨areaIndex (3,4,7),false,(127249/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[34, 7, 129],⟨areaIndex (1,3,4),true,(353243/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 138, 130],⟨areaIndex (2,3,4),true,(304917/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[139, 8, 124],⟨areaIndex (2,4,9),true,(319371/1000000)⟩⟩, .regular ⟨.polynomial 2,[1, 138, 144, 141, 25],⟨areaIndex (2,3,7),true,(33853/250000)⟩⟩,
   .regular ⟨.polynomial 42,[145, 130, 0, 131, 14],⟨areaIndex (2,3,8),true,(59473/500000)⟩⟩, .regular ⟨.polynomial 43,[7, 127, 9, 142, 28],⟨areaIndex (0,4,8),true,(82471/500000)⟩⟩,
   .regular ⟨.polynomial 6,[169, 3, 10, 157, 116],⟨areaIndex (0,2,9),true,(111043/1000000)⟩⟩, .regular ⟨.polynomial 7,[170, 130, 161, 10, 123],⟨areaIndex (1,7,9),true,(105599/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 162, 5, 73, 159, 23, 118],⟨areaIndex (0,2,7),true,(987/10000)⟩⟩, .regular ⟨.polynomial 11,[35, 157, 144, 8, 147, 158, 124],⟨areaIndex (4,5,7),true,(44151/250000)⟩⟩,
   .regular ⟨.polynomial 12,[145, 44, 143, 159, 35, 158, 125],⟨areaIndex (5,7,8),true,(69283/500000)⟩⟩, .regular ⟨.polynomial 46,[42, 148, 138, 13, 170, 37, 31],⟨areaIndex (0,5,8),true,(20061/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(20061/125000)⟩, ⟨areaIndex (5,7,8),true,(69283/500000)⟩, ⟨areaIndex (4,5,7),true,(44151/250000)⟩,
   ⟨areaIndex (0,2,7),true,(987/10000)⟩, ⟨areaIndex (1,7,9),true,(105599/1000000)⟩, ⟨areaIndex (0,2,9),true,(111043/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(82471/500000)⟩, ⟨areaIndex (2,3,8),true,(59473/500000)⟩, ⟨areaIndex (2,3,7),true,(33853/250000)⟩,
   ⟨areaIndex (2,4,9),true,(319371/1000000)⟩, ⟨areaIndex (2,3,4),true,(304917/1000000)⟩, ⟨areaIndex (1,3,4),true,(353243/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 47,[11, 147, 142, 33, 160, 38, 88],⟨areaIndex (1,4,7),true,(3581/20000)⟩⟩, .regular ⟨.polynomial 15,[181, 135, 172, 16, 26, 141, 129],⟨areaIndex (1,3,8),true,(104979/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 31, 147],⟨areaIndex (0,2,8),true,(39817/125000)⟩⟩, .regular ⟨.polynomial 18,[174, 9, 144],⟨areaIndex (0,3,4),true,(175471/500000)⟩⟩,
   .regular ⟨.polynomial 21,[34, 164, 12],⟨areaIndex (1,2,3),true,(177219/500000)⟩⟩, .regular ⟨.polynomial 22,[35, 4, 155],⟨areaIndex (1,2,4),true,(99519/250000)⟩⟩,
   .regular ⟨.polynomial 23,[166, 10, 34],⟨areaIndex (1,3,9),true,(163219/500000)⟩⟩, .regular ⟨.polynomial 24,[14, 156, 148],⟨areaIndex (2,3,4),true,(152473/500000)⟩⟩,
   .regular ⟨.polynomial 25,[158, 155, 10],⟨areaIndex (2,4,5),true,(90651/250000)⟩⟩, .regular ⟨.polynomial 27,[156, 154, 10],⟨areaIndex (2,5,8),true,(162283/500000)⟩⟩,
   .regular ⟨.polynomial 29,[1],⟨areaIndex (2,4,9),false,(159349/250000)⟩⟩, .regular ⟨.polynomial 29,[20],⟨areaIndex (2,4,5),false,(680629/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(680629/1000000)⟩, ⟨areaIndex (2,4,9),false,(159349/250000)⟩, ⟨areaIndex (2,5,8),true,(162283/500000)⟩,
   ⟨areaIndex (2,4,5),true,(90651/250000)⟩, ⟨areaIndex (2,3,4),true,(152473/500000)⟩, ⟨areaIndex (1,3,9),true,(163219/500000)⟩,
   ⟨areaIndex (1,2,4),true,(99519/250000)⟩, ⟨areaIndex (1,2,3),true,(177219/500000)⟩, ⟨areaIndex (0,3,4),true,(175471/500000)⟩,
   ⟨areaIndex (0,2,8),true,(39817/125000)⟩, ⟨areaIndex (1,3,8),true,(104979/1000000)⟩, ⟨areaIndex (1,4,7),true,(3581/20000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(177219/500000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (2,3,4),false,(159349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[144, 153, 14, 185, 91, 174, 40],⟨areaIndex (1,7,8),true,(25893/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[36, 147, 181, 44, 196, 27, 178],⟨areaIndex (1,2,7),true,(63873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[143, 24, 176, 0, 41, 13, 187],⟨areaIndex (0,7,8),true,(16083/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[37, 162, 2, 1, 10, 169, 154],⟨areaIndex (3,7,9),true,(12849/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[141, 0, 22, 178, 197, 14, 34],⟨areaIndex (0,4,7),true,(112263/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[107, 158, 9, 26, 200, 199, 197],⟨areaIndex (0,1,8),true,(60501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 22, 167, 170, 12, 173],⟨areaIndex (2,3,7),true,(68247/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 23, 168, 171, 7, 108],⟨areaIndex (3,4,7),false,(252511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 24, 169, 172, 110, 165],⟨areaIndex (3,5,7),false,(646431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[12, 157, 41, 172, 28, 151],⟨areaIndex (0,8,9),false,(607101/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(607101/1000000)⟩, ⟨areaIndex (3,5,7),false,(646431/1000000)⟩, ⟨areaIndex (3,4,7),false,(252511/500000)⟩,
   ⟨areaIndex (2,3,7),true,(68247/500000)⟩, ⟨areaIndex (0,1,8),true,(60501/500000)⟩, ⟨areaIndex (0,4,7),true,(112263/500000)⟩,
   ⟨areaIndex (3,7,9),true,(12849/100000)⟩, ⟨areaIndex (0,7,8),true,(16083/125000)⟩, ⟨areaIndex (1,2,7),true,(63873/500000)⟩,
   ⟨areaIndex (1,7,8),true,(25893/250000)⟩, ⟨areaIndex (2,3,4),false,(159349/250000)⟩, ⟨areaIndex (1,2,5),true,(177219/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[13, 158, 42, 173, 150, 148],⟨areaIndex (1,2,8),false,(305337/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[14, 159, 43, 174, 19, 40],⟨areaIndex (1,4,8),true,(32083/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[4, 162, 164, 167, 178, 35, 170],⟨areaIndex (2,8,9),true,(67343/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 28, 165, 166, 180, 6],⟨areaIndex (2,3,8),true,(2987/25000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 164],⟨areaIndex (0,4,9),true,(364257/500000)⟩⟩, .regular ⟨.polynomial 34,[14, 165],⟨areaIndex (1,4,9),true,(351711/500000)⟩⟩,
   .regular ⟨.polynomial 35,[33, 11, 180],⟨areaIndex (0,2,4),true,(208113/500000)⟩⟩, .regular ⟨.polynomial 37,[15, 30, 181],⟨areaIndex (1,2,4),true,(99949/250000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 17, 177],⟨areaIndex (1,2,8),true,(162159/500000)⟩⟩, .regular ⟨.polynomial 39,[31, 7, 174],⟨areaIndex (1,3,4),true,(179197/500000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 183, 175],⟨areaIndex (2,3,4),true,(7637/25000)⟩⟩, .regular ⟨.polynomial 41,[184, 8, 169],⟨areaIndex (2,4,9),true,(160343/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(160343/500000)⟩, ⟨areaIndex (2,3,4),true,(7637/25000)⟩, ⟨areaIndex (1,3,4),true,(179197/500000)⟩,
   ⟨areaIndex (1,2,8),true,(162159/500000)⟩, ⟨areaIndex (1,2,4),true,(99949/250000)⟩, ⟨areaIndex (0,2,4),true,(208113/500000)⟩,
   ⟨areaIndex (1,4,9),true,(351711/500000)⟩, ⟨areaIndex (0,4,9),true,(364257/500000)⟩, ⟨areaIndex (2,3,8),true,(2987/25000)⟩,
   ⟨areaIndex (2,8,9),true,(67343/500000)⟩, ⟨areaIndex (1,4,8),true,(32083/200000)⟩, ⟨areaIndex (1,2,8),false,(305337/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 2,[1, 183, 189, 186, 24],⟨areaIndex (2,3,7),true,(136567/1000000)⟩⟩, .regular ⟨.polynomial 42,[190, 175, 0, 176, 14],⟨areaIndex (2,3,8),true,(119491/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 172, 9, 187, 27],⟨areaIndex (0,4,8),true,(10439/62500)⟩⟩, .regular ⟨.polynomial 6,[214, 3, 10, 202, 161],⟨areaIndex (0,2,9),true,(111379/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[215, 175, 206, 10, 168],⟨areaIndex (1,7,9),true,(13227/125000)⟩⟩, .regular ⟨.polynomial 45,[9, 207, 5, 118, 204, 22, 163],⟨areaIndex (0,2,7),true,(101149/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[33, 202, 189, 8, 192, 203, 169],⟨areaIndex (4,5,7),true,(177833/1000000)⟩⟩, .regular ⟨.polynomial 12,[190, 41, 188, 204, 33, 203, 170],⟨areaIndex (5,7,8),true,(138777/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 191, 186, 31, 204, 35, 132],⟨areaIndex (1,4,7),true,(36591/200000)⟩⟩, .regular ⟨.polynomial 15,[225, 179, 216, 15, 25, 185, 173],⟨areaIndex (1,3,8),true,(13151/125000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 29, 191],⟨areaIndex (0,2,8),true,(322813/1000000)⟩⟩, .regular ⟨.polynomial 18,[218, 8, 188],⟨areaIndex (0,3,4),true,(5516/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(5516/15625)⟩, ⟨areaIndex (0,2,8),true,(322813/1000000)⟩, ⟨areaIndex (1,3,8),true,(13151/125000)⟩,
   ⟨areaIndex (1,4,7),true,(36591/200000)⟩, ⟨areaIndex (5,7,8),true,(138777/1000000)⟩, ⟨areaIndex (4,5,7),true,(177833/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(101149/1000000)⟩, ⟨areaIndex (1,7,9),true,(13227/125000)⟩, ⟨areaIndex (0,2,9),true,(111379/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(10439/62500)⟩, ⟨areaIndex (2,3,8),true,(119491/1000000)⟩, ⟨areaIndex (2,3,7),true,(136567/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 21,[32, 208, 11],⟨areaIndex (1,2,3),true,(357313/1000000)⟩⟩, .regular ⟨.polynomial 22,[33, 4, 199],⟨areaIndex (1,2,4),true,(403701/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[210, 9, 32],⟨areaIndex (1,3,9),true,(163653/500000)⟩⟩, .regular ⟨.polynomial 24,[13, 200, 192],⟨areaIndex (2,3,4),true,(305491/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[202, 199, 9],⟨areaIndex (2,4,5),true,(363833/1000000)⟩⟩, .regular ⟨.polynomial 27,[200, 198, 9],⟨areaIndex (2,5,8),true,(324777/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[1],⟨areaIndex (2,4,9),false,(636167/1000000)⟩⟩, .regular ⟨.polynomial 29,[19],⟨areaIndex (2,4,5),false,(339657/500000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(357313/1000000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (2,3,4),false,(636167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[189, 199, 19, 229, 135, 218, 13],⟨areaIndex (1,7,8),true,(51997/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[35, 191, 225, 42, 240, 26, 222],⟨areaIndex (1,2,7),true,(64217/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(64217/500000)⟩, ⟨areaIndex (1,7,8),true,(51997/500000)⟩, ⟨areaIndex (2,3,4),false,(636167/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(357313/1000000)⟩, ⟨areaIndex (2,4,5),false,(339657/500000)⟩, ⟨areaIndex (2,4,9),false,(636167/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(324777/1000000)⟩, ⟨areaIndex (2,4,5),true,(363833/1000000)⟩, ⟨areaIndex (2,3,4),true,(305491/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(163653/500000)⟩, ⟨areaIndex (1,2,4),true,(403701/1000000)⟩, ⟨areaIndex (1,2,3),true,(357313/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[187, 23, 220, 0, 40, 13, 231],⟨areaIndex (0,7,8),true,(64653/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[36, 206, 2, 1, 10, 213, 198],⟨areaIndex (3,7,9),true,(64341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[185, 0, 21, 222, 241, 14, 33],⟨areaIndex (0,4,7),true,(56289/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[151, 202, 9, 25, 244, 243, 241],⟨areaIndex (0,1,8),true,(6051/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 21, 211, 214, 12, 217],⟨areaIndex (2,3,7),true,(136833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 22, 212, 215, 7, 152],⟨areaIndex (3,4,7),false,(251937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 23, 213, 216, 154, 209],⟨areaIndex (3,5,7),false,(645927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[12, 201, 40, 216, 27, 195],⟨areaIndex (0,8,9),false,(151631/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[13, 202, 41, 217, 194, 192],⟨areaIndex (1,2,8),false,(122071/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[14, 203, 42, 218, 19, 39],⟨areaIndex (1,4,8),true,(20231/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[4, 206, 208, 211, 222, 34, 214],⟨areaIndex (2,8,9),true,(135023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 27, 209, 210, 224, 6],⟨areaIndex (2,3,8),true,(59811/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(59811/500000)⟩, ⟨areaIndex (2,8,9),true,(135023/1000000)⟩, ⟨areaIndex (1,4,8),true,(20231/125000)⟩,
   ⟨areaIndex (1,2,8),false,(122071/200000)⟩, ⟨areaIndex (0,8,9),false,(151631/250000)⟩, ⟨areaIndex (3,5,7),false,(645927/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(251937/500000)⟩, ⟨areaIndex (2,3,7),true,(136833/1000000)⟩, ⟨areaIndex (0,1,8),true,(6051/50000)⟩,
   ⟨areaIndex (0,4,7),true,(56289/250000)⟩, ⟨areaIndex (3,7,9),true,(64341/500000)⟩, ⟨areaIndex (0,7,8),true,(64653/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[11, 208],⟨areaIndex (0,4,9),true,(182289/250000)⟩⟩, .regular ⟨.polynomial 34,[14, 209],⟨areaIndex (1,4,9),true,(175961/250000)⟩⟩,
   .regular ⟨.polynomial 35,[32, 11, 224],⟨areaIndex (0,2,4),true,(83861/200000)⟩⟩, .regular ⟨.polynomial 37,[15, 30, 225],⟨areaIndex (1,2,4),true,(404389/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 17, 221],⟨areaIndex (1,2,8),true,(81357/250000)⟩⟩, .regular ⟨.polynomial 39,[31, 7, 218],⟨areaIndex (1,3,4),true,(45007/125000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 227, 219],⟨areaIndex (2,3,4),true,(152811/500000)⟩⟩, .regular ⟨.polynomial 41,[228, 8, 213],⟨areaIndex (2,4,9),true,(321023/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 227, 233, 230, 24],⟨areaIndex (2,3,7),true,(136851/1000000)⟩⟩, .regular ⟨.polynomial 42,[234, 219, 0, 220, 14],⟨areaIndex (2,3,8),true,(957/8000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 216, 9, 231, 27],⟨areaIndex (0,4,8),true,(167891/1000000)⟩⟩, .regular ⟨.polynomial 6,[258, 3, 10, 246, 205],⟨areaIndex (0,2,9),true,(111483/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(111483/1000000)⟩, ⟨areaIndex (0,4,8),true,(167891/1000000)⟩, ⟨areaIndex (2,3,8),true,(957/8000)⟩,
   ⟨areaIndex (2,3,7),true,(136851/1000000)⟩, ⟨areaIndex (2,4,9),true,(321023/1000000)⟩, ⟨areaIndex (2,3,4),true,(152811/500000)⟩,
   ⟨areaIndex (1,3,4),true,(45007/125000)⟩, ⟨areaIndex (1,2,8),true,(81357/250000)⟩, ⟨areaIndex (1,2,4),true,(404389/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(83861/200000)⟩, ⟨areaIndex (1,4,9),true,(175961/250000)⟩, ⟨areaIndex (0,4,9),true,(182289/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 7,[259, 219, 250, 10, 212],⟨areaIndex (1,7,9),true,(5293/50000)⟩⟩, .regular ⟨.polynomial 45,[9, 251, 5, 162, 248, 22, 207],⟨areaIndex (0,2,7),true,(10173/100000)⟩⟩,
   .regular ⟨.polynomial 11,[33, 246, 233, 8, 236, 247, 213],⟨areaIndex (4,5,7),true,(8911/50000)⟩⟩, .regular ⟨.polynomial 12,[234, 41, 232, 248, 33, 247, 214],⟨areaIndex (5,7,8),true,(34709/250000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 235, 230, 31, 248, 35, 176],⟨areaIndex (1,4,7),true,(23017/125000)⟩⟩, .regular ⟨.polynomial 15,[269, 223, 260, 15, 25, 229, 217],⟨areaIndex (1,3,8),true,(52627/500000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 29, 235],⟨areaIndex (0,2,8),true,(81009/250000)⟩⟩, .regular ⟨.polynomial 18,[262, 8, 232],⟨areaIndex (0,3,4),true,(353891/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[32, 252, 11],⟨areaIndex (1,2,3),true,(71657/200000)⟩⟩, .regular ⟨.polynomial 22,[33, 4, 243],⟨areaIndex (1,2,4),true,(40557/100000)⟩⟩,
   .regular ⟨.polynomial 23,[254, 9, 32],⟨areaIndex (1,3,9),true,(163771/500000)⟩⟩, .regular ⟨.polynomial 24,[13, 244, 236],⟨areaIndex (2,3,4),true,(489/1600)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(489/1600)⟩, ⟨areaIndex (1,3,9),true,(163771/500000)⟩, ⟨areaIndex (1,2,4),true,(40557/100000)⟩,
   ⟨areaIndex (1,2,3),true,(71657/200000)⟩, ⟨areaIndex (0,3,4),true,(353891/1000000)⟩, ⟨areaIndex (0,2,8),true,(81009/250000)⟩,
   ⟨areaIndex (1,3,8),true,(52627/500000)⟩, ⟨areaIndex (1,4,7),true,(23017/125000)⟩, ⟨areaIndex (5,7,8),true,(34709/250000)⟩,
   ⟨areaIndex (4,5,7),true,(8911/50000)⟩, ⟨areaIndex (0,2,7),true,(10173/100000)⟩, ⟨areaIndex (1,7,9),true,(5293/50000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[246, 243, 9],⟨areaIndex (2,4,5),true,(18211/50000)⟩⟩, .regular ⟨.polynomial 27,[244, 242, 9],⟨areaIndex (2,5,8),true,(81209/250000)⟩⟩,
   .regular ⟨.polynomial 29,[1],⟨areaIndex (2,4,9),false,(31789/50000)⟩⟩, .regular ⟨.polynomial 29,[19],⟨areaIndex (2,4,5),false,(678977/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(71657/200000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (2,3,4),false,(31789/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[233, 243, 19, 273, 179, 262, 13],⟨areaIndex (1,7,8),true,(104127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[35, 235, 269, 42, 284, 26, 266],⟨areaIndex (1,2,7),true,(64319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[231, 23, 264, 0, 40, 13, 275],⟨areaIndex (0,7,8),true,(25897/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[36, 250, 2, 1, 10, 257, 242],⟨areaIndex (3,7,9),true,(128737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[229, 0, 21, 266, 285, 14, 33],⟨areaIndex (0,4,7),true,(112693/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[195, 246, 9, 25, 288, 287, 285],⟨areaIndex (0,1,8),true,(4841/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(4841/40000)⟩, ⟨areaIndex (0,4,7),true,(112693/500000)⟩, ⟨areaIndex (3,7,9),true,(128737/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(25897/200000)⟩, ⟨areaIndex (1,2,7),true,(64319/500000)⟩, ⟨areaIndex (1,7,8),true,(104127/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(31789/50000)⟩, ⟨areaIndex (1,2,5),true,(71657/200000)⟩, ⟨areaIndex (2,4,5),false,(678977/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(31789/50000)⟩, ⟨areaIndex (2,5,8),true,(81209/250000)⟩, ⟨areaIndex (2,4,5),true,(18211/50000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 21, 255, 258, 12, 261],⟨areaIndex (2,3,7),true,(136919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 22, 256, 259, 7, 196],⟨areaIndex (3,4,7),false,(503527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 23, 257, 260, 198, 253],⟨areaIndex (3,5,7),false,(645797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[12, 245, 40, 260, 27, 239],⟨areaIndex (0,8,9),false,(303171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[13, 246, 41, 261, 238, 236],⟨areaIndex (1,2,8),false,(305127/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[14, 247, 42, 262, 19, 39],⟨areaIndex (1,4,8),true,(162281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[4, 250, 252, 255, 266, 34, 258],⟨areaIndex (2,8,9),true,(27023/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 27, 253, 254, 268, 6],⟨areaIndex (2,3,8),true,(119659/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 252],⟨areaIndex (0,4,9),true,(145867/200000)⟩⟩, .regular ⟨.polynomial 34,[14, 253],⟨areaIndex (1,4,9),true,(703977/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[32, 11, 268],⟨areaIndex (0,2,4),true,(105029/250000)⟩⟩, .regular ⟨.polynomial 37,[15, 30, 269],⟨areaIndex (1,2,4),true,(202887/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(202887/500000)⟩, ⟨areaIndex (0,2,4),true,(105029/250000)⟩, ⟨areaIndex (1,4,9),true,(703977/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(145867/200000)⟩, ⟨areaIndex (2,3,8),true,(119659/1000000)⟩, ⟨areaIndex (2,8,9),true,(27023/200000)⟩,
   ⟨areaIndex (1,4,8),true,(162281/1000000)⟩, ⟨areaIndex (1,2,8),false,(305127/500000)⟩, ⟨areaIndex (0,8,9),false,(303171/500000)⟩,
   ⟨areaIndex (3,5,7),false,(645797/1000000)⟩, ⟨areaIndex (3,4,7),false,(503527/1000000)⟩, ⟨areaIndex (2,3,7),true,(136919/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 38,[16, 17, 265],⟨areaIndex (1,2,8),true,(65153/200000)⟩⟩, .regular ⟨.polynomial 39,[31, 7, 262],⟨areaIndex (1,3,4),true,(72107/200000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 271, 263],⟨areaIndex (2,3,4),true,(305659/1000000)⟩⟩, .regular ⟨.polynomial 41,[272, 8, 257],⟨areaIndex (2,4,9),true,(64223/200000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 271, 277, 274, 24],⟨areaIndex (2,3,7),true,(34231/250000)⟩⟩, .regular ⟨.polynomial 43,[6, 259, 8, 274, 26],⟨areaIndex (0,4,8),true,(84069/500000)⟩⟩,
   .regular ⟨.polynomial 6,[301, 2, 9, 289, 248],⟨areaIndex (0,2,9),true,(13939/125000)⟩⟩, .regular ⟨.polynomial 7,[302, 262, 293, 9, 255],⟨areaIndex (1,7,9),true,(52937/500000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 294, 4, 205, 291, 21, 250],⟨areaIndex (0,2,7),true,(101909/1000000)⟩⟩, .regular ⟨.polynomial 11,[32, 289, 276, 7, 279, 290, 256],⟨areaIndex (4,5,7),true,(178337/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[277, 40, 275, 291, 32, 290, 257],⟨areaIndex (5,7,8),true,(2777/20000)⟩⟩, .regular ⟨.polynomial 47,[9, 278, 273, 30, 291, 34, 219],⟨areaIndex (1,4,7),true,(46131/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(46131/250000)⟩, ⟨areaIndex (5,7,8),true,(2777/20000)⟩, ⟨areaIndex (4,5,7),true,(178337/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(101909/1000000)⟩, ⟨areaIndex (1,7,9),true,(52937/500000)⟩, ⟨areaIndex (0,2,9),true,(13939/125000)⟩,
   ⟨areaIndex (0,4,8),true,(84069/500000)⟩, ⟨areaIndex (2,3,7),true,(34231/250000)⟩, ⟨areaIndex (2,4,9),true,(64223/200000)⟩,
   ⟨areaIndex (2,3,4),true,(305659/1000000)⟩, ⟨areaIndex (1,3,4),true,(72107/200000)⟩, ⟨areaIndex (1,2,8),true,(65153/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 15,[312, 266, 303, 14, 24, 272, 260],⟨areaIndex (1,3,8),true,(105269/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 28, 278],⟨areaIndex (0,2,8),true,(162197/500000)⟩⟩,
   .regular ⟨.polynomial 18,[305, 8, 275],⟨areaIndex (0,3,4),true,(177069/500000)⟩⟩, .regular ⟨.polynomial 21,[31, 295, 10],⟨areaIndex (1,2,3),true,(179281/500000)⟩⟩,
   .regular ⟨.polynomial 22,[32, 4, 286],⟨areaIndex (1,2,4),true,(203081/500000)⟩⟩, .regular ⟨.polynomial 23,[297, 9, 31],⟨areaIndex (1,3,9),true,(327611/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[288, 285, 8],⟨areaIndex (2,4,5),true,(364337/1000000)⟩⟩, .regular ⟨.polynomial 27,[286, 284, 8],⟨areaIndex (2,5,8),true,(6497/20000)⟩⟩,
   .regular ⟨.polynomial 29,[1],⟨areaIndex (2,4,9),false,(635663/1000000)⟩⟩, .regular ⟨.polynomial 29,[17],⟨areaIndex (2,4,5),false,(135777/200000)⟩⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(179281/500000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (2,3,4),false,(635663/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(635663/1000000)⟩, ⟨areaIndex (1,2,5),true,(179281/500000)⟩, ⟨areaIndex (2,4,5),false,(135777/200000)⟩,
   ⟨areaIndex (2,4,9),false,(635663/1000000)⟩, ⟨areaIndex (2,5,8),true,(6497/20000)⟩, ⟨areaIndex (2,4,5),true,(364337/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(327611/1000000)⟩, ⟨areaIndex (1,2,4),true,(203081/500000)⟩, ⟨areaIndex (1,2,3),true,(179281/500000)⟩,
   ⟨areaIndex (0,3,4),true,(177069/500000)⟩, ⟨areaIndex (0,2,8),true,(162197/500000)⟩, ⟨areaIndex (1,3,8),true,(105269/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[275, 285, 18, 315, 221, 304, 12],⟨areaIndex (1,7,8),true,(10417/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[33, 277, 311, 40, 326, 24, 308],⟨areaIndex (1,2,7),true,(128701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[273, 21, 306, 0, 38, 12, 317],⟨areaIndex (0,7,8),true,(129537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[34, 292, 2, 1, 9, 299, 284],⟨areaIndex (3,7,9),true,(128753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[271, 0, 20, 308, 327, 13, 31],⟨areaIndex (0,4,7),true,(56363/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[237, 288, 9, 33, 330, 329, 327],⟨areaIndex (0,1,8),true,(60513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 20, 297, 300, 27, 303],⟨areaIndex (2,3,7),true,(68471/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 21, 298, 301, 7, 238],⟨areaIndex (3,4,7),false,(7866/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 22, 299, 302, 240, 295],⟨areaIndex (3,5,7),false,(322881/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[12, 287, 38, 302, 26, 281],⟨areaIndex (0,8,9),false,(37893/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[13, 288, 39, 303, 280, 278],⟨areaIndex (1,2,8),false,(38139/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[14, 289, 40, 304, 18, 37],⟨areaIndex (1,4,8),true,(162417/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(162417/1000000)⟩, ⟨areaIndex (1,2,8),false,(38139/62500)⟩, ⟨areaIndex (0,8,9),false,(37893/62500)⟩,
   ⟨areaIndex (3,5,7),false,(322881/500000)⟩, ⟨areaIndex (3,4,7),false,(7866/15625)⟩, ⟨areaIndex (2,3,7),true,(68471/500000)⟩,
   ⟨areaIndex (0,1,8),true,(60513/500000)⟩, ⟨areaIndex (0,4,7),true,(56363/250000)⟩, ⟨areaIndex (3,7,9),true,(128753/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(129537/1000000)⟩, ⟨areaIndex (1,2,7),true,(128701/1000000)⟩, ⟨areaIndex (1,7,8),true,(10417/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[4, 292, 294, 297, 308, 32, 300],⟨areaIndex (2,8,9),true,(6757/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 26, 295, 296, 310, 6],⟨areaIndex (2,3,8),true,(29917/250000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 294],⟨areaIndex (0,4,9),true,(729387/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 295],⟨areaIndex (1,4,9),true,(35201/50000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 11, 310],⟨areaIndex (0,2,4),true,(420361/1000000)⟩⟩, .regular ⟨.polynomial 37,[15, 29, 311],⟨areaIndex (1,2,4),true,(16249/40000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 17, 307],⟨areaIndex (1,2,8),true,(325871/1000000)⟩⟩, .regular ⟨.polynomial 39,[30, 7, 304],⟨areaIndex (1,3,4),true,(180343/500000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 313, 305],⟨areaIndex (2,3,4),true,(76417/250000)⟩⟩, .regular ⟨.polynomial 41,[314, 8, 299],⟨areaIndex (2,4,9),true,(16057/50000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 313, 319, 316, 24],⟨areaIndex (2,3,7),true,(136943/1000000)⟩⟩, .regular ⟨.polynomial 42,[320, 305, 0, 306, 14],⟨areaIndex (2,3,8),true,(119669/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(119669/1000000)⟩, ⟨areaIndex (2,3,7),true,(136943/1000000)⟩, ⟨areaIndex (2,4,9),true,(16057/50000)⟩,
   ⟨areaIndex (2,3,4),true,(76417/250000)⟩, ⟨areaIndex (1,3,4),true,(180343/500000)⟩, ⟨areaIndex (1,2,8),true,(325871/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(16249/40000)⟩, ⟨areaIndex (0,2,4),true,(420361/1000000)⟩, ⟨areaIndex (1,4,9),true,(35201/50000)⟩,
   ⟨areaIndex (0,4,9),true,(729387/1000000)⟩, ⟨areaIndex (2,3,8),true,(29917/250000)⟩, ⟨areaIndex (2,8,9),true,(6757/50000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 43,[7, 302, 9, 317, 27],⟨areaIndex (0,4,8),true,(42053/250000)⟩⟩, .regular ⟨.polynomial 6,[344, 3, 10, 332, 291],⟨areaIndex (0,2,9),true,(697/6250)⟩⟩,
   .regular ⟨.polynomial 7,[345, 305, 336, 10, 298],⟨areaIndex (1,7,9),true,(105879/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 337, 5, 248, 334, 22, 293],⟨areaIndex (0,2,7),true,(20393/200000)⟩⟩,
   .regular ⟨.polynomial 11,[33, 332, 319, 8, 322, 333, 299],⟨areaIndex (4,5,7),true,(44593/250000)⟩⟩, .regular ⟨.polynomial 12,[320, 40, 318, 334, 33, 333, 300],⟨areaIndex (5,7,8),true,(69427/500000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 321, 316, 31, 334, 35, 262],⟨areaIndex (1,4,7),true,(184637/1000000)⟩⟩, .regular ⟨.polynomial 15,[355, 309, 346, 15, 25, 315, 303],⟨areaIndex (1,3,8),true,(52637/500000)⟩⟩,
   .regular ⟨.polynomial 17,[4, 29, 321],⟨areaIndex (0,2,8),true,(162251/500000)⟩⟩, .regular ⟨.polynomial 18,[348, 8, 318],⟨areaIndex (0,3,4),true,(88553/250000)⟩⟩,
   .regular ⟨.polynomial 21,[32, 338, 11],⟨areaIndex (1,2,3),true,(89661/250000)⟩⟩, .regular ⟨.polynomial 22,[33, 4, 329],⟨areaIndex (1,2,4),true,(203169/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(203169/500000)⟩, ⟨areaIndex (1,2,3),true,(89661/250000)⟩, ⟨areaIndex (0,3,4),true,(88553/250000)⟩,
   ⟨areaIndex (0,2,8),true,(162251/500000)⟩, ⟨areaIndex (1,3,8),true,(52637/500000)⟩, ⟨areaIndex (1,4,7),true,(184637/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(69427/500000)⟩, ⟨areaIndex (4,5,7),true,(44593/250000)⟩, ⟨areaIndex (0,2,7),true,(20393/200000)⟩,
   ⟨areaIndex (1,7,9),true,(105879/1000000)⟩, ⟨areaIndex (0,2,9),true,(697/6250)⟩, ⟨areaIndex (0,4,8),true,(42053/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 23,[340, 9, 32],⟨areaIndex (1,3,9),true,(20477/62500)⟩⟩, .regular ⟨.polynomial 24,[13, 330, 322],⟨areaIndex (2,3,4),true,(305669/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[332, 329, 9],⟨areaIndex (2,4,5),true,(91093/250000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,4,9),false,(158907/250000)⟩⟩,
   .regular ⟨.polynomial 29,[18],⟨areaIndex (2,4,5),false,(33943/50000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(89661/250000)⟩⟩,
   .regular ⟨.polynomial 32,[3],⟨areaIndex (2,3,4),false,(158907/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[318, 328, 18, 358, 264, 347, 12],⟨areaIndex (1,7,8),true,(104183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[34, 320, 354, 41, 369, 25, 351],⟨areaIndex (1,2,7),true,(1609/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[316, 22, 349, 0, 39, 12, 360],⟨areaIndex (0,7,8),true,(8097/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[35, 335, 2, 1, 9, 342, 327],⟨areaIndex (3,7,9),true,(64379/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[314, 0, 20, 351, 370, 13, 32],⟨areaIndex (0,4,7),true,(3523/15625)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(3523/15625)⟩, ⟨areaIndex (3,7,9),true,(64379/500000)⟩, ⟨areaIndex (0,7,8),true,(8097/62500)⟩,
   ⟨areaIndex (1,2,7),true,(1609/12500)⟩, ⟨areaIndex (1,7,8),true,(104183/1000000)⟩, ⟨areaIndex (2,3,4),false,(158907/250000)⟩,
   ⟨areaIndex (1,2,5),true,(89661/250000)⟩, ⟨areaIndex (2,4,5),false,(33943/50000)⟩, ⟨areaIndex (2,4,9),false,(158907/250000)⟩,
   ⟨areaIndex (2,4,5),true,(91093/250000)⟩, ⟨areaIndex (2,3,4),true,(305669/1000000)⟩, ⟨areaIndex (1,3,9),true,(20477/62500)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 19, 339, 342, 10, 345],⟨areaIndex (2,3,7),true,(136949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 20, 340, 343, 6, 280],⟨areaIndex (3,4,7),false,(251697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 21, 341, 344, 282, 337],⟨areaIndex (3,5,7),false,(80719/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[11, 329, 38, 344, 25, 323],⟨areaIndex (0,8,9),false,(9473/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[12, 330, 39, 345, 322, 320],⟨areaIndex (1,2,8),false,(305107/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[13, 331, 40, 346, 17, 37],⟨areaIndex (1,4,8),true,(81229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[4, 334, 336, 339, 350, 32, 342],⟨areaIndex (2,8,9),true,(135147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 25, 337, 338, 352, 6],⟨areaIndex (2,3,8),true,(119671/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[10, 336],⟨areaIndex (0,4,9),true,(364701/500000)⟩⟩, .regular ⟨.polynomial 34,[13, 337],⟨areaIndex (1,4,9),true,(704033/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[30, 10, 352],⟨areaIndex (0,2,4),true,(420437/1000000)⟩⟩, .regular ⟨.polynomial 49,[14, 363, 10],⟨areaIndex (1,2,3),true,(358669/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(358669/1000000)⟩, ⟨areaIndex (0,2,4),true,(420437/1000000)⟩, ⟨areaIndex (1,4,9),true,(704033/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(364701/500000)⟩, ⟨areaIndex (2,3,8),true,(119671/1000000)⟩, ⟨areaIndex (2,8,9),true,(135147/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(81229/500000)⟩, ⟨areaIndex (1,2,8),false,(305107/500000)⟩, ⟨areaIndex (0,8,9),false,(9473/15625)⟩,
   ⟨areaIndex (3,5,7),false,(80719/125000)⟩, ⟨areaIndex (3,4,7),false,(251697/500000)⟩, ⟨areaIndex (2,3,7),true,(136949/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 37,[15, 29, 354],⟨areaIndex (1,2,4),true,(406357/1000000)⟩⟩, .regular ⟨.polynomial 38,[16, 17, 350],⟨areaIndex (1,2,8),true,(325903/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[30, 8, 347],⟨areaIndex (1,3,4),true,(90183/250000)⟩⟩, .regular ⟨.polynomial 40,[7, 356, 348],⟨areaIndex (2,3,4),true,(305671/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[357, 9, 342],⟨areaIndex (2,4,9),true,(321147/1000000)⟩⟩, .regular ⟨.polynomial 43,[6, 343, 8, 358, 25],⟨areaIndex (0,4,8),true,(33647/200000)⟩⟩,
   .regular ⟨.polynomial 6,[385, 1, 9, 373, 332],⟨areaIndex (0,2,9),true,(111523/1000000)⟩⟩, .regular ⟨.polynomial 7,[386, 346, 377, 9, 339],⟨areaIndex (1,7,9),true,(2647/25000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 378, 3, 289, 375, 20, 334],⟨areaIndex (0,2,7),true,(50991/500000)⟩⟩, .regular ⟨.polynomial 11,[30, 373, 360, 6, 363, 374, 340],⟨areaIndex (4,5,7),true,(178383/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 361, 356, 28, 374, 31, 302],⟨areaIndex (1,4,7),true,(18467/100000)⟩⟩, .regular ⟨.polynomial 15,[395, 349, 386, 13, 65, 355, 343],⟨areaIndex (1,3,8),true,(4211/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(4211/40000)⟩, ⟨areaIndex (1,4,7),true,(18467/100000)⟩, ⟨areaIndex (4,5,7),true,(178383/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(50991/500000)⟩, ⟨areaIndex (1,7,9),true,(2647/25000)⟩, ⟨areaIndex (0,2,9),true,(111523/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(33647/200000)⟩, ⟨areaIndex (2,4,9),true,(321147/1000000)⟩, ⟨areaIndex (2,3,4),true,(305671/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(90183/250000)⟩, ⟨areaIndex (1,2,8),true,(325903/1000000)⟩, ⟨areaIndex (1,2,4),true,(406357/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 17,[3, 26, 361],⟨areaIndex (0,2,8),true,(162267/500000)⟩⟩, .regular ⟨.polynomial 18,[388, 7, 358],⟨areaIndex (0,3,4),true,(70847/200000)⟩⟩,
   .regular ⟨.polynomial 22,[29, 3, 368],⟨areaIndex (1,2,4),true,(40639/100000)⟩⟩, .regular ⟨.polynomial 23,[379, 7, 28],⟨areaIndex (1,3,9),true,(163819/500000)⟩⟩,
   .regular ⟨.polynomial 25,[370, 367, 6],⟨areaIndex (2,4,5),true,(364383/1000000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,4,9),false,(635617/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (2,4,5),false,(678853/1000000)⟩⟩, .regular ⟨.polynomial 30,[19],⟨areaIndex (1,2,5),true,(358669/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[3],⟨areaIndex (2,3,4),false,(635617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[356, 366, 15, 396, 302, 385, 10],⟨areaIndex (1,7,8),true,(104187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[30, 358, 392, 36, 407, 20, 389],⟨areaIndex (1,2,7),true,(64363/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[354, 34, 387, 0, 77, 10, 398],⟨areaIndex (0,7,8),true,(129557/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(129557/1000000)⟩, ⟨areaIndex (1,2,7),true,(64363/500000)⟩, ⟨areaIndex (1,7,8),true,(104187/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(635617/1000000)⟩, ⟨areaIndex (1,2,5),true,(358669/1000000)⟩, ⟨areaIndex (2,4,5),false,(678853/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(635617/1000000)⟩, ⟨areaIndex (2,4,5),true,(364383/1000000)⟩, ⟨areaIndex (1,3,9),true,(163819/500000)⟩,
   ⟨areaIndex (1,2,4),true,(40639/100000)⟩, ⟨areaIndex (0,3,4),true,(70847/200000)⟩, ⟨areaIndex (0,2,8),true,(162267/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[31, 373, 2, 1, 8, 380, 365],⟨areaIndex (3,7,9),true,(3219/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[352, 0, 17, 389, 408, 11, 28],⟨areaIndex (0,4,7),true,(112739/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 16, 377, 380, 22, 383],⟨areaIndex (2,3,7),true,(2739/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 17, 378, 381, 6, 318],⟨areaIndex (3,4,7),false,(100677/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[10, 366, 33, 381, 21, 360],⟨areaIndex (0,8,9),false,(303133/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[11, 367, 34, 382, 14, 31],⟨areaIndex (1,4,8),true,(162471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 370, 372, 375, 386, 25, 378],⟨areaIndex (2,8,9),true,(135149/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 371],⟨areaIndex (0,4,9),true,(729407/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 372],⟨areaIndex (1,4,9),true,(704037/1000000)⟩⟩, .regular ⟨.polynomial 35,[24, 7, 387],⟨areaIndex (0,2,4),true,(21023/50000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 23, 388],⟨areaIndex (1,2,4),true,(101599/250000)⟩⟩, .regular ⟨.polynomial 38,[12, 13, 384],⟨areaIndex (1,2,8),true,(325913/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(325913/1000000)⟩, ⟨areaIndex (1,2,4),true,(101599/250000)⟩, ⟨areaIndex (0,2,4),true,(21023/50000)⟩,
   ⟨areaIndex (1,4,9),true,(704037/1000000)⟩, ⟨areaIndex (0,4,9),true,(729407/1000000)⟩, ⟨areaIndex (2,8,9),true,(135149/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(162471/1000000)⟩, ⟨areaIndex (0,8,9),false,(303133/500000)⟩, ⟨areaIndex (3,4,7),false,(100677/200000)⟩,
   ⟨areaIndex (2,3,7),true,(2739/20000)⟩, ⟨areaIndex (0,4,7),true,(112739/500000)⟩, ⟨areaIndex (3,7,9),true,(3219/25000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 39,[24, 6, 381],⟨areaIndex (1,3,4),true,(180373/500000)⟩⟩, .regular ⟨.polynomial 41,[390, 6, 375],⟨areaIndex (2,4,9),true,(321149/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 376, 6, 391, 20],⟨areaIndex (0,4,8),true,(84121/500000)⟩⟩, .regular ⟨.polynomial 7,[418, 378, 409, 6, 371],⟨areaIndex (1,7,9),true,(105881/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 410, 2, 321, 407, 14, 366],⟨areaIndex (0,2,7),true,(101987/1000000)⟩⟩, .regular ⟨.polynomial 11,[24, 405, 392, 4, 395, 406, 372],⟨areaIndex (4,5,7),true,(178387/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 393, 388, 22, 406, 25, 334],⟨areaIndex (1,4,7),true,(4617/25000)⟩⟩, .regular ⟨.polynomial 17,[2, 19, 392],⟨areaIndex (0,2,8),true,(5071/15625)⟩⟩,
   .regular ⟨.polynomial 18,[419, 5, 389],⟨areaIndex (0,3,4),true,(177121/500000)⟩⟩, .regular ⟨.polynomial 22,[22, 2, 399],⟨areaIndex (1,2,4),true,(203203/500000)⟩⟩,
   .regular ⟨.polynomial 25,[400, 397, 4],⟨areaIndex (2,4,5),true,(364387/1000000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,4,9),false,(635613/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(635613/1000000)⟩, ⟨areaIndex (2,4,5),true,(364387/1000000)⟩, ⟨areaIndex (1,2,4),true,(203203/500000)⟩,
   ⟨areaIndex (0,3,4),true,(177121/500000)⟩, ⟨areaIndex (0,2,8),true,(5071/15625)⟩, ⟨areaIndex (1,4,7),true,(4617/25000)⟩,
   ⟨areaIndex (4,5,7),true,(178387/1000000)⟩, ⟨areaIndex (0,2,7),true,(101987/1000000)⟩, ⟨areaIndex (1,7,9),true,(105881/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(84121/500000)⟩, ⟨areaIndex (2,4,9),true,(321149/1000000)⟩, ⟨areaIndex (1,3,4),true,(180373/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 29,[10],⟨areaIndex (2,4,5),false,(678851/1000000)⟩⟩, .regular ⟨.polynomial 32,[2],⟨areaIndex (2,3,4),false,(635613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[385, 395, 11, 425, 331, 414, 7],⟨areaIndex (1,7,8),true,(26047/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[22, 387, 421, 27, 436, 15, 418],⟨areaIndex (1,2,7),true,(16091/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[383, 25, 416, 0, 106, 8, 427],⟨areaIndex (0,7,8),true,(64779/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[380, 28, 13, 417, 436, 8, 21],⟨areaIndex (0,4,7),true,(5637/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[5, 12, 405, 408, 4, 345],⟨areaIndex (3,4,7),false,(503381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,4, true⟩,[7, 393, 24, 408, 9, 22],⟨areaIndex (1,4,8),true,(81237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 396, 398, 401, 412, 18, 404],⟨areaIndex (2,8,9),true,(2703/20000)⟩⟩, .regular ⟨.polynomial 33,[4, 397],⟨areaIndex (0,4,9),true,(11397/15625)⟩⟩,
   .regular ⟨.polynomial 37,[6, 15, 412],⟨areaIndex (1,2,4),true,(50801/125000)⟩⟩, .regular ⟨.polynomial 39,[47, 3, 404],⟨areaIndex (1,3,4),true,(360749/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(360749/1000000)⟩, ⟨areaIndex (1,2,4),true,(50801/125000)⟩, ⟨areaIndex (0,4,9),true,(11397/15625)⟩,
   ⟨areaIndex (2,8,9),true,(2703/20000)⟩, ⟨areaIndex (1,4,8),true,(81237/500000)⟩, ⟨areaIndex (3,4,7),false,(503381/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(5637/25000)⟩, ⟨areaIndex (0,7,8),true,(64779/500000)⟩, ⟨areaIndex (1,2,7),true,(16091/125000)⟩,
   ⟨areaIndex (1,7,8),true,(26047/250000)⟩, ⟨areaIndex (2,3,4),false,(635613/1000000)⟩, ⟨areaIndex (2,4,5),false,(678851/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 41,[413, 3, 398],⟨areaIndex (2,4,9),true,(6423/20000)⟩⟩, .regular ⟨.polynomial 6,[440, 0, 3, 428, 387],⟨areaIndex (0,2,9),true,(27881/250000)⟩⟩,
   .regular ⟨.polynomial 45,[3, 432, 1, 343, 429, 8, 388],⟨areaIndex (0,2,7),true,(25497/250000)⟩⟩, .regular ⟨.polynomial 11,[16, 427, 414, 3, 417, 428, 394],⟨areaIndex (4,5,7),true,(44597/250000)⟩⟩,
   .regular ⟨.polynomial 25,[418, 415, 0],⟨areaIndex (2,4,5),true,(91097/250000)⟩⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (2,4,9),false,(158903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[0, 404, 9, 419, 4, 398],⟨areaIndex (0,8,9),false,(75783/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(75783/125000)⟩, ⟨areaIndex (2,4,9),false,(158903/250000)⟩, ⟨areaIndex (2,4,5),true,(91097/250000)⟩,
   ⟨areaIndex (4,5,7),true,(44597/250000)⟩, ⟨areaIndex (0,2,7),true,(25497/250000)⟩, ⟨areaIndex (0,2,9),true,(27881/250000)⟩,
   ⟨areaIndex (2,4,9),true,(6423/20000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(25497/250000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(5637/25000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),false,(75783/125000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,7),true,(16091/125000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(26047/250000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmppmStage2
