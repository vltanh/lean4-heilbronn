module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((226167/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(117717/200000)), ((117341/500000),(907/1000)), ((370533/1000000),(907/1000)), ((125449/200000),(1)), ((119863/1000000),(737189/1000000))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(803204457771/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,8),false,(351862487/500000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(84946721533/250000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (803204457771/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (351862487/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (84946721533/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 9 1 3 4 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 0 4 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 2 4 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 2 5 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 4 1 3 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 9 0 1 3 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 9 0 1 3 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 8 0 1 4 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,2,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,4,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,4,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,3,7)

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

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,2,4) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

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

def relation42 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 0 7 1 2 4 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 4 0 3 5 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,3,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 5 1 3 4 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,2,3) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,2,4,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,3,7,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (1,3,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,8,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (1,2,4,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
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
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 47, 15],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 47, 15],⟨areaIndex (0,4,8),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[64, 38, 62, 44, 8],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩, .regular ⟨.polynomial 3,[65, 36, 57, 48, 15],⟨areaIndex (1,2,5),true,(101599/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 31, 37, 34, 5],⟨areaIndex (2,3,7),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[61, 24, 55, 38, 15],⟨areaIndex (2,3,8),true,(21847/200000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 20, 54, 35, 6],⟨areaIndex (0,4,8),true,(112659/1000000)⟩⟩, .regular ⟨.polynomial 7,[66, 40, 58, 3, 11],⟨areaIndex (0,2,5),true,(9381/100000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 22, 54, 37, 6],⟨areaIndex (2,8,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 9,[6, 24, 56, 45, 17],⟨areaIndex (1,7,9),true,(103717/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 57, 32, 7, 49, 58, 19],⟨areaIndex (1,4,7),true,(29787/200000)⟩⟩, .regular ⟨.polynomial 11,[26, 72, 58, 52, 59, 50, 14],⟨areaIndex (0,4,7),true,(9821/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(9821/50000)⟩, ⟨areaIndex (1,4,7),true,(29787/200000)⟩, ⟨areaIndex (1,7,9),true,(103717/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(51063/500000)⟩, ⟨areaIndex (0,2,5),true,(9381/100000)⟩, ⟨areaIndex (0,4,8),true,(112659/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(21847/200000)⟩, ⟨areaIndex (2,3,7),true,(25661/250000)⟩, ⟨areaIndex (1,2,5),true,(101599/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(47927/500000)⟩, ⟨areaIndex (0,4,8),false,(508137/1000000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 51, 39, 53, 42, 52, 19],⟨areaIndex (4,5,7),true,(15599/100000)⟩⟩, .regular ⟨.polynomial 13,[40, 51, 38, 53, 39, 52, 20],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩,
   .regular ⟨.polynomial 14,[53, 42, 4, 48, 51, 44, 20],⟨areaIndex (3,7,9),true,(104179/1000000)⟩⟩, .regular ⟨.polynomial 15,[76, 30, 54, 63, 73, 35, 17],⟨areaIndex (0,3,7),true,(135267/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[77, 30, 66, 52, 73, 36, 24],⟨areaIndex (1,3,8),true,(50627/500000)⟩⟩, .regular ⟨.polynomial 17,[77, 30, 65, 52, 14, 33, 19],⟨areaIndex (0,7,8),true,(93129/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[71, 0, 43],⟨areaIndex (0,2,8),true,(279129/1000000)⟩⟩, .regular ⟨.polynomial 19,[69, 12, 40],⟨areaIndex (0,3,4),true,(298659/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 28, 67],⟨areaIndex (4,7,9),false,(590717/1000000)⟩⟩, .regular ⟨.polynomial 21,[14, 29, 35],⟨areaIndex (0,8,9),false,(337239/500000)⟩⟩,
   .regular ⟨.polynomial 22,[66, 61, 17],⟨areaIndex (1,2,3),true,(72161/250000)⟩⟩, .regular ⟨.polynomial 23,[62, 13, 8],⟨areaIndex (1,3,9),true,(9403/31250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(9403/31250)⟩, ⟨areaIndex (1,2,3),true,(72161/250000)⟩, ⟨areaIndex (0,8,9),false,(337239/500000)⟩,
   ⟨areaIndex (4,7,9),false,(590717/1000000)⟩, ⟨areaIndex (0,3,4),true,(298659/1000000)⟩, ⟨areaIndex (0,2,8),true,(279129/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(93129/1000000)⟩, ⟨areaIndex (1,3,8),true,(50627/500000)⟩, ⟨areaIndex (0,3,7),true,(135267/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(104179/1000000)⟩, ⟨areaIndex (5,7,8),true,(26213/200000)⟩, ⟨areaIndex (4,5,7),true,(15599/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[18, 53, 45],⟨areaIndex (2,3,4),true,(59047/200000)⟩⟩, .regular ⟨.polynomial 25,[55, 52, 12],⟨areaIndex (2,4,5),true,(34199/100000)⟩⟩,
   .regular ⟨.polynomial 26,[55, 17, 40],⟨areaIndex (2,4,9),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 27,[54, 52, 13],⟨areaIndex (2,5,8),true,(63413/200000)⟩⟩,
   .regular ⟨.polynomial 28,[47, 46, 14],⟨areaIndex (3,5,7),true,(63413/200000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(72161/250000)⟩⟩,
   .regular ⟨.polynomial 30,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 30,[64],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 31,[7],⟨areaIndex (2,4,5),false,(140953/200000)⟩⟩, .regular ⟨.polynomial 31,[7],⟨areaIndex (2,3,4),false,(65801/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[45, 55, 27, 84, 92, 73, 23],⟨areaIndex (1,7,8),true,(24819/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[13, 48, 82, 17, 97, 78, 77],⟨areaIndex (1,2,7),true,(59323/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(59323/500000)⟩, ⟨areaIndex (1,7,8),true,(24819/250000)⟩, ⟨areaIndex (2,3,4),false,(65801/100000)⟩,
   ⟨areaIndex (2,4,5),false,(140953/200000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(72161/250000)⟩, ⟨areaIndex (3,5,7),true,(63413/200000)⟩, ⟨areaIndex (2,5,8),true,(63413/200000)⟩,
   ⟨areaIndex (2,4,9),true,(144063/500000)⟩, ⟨areaIndex (2,4,5),true,(34199/100000)⟩, ⟨areaIndex (2,3,4),true,(59047/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[43, 31, 75, 0, 95, 28, 87],⟨areaIndex (0,5,7),true,(124907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[44, 32, 76, 1, 94, 18, 87],⟨areaIndex (0,7,8),true,(58971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[43, 63, 3, 2, 14, 70, 55],⟨areaIndex (3,7,9),true,(60237/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[42, 0, 29, 78, 99, 19, 87],⟨areaIndex (0,4,7),true,(26481/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[6, 61, 69, 34, 47, 46],⟨areaIndex (1,2,8),false,(13093/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 12, 68, 36, 103, 102, 100],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[11, 13, 69, 37, 12, 82],⟨areaIndex (1,5,7),true,(32609/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 62, 15, 37, 105, 104, 102],⟨areaIndex (0,1,8),true,(60177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 31, 71, 74, 19, 77],⟨areaIndex (2,3,7),true,(65269/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 32, 72, 75, 11, 13],⟨areaIndex (3,4,7),false,(524729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 33, 73, 76, 15, 69],⟨areaIndex (3,5,7),false,(131071/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 63, 65, 68, 98, 96, 10],⟨areaIndex (0,5,8),true,(6581/50000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(6581/50000)⟩, ⟨areaIndex (3,5,7),false,(131071/200000)⟩, ⟨areaIndex (3,4,7),false,(524729/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(65269/500000)⟩, ⟨areaIndex (0,1,8),true,(60177/500000)⟩, ⟨areaIndex (1,5,7),true,(32609/200000)⟩,
   ⟨areaIndex (0,1,7),true,(101023/1000000)⟩, ⟨areaIndex (1,2,8),false,(13093/20000)⟩, ⟨areaIndex (0,4,7),true,(26481/125000)⟩,
   ⟨areaIndex (3,7,9),true,(60237/500000)⟩, ⟨areaIndex (0,7,8),true,(58971/500000)⟩, ⟨areaIndex (0,5,7),true,(124907/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 64, 66, 69, 80, 21, 72],⟨areaIndex (2,8,9),true,(127583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 35, 67, 68, 82, 4],⟨areaIndex (2,3,8),true,(7313/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[29, 63, 64, 66, 39, 86],⟨areaIndex (1,4,8),true,(33177/250000)⟩⟩, .regular ⟨.polynomial 32,[13, 67],⟨areaIndex (0,4,9),true,(22431/31250)⟩⟩,
   .regular ⟨.polynomial 33,[17, 68],⟨areaIndex (1,4,9),true,(349563/500000)⟩⟩, .regular ⟨.polynomial 34,[106, 13, 83],⟨areaIndex (0,2,4),true,(49731/125000)⟩⟩,
   .regular ⟨.polynomial 35,[104, 6, 73],⟨areaIndex (0,3,5),true,(15881/50000)⟩⟩, .regular ⟨.polynomial 0,[63, 15, 102],⟨areaIndex (4,7,9),false,(575289/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 45, 86],⟨areaIndex (1,2,4),true,(360581/1000000)⟩⟩, .regular ⟨.polynomial 37,[21, 22, 82],⟨areaIndex (1,2,8),true,(155461/500000)⟩⟩,
   .regular ⟨.polynomial 38,[41, 7, 79],⟨areaIndex (1,3,4),true,(163481/500000)⟩⟩, .regular ⟨.polynomial 39,[9, 88, 80],⟨areaIndex (2,3,4),true,(9469/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(9469/31250)⟩, ⟨areaIndex (1,3,4),true,(163481/500000)⟩, ⟨areaIndex (1,2,8),true,(155461/500000)⟩,
   ⟨areaIndex (1,2,4),true,(360581/1000000)⟩, ⟨areaIndex (4,7,9),false,(575289/1000000)⟩, ⟨areaIndex (0,3,5),true,(15881/50000)⟩,
   ⟨areaIndex (0,2,4),true,(49731/125000)⟩, ⟨areaIndex (1,4,9),true,(349563/500000)⟩, ⟨areaIndex (0,4,9),true,(22431/31250)⟩,
   ⟨areaIndex (1,4,8),true,(33177/250000)⟩, ⟨areaIndex (2,3,8),true,(7313/62500)⟩, ⟨areaIndex (2,8,9),true,(127583/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[89, 11, 74],⟨areaIndex (2,4,9),true,(313583/1000000)⟩⟩, .regular ⟨.polynomial 2,[123, 8, 121, 103, 67],⟨areaIndex (0,1,9),true,(24117/250000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 89, 95, 92, 29],⟨areaIndex (2,3,7),true,(32891/250000)⟩⟩, .regular ⟨.polynomial 41,[96, 81, 0, 82, 16],⟨areaIndex (2,3,8),true,(117153/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[24, 78, 12, 80, 8],⟨areaIndex (0,4,8),true,(150283/1000000)⟩⟩, .regular ⟨.polynomial 43,[49, 80, 112, 87, 64],⟨areaIndex (3,7,9),true,(125333/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 81, 113, 13, 74],⟨areaIndex (1,7,9),true,(104453/1000000)⟩⟩, .regular ⟨.polynomial 44,[10, 114, 6, 25, 109, 27, 69],⟨areaIndex (0,2,7),true,(1899/20000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 115, 90, 6, 107, 16, 77],⟨areaIndex (1,4,7),true,(15763/100000)⟩⟩, .regular ⟨.polynomial 12,[43, 108, 96, 10, 99, 109, 76],⟨areaIndex (4,5,7),true,(170859/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[97, 53, 95, 110, 42, 109, 77],⟨areaIndex (5,7,8),true,(17159/125000)⟩⟩, .regular ⟨.polynomial 45,[16, 100, 90, 17, 121, 45, 37],⟨areaIndex (0,5,8),true,(9341/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(9341/62500)⟩, ⟨areaIndex (5,7,8),true,(17159/125000)⟩, ⟨areaIndex (4,5,7),true,(170859/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(15763/100000)⟩, ⟨areaIndex (0,2,7),true,(1899/20000)⟩, ⟨areaIndex (1,7,9),true,(104453/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(125333/1000000)⟩, ⟨areaIndex (0,4,8),true,(150283/1000000)⟩, ⟨areaIndex (2,3,8),true,(117153/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(32891/250000)⟩, ⟨areaIndex (0,1,9),true,(24117/250000)⟩, ⟨areaIndex (2,4,9),true,(313583/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[133, 87, 111, 20, 30, 92, 74],⟨areaIndex (0,3,7),true,(5543/40000)⟩⟩, .regular ⟨.polynomial 16,[134, 87, 123, 20, 29, 93, 81],⟨areaIndex (1,3,8),true,(52343/500000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 36, 99],⟨areaIndex (0,2,8),true,(76473/250000)⟩⟩, .regular ⟨.polynomial 19,[125, 10, 96],⟨areaIndex (0,3,4),true,(336283/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[126, 4, 95],⟨areaIndex (0,3,5),true,(10483/31250)⟩⟩, .regular ⟨.polynomial 21,[12, 85, 91],⟨areaIndex (0,8,9),false,(318427/500000)⟩⟩,
   .regular ⟨.polynomial 22,[42, 117, 15],⟨areaIndex (1,2,3),true,(34321/100000)⟩⟩, .regular ⟨.polynomial 23,[118, 12, 13],⟨areaIndex (1,3,9),true,(161393/500000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 109, 101],⟨areaIndex (2,3,4),true,(303153/1000000)⟩⟩, .regular ⟨.polynomial 25,[111, 108, 11],⟨areaIndex (2,4,5),true,(356859/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[109, 107, 11],⟨areaIndex (2,5,8),true,(40409/125000)⟩⟩, .regular ⟨.polynomial 28,[102, 101, 12],⟨areaIndex (3,5,7),true,(40409/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(40409/125000)⟩, ⟨areaIndex (2,5,8),true,(40409/125000)⟩, ⟨areaIndex (2,4,5),true,(356859/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(303153/1000000)⟩, ⟨areaIndex (1,3,9),true,(161393/500000)⟩, ⟨areaIndex (1,2,3),true,(34321/100000)⟩,
   ⟨areaIndex (0,8,9),false,(318427/500000)⟩, ⟨areaIndex (0,3,5),true,(10483/31250)⟩, ⟨areaIndex (0,3,4),true,(336283/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(76473/250000)⟩, ⟨areaIndex (1,3,8),true,(52343/500000)⟩, ⟨areaIndex (0,3,7),true,(5543/40000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[5],⟨areaIndex (1,2,5),true,(34321/100000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,4,5),false,(696847/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(643141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[97, 106, 15, 137, 45, 126, 44],⟨areaIndex (1,7,8),true,(101249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[10, 101, 135, 50, 150, 30, 130],⟨areaIndex (1,2,7),true,(124823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[96, 26, 128, 0, 45, 14, 139],⟨areaIndex (0,7,8),true,(63357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[49, 115, 2, 1, 10, 122, 107],⟨areaIndex (3,7,9),true,(125643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[94, 0, 24, 130, 151, 15, 39],⟨areaIndex (0,4,7),true,(27597/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[61, 8, 119, 29, 7, 132],⟨areaIndex (1,5,7),true,(184469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[62, 112, 10, 29, 155, 154, 152],⟨areaIndex (0,1,8),true,(12089/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 24, 121, 124, 13, 127],⟨areaIndex (2,3,7),true,(66539/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 25, 122, 125, 8, 63],⟨areaIndex (3,4,7),false,(102463/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(102463/200000)⟩, ⟨areaIndex (2,3,7),true,(66539/500000)⟩, ⟨areaIndex (0,1,8),true,(12089/100000)⟩,
   ⟨areaIndex (1,5,7),true,(184469/1000000)⟩, ⟨areaIndex (0,4,7),true,(27597/125000)⟩, ⟨areaIndex (3,7,9),true,(125643/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(63357/500000)⟩, ⟨areaIndex (1,2,7),true,(124823/1000000)⟩, ⟨areaIndex (1,7,8),true,(101249/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(643141/1000000)⟩, ⟨areaIndex (2,4,5),false,(696847/1000000)⟩, ⟨areaIndex (1,2,5),true,(34321/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 26, 123, 126, 65, 119],⟨areaIndex (3,5,7),false,(40781/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 113, 115, 118, 129, 36, 121],⟨areaIndex (2,8,9),true,(66521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 27, 116, 117, 131, 3],⟨areaIndex (2,3,8),true,(117883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[43, 112, 113, 115, 30, 46],⟨areaIndex (1,4,8),true,(138501/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 116],⟨areaIndex (0,4,9),true,(181641/250000)⟩⟩, .regular ⟨.polynomial 33,[13, 117],⟨areaIndex (1,4,9),true,(701099/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[34, 10, 132],⟨areaIndex (0,2,4),true,(204363/500000)⟩⟩, .regular ⟨.polynomial 0,[111, 11, 150],⟨areaIndex (4,7,9),false,(566361/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 35, 134],⟨areaIndex (1,2,4),true,(375453/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 17, 130],⟨areaIndex (1,2,8),true,(9971/31250)⟩⟩,
   .regular ⟨.polynomial 38,[32, 6, 127],⟨areaIndex (1,3,4),true,(336187/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 136, 128],⟨areaIndex (2,3,4),true,(303883/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(303883/1000000)⟩, ⟨areaIndex (1,3,4),true,(336187/1000000)⟩, ⟨areaIndex (1,2,8),true,(9971/31250)⟩,
   ⟨areaIndex (1,2,4),true,(375453/1000000)⟩, ⟨areaIndex (4,7,9),false,(566361/1000000)⟩, ⟨areaIndex (0,2,4),true,(204363/500000)⟩,
   ⟨areaIndex (1,4,9),true,(701099/1000000)⟩, ⟨areaIndex (0,4,9),true,(181641/250000)⟩, ⟨areaIndex (1,4,8),true,(138501/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(117883/1000000)⟩, ⟨areaIndex (2,8,9),true,(66521/500000)⟩, ⟨areaIndex (3,5,7),false,(40781/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 40,[137, 10, 122],⟨areaIndex (2,4,9),true,(159521/500000)⟩⟩, .regular ⟨.polynomial 2,[171, 7, 169, 151, 115],⟨areaIndex (0,1,9),true,(19341/200000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 137, 143, 140, 24],⟨areaIndex (2,3,7),true,(5327/40000)⟩⟩, .regular ⟨.polynomial 41,[144, 129, 0, 130, 14],⟨areaIndex (2,3,8),true,(14737/125000)⟩⟩,
   .regular ⟨.polynomial 42,[20, 126, 11, 128, 8],⟨areaIndex (0,4,8),true,(155559/1000000)⟩⟩, .regular ⟨.polynomial 43,[40, 128, 160, 135, 112],⟨areaIndex (3,7,9),true,(127149/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 129, 161, 12, 122],⟨areaIndex (1,7,9),true,(3273/31250)⟩⟩, .regular ⟨.polynomial 44,[10, 162, 6, 73, 157, 23, 117],⟨areaIndex (0,2,7),true,(49021/500000)⟩⟩,
   .regular ⟨.polynomial 12,[34, 155, 143, 9, 146, 156, 123],⟨areaIndex (4,5,7),true,(174087/1000000)⟩⟩, .regular ⟨.polynomial 13,[144, 43, 142, 157, 34, 156, 124],⟨areaIndex (5,7,8),true,(34641/250000)⟩⟩,
   .regular ⟨.polynomial 45,[41, 147, 137, 15, 168, 36, 31],⟨areaIndex (0,5,8),true,(159213/1000000)⟩⟩, .regular ⟨.polynomial 47,[12, 146, 141, 34, 158, 37, 88],⟨areaIndex (1,4,7),true,(44159/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(44159/250000)⟩, ⟨areaIndex (0,5,8),true,(159213/1000000)⟩, ⟨areaIndex (5,7,8),true,(34641/250000)⟩,
   ⟨areaIndex (4,5,7),true,(174087/1000000)⟩, ⟨areaIndex (0,2,7),true,(49021/500000)⟩, ⟨areaIndex (1,7,9),true,(3273/31250)⟩,
   ⟨areaIndex (3,7,9),true,(127149/1000000)⟩, ⟨areaIndex (0,4,8),true,(155559/1000000)⟩, ⟨areaIndex (2,3,8),true,(14737/125000)⟩,
   ⟨areaIndex (2,3,7),true,(5327/40000)⟩, ⟨areaIndex (0,1,9),true,(19341/200000)⟩, ⟨areaIndex (2,4,9),true,(159521/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 15,[181, 135, 159, 19, 78, 140, 122],⟨areaIndex (0,3,7),true,(139487/1000000)⟩⟩, .regular ⟨.polynomial 16,[182, 135, 171, 19, 27, 141, 129],⟨areaIndex (1,3,8),true,(104951/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 32, 147],⟨areaIndex (0,2,8),true,(79439/250000)⟩⟩, .regular ⟨.polynomial 19,[173, 10, 144],⟨areaIndex (0,3,4),true,(341559/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[174, 5, 143],⟨areaIndex (0,3,5),true,(345213/1000000)⟩⟩, .regular ⟨.polynomial 21,[12, 133, 139],⟨areaIndex (0,8,9),false,(315789/500000)⟩⟩,
   .regular ⟨.polynomial 22,[37, 165, 15],⟨areaIndex (1,2,3),true,(175499/500000)⟩⟩, .regular ⟨.polynomial 24,[15, 156, 148],⟨areaIndex (2,3,4),true,(37987/125000)⟩⟩,
   .regular ⟨.polynomial 25,[158, 155, 11],⟨areaIndex (2,4,5),true,(360087/1000000)⟩⟩, .regular ⟨.polynomial 27,[156, 154, 11],⟨areaIndex (2,5,8),true,(81141/250000)⟩⟩,
   .regular ⟨.polynomial 28,[149, 148, 12],⟨areaIndex (3,5,7),true,(81141/250000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (1,2,5),true,(175499/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(175499/500000)⟩, ⟨areaIndex (3,5,7),true,(81141/250000)⟩, ⟨areaIndex (2,5,8),true,(81141/250000)⟩,
   ⟨areaIndex (2,4,5),true,(360087/1000000)⟩, ⟨areaIndex (2,3,4),true,(37987/125000)⟩, ⟨areaIndex (1,2,3),true,(175499/500000)⟩,
   ⟨areaIndex (0,8,9),false,(315789/500000)⟩, ⟨areaIndex (0,3,5),true,(345213/1000000)⟩, ⟨areaIndex (0,3,4),true,(341559/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(79439/250000)⟩, ⟨areaIndex (1,3,8),true,(104951/1000000)⟩, ⟨areaIndex (0,3,7),true,(139487/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 31,[4],⟨areaIndex (2,4,5),false,(87013/125000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(639913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[144, 153, 15, 184, 92, 173, 41],⟨areaIndex (1,7,8),true,(12939/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 148, 182, 45, 197, 29, 177],⟨areaIndex (1,2,7),true,(126289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[143, 25, 175, 0, 42, 13, 186],⟨areaIndex (0,7,8),true,(12847/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[140, 23, 22, 176, 197, 13, 36],⟨areaIndex (0,4,7),true,(222813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[107, 7, 165, 27, 6, 178],⟨areaIndex (1,5,7),true,(37549/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[108, 158, 9, 27, 201, 200, 198],⟨areaIndex (0,1,8),true,(121001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 23, 167, 170, 12, 173],⟨areaIndex (2,3,7),true,(133319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 24, 168, 171, 7, 109],⟨areaIndex (3,4,7),false,(50981/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 25, 169, 172, 111, 165],⟨areaIndex (3,5,7),false,(10191/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 159, 161, 164, 175, 34, 167],⟨areaIndex (2,8,9),true,(67117/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(67117/500000)⟩, ⟨areaIndex (3,5,7),false,(10191/15625)⟩, ⟨areaIndex (3,4,7),false,(50981/100000)⟩,
   ⟨areaIndex (2,3,7),true,(133319/1000000)⟩, ⟨areaIndex (0,1,8),true,(121001/1000000)⟩, ⟨areaIndex (1,5,7),true,(37549/200000)⟩,
   ⟨areaIndex (0,4,7),true,(222813/1000000)⟩, ⟨areaIndex (0,7,8),true,(12847/100000)⟩, ⟨areaIndex (1,2,7),true,(126289/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(12939/125000)⟩, ⟨areaIndex (2,3,4),false,(639913/1000000)⟩, ⟨areaIndex (2,4,5),false,(87013/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 26, 162, 163, 177, 3],⟨areaIndex (2,3,8),true,(58983/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[41, 158, 159, 161, 25, 43],⟨areaIndex (1,4,8),true,(144129/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 162],⟨areaIndex (0,4,9),true,(2276/3125)⟩⟩, .regular ⟨.polynomial 33,[12, 163],⟨areaIndex (1,4,9),true,(351681/500000)⟩⟩,
   .regular ⟨.polynomial 34,[32, 10, 178],⟨areaIndex (0,2,4),true,(82771/200000)⟩⟩, .regular ⟨.polynomial 0,[157, 11, 196],⟨areaIndex (4,7,9),false,(141081/250000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 30, 180],⟨areaIndex (1,2,4),true,(15837/40000)⟩⟩, .regular ⟨.polynomial 37,[15, 16, 176],⟨areaIndex (1,2,8),true,(322801/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[30, 6, 173],⟨areaIndex (1,3,4),true,(1069/3125)⟩⟩, .regular ⟨.polynomial 39,[8, 182, 174],⟨areaIndex (2,3,4),true,(151983/500000)⟩⟩,
   .regular ⟨.polynomial 40,[183, 10, 168],⟨areaIndex (2,4,9),true,(160117/500000)⟩⟩, .regular ⟨.polynomial 2,[217, 7, 215, 197, 161],⟨areaIndex (0,1,9),true,(6061/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(6061/62500)⟩, ⟨areaIndex (2,4,9),true,(160117/500000)⟩, ⟨areaIndex (2,3,4),true,(151983/500000)⟩,
   ⟨areaIndex (1,3,4),true,(1069/3125)⟩, ⟨areaIndex (1,2,8),true,(322801/1000000)⟩, ⟨areaIndex (1,2,4),true,(15837/40000)⟩,
   ⟨areaIndex (4,7,9),false,(141081/250000)⟩, ⟨areaIndex (0,2,4),true,(82771/200000)⟩, ⟨areaIndex (1,4,9),true,(351681/500000)⟩,
   ⟨areaIndex (0,4,9),true,(2276/3125)⟩, ⟨areaIndex (1,4,8),true,(144129/1000000)⟩, ⟨areaIndex (2,3,8),true,(58983/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 4,[2, 183, 189, 186, 23],⟨areaIndex (2,3,7),true,(8333/62500)⟩⟩, .regular ⟨.polynomial 41,[190, 175, 0, 176, 14],⟨areaIndex (2,3,8),true,(117967/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[20, 172, 11, 174, 8],⟨areaIndex (0,4,8),true,(31349/200000)⟩⟩, .regular ⟨.polynomial 43,[38, 174, 206, 181, 158],⟨areaIndex (3,7,9),true,(2553/20000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 175, 207, 12, 168],⟨areaIndex (1,7,9),true,(52531/500000)⟩⟩, .regular ⟨.polynomial 44,[10, 208, 6, 119, 203, 23, 163],⟨areaIndex (0,2,7),true,(100517/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[33, 201, 189, 9, 192, 202, 169],⟨areaIndex (4,5,7),true,(17531/100000)⟩⟩, .regular ⟨.polynomial 13,[190, 41, 188, 203, 33, 202, 170],⟨areaIndex (5,7,8),true,(138773/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[39, 193, 183, 15, 214, 35, 30],⟨areaIndex (0,5,8),true,(162649/1000000)⟩⟩, .regular ⟨.polynomial 47,[12, 192, 187, 33, 204, 36, 134],⟨areaIndex (1,4,7),true,(89983/500000)⟩⟩,
   .regular ⟨.polynomial 15,[227, 181, 205, 19, 124, 186, 168],⟨areaIndex (0,3,7),true,(13967/100000)⟩⟩, .regular ⟨.polynomial 16,[228, 181, 217, 19, 27, 187, 175],⟨areaIndex (1,3,8),true,(105201/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(105201/1000000)⟩, ⟨areaIndex (0,3,7),true,(13967/100000)⟩, ⟨areaIndex (1,4,7),true,(89983/500000)⟩,
   ⟨areaIndex (0,5,8),true,(162649/1000000)⟩, ⟨areaIndex (5,7,8),true,(138773/1000000)⟩, ⟨areaIndex (4,5,7),true,(17531/100000)⟩,
   ⟨areaIndex (0,2,7),true,(100517/1000000)⟩, ⟨areaIndex (1,7,9),true,(52531/500000)⟩, ⟨areaIndex (3,7,9),true,(2553/20000)⟩,
   ⟨areaIndex (0,4,8),true,(31349/200000)⟩, ⟨areaIndex (2,3,8),true,(117967/1000000)⟩, ⟨areaIndex (2,3,7),true,(8333/62500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 18,[6, 31, 193],⟨areaIndex (0,2,8),true,(321987/1000000)⟩⟩, .regular ⟨.polynomial 19,[219, 10, 190],⟨areaIndex (0,3,4),true,(68549/200000)⟩⟩,
   .regular ⟨.polynomial 46,[220, 5, 189],⟨areaIndex (0,3,5),true,(348649/1000000)⟩⟩, .regular ⟨.polynomial 21,[12, 179, 185],⟨areaIndex (0,8,9),false,(78799/125000)⟩⟩,
   .regular ⟨.polynomial 22,[36, 211, 15],⟨areaIndex (1,2,3),true,(352617/1000000)⟩⟩, .regular ⟨.polynomial 24,[15, 202, 194],⟨areaIndex (2,3,4),true,(303967/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[204, 201, 11],⟨areaIndex (2,4,5),true,(36131/100000)⟩⟩, .regular ⟨.polynomial 27,[202, 200, 11],⟨areaIndex (2,5,8),true,(324773/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[195, 194, 12],⟨areaIndex (3,5,7),true,(324773/1000000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (1,2,5),true,(352617/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (2,4,5),false,(696033/1000000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(63869/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(63869/100000)⟩, ⟨areaIndex (2,4,5),false,(696033/1000000)⟩, ⟨areaIndex (1,2,5),true,(352617/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(324773/1000000)⟩, ⟨areaIndex (2,5,8),true,(324773/1000000)⟩, ⟨areaIndex (2,4,5),true,(36131/100000)⟩,
   ⟨areaIndex (2,3,4),true,(303967/1000000)⟩, ⟨areaIndex (1,2,3),true,(352617/1000000)⟩, ⟨areaIndex (0,8,9),false,(78799/125000)⟩,
   ⟨areaIndex (0,3,5),true,(348649/1000000)⟩, ⟨areaIndex (0,3,4),true,(68549/200000)⟩, ⟨areaIndex (0,2,8),true,(321987/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[190, 199, 15, 230, 138, 219, 41],⟨areaIndex (1,7,8),true,(103859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 194, 228, 44, 243, 29, 223],⟨areaIndex (1,2,7),true,(126901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[189, 25, 221, 0, 42, 13, 232],⟨areaIndex (0,7,8),true,(16133/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[186, 23, 22, 222, 243, 13, 36],⟨areaIndex (0,4,7),true,(223331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[153, 7, 211, 27, 6, 224],⟨areaIndex (1,5,7),true,(37681/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[154, 204, 9, 27, 247, 246, 244],⟨areaIndex (0,1,8),true,(121019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 23, 213, 216, 12, 219],⟨areaIndex (2,3,7),true,(66671/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 24, 214, 217, 7, 155],⟨areaIndex (3,4,7),false,(5089/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 25, 215, 218, 157, 211],⟨areaIndex (3,5,7),false,(326099/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 205, 207, 210, 221, 34, 213],⟨areaIndex (2,8,9),true,(67263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 26, 208, 209, 223, 3],⟨areaIndex (2,3,8),true,(58987/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[41, 204, 205, 207, 25, 43],⟨areaIndex (1,4,8),true,(145571/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(145571/1000000)⟩, ⟨areaIndex (2,3,8),true,(58987/500000)⟩, ⟨areaIndex (2,8,9),true,(67263/500000)⟩,
   ⟨areaIndex (3,5,7),false,(326099/500000)⟩, ⟨areaIndex (3,4,7),false,(5089/10000)⟩, ⟨areaIndex (2,3,7),true,(66671/500000)⟩,
   ⟨areaIndex (0,1,8),true,(121019/1000000)⟩, ⟨areaIndex (1,5,7),true,(37681/200000)⟩, ⟨areaIndex (0,4,7),true,(223331/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(16133/125000)⟩, ⟨areaIndex (1,2,7),true,(126901/1000000)⟩, ⟨areaIndex (1,7,8),true,(103859/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 32,[9, 208],⟨areaIndex (0,4,9),true,(364457/500000)⟩⟩, .regular ⟨.polynomial 33,[12, 209],⟨areaIndex (1,4,9),true,(703709/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[32, 10, 224],⟨areaIndex (0,2,4),true,(26053/62500)⟩⟩, .regular ⟨.polynomial 0,[203, 11, 242],⟨areaIndex (4,7,9),false,(281903/500000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 30, 226],⟨areaIndex (1,2,4),true,(399867/1000000)⟩⟩, .regular ⟨.polynomial 37,[15, 16, 222],⟨areaIndex (1,2,8),true,(4047/12500)⟩⟩,
   .regular ⟨.polynomial 38,[30, 6, 219],⟨areaIndex (1,3,4),true,(85943/250000)⟩⟩, .regular ⟨.polynomial 39,[8, 228, 220],⟨areaIndex (2,3,4),true,(151987/500000)⟩⟩,
   .regular ⟨.polynomial 40,[229, 10, 214],⟨areaIndex (2,4,9),true,(160263/500000)⟩⟩, .regular ⟨.polynomial 2,[263, 7, 261, 243, 207],⟨areaIndex (0,1,9),true,(48509/500000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 229, 235, 232, 23],⟨areaIndex (2,3,7),true,(133343/1000000)⟩⟩, .regular ⟨.polynomial 42,[19, 217, 10, 219, 7],⟨areaIndex (0,4,8),true,(157073/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(157073/1000000)⟩, ⟨areaIndex (2,3,7),true,(133343/1000000)⟩, ⟨areaIndex (0,1,9),true,(48509/500000)⟩,
   ⟨areaIndex (2,4,9),true,(160263/500000)⟩, ⟨areaIndex (2,3,4),true,(151987/500000)⟩, ⟨areaIndex (1,3,4),true,(85943/250000)⟩,
   ⟨areaIndex (1,2,8),true,(4047/12500)⟩, ⟨areaIndex (1,2,4),true,(399867/1000000)⟩, ⟨areaIndex (4,7,9),false,(281903/500000)⟩,
   ⟨areaIndex (0,2,4),true,(26053/62500)⟩, ⟨areaIndex (1,4,9),true,(703709/1000000)⟩, ⟨areaIndex (0,4,9),true,(364457/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 43,[37, 219, 251, 226, 203],⟨areaIndex (3,7,9),true,(511/4000)⟩⟩, .regular ⟨.polynomial 9,[3, 220, 252, 11, 213],⟨areaIndex (1,7,9),true,(105111/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 253, 5, 164, 248, 22, 208],⟨areaIndex (0,2,7),true,(50507/500000)⟩⟩, .regular ⟨.polynomial 12,[32, 246, 234, 8, 237, 247, 214],⟨areaIndex (4,5,7),true,(1757/10000)⟩⟩,
   .regular ⟨.polynomial 13,[235, 40, 233, 248, 32, 247, 215],⟨areaIndex (5,7,8),true,(69417/500000)⟩⟩, .regular ⟨.polynomial 45,[38, 238, 228, 14, 259, 34, 29],⟨areaIndex (0,5,8),true,(82037/500000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 237, 232, 32, 249, 35, 179],⟨areaIndex (1,4,7),true,(180763/1000000)⟩⟩, .regular ⟨.polynomial 15,[272, 226, 250, 18, 169, 231, 213],⟨areaIndex (0,3,7),true,(34933/250000)⟩⟩,
   .regular ⟨.polynomial 16,[273, 226, 262, 18, 26, 232, 220],⟨areaIndex (1,3,8),true,(2631/25000)⟩⟩, .regular ⟨.polynomial 18,[6, 30, 238],⟨areaIndex (0,2,8),true,(161539/500000)⟩⟩,
   .regular ⟨.polynomial 19,[264, 10, 235],⟨areaIndex (0,3,4),true,(343073/1000000)⟩⟩, .regular ⟨.polynomial 46,[265, 5, 234],⟨areaIndex (0,3,5),true,(175037/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(175037/500000)⟩, ⟨areaIndex (0,3,4),true,(343073/1000000)⟩, ⟨areaIndex (0,2,8),true,(161539/500000)⟩,
   ⟨areaIndex (1,3,8),true,(2631/25000)⟩, ⟨areaIndex (0,3,7),true,(34933/250000)⟩, ⟨areaIndex (1,4,7),true,(180763/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(82037/500000)⟩, ⟨areaIndex (5,7,8),true,(69417/500000)⟩, ⟨areaIndex (4,5,7),true,(1757/10000)⟩,
   ⟨areaIndex (0,2,7),true,(50507/500000)⟩, ⟨areaIndex (1,7,9),true,(105111/1000000)⟩, ⟨areaIndex (3,7,9),true,(511/4000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[12, 224, 230],⟨areaIndex (0,8,9),false,(39379/62500)⟩⟩, .regular ⟨.polynomial 22,[35, 256, 14],⟨areaIndex (1,2,3),true,(88311/250000)⟩⟩,
   .regular ⟨.polynomial 25,[248, 245, 10],⟨areaIndex (2,4,5),true,(3617/10000)⟩⟩, .regular ⟨.polynomial 27,[246, 244, 10],⟨areaIndex (2,5,8),true,(162417/500000)⟩⟩,
   .regular ⟨.polynomial 28,[239, 238, 11],⟨areaIndex (3,5,7),true,(162417/500000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(88311/250000)⟩⟩,
   .regular ⟨.polynomial 31,[22],⟨areaIndex (2,4,5),false,(348013/500000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(6383/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[234, 243, 14, 274, 182, 263, 39],⟨areaIndex (1,7,8),true,(12991/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[8, 238, 272, 42, 287, 27, 267],⟨areaIndex (1,2,7),true,(127061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[233, 23, 265, 0, 40, 12, 276],⟨areaIndex (0,7,8),true,(25843/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[230, 22, 21, 266, 287, 12, 34],⟨areaIndex (0,4,7),true,(8939/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(8939/40000)⟩, ⟨areaIndex (0,7,8),true,(25843/200000)⟩, ⟨areaIndex (1,2,7),true,(127061/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(12991/125000)⟩, ⟨areaIndex (2,3,4),false,(6383/10000)⟩, ⟨areaIndex (2,4,5),false,(348013/500000)⟩,
   ⟨areaIndex (1,2,5),true,(88311/250000)⟩, ⟨areaIndex (3,5,7),true,(162417/500000)⟩, ⟨areaIndex (2,5,8),true,(162417/500000)⟩,
   ⟨areaIndex (2,4,5),true,(3617/10000)⟩, ⟨areaIndex (1,2,3),true,(88311/250000)⟩, ⟨areaIndex (0,8,9),false,(39379/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[197, 7, 255, 25, 6, 268],⟨areaIndex (1,5,7),true,(94327/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[198, 248, 9, 38, 291, 290, 288],⟨areaIndex (0,1,8),true,(4841/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 22, 257, 260, 30, 263],⟨areaIndex (2,3,7),true,(4167/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 23, 258, 261, 7, 199],⟨areaIndex (3,4,7),false,(508613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 24, 259, 262, 201, 255],⟨areaIndex (3,5,7),false,(130439/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 249, 251, 254, 265, 32, 257],⟨areaIndex (2,8,9),true,(134603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 25, 252, 253, 267, 3],⟨areaIndex (2,3,8),true,(4719/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[39, 248, 249, 251, 24, 41],⟨areaIndex (1,4,8),true,(145893/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 252],⟨areaIndex (0,4,9),true,(145813/200000)⟩⟩, .regular ⟨.polynomial 33,[12, 253],⟨areaIndex (1,4,9),true,(351889/500000)⟩⟩,
   .regular ⟨.polynomial 34,[31, 10, 268],⟨areaIndex (0,2,4),true,(417489/1000000)⟩⟩, .regular ⟨.polynomial 0,[247, 11, 286],⟨areaIndex (4,7,9),false,(281831/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(281831/500000)⟩, ⟨areaIndex (0,2,4),true,(417489/1000000)⟩, ⟨areaIndex (1,4,9),true,(351889/500000)⟩,
   ⟨areaIndex (0,4,9),true,(145813/200000)⟩, ⟨areaIndex (1,4,8),true,(145893/1000000)⟩, ⟨areaIndex (2,3,8),true,(4719/40000)⟩,
   ⟨areaIndex (2,8,9),true,(134603/1000000)⟩, ⟨areaIndex (3,5,7),false,(130439/200000)⟩, ⟨areaIndex (3,4,7),false,(508613/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(4167/31250)⟩, ⟨areaIndex (0,1,8),true,(4841/40000)⟩, ⟨areaIndex (1,5,7),true,(94327/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 36,[14, 29, 270],⟨areaIndex (1,2,4),true,(50103/125000)⟩⟩, .regular ⟨.polynomial 37,[15, 16, 266],⟨areaIndex (1,2,8),true,(323989/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[29, 6, 263],⟨areaIndex (1,3,4),true,(344133/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 272, 264],⟨areaIndex (2,3,4),true,(12159/40000)⟩⟩,
   .regular ⟨.polynomial 40,[273, 10, 258],⟨areaIndex (2,4,9),true,(320603/1000000)⟩⟩, .regular ⟨.polynomial 2,[307, 7, 305, 287, 251],⟨areaIndex (0,1,9),true,(48513/500000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 273, 279, 276, 23],⟨areaIndex (2,3,7),true,(26669/200000)⟩⟩, .regular ⟨.polynomial 42,[19, 261, 10, 263, 7],⟨areaIndex (0,4,8),true,(157161/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[36, 263, 295, 270, 247],⟨areaIndex (3,7,9),true,(15973/125000)⟩⟩, .regular ⟨.polynomial 9,[3, 264, 296, 11, 257],⟨areaIndex (1,7,9),true,(105121/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 297, 5, 208, 292, 22, 252],⟨areaIndex (0,2,7),true,(101137/1000000)⟩⟩, .regular ⟨.polynomial 12,[32, 290, 278, 8, 281, 291, 258],⟨areaIndex (4,5,7),true,(175801/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(175801/1000000)⟩, ⟨areaIndex (0,2,7),true,(101137/1000000)⟩, ⟨areaIndex (1,7,9),true,(105121/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(15973/125000)⟩, ⟨areaIndex (0,4,8),true,(157161/1000000)⟩, ⟨areaIndex (2,3,7),true,(26669/200000)⟩,
   ⟨areaIndex (0,1,9),true,(48513/500000)⟩, ⟨areaIndex (2,4,9),true,(320603/1000000)⟩, ⟨areaIndex (2,3,4),true,(12159/40000)⟩,
   ⟨areaIndex (1,3,4),true,(344133/1000000)⟩, ⟨areaIndex (1,2,8),true,(323989/1000000)⟩, ⟨areaIndex (1,2,4),true,(50103/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 13,[279, 39, 277, 292, 32, 291, 259],⟨areaIndex (5,7,8),true,(4339/31250)⟩⟩, .regular ⟨.polynomial 45,[37, 282, 272, 14, 303, 34, 29],⟨areaIndex (0,5,8),true,(164533/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 281, 276, 32, 293, 35, 223],⟨areaIndex (1,4,7),true,(181033/1000000)⟩⟩, .regular ⟨.polynomial 15,[316, 270, 294, 18, 213, 275, 257],⟨areaIndex (0,3,7),true,(34937/250000)⟩⟩,
   .regular ⟨.polynomial 16,[317, 270, 306, 18, 26, 276, 264],⟨areaIndex (1,3,8),true,(3289/31250)⟩⟩, .regular ⟨.polynomial 18,[6, 30, 282],⟨areaIndex (0,2,8),true,(40419/125000)⟩⟩,
   .regular ⟨.polynomial 19,[308, 10, 279],⟨areaIndex (0,3,4),true,(343161/1000000)⟩⟩, .regular ⟨.polynomial 46,[309, 5, 278],⟨areaIndex (0,3,5),true,(350533/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 268, 274],⟨areaIndex (0,8,9),false,(78747/125000)⟩⟩, .regular ⟨.polynomial 22,[35, 300, 14],⟨areaIndex (1,2,3),true,(176703/500000)⟩⟩,
   .regular ⟨.polynomial 25,[292, 289, 10],⟨areaIndex (2,4,5),true,(361801/1000000)⟩⟩, .regular ⟨.polynomial 27,[290, 288, 10],⟨areaIndex (2,5,8),true,(20303/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(20303/62500)⟩, ⟨areaIndex (2,4,5),true,(361801/1000000)⟩, ⟨areaIndex (1,2,3),true,(176703/500000)⟩,
   ⟨areaIndex (0,8,9),false,(78747/125000)⟩, ⟨areaIndex (0,3,5),true,(350533/1000000)⟩, ⟨areaIndex (0,3,4),true,(343161/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(40419/125000)⟩, ⟨areaIndex (1,3,8),true,(3289/31250)⟩, ⟨areaIndex (0,3,7),true,(34937/250000)⟩,
   ⟨areaIndex (1,4,7),true,(181033/1000000)⟩, ⟨areaIndex (0,5,8),true,(164533/1000000)⟩, ⟨areaIndex (5,7,8),true,(4339/31250)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[283, 282, 11],⟨areaIndex (3,5,7),true,(20303/62500)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(176703/500000)⟩⟩,
   .regular ⟨.polynomial 31,[22],⟨areaIndex (2,4,5),false,(27841/40000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (2,3,4),false,(638199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[278, 287, 14, 318, 226, 307, 39],⟨areaIndex (1,7,8),true,(20791/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[8, 282, 316, 42, 331, 27, 311],⟨areaIndex (1,2,7),true,(127099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[277, 23, 309, 0, 40, 12, 320],⟨areaIndex (0,7,8),true,(129253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[274, 22, 21, 310, 331, 12, 34],⟨areaIndex (0,4,7),true,(223511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[241, 7, 299, 25, 6, 312],⟨areaIndex (1,5,7),true,(188717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[242, 292, 9, 38, 335, 334, 332],⟨areaIndex (0,1,8),true,(60513/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 22, 301, 304, 6, 242],⟨areaIndex (3,4,7),false,(508539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[0, 291, 293, 296, 307, 30, 299],⟨areaIndex (2,8,9),true,(134623/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(134623/1000000)⟩, ⟨areaIndex (3,4,7),false,(508539/1000000)⟩, ⟨areaIndex (0,1,8),true,(60513/500000)⟩,
   ⟨areaIndex (1,5,7),true,(188717/1000000)⟩, ⟨areaIndex (0,4,7),true,(223511/1000000)⟩, ⟨areaIndex (0,7,8),true,(129253/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(127099/1000000)⟩, ⟨areaIndex (1,7,8),true,(20791/200000)⟩, ⟨areaIndex (2,3,4),false,(638199/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(27841/40000)⟩, ⟨areaIndex (1,2,5),true,(176703/500000)⟩, ⟨areaIndex (3,5,7),true,(20303/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[36, 289, 290, 292, 21, 38],⟨areaIndex (1,4,8),true,(145987/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 293],⟨areaIndex (0,4,9),true,(729103/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 294],⟨areaIndex (1,4,9),true,(140761/200000)⟩⟩, .regular ⟨.polynomial 34,[28, 7, 309],⟨areaIndex (0,2,4),true,(26103/62500)⟩⟩,
   .regular ⟨.polynomial 0,[288, 8, 327],⟨areaIndex (4,7,9),false,(281813/500000)⟩⟩, .regular ⟨.polynomial 48,[11, 320, 34],⟨areaIndex (1,2,3),true,(88361/250000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 27, 312],⟨areaIndex (1,2,4),true,(100283/250000)⟩⟩, .regular ⟨.polynomial 37,[13, 14, 308],⟨areaIndex (1,2,8),true,(162027/500000)⟩⟩,
   .regular ⟨.polynomial 38,[27, 7, 305],⟨areaIndex (1,3,4),true,(68847/200000)⟩⟩, .regular ⟨.polynomial 40,[314, 9, 299],⟨areaIndex (2,4,9),true,(320623/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[348, 7, 346, 328, 292],⟨areaIndex (0,1,9),true,(97029/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 301, 9, 303, 6],⟨areaIndex (0,4,8),true,(2456/15625)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(2456/15625)⟩, ⟨areaIndex (0,1,9),true,(97029/1000000)⟩, ⟨areaIndex (2,4,9),true,(320623/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(68847/200000)⟩, ⟨areaIndex (1,2,8),true,(162027/500000)⟩, ⟨areaIndex (1,2,4),true,(100283/250000)⟩,
   ⟨areaIndex (1,2,3),true,(88361/250000)⟩, ⟨areaIndex (4,7,9),false,(281813/500000)⟩, ⟨areaIndex (0,2,4),true,(26103/62500)⟩,
   ⟨areaIndex (1,4,9),true,(140761/200000)⟩, ⟨areaIndex (0,4,9),true,(729103/1000000)⟩, ⟨areaIndex (1,4,8),true,(145987/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 43,[32, 303, 335, 310, 287],⟨areaIndex (3,7,9),true,(127793/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 304, 336, 10, 297],⟨areaIndex (1,7,9),true,(841/8000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 337, 4, 248, 332, 18, 292],⟨areaIndex (0,2,7),true,(4047/40000)⟩⟩, .regular ⟨.polynomial 12,[28, 330, 318, 6, 321, 331, 298],⟨areaIndex (4,5,7),true,(43957/250000)⟩⟩,
   .regular ⟨.polynomial 13,[319, 35, 317, 332, 28, 331, 299],⟨areaIndex (5,7,8),true,(138851/1000000)⟩⟩, .regular ⟨.polynomial 45,[33, 322, 312, 13, 343, 30, 25],⟨areaIndex (0,5,8),true,(164663/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 321, 316, 28, 333, 31, 263],⟨areaIndex (1,4,7),true,(11319/62500)⟩⟩, .regular ⟨.polynomial 15,[356, 310, 334, 17, 253, 315, 297],⟨areaIndex (0,3,7),true,(17469/125000)⟩⟩,
   .regular ⟨.polynomial 16,[357, 310, 346, 17, 22, 316, 304],⟨areaIndex (1,3,8),true,(105251/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 26, 322],⟨areaIndex (0,2,8),true,(80857/250000)⟩⟩,
   .regular ⟨.polynomial 19,[348, 10, 319],⟨areaIndex (0,3,4),true,(21449/62500)⟩⟩, .regular ⟨.polynomial 46,[349, 5, 318],⟨areaIndex (0,3,5),true,(350663/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(350663/1000000)⟩, ⟨areaIndex (0,3,4),true,(21449/62500)⟩, ⟨areaIndex (0,2,8),true,(80857/250000)⟩,
   ⟨areaIndex (1,3,8),true,(105251/1000000)⟩, ⟨areaIndex (0,3,7),true,(17469/125000)⟩, ⟨areaIndex (1,4,7),true,(11319/62500)⟩,
   ⟨areaIndex (0,5,8),true,(164663/1000000)⟩, ⟨areaIndex (5,7,8),true,(138851/1000000)⟩, ⟨areaIndex (4,5,7),true,(43957/250000)⟩,
   ⟨areaIndex (0,2,7),true,(4047/40000)⟩, ⟨areaIndex (1,7,9),true,(841/8000)⟩, ⟨areaIndex (3,7,9),true,(127793/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 21,[12, 308, 314],⟨areaIndex (0,8,9),false,(629953/1000000)⟩⟩, .regular ⟨.polynomial 25,[331, 328, 9],⟨areaIndex (2,4,5),true,(90457/250000)⟩⟩,
   .regular ⟨.polynomial 28,[321, 320, 9],⟨areaIndex (3,5,7),true,(324851/1000000)⟩⟩, .regular ⟨.polynomial 29,[21],⟨areaIndex (1,2,5),true,(88361/250000)⟩⟩,
   .regular ⟨.polynomial 31,[2],⟨areaIndex (2,3,4),false,(159543/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[315, 324, 11, 355, 263, 344, 32],⟨areaIndex (1,7,8),true,(103961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[5, 319, 353, 35, 368, 22, 348],⟨areaIndex (1,2,7),true,(12711/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[314, 60, 346, 0, 33, 9, 357],⟨areaIndex (0,7,8),true,(129263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[311, 19, 18, 347, 368, 9, 30],⟨areaIndex (0,4,7),true,(223521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[278, 6, 336, 62, 5, 349],⟨areaIndex (1,5,7),true,(47183/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[43, 18, 337, 340, 5, 278],⟨areaIndex (3,4,7),false,(508519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[0, 327, 329, 332, 343, 25, 335],⟨areaIndex (2,8,9),true,(33657/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(33657/250000)⟩, ⟨areaIndex (3,4,7),false,(508519/1000000)⟩, ⟨areaIndex (1,5,7),true,(47183/250000)⟩,
   ⟨areaIndex (0,4,7),true,(223521/1000000)⟩, ⟨areaIndex (0,7,8),true,(129263/1000000)⟩, ⟨areaIndex (1,2,7),true,(12711/100000)⟩,
   ⟨areaIndex (1,7,8),true,(103961/1000000)⟩, ⟨areaIndex (2,3,4),false,(159543/250000)⟩, ⟨areaIndex (1,2,5),true,(88361/250000)⟩,
   ⟨areaIndex (3,5,7),true,(324851/1000000)⟩, ⟨areaIndex (2,4,5),true,(90457/250000)⟩, ⟨areaIndex (0,8,9),false,(629953/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[31, 325, 326, 328, 17, 33],⟨areaIndex (1,4,8),true,(36503/250000)⟩⟩, .regular ⟨.polynomial 32,[5, 329],⟨areaIndex (0,4,9),true,(729113/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 330],⟨areaIndex (1,4,9),true,(703811/1000000)⟩⟩, .regular ⟨.polynomial 34,[24, 6, 345],⟨areaIndex (0,2,4),true,(13053/31250)⟩⟩,
   .regular ⟨.polynomial 0,[324, 7, 363],⟨areaIndex (4,7,9),false,(17613/31250)⟩⟩, .regular ⟨.polynomial 36,[10, 22, 347],⟨areaIndex (1,2,4),true,(200607/500000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 12, 343],⟨areaIndex (1,2,8),true,(324071/1000000)⟩⟩, .regular ⟨.polynomial 38,[22, 6, 340],⟨areaIndex (1,3,4),true,(344263/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[349, 8, 334],⟨areaIndex (2,4,9),true,(80157/250000)⟩⟩, .regular ⟨.polynomial 2,[383, 6, 381, 363, 327],⟨areaIndex (0,1,9),true,(9703/100000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 336, 8, 338, 5],⟨areaIndex (0,4,8),true,(15719/100000)⟩⟩, .regular ⟨.polynomial 43,[27, 338, 370, 345, 322],⟨areaIndex (3,7,9),true,(25559/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(25559/200000)⟩, ⟨areaIndex (0,4,8),true,(15719/100000)⟩, ⟨areaIndex (0,1,9),true,(9703/100000)⟩,
   ⟨areaIndex (2,4,9),true,(80157/250000)⟩, ⟨areaIndex (1,3,4),true,(344263/1000000)⟩, ⟨areaIndex (1,2,8),true,(324071/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(200607/500000)⟩, ⟨areaIndex (4,7,9),false,(17613/31250)⟩, ⟨areaIndex (0,2,4),true,(13053/31250)⟩,
   ⟨areaIndex (1,4,9),true,(703811/1000000)⟩, ⟨areaIndex (0,4,9),true,(729113/1000000)⟩, ⟨areaIndex (1,4,8),true,(36503/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 9,[2, 339, 371, 9, 332],⟨areaIndex (1,7,9),true,(52563/500000)⟩⟩, .regular ⟨.polynomial 44,[7, 372, 4, 283, 367, 16, 327],⟨areaIndex (0,2,7),true,(50593/500000)⟩⟩,
   .regular ⟨.polynomial 12,[24, 365, 353, 6, 356, 366, 333],⟨areaIndex (4,5,7),true,(35167/200000)⟩⟩, .regular ⟨.polynomial 45,[27, 356, 346, 11, 377, 25, 22],⟨areaIndex (0,5,8),true,(1647/10000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 355, 350, 24, 367, 26, 297],⟨areaIndex (1,4,7),true,(181121/1000000)⟩⟩, .regular ⟨.polynomial 15,[390, 344, 368, 15, 287, 349, 331],⟨areaIndex (0,3,7),true,(139753/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[391, 344, 380, 15, 56, 350, 338],⟨areaIndex (1,3,8),true,(26313/250000)⟩⟩, .regular ⟨.polynomial 18,[5, 23, 356],⟨areaIndex (0,2,8),true,(323449/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[382, 9, 353],⟨areaIndex (0,3,4),true,(34319/100000)⟩⟩, .regular ⟨.polynomial 46,[383, 5, 352],⟨areaIndex (0,3,5),true,(3507/10000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 342, 348],⟨areaIndex (0,8,9),false,(629947/1000000)⟩⟩, .regular ⟨.polynomial 25,[365, 362, 8],⟨areaIndex (2,4,5),true,(72367/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(72367/200000)⟩, ⟨areaIndex (0,8,9),false,(629947/1000000)⟩, ⟨areaIndex (0,3,5),true,(3507/10000)⟩,
   ⟨areaIndex (0,3,4),true,(34319/100000)⟩, ⟨areaIndex (0,2,8),true,(323449/1000000)⟩, ⟨areaIndex (1,3,8),true,(26313/250000)⟩,
   ⟨areaIndex (0,3,7),true,(139753/1000000)⟩, ⟨areaIndex (1,4,7),true,(181121/1000000)⟩, ⟨areaIndex (0,5,8),true,(1647/10000)⟩,
   ⟨areaIndex (4,5,7),true,(35167/200000)⟩, ⟨areaIndex (0,2,7),true,(50593/500000)⟩, ⟨areaIndex (1,7,9),true,(52563/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 31,[0],⟨areaIndex (2,3,4),false,(127633/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[347, 356, 9, 387, 295, 376, 27],⟨areaIndex (1,7,8),true,(103963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[3, 351, 385, 30, 400, 19, 380],⟨areaIndex (1,2,7),true,(127113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[346, 92, 378, 0, 65, 7, 389],⟨areaIndex (0,7,8),true,(64633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[343, 16, 15, 379, 400, 7, 26],⟨areaIndex (0,4,7),true,(55881/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[74, 14, 368, 371, 4, 309],⟨areaIndex (3,4,7),false,(254257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[0, 358, 360, 363, 374, 21, 366],⟨areaIndex (2,8,9),true,(134629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[26, 356, 357, 359, 14, 28],⟨areaIndex (1,4,8),true,(146019/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 360],⟨areaIndex (0,4,9),true,(182279/250000)⟩⟩, .regular ⟨.polynomial 33,[7, 361],⟨areaIndex (1,4,9),true,(703813/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 5, 376],⟨areaIndex (0,2,4),true,(41771/100000)⟩⟩, .regular ⟨.polynomial 0,[355, 6, 394],⟨areaIndex (4,7,9),false,(563613/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(563613/1000000)⟩, ⟨areaIndex (0,2,4),true,(41771/100000)⟩, ⟨areaIndex (1,4,9),true,(703813/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(182279/250000)⟩, ⟨areaIndex (1,4,8),true,(146019/1000000)⟩, ⟨areaIndex (2,8,9),true,(134629/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(254257/500000)⟩, ⟨areaIndex (0,4,7),true,(55881/250000)⟩, ⟨areaIndex (0,7,8),true,(64633/500000)⟩,
   ⟨areaIndex (1,2,7),true,(127113/1000000)⟩, ⟨areaIndex (1,7,8),true,(103963/1000000)⟩, ⟨areaIndex (2,3,4),false,(127633/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 48,[9, 387, 101],⟨areaIndex (1,2,3),true,(176729/500000)⟩⟩, .regular ⟨.polynomial 36,[10, 20, 379],⟨areaIndex (1,2,4),true,(200617/500000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 12, 375],⟨areaIndex (1,2,8),true,(81019/250000)⟩⟩, .regular ⟨.polynomial 38,[20, 7, 372],⟨areaIndex (1,3,4),true,(344271/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[381, 9, 366],⟨areaIndex (2,4,9),true,(320629/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 367, 8, 369, 5],⟨areaIndex (0,4,8),true,(19649/125000)⟩⟩,
   .regular ⟨.polynomial 49,[25, 368, 8, 370, 6],⟨areaIndex (1,4,8),true,(7301/50000)⟩⟩, .regular ⟨.polynomial 43,[25, 370, 402, 377, 354],⟨areaIndex (3,7,9),true,(31949/250000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 403, 3, 314, 398, 15, 358],⟨areaIndex (0,2,7),true,(25297/250000)⟩⟩, .regular ⟨.polynomial 12,[21, 396, 384, 5, 387, 397, 364],⟨areaIndex (4,5,7),true,(175837/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[24, 387, 377, 11, 408, 22, 21],⟨areaIndex (0,5,8),true,(16471/100000)⟩⟩, .regular ⟨.polynomial 50,[2, 18, 389],⟨areaIndex (0,2,4),true,(26107/62500)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(26107/62500)⟩, ⟨areaIndex (0,5,8),true,(16471/100000)⟩, ⟨areaIndex (4,5,7),true,(175837/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(25297/250000)⟩, ⟨areaIndex (3,7,9),true,(31949/250000)⟩, ⟨areaIndex (1,4,8),true,(7301/50000)⟩,
   ⟨areaIndex (0,4,8),true,(19649/125000)⟩, ⟨areaIndex (2,4,9),true,(320629/1000000)⟩, ⟨areaIndex (1,3,4),true,(344271/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(81019/250000)⟩, ⟨areaIndex (1,2,4),true,(200617/500000)⟩, ⟨areaIndex (1,2,3),true,(176729/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 18,[3, 20, 385],⟨areaIndex (0,2,8),true,(161727/500000)⟩⟩, .regular ⟨.polynomial 46,[411, 2, 380],⟨areaIndex (0,3,5),true,(35071/100000)⟩⟩,
   .regular ⟨.polynomial 51,[32, 409, 6],⟨areaIndex (0,3,9),true,(360549/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 371, 377],⟨areaIndex (0,8,9),false,(125989/200000)⟩⟩,
   .regular ⟨.polynomial 52,[33, 9, 385],⟨areaIndex (1,3,4),true,(21517/62500)⟩⟩, .regular ⟨.polynomial 23,[404, 40, 9],⟨areaIndex (1,3,9),true,(162961/500000)⟩⟩,
   .regular ⟨.polynomial 25,[396, 393, 8],⟨areaIndex (2,4,5),true,(361837/1000000)⟩⟩, .regular ⟨.polynomial 29,[18],⟨areaIndex (1,2,5),true,(176729/500000)⟩⟩,
   .regular ⟨.polynomial 31,[1],⟨areaIndex (2,3,4),false,(638163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[5, 382, 416, 29, 431, 18, 411],⟨areaIndex (1,2,7),true,(63557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[377, 123, 409, 0, 96, 9, 420],⟨areaIndex (0,7,8),true,(129267/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 387],⟨areaIndex (0,4,9),true,(729117/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(729117/1000000)⟩, ⟨areaIndex (0,7,8),true,(129267/1000000)⟩, ⟨areaIndex (1,2,7),true,(63557/500000)⟩,
   ⟨areaIndex (2,3,4),false,(638163/1000000)⟩, ⟨areaIndex (1,2,5),true,(176729/500000)⟩, ⟨areaIndex (2,4,5),true,(361837/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(162961/500000)⟩, ⟨areaIndex (1,3,4),true,(21517/62500)⟩, ⟨areaIndex (0,8,9),false,(125989/200000)⟩,
   ⟨areaIndex (0,3,9),true,(360549/1000000)⟩, ⟨areaIndex (0,3,5),true,(35071/100000)⟩, ⟨areaIndex (0,2,8),true,(161727/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 53,[1, 419, 385],⟨areaIndex (0,8,9),true,(315267/1000000)⟩⟩, .regular ⟨.polynomial 48,[3, 412, 126],⟨areaIndex (1,2,3),true,(353459/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 36, 399],⟨areaIndex (1,2,8),true,(324077/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 404, 394, 15, 425, 8, 6],⟨areaIndex (0,5,8),true,(164713/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 403, 398, 8, 415, 9, 345],⟨areaIndex (1,4,7),true,(181127/1000000)⟩⟩, .regular ⟨.polynomial 46,[427, 1, 396],⟨areaIndex (0,3,5),true,(350713/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 1, 408],⟨areaIndex (1,2,4),true,(401241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[31, 392, 393, 395, 2, 33],⟨areaIndex (1,4,8),true,(146021/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(146021/1000000)⟩, ⟨areaIndex (1,2,4),true,(401241/1000000)⟩, ⟨areaIndex (0,3,5),true,(350713/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(181127/1000000)⟩, ⟨areaIndex (0,5,8),true,(164713/1000000)⟩, ⟨areaIndex (1,2,8),true,(324077/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(353459/1000000)⟩, ⟨areaIndex (0,8,9),true,(315267/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(350713/1000000)⟩, ⟨areaIndex (0,3,9),true,(360549/1000000)⟩, ⟨areaIndex (0,4,9),true,(729117/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(315267/1000000)⟩, ⟨areaIndex (1,2,3),true,(353459/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(401241/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(63557/500000)⟩,
   ⟨areaIndex (1,2,8),true,(324077/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(162961/500000)⟩,
   ⟨areaIndex (1,4,8),true,(146021/1000000)⟩, ⟨areaIndex (1,4,9),true,(703813/1000000)⟩, ⟨areaIndex (1,7,8),true,(103963/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(12159/40000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hsub : exported.all (state31.contains) = true := by decide +kernel
  intro e he
  exact hb32 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmpStage0
