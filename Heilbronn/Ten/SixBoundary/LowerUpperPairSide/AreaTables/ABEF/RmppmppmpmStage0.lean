module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(25273/40000)), ((21139/200000),(142239/250000)), ((76939/200000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(142239/250000)), ((244019/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(375553/500000)), ((119863/1000000),(31497/50000)), ((98897/250000),(907/1000)), ((329997/1000000),(870211/1000000)), ((32941/40000),(1)), ((119863/1000000),(188283/250000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(7214373753/10000000000)⟩, ⟨areaIndex (3,5,9),false,(32141967/40000000)⟩, ⟨areaIndex (2,5,9),false,(45251555737/50000000000)⟩,
   ⟨areaIndex (2,3,5),false,(192844673/200000000)⟩, ⟨areaIndex (1,5,9),false,(48695364337/50000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,9),false,(175210836373/250000000000)⟩, ⟨areaIndex (0,1,8),false,(44293526251/62500000000)⟩, ⟨areaIndex (0,1,4),false,(142239/250000)⟩,
   ⟨areaIndex (0,1,3),false,(7883874673/10000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (7214373753/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (32141967/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (45251555737/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (192844673/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (48695364337/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (175210836373/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (44293526251/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (142239/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (7883874673/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,4,7,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 3 1 4 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 5 1 3 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 7 2 3 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 8 2 3 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 4 0 3 5 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 8 2 3 5 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 5 1 3 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 4 8 0 1 3 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 4 9 0 1 3 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 9 0 1 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,2,3,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,4,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,3,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,4,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,5,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,4,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (4,5,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (0,1,3) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,1,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,2,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,2,9) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,3,5) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,5,8) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (2,4,5) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,4,9) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (2,5,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (4,5,9) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 0 7 1 3 5 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 0 7 1 4 5 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 9 1 4 7 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,4,7,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (2,3,4,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (4,7,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def terms60 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation61 : Relation := .fan (1,5,9) 7

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 0 8 1 3 5 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 7 8 1 2 3 5

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (0,2,3) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   clause60_holds S hs,
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 48, 29],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[7, 49, 27],⟨areaIndex (1,5,8),false,(804171/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 47, 20],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 3,[6, 43, 29],⟨areaIndex (2,5,8),false,(48639/62500)⟩⟩,
   .regular ⟨.polynomial 4,[58, 51, 55, 54, 9],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 5,[53, 49, 52, 50, 12],⟨areaIndex (1,8,9),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 0, 50, 48, 5],⟨areaIndex (1,7,9),true,(104407/1000000)⟩⟩, .regular ⟨.polynomial 7,[76, 36, 66, 57, 17],⟨areaIndex (1,3,8),true,(106603/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[72, 33, 68, 47, 11],⟨areaIndex (0,3,9),true,(53819/500000)⟩⟩, .regular ⟨.polynomial 9,[4, 34, 58, 48, 12],⟨areaIndex (1,3,9),true,(48107/500000)⟩⟩,
   .regular ⟨.polynomial 10,[78, 31, 68, 54, 18],⟨areaIndex (1,4,5),true,(26709/250000)⟩⟩, .regular ⟨.polynomial 11,[61, 29, 56, 39, 16],⟨areaIndex (3,4,8),true,(101183/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(101183/1000000)⟩, ⟨areaIndex (1,4,5),true,(26709/250000)⟩, ⟨areaIndex (1,3,9),true,(48107/500000)⟩,
   ⟨areaIndex (0,3,9),true,(53819/500000)⟩, ⟨areaIndex (1,3,8),true,(106603/1000000)⟩, ⟨areaIndex (1,7,9),true,(104407/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(101183/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (2,5,8),false,(48639/62500)⟩,
   ⟨areaIndex (1,8,9),false,(104461/200000)⟩, ⟨areaIndex (1,5,8),false,(804171/1000000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65, 39, 61, 47, 15],⟨areaIndex (1,5,7),true,(46923/500000)⟩⟩, .regular ⟨.polynomial 13,[58, 29, 56, 31, 10],⟨areaIndex (4,5,8),true,(19871/200000)⟩⟩,
   .regular ⟨.polynomial 14,[59, 5, 32, 83, 58, 73, 24],⟨areaIndex (1,8,9),true,(141981/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 82, 60, 75, 7, 73, 22],⟨areaIndex (0,5,8),true,(13581/125000)⟩⟩,
   .regular ⟨.polynomial 16,[57, 71, 41, 79, 55, 73, 18],⟨areaIndex (0,3,7),true,(5477/50000)⟩⟩, .regular ⟨.polynomial 17,[42, 79, 50, 76, 56, 1, 20],⟨areaIndex (0,8,9),true,(59059/500000)⟩⟩,
   .regular ⟨.polynomial 18,[78, 63, 44, 86, 77, 7, 25],⟨areaIndex (0,5,8),true,(54571/500000)⟩⟩, .regular ⟨.polynomial 19,[60, 61, 46, 71, 54, 11, 17],⟨areaIndex (2,3,7),true,(31213/250000)⟩⟩,
   .regular ⟨.polynomial 20,[44, 73, 62, 61, 12, 55, 16],⟨areaIndex (1,3,7),true,(26697/250000)⟩⟩, .regular ⟨.polynomial 21,[90, 7, 81, 66, 88, 9, 27],⟨areaIndex (0,4,8),true,(7257/62500)⟩⟩,
   .regular ⟨.polynomial 22,[91, 40, 81, 66, 87, 50, 30],⟨areaIndex (1,3,8),true,(132293/1000000)⟩⟩, .regular ⟨.polynomial 23,[72, 78, 83, 16, 90, 46, 38],⟨areaIndex (5,7,9),true,(16223/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(16223/125000)⟩, ⟨areaIndex (1,3,8),true,(132293/1000000)⟩, ⟨areaIndex (0,4,8),true,(7257/62500)⟩,
   ⟨areaIndex (1,3,7),true,(26697/250000)⟩, ⟨areaIndex (2,3,7),true,(31213/250000)⟩, ⟨areaIndex (0,5,8),true,(54571/500000)⟩,
   ⟨areaIndex (0,8,9),true,(59059/500000)⟩, ⟨areaIndex (0,3,7),true,(5477/50000)⟩, ⟨areaIndex (0,5,8),true,(13581/125000)⟩,
   ⟨areaIndex (1,8,9),true,(141981/1000000)⟩, ⟨areaIndex (4,5,8),true,(19871/200000)⟩, ⟨areaIndex (1,5,7),true,(46923/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[90, 79, 17],⟨areaIndex (0,1,9),true,(290407/1000000)⟩⟩, .regular ⟨.polynomial 25,[88, 8, 5],⟨areaIndex (0,2,3),true,(10231/31250)⟩⟩,
   .regular ⟨.polynomial 26,[85, 7, 52],⟨areaIndex (0,3,5),true,(147571/500000)⟩⟩, .regular ⟨.polynomial 27,[5, 9, 45],⟨areaIndex (0,4,9),true,(32723/100000)⟩⟩,
   .regular ⟨.polynomial 28,[34, 5, 54],⟨areaIndex (1,5,8),false,(382439/500000)⟩⟩, .regular ⟨.polynomial 29,[34, 14, 47],⟨areaIndex (1,4,8),false,(164831/250000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 72, 47],⟨areaIndex (1,5,8),true,(139923/500000)⟩⟩, .regular ⟨.polynomial 31,[66, 62, 7],⟨areaIndex (2,5,9),true,(39473/125000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 56, 52],⟨areaIndex (3,4,7),true,(287183/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 51, 49],⟨areaIndex (4,5,9),true,(57071/200000)⟩⟩,
   .regular ⟨.polynomial 34,[29],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 35,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (4,5,9),true,(57071/200000)⟩,
   ⟨areaIndex (3,4,7),true,(287183/1000000)⟩, ⟨areaIndex (2,5,9),true,(39473/125000)⟩, ⟨areaIndex (1,5,8),true,(139923/500000)⟩,
   ⟨areaIndex (1,4,8),false,(164831/250000)⟩, ⟨areaIndex (1,5,8),false,(382439/500000)⟩, ⟨areaIndex (0,4,9),true,(32723/100000)⟩,
   ⟨areaIndex (0,3,5),true,(147571/500000)⟩, ⟨areaIndex (0,2,3),true,(10231/31250)⟩, ⟨areaIndex (0,1,9),true,(290407/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[77],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 36,[75],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[53, 17, 21, 104, 99, 89, 77],⟨areaIndex (2,7,9),true,(118193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[52, 81, 95, 105, 30, 29, 61],⟨areaIndex (3,7,9),true,(47671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[52, 33, 95, 106, 99, 17, 62],⟨areaIndex (3,7,8),true,(49107/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[52, 2, 96, 104, 14, 82, 66],⟨areaIndex (3,5,7),true,(337361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[53, 3, 97, 105, 100, 80, 8],⟨areaIndex (4,5,7),true,(143701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[54, 4, 98, 106, 24, 77, 59],⟨areaIndex (5,7,8),true,(60337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[54, 32, 22, 103, 19, 34, 88],⟨areaIndex (1,8,9),true,(23107/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[55, 33, 23, 104, 100, 5, 64],⟨areaIndex (7,8,9),true,(56849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[55, 72, 27, 105, 20, 87],⟨areaIndex (2,3,8),true,(4317/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[56, 73, 28, 106, 108, 86, 15],⟨areaIndex (2,8,9),true,(68097/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(68097/500000)⟩, ⟨areaIndex (2,3,8),true,(4317/40000)⟩, ⟨areaIndex (7,8,9),true,(56849/500000)⟩,
   ⟨areaIndex (1,8,9),true,(23107/125000)⟩, ⟨areaIndex (5,7,8),true,(60337/500000)⟩, ⟨areaIndex (4,5,7),true,(143701/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(337361/1000000)⟩, ⟨areaIndex (3,7,8),true,(49107/500000)⟩, ⟨areaIndex (3,7,9),true,(47671/500000)⟩,
   ⟨areaIndex (2,7,9),true,(118193/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[55, 15, 94, 27, 115, 21, 106],⟨areaIndex (0,5,7),true,(114021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[56, 37, 94, 26, 116, 22, 107],⟨areaIndex (0,5,8),true,(156063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[56, 76, 19, 27, 15, 14],⟨areaIndex (2,5,8),false,(86391/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[21, 71, 93, 97, 101, 28],⟨areaIndex (1,3,7),true,(116551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[22, 72, 94, 98, 96, 7],⟨areaIndex (1,7,9),true,(24793/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[58, 71, 8, 98, 67, 65],⟨areaIndex (0,1,8),false,(600701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[59, 72, 9, 99, 43, 20],⟨areaIndex (4,5,8),true,(100133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[26, 11, 97, 42, 50, 96, 8],⟨areaIndex (2,3,7),true,(174089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[27, 12, 98, 43, 107, 24, 8],⟨areaIndex (2,7,9),true,(125387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[21, 15, 92, 1, 22, 106],⟨areaIndex (1,5,7),true,(21759/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[22, 16, 93, 2, 20, 21],⟨areaIndex (3,4,7),false,(567417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[23, 17, 94, 3, 23],⟨areaIndex (3,5,7),false,(639911/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(639911/1000000)⟩, ⟨areaIndex (3,4,7),false,(567417/1000000)⟩, ⟨areaIndex (1,5,7),true,(21759/200000)⟩,
   ⟨areaIndex (2,7,9),true,(125387/1000000)⟩, ⟨areaIndex (2,3,7),true,(174089/1000000)⟩, ⟨areaIndex (4,5,8),true,(100133/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(600701/1000000)⟩, ⟨areaIndex (1,7,9),true,(24793/200000)⟩, ⟨areaIndex (1,3,7),true,(116551/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(86391/125000)⟩, ⟨areaIndex (0,5,8),true,(156063/1000000)⟩, ⟨areaIndex (0,5,7),true,(114021/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 16, 92, 95, 130, 127, 125],⟨areaIndex (0,1,7),true,(29507/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 17, 93, 96, 100, 86, 83],⟨areaIndex (3,7,9),true,(29507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 82, 21, 50, 112, 10],⟨areaIndex (1,3,8),true,(140907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[4, 83, 22, 51, 53, 107, 10],⟨areaIndex (1,8,9),true,(204633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[65, 80, 86, 90, 47, 15, 119],⟨areaIndex (0,7,8),true,(97347/1000000)⟩⟩, .regular ⟨.polynomial 37,[107, 24],⟨areaIndex (1,3,4),true,(43629/62500)⟩⟩,
   .regular ⟨.polynomial 38,[108, 25],⟨areaIndex (1,3,5),true,(43629/62500)⟩⟩, .regular ⟨.polynomial 39,[109, 21],⟨areaIndex (1,4,9),true,(178387/250000)⟩⟩,
   .regular ⟨.polynomial 40,[100, 27],⟨areaIndex (2,3,5),true,(43629/62500)⟩⟩, .regular ⟨.polynomial 41,[8, 52, 17],⟨areaIndex (0,1,3),true,(344119/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 5, 112],⟨areaIndex (0,1,8),true,(2467/8000)⟩⟩, .regular ⟨.polynomial 43,[134, 6, 103],⟨areaIndex (0,2,8),true,(283347/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(283347/1000000)⟩, ⟨areaIndex (0,1,8),true,(2467/8000)⟩, ⟨areaIndex (0,1,3),true,(344119/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(43629/62500)⟩, ⟨areaIndex (1,4,9),true,(178387/250000)⟩, ⟨areaIndex (1,3,5),true,(43629/62500)⟩,
   ⟨areaIndex (1,3,4),true,(43629/62500)⟩, ⟨areaIndex (0,7,8),true,(97347/1000000)⟩, ⟨areaIndex (1,8,9),true,(204633/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(140907/1000000)⟩, ⟨areaIndex (3,7,9),true,(29507/250000)⟩, ⟨areaIndex (0,1,7),true,(29507/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[135, 127, 15],⟨areaIndex (0,2,9),true,(311387/1000000)⟩⟩, .regular ⟨.polynomial 45,[132, 23, 99],⟨areaIndex (0,3,5),true,(342063/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[79, 10, 92],⟨areaIndex (1,4,8),false,(9323/15625)⟩⟩, .regular ⟨.polynomial 46,[17, 117, 31],⟨areaIndex (1,5,8),true,(322469/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[113, 111, 33],⟨areaIndex (2,4,5),true,(329701/1000000)⟩⟩, .regular ⟨.polynomial 48,[113, 29, 95],⟨areaIndex (2,4,9),true,(161097/500000)⟩⟩,
   .regular ⟨.polynomial 49,[113, 21, 54],⟨areaIndex (2,5,9),true,(348171/1000000)⟩⟩, .regular ⟨.polynomial 50,[24, 97, 95],⟨areaIndex (4,5,9),true,(286133/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[134, 70, 131, 14, 85],⟨areaIndex (1,2,3),true,(6413/62500)⟩⟩, .regular ⟨.polynomial 51,[15, 123, 18, 127, 6],⟨areaIndex (1,3,7),true,(26153/200000)⟩⟩,
   .regular ⟨.polynomial 6,[128, 18, 14, 124, 7],⟨areaIndex (1,7,9),true,(143111/1000000)⟩⟩, .regular ⟨.polynomial 52,[2, 111, 17, 122, 45],⟨areaIndex (1,3,9),true,(25819/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(25819/250000)⟩, ⟨areaIndex (1,7,9),true,(143111/1000000)⟩, ⟨areaIndex (1,3,7),true,(26153/200000)⟩,
   ⟨areaIndex (1,2,3),true,(6413/62500)⟩, ⟨areaIndex (4,5,9),true,(286133/1000000)⟩, ⟨areaIndex (2,5,9),true,(348171/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(161097/500000)⟩, ⟨areaIndex (2,4,5),true,(329701/1000000)⟩, ⟨areaIndex (1,5,8),true,(322469/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(9323/15625)⟩, ⟨areaIndex (0,3,5),true,(342063/1000000)⟩, ⟨areaIndex (0,2,9),true,(311387/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[15, 43, 28, 110, 24],⟨areaIndex (2,3,8),true,(3311/25000)⟩⟩, .regular ⟨.polynomial 10,[153, 5, 143, 17, 93],⟨areaIndex (1,4,5),true,(54879/500000)⟩⟩,
   .regular ⟨.polynomial 11,[20, 104, 131, 114, 91],⟨areaIndex (3,4,8),true,(50803/500000)⟩⟩, .regular ⟨.polynomial 12,[52, 45, 20, 122, 51],⟨areaIndex (1,5,7),true,(109211/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[133, 104, 12, 106, 85],⟨areaIndex (4,5,8),true,(21419/200000)⟩⟩, .regular ⟨.polynomial 54,[22, 144, 114, 28, 5, 40, 93],⟨areaIndex (0,3,7),true,(56281/500000)⟩⟩,
   .regular ⟨.polynomial 55,[4, 145, 10, 29, 22, 41, 94],⟨areaIndex (0,4,7),true,(16087/125000)⟩⟩, .regular ⟨.polynomial 17,[116, 19, 12, 150, 130, 41, 55],⟨areaIndex (0,8,9),true,(138861/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[138, 0, 134, 64, 137, 147, 104],⟨areaIndex (4,7,8),true,(98871/1000000)⟩⟩, .regular ⟨.polynomial 21,[23, 4, 19, 138, 160, 6, 99],⟨areaIndex (0,4,8),true,(28629/200000)⟩⟩,
   .regular ⟨.polynomial 22,[24, 112, 153, 26, 23, 122, 102],⟨areaIndex (1,3,8),true,(144343/1000000)⟩⟩, .regular ⟨.polynomial 23,[28, 150, 21, 12, 162, 33, 110],⟨areaIndex (5,7,9),true,(3959/25000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(3959/25000)⟩, ⟨areaIndex (1,3,8),true,(144343/1000000)⟩, ⟨areaIndex (0,4,8),true,(28629/200000)⟩,
   ⟨areaIndex (4,7,8),true,(98871/1000000)⟩, ⟨areaIndex (0,8,9),true,(138861/1000000)⟩, ⟨areaIndex (0,4,7),true,(16087/125000)⟩,
   ⟨areaIndex (0,3,7),true,(56281/500000)⟩, ⟨areaIndex (4,5,8),true,(21419/200000)⟩, ⟨areaIndex (1,5,7),true,(109211/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(50803/500000)⟩, ⟨areaIndex (1,4,5),true,(54879/500000)⟩, ⟨areaIndex (2,3,8),true,(3311/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[2, 4, 114],⟨areaIndex (0,4,9),true,(187503/500000)⟩⟩, .regular ⟨.polynomial 28,[103, 2, 123],⟨areaIndex (1,5,8),false,(188207/250000)⟩⟩,
   .regular ⟨.polynomial 57,[144, 140, 5],⟨areaIndex (1,4,8),true,(284871/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 104, 117],⟨areaIndex (1,8,9),false,(258217/500000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 142, 56],⟨areaIndex (1,5,8),true,(64577/200000)⟩⟩, .regular ⟨.polynomial 58,[16, 137, 14],⟨areaIndex (2,3,4),true,(163523/500000)⟩⟩,
   .regular ⟨.polynomial 31,[137, 45, 6],⟨areaIndex (2,5,9),true,(376747/1000000)⟩⟩, .regular ⟨.polynomial 32,[16, 62, 10],⟨areaIndex (3,4,7),true,(298691/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 122, 120],⟨areaIndex (4,5,9),true,(58619/200000)⟩⟩, .regular ⟨.polynomial 59,[12, 123, 59],⟨areaIndex (4,7,9),true,(305569/1000000)⟩⟩,
   .support 60 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 31] ⟨areaIndex (0,1,4),true,(128513/1000000)⟩, .regular ⟨.polynomial 34,[26],⟨areaIndex (1,2,5),true,(6413/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(6413/62500)⟩, ⟨areaIndex (0,1,4),true,(128513/1000000)⟩, ⟨areaIndex (4,7,9),true,(305569/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(58619/200000)⟩, ⟨areaIndex (3,4,7),true,(298691/1000000)⟩, ⟨areaIndex (2,5,9),true,(376747/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(163523/500000)⟩, ⟨areaIndex (1,5,8),true,(64577/200000)⟩, ⟨areaIndex (1,8,9),false,(258217/500000)⟩,
   ⟨areaIndex (1,4,8),true,(284871/1000000)⟩, ⟨areaIndex (1,5,8),false,(188207/250000)⟩, ⟨areaIndex (0,4,9),true,(187503/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[39],⟨areaIndex (3,4,5),false,(18871/62500)⟩⟩, .regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,5),false,(336477/500000)⟩⟩,
   .regular ⟨.polynomial 36,[33],⟨areaIndex (2,3,4),false,(670299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[57, 153, 46, 50, 38, 162, 63],⟨areaIndex (2,7,9),true,(135297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[124, 29, 167, 51, 38, 45, 137],⟨areaIndex (3,5,7),true,(173743/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[125, 30, 168, 52, 172, 18, 135],⟨areaIndex (3,7,8),true,(99813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[126, 31, 169, 53, 64, 13, 130],⟨areaIndex (5,7,8),true,(68191/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[126, 3, 170, 178, 173, 38, 10],⟨areaIndex (4,5,7),true,(151533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[126, 29, 22, 175, 171, 54, 10],⟨areaIndex (7,8,9),true,(120509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[126, 143, 67, 176, 44, 156, 14],⟨areaIndex (2,8,9),true,(73029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[125, 14, 164, 36, 185, 44, 176],⟨areaIndex (0,5,7),true,(1189/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[126, 32, 20, 24, 186, 45, 177],⟨areaIndex (0,5,8),true,(10771/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(10771/62500)⟩, ⟨areaIndex (0,5,7),true,(1189/10000)⟩, ⟨areaIndex (2,8,9),true,(73029/500000)⟩,
   ⟨areaIndex (7,8,9),true,(120509/1000000)⟩, ⟨areaIndex (4,5,7),true,(151533/1000000)⟩, ⟨areaIndex (5,7,8),true,(68191/500000)⟩,
   ⟨areaIndex (3,7,8),true,(99813/1000000)⟩, ⟨areaIndex (3,5,7),true,(173743/500000)⟩, ⟨areaIndex (2,7,9),true,(135297/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(670299/1000000)⟩, ⟨areaIndex (2,4,5),false,(336477/500000)⟩, ⟨areaIndex (3,4,5),false,(18871/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[126, 146, 19, 25, 12, 84],⟨areaIndex (2,5,8),false,(169989/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[46, 28, 163, 167, 55, 26],⟨areaIndex (1,3,7),true,(131301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[47, 29, 164, 168, 173, 44, 4],⟨areaIndex (2,7,9),true,(136993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[128, 141, 59, 24, 137, 135],⟨areaIndex (0,1,8),false,(74723/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[129, 142, 60, 25, 58, 152],⟨areaIndex (3,4,8),true,(12777/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[27, 10, 167, 37, 44, 56, 40],⟨areaIndex (2,3,7),true,(90247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[90, 13, 161, 0, 18, 59],⟨areaIndex (1,5,7),true,(110887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[91, 14, 162, 1, 91],⟨areaIndex (3,5,7),false,(316753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[18, 12, 163, 165, 17, 19],⟨areaIndex (3,4,7),false,(13169/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[19, 13, 164, 166, 168, 157, 154],⟨areaIndex (3,7,9),true,(7419/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 15, 162, 165, 200, 197, 59],⟨areaIndex (0,1,7),true,(122457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 38, 17, 6, 65, 9],⟨areaIndex (1,3,8),true,(157751/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(157751/1000000)⟩, ⟨areaIndex (0,1,7),true,(122457/1000000)⟩, ⟨areaIndex (3,7,9),true,(7419/62500)⟩,
   ⟨areaIndex (3,4,7),false,(13169/25000)⟩, ⟨areaIndex (3,5,7),false,(316753/500000)⟩, ⟨areaIndex (1,5,7),true,(110887/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(90247/500000)⟩, ⟨areaIndex (3,4,8),true,(12777/125000)⟩, ⟨areaIndex (0,1,8),false,(74723/125000)⟩,
   ⟨areaIndex (2,7,9),true,(136993/1000000)⟩, ⟨areaIndex (1,3,7),true,(131301/1000000)⟩, ⟨areaIndex (2,5,8),false,(169989/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[3, 39, 18, 7, 48, 64, 49],⟨areaIndex (1,8,9),true,(226643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[133, 149, 151, 44, 42, 14, 188],⟨areaIndex (0,7,8),true,(5047/50000)⟩⟩,
   .regular ⟨.polynomial 37,[176, 20],⟨areaIndex (1,3,4),true,(699663/1000000)⟩⟩, .regular ⟨.polynomial 38,[177, 21],⟨areaIndex (1,3,5),true,(699663/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[178, 19],⟨areaIndex (1,4,9),true,(720359/1000000)⟩⟩, .regular ⟨.polynomial 40,[169, 23],⟨areaIndex (2,3,5),true,(699663/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 48, 16],⟨areaIndex (0,1,3),true,(4579/12500)⟩⟩, .regular ⟨.polynomial 42,[8, 5, 181],⟨areaIndex (0,1,8),true,(316397/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[203, 195, 17],⟨areaIndex (0,2,9),true,(322993/1000000)⟩⟩, .regular ⟨.polynomial 45,[200, 21, 167],⟨areaIndex (0,3,5),true,(5599/15625)⟩⟩,
   .regular ⟨.polynomial 2,[147, 9, 160],⟨areaIndex (1,4,8),false,(287331/500000)⟩⟩, .regular ⟨.polynomial 46,[16, 185, 28],⟨areaIndex (1,5,8),true,(340269/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(340269/1000000)⟩, ⟨areaIndex (1,4,8),false,(287331/500000)⟩, ⟨areaIndex (0,3,5),true,(5599/15625)⟩,
   ⟨areaIndex (0,2,9),true,(322993/1000000)⟩, ⟨areaIndex (0,1,8),true,(316397/1000000)⟩, ⟨areaIndex (0,1,3),true,(4579/12500)⟩,
   ⟨areaIndex (2,3,5),true,(699663/1000000)⟩, ⟨areaIndex (1,4,9),true,(720359/1000000)⟩, ⟨areaIndex (1,3,5),true,(699663/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(699663/1000000)⟩, ⟨areaIndex (0,7,8),true,(5047/50000)⟩, ⟨areaIndex (1,8,9),true,(226643/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 61,[17, 61, 48],⟨areaIndex (1,5,9),true,(206179/500000)⟩⟩, .regular ⟨.polynomial 47,[182, 180, 29],⟨areaIndex (2,4,5),true,(337533/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[182, 28, 164],⟨areaIndex (2,4,9),true,(166029/500000)⟩⟩, .regular ⟨.polynomial 4,[201, 63, 198, 12, 152],⟨areaIndex (1,2,3),true,(52489/500000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 190, 16, 194, 5],⟨areaIndex (1,3,7),true,(69379/500000)⟩⟩, .regular ⟨.polynomial 6,[195, 16, 12, 191, 6],⟨areaIndex (1,7,9),true,(153257/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[2, 178, 15, 189, 39],⟨areaIndex (1,3,9),true,(111639/1000000)⟩⟩, .regular ⟨.polynomial 62,[16, 37, 2, 26, 22],⟨areaIndex (1,3,8),true,(159501/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 38, 26, 178, 24],⟨areaIndex (2,3,8),true,(136733/1000000)⟩⟩, .regular ⟨.polynomial 10,[46, 48, 211, 16, 161],⟨areaIndex (1,4,5),true,(118913/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[19, 172, 55, 182, 159],⟨areaIndex (3,4,8),true,(102383/1000000)⟩⟩, .regular ⟨.polynomial 12,[47, 42, 19, 190, 119],⟨areaIndex (1,5,7),true,(111051/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(111051/1000000)⟩, ⟨areaIndex (3,4,8),true,(102383/1000000)⟩, ⟨areaIndex (1,4,5),true,(118913/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(136733/1000000)⟩, ⟨areaIndex (1,3,8),true,(159501/1000000)⟩, ⟨areaIndex (1,3,9),true,(111639/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(153257/1000000)⟩, ⟨areaIndex (1,3,7),true,(69379/500000)⟩, ⟨areaIndex (1,2,3),true,(52489/500000)⟩,
   ⟨areaIndex (2,4,9),true,(166029/500000)⟩, ⟨areaIndex (2,4,5),true,(337533/1000000)⟩, ⟨areaIndex (1,5,9),true,(206179/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 13,[57, 172, 12, 174, 56],⟨areaIndex (4,5,8),true,(4503/40000)⟩⟩, .regular ⟨.polynomial 54,[21, 212, 182, 26, 6, 38, 161],⟨areaIndex (0,3,7),true,(57761/500000)⟩⟩,
   .regular ⟨.polynomial 55,[4, 213, 53, 27, 21, 39, 162],⟨areaIndex (0,4,7),true,(136153/1000000)⟩⟩, .regular ⟨.polynomial 63,[184, 19, 14, 218, 8, 39, 165],⟨areaIndex (0,8,9),true,(147311/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[206, 0, 202, 63, 61, 215, 172],⟨areaIndex (4,7,8),true,(107111/1000000)⟩⟩, .regular ⟨.polynomial 21,[22, 4, 19, 62, 228, 6, 167],⟨areaIndex (0,4,8),true,(38589/250000)⟩⟩,
   .regular ⟨.polynomial 23,[26, 217, 20, 12, 229, 32, 177],⟨areaIndex (5,7,9),true,(83097/500000)⟩⟩, .regular ⟨.polynomial 27,[1, 3, 181],⟨areaIndex (0,4,9),true,(394667/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[170, 12, 190],⟨areaIndex (1,5,8),false,(73767/100000)⟩⟩, .regular ⟨.polynomial 57,[211, 207, 4],⟨areaIndex (1,4,8),true,(293111/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 171, 184],⟨areaIndex (1,8,9),false,(254097/500000)⟩⟩, .regular ⟨.polynomial 30,[11, 209, 52],⟨areaIndex (1,5,8),true,(340433/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(340433/1000000)⟩, ⟨areaIndex (1,8,9),false,(254097/500000)⟩, ⟨areaIndex (1,4,8),true,(293111/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(73767/100000)⟩, ⟨areaIndex (0,4,9),true,(394667/1000000)⟩, ⟨areaIndex (5,7,9),true,(83097/500000)⟩,
   ⟨areaIndex (0,4,8),true,(38589/250000)⟩, ⟨areaIndex (4,7,8),true,(107111/1000000)⟩, ⟨areaIndex (0,8,9),true,(147311/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(136153/1000000)⟩, ⟨areaIndex (0,3,7),true,(57761/500000)⟩, ⟨areaIndex (4,5,8),true,(4503/40000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 58,[15, 204, 13],⟨areaIndex (2,3,4),true,(83029/250000)⟩⟩, .regular ⟨.polynomial 31,[204, 46, 6],⟨areaIndex (2,5,9),true,(396187/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 56, 9],⟨areaIndex (3,4,7),true,(309307/1000000)⟩⟩, .regular ⟨.polynomial 33,[14, 189, 187],⟨areaIndex (4,5,9),true,(11943/40000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 190, 55],⟨areaIndex (4,7,9),true,(16031/50000)⟩⟩, .support 60 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [33, 30] ⟨areaIndex (0,1,4),true,(138663/1000000)⟩,
   .regular ⟨.polynomial 34,[26],⟨areaIndex (1,2,5),true,(52489/500000)⟩⟩, .regular ⟨.polynomial 35,[37],⟨areaIndex (3,4,5),false,(300337/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,5),false,(166971/250000)⟩⟩, .regular ⟨.polynomial 36,[31],⟨areaIndex (2,3,4),false,(662467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[54, 220, 44, 47, 37, 229, 60],⟨areaIndex (2,7,9),true,(2793/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[191, 29, 234, 48, 37, 43, 204],⟨areaIndex (3,5,7),true,(352169/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(352169/1000000)⟩, ⟨areaIndex (2,7,9),true,(2793/20000)⟩, ⟨areaIndex (2,3,4),false,(662467/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(166971/250000)⟩, ⟨areaIndex (3,4,5),false,(300337/1000000)⟩, ⟨areaIndex (1,2,5),true,(52489/500000)⟩,
   ⟨areaIndex (0,1,4),true,(138663/1000000)⟩, ⟨areaIndex (4,7,9),true,(16031/50000)⟩, ⟨areaIndex (4,5,9),true,(11943/40000)⟩,
   ⟨areaIndex (3,4,7),true,(309307/1000000)⟩, ⟨areaIndex (2,5,9),true,(396187/1000000)⟩, ⟨areaIndex (2,3,4),true,(83029/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[192, 30, 235, 49, 239, 28, 202],⟨areaIndex (3,7,8),true,(1591/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[193, 31, 236, 50, 61, 13, 197],⟨areaIndex (5,7,8),true,(71591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[193, 3, 237, 245, 240, 36, 10],⟨areaIndex (4,5,7),true,(153317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[193, 28, 21, 242, 238, 53, 10],⟨areaIndex (7,8,9),true,(30653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[193, 210, 64, 243, 43, 223, 14],⟨areaIndex (2,8,9),true,(74669/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[192, 14, 231, 36, 252, 43, 243],⟨areaIndex (0,5,7),true,(7537/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[193, 31, 20, 34, 253, 44, 244],⟨areaIndex (0,5,8),true,(44991/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[193, 213, 19, 35, 12, 151],⟨areaIndex (2,5,8),false,(665849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[45, 27, 230, 234, 53, 36],⟨areaIndex (1,3,7),true,(69521/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[46, 28, 231, 235, 240, 42, 4],⟨areaIndex (2,7,9),true,(28161/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[195, 208, 57, 24, 204, 202],⟨areaIndex (0,1,8),false,(297269/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[196, 209, 58, 25, 56, 219],⟨areaIndex (3,4,8),true,(103239/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(103239/1000000)⟩, ⟨areaIndex (0,1,8),false,(297269/500000)⟩, ⟨areaIndex (2,7,9),true,(28161/200000)⟩,
   ⟨areaIndex (1,3,7),true,(69521/500000)⟩, ⟨areaIndex (2,5,8),false,(665849/1000000)⟩, ⟨areaIndex (0,5,8),true,(44991/250000)⟩,
   ⟨areaIndex (0,5,7),true,(7537/62500)⟩, ⟨areaIndex (2,8,9),true,(74669/500000)⟩, ⟨areaIndex (7,8,9),true,(30653/250000)⟩,
   ⟨areaIndex (4,5,7),true,(153317/1000000)⟩, ⟨areaIndex (5,7,8),true,(71591/500000)⟩, ⟨areaIndex (3,7,8),true,(1591/15625)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[27, 10, 234, 36, 44, 54, 39],⟨areaIndex (2,3,7),true,(184731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[28, 11, 235, 37, 42, 218, 215],⟨areaIndex (3,7,9),true,(120067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[158, 14, 229, 1, 19, 58],⟨areaIndex (1,5,7),true,(112501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[159, 15, 230, 2, 159],⟨areaIndex (3,5,7),false,(629269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[19, 13, 231, 233, 18, 20],⟨areaIndex (3,4,7),false,(519797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 15, 229, 232, 267, 264, 57],⟨areaIndex (0,1,7),true,(62101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 37, 17, 6, 63, 9],⟨areaIndex (1,3,8),true,(164673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 38, 18, 7, 48, 62, 49],⟨areaIndex (1,8,9),true,(59787/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[200, 216, 218, 43, 41, 14, 255],⟨areaIndex (0,7,8),true,(102119/1000000)⟩⟩, .regular ⟨.polynomial 37,[243, 20],⟨areaIndex (1,3,4),true,(350837/500000)⟩⟩,
   .regular ⟨.polynomial 38,[244, 21],⟨areaIndex (1,3,5),true,(350837/500000)⟩⟩, .regular ⟨.polynomial 39,[245, 19],⟨areaIndex (1,4,9),true,(361231/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(361231/500000)⟩, ⟨areaIndex (1,3,5),true,(350837/500000)⟩, ⟨areaIndex (1,3,4),true,(350837/500000)⟩,
   ⟨areaIndex (0,7,8),true,(102119/1000000)⟩, ⟨areaIndex (1,8,9),true,(59787/250000)⟩, ⟨areaIndex (1,3,8),true,(164673/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(62101/500000)⟩, ⟨areaIndex (3,4,7),false,(519797/1000000)⟩, ⟨areaIndex (3,5,7),false,(629269/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(112501/1000000)⟩, ⟨areaIndex (3,7,9),true,(120067/1000000)⟩, ⟨areaIndex (2,3,7),true,(184731/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 40,[236, 23],⟨areaIndex (2,3,5),true,(350837/500000)⟩⟩, .regular ⟨.polynomial 41,[7, 47, 16],⟨areaIndex (0,1,3),true,(189383/500000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 5, 248],⟨areaIndex (0,1,8),true,(319321/1000000)⟩⟩, .regular ⟨.polynomial 44,[270, 262, 17],⟨areaIndex (0,2,9),true,(65361/200000)⟩⟩,
   .regular ⟨.polynomial 45,[267, 21, 234],⟨areaIndex (0,3,5),true,(91491/250000)⟩⟩, .regular ⟨.polynomial 2,[214, 9, 227],⟨areaIndex (1,4,8),false,(562157/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 252, 28],⟨areaIndex (1,5,8),true,(348683/1000000)⟩⟩, .regular ⟨.polynomial 61,[16, 61, 48],⟨areaIndex (1,5,9),true,(26997/62500)⟩⟩,
   .regular ⟨.polynomial 47,[249, 247, 29],⟨areaIndex (2,4,5),true,(339317/1000000)⟩⟩, .regular ⟨.polynomial 48,[249, 28, 231],⟨areaIndex (2,4,9),true,(167669/500000)⟩⟩,
   .regular ⟨.polynomial 4,[268, 63, 265, 12, 219],⟨areaIndex (1,2,3),true,(26949/250000)⟩⟩, .regular ⟨.polynomial 51,[13, 257, 16, 261, 5],⟨areaIndex (1,3,7),true,(143323/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(143323/1000000)⟩, ⟨areaIndex (1,2,3),true,(26949/250000)⟩, ⟨areaIndex (2,4,9),true,(167669/500000)⟩,
   ⟨areaIndex (2,4,5),true,(339317/1000000)⟩, ⟨areaIndex (1,5,9),true,(26997/62500)⟩, ⟨areaIndex (1,5,8),true,(348683/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(562157/1000000)⟩, ⟨areaIndex (0,3,5),true,(91491/250000)⟩, ⟨areaIndex (0,2,9),true,(65361/200000)⟩,
   ⟨areaIndex (0,1,8),true,(319321/1000000)⟩, ⟨areaIndex (0,1,3),true,(189383/500000)⟩, ⟨areaIndex (2,3,5),true,(350837/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 6,[262, 16, 12, 258, 6],⟨areaIndex (1,7,9),true,(159083/1000000)⟩⟩, .regular ⟨.polynomial 52,[2, 245, 15, 256, 39],⟨areaIndex (1,3,9),true,(28409/250000)⟩⟩,
   .regular ⟨.polynomial 62,[16, 37, 2, 26, 21],⟨areaIndex (1,3,8),true,(82959/500000)⟩⟩, .regular ⟨.polynomial 53,[14, 38, 26, 245, 23],⟨areaIndex (2,3,8),true,(140841/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 48, 278, 16, 228],⟨areaIndex (1,4,5),true,(61689/500000)⟩⟩, .regular ⟨.polynomial 11,[19, 239, 55, 249, 226],⟨areaIndex (3,4,8),true,(103449/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[47, 42, 19, 257, 186],⟨areaIndex (1,5,7),true,(112707/1000000)⟩⟩, .regular ⟨.polynomial 13,[57, 239, 12, 241, 56],⟨areaIndex (4,5,8),true,(14681/125000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 279, 249, 26, 6, 38, 228],⟨areaIndex (0,3,7),true,(23331/200000)⟩⟩, .regular ⟨.polynomial 55,[4, 280, 53, 27, 21, 39, 229],⟨areaIndex (0,4,7),true,(34829/250000)⟩⟩,
   .regular ⟨.polynomial 63,[251, 19, 14, 285, 8, 39, 232],⟨areaIndex (0,8,9),true,(75599/500000)⟩⟩, .regular ⟨.polynomial 56,[273, 0, 269, 63, 61, 282, 239],⟨areaIndex (4,7,8),true,(111329/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(111329/1000000)⟩, ⟨areaIndex (0,8,9),true,(75599/500000)⟩, ⟨areaIndex (0,4,7),true,(34829/250000)⟩,
   ⟨areaIndex (0,3,7),true,(23331/200000)⟩, ⟨areaIndex (4,5,8),true,(14681/125000)⟩, ⟨areaIndex (1,5,7),true,(112707/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(103449/1000000)⟩, ⟨areaIndex (1,4,5),true,(61689/500000)⟩, ⟨areaIndex (2,3,8),true,(140841/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(82959/500000)⟩, ⟨areaIndex (1,3,9),true,(28409/250000)⟩, ⟨areaIndex (1,7,9),true,(159083/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 21,[22, 4, 19, 62, 295, 6, 234],⟨areaIndex (0,4,8),true,(5093/31250)⟩⟩, .regular ⟨.polynomial 23,[26, 284, 20, 12, 296, 35, 244],⟨areaIndex (5,7,9),true,(170779/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 3, 248],⟨areaIndex (0,4,9),true,(203587/500000)⟩⟩, .regular ⟨.polynomial 28,[237, 12, 257],⟨areaIndex (1,5,8),false,(731253/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[278, 274, 4],⟨areaIndex (1,4,8),true,(297329/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 238, 251],⟨areaIndex (1,8,9),false,(62997/125000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 276, 52],⟨areaIndex (1,5,8),true,(348889/1000000)⟩⟩, .regular ⟨.polynomial 58,[15, 271, 13],⟨areaIndex (2,3,4),true,(33729/100000)⟩⟩,
   .regular ⟨.polynomial 31,[271, 46, 6],⟨areaIndex (2,5,9),true,(50573/125000)⟩⟩, .regular ⟨.polynomial 32,[15, 56, 9],⟨areaIndex (3,4,7),true,(158301/500000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 256, 254],⟨areaIndex (4,5,9),true,(37931/125000)⟩⟩, .regular ⟨.polynomial 59,[11, 257, 55],⟨areaIndex (4,7,9),true,(326941/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(326941/1000000)⟩, ⟨areaIndex (4,5,9),true,(37931/125000)⟩, ⟨areaIndex (3,4,7),true,(158301/500000)⟩,
   ⟨areaIndex (2,5,9),true,(50573/125000)⟩, ⟨areaIndex (2,3,4),true,(33729/100000)⟩, ⟨areaIndex (1,5,8),true,(348889/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(62997/125000)⟩, ⟨areaIndex (1,4,8),true,(297329/1000000)⟩, ⟨areaIndex (1,5,8),false,(731253/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(203587/500000)⟩, ⟨areaIndex (5,7,9),true,(170779/1000000)⟩, ⟨areaIndex (0,4,8),true,(5093/31250)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.support 60 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [33, 30] ⟨areaIndex (0,1,4),true,(17981/125000)⟩, .regular ⟨.polynomial 34,[26],⟨areaIndex (1,2,5),true,(26949/250000)⟩⟩,
   .regular ⟨.polynomial 35,[37],⟨areaIndex (3,4,5),false,(149163/500000)⟩⟩, .regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,5),false,(66271/100000)⟩⟩,
   .regular ⟨.polynomial 36,[31],⟨areaIndex (2,3,4),false,(660683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[54, 287, 44, 47, 37, 296, 60],⟨areaIndex (2,7,9),true,(70671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[258, 29, 301, 48, 37, 43, 271],⟨areaIndex (3,5,7),true,(354827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[259, 30, 302, 49, 306, 28, 269],⟨areaIndex (3,7,8),true,(25669/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[260, 31, 303, 50, 61, 13, 264],⟨areaIndex (5,7,8),true,(29339/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[260, 3, 304, 312, 307, 36, 10],⟨areaIndex (4,5,7),true,(154209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[260, 28, 21, 309, 305, 56, 10],⟨areaIndex (7,8,9),true,(123827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[260, 277, 64, 310, 43, 290, 14],⟨areaIndex (2,8,9),true,(37657/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(37657/250000)⟩, ⟨areaIndex (7,8,9),true,(123827/1000000)⟩, ⟨areaIndex (4,5,7),true,(154209/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(29339/200000)⟩, ⟨areaIndex (3,7,8),true,(25669/250000)⟩, ⟨areaIndex (3,5,7),true,(354827/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(70671/500000)⟩, ⟨areaIndex (2,3,4),false,(660683/1000000)⟩, ⟨areaIndex (2,4,5),false,(66271/100000)⟩,
   ⟨areaIndex (3,4,5),false,(149163/500000)⟩, ⟨areaIndex (1,2,5),true,(26949/250000)⟩, ⟨areaIndex (0,1,4),true,(17981/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[259, 14, 298, 36, 319, 43, 310],⟨areaIndex (0,5,7),true,(24277/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[260, 31, 20, 34, 320, 44, 311],⟨areaIndex (0,5,8),true,(22969/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[260, 280, 19, 35, 12, 218],⟨areaIndex (2,5,8),false,(329853/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[45, 27, 297, 301, 53, 36],⟨areaIndex (1,3,7),true,(143529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[46, 28, 298, 302, 307, 42, 4],⟨areaIndex (2,7,9),true,(4457/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[262, 275, 57, 24, 55, 285],⟨areaIndex (3,4,8),true,(103887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[26, 9, 300, 35, 43, 53, 38],⟨areaIndex (2,3,7),true,(188417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[27, 10, 301, 36, 41, 284, 281],⟨areaIndex (3,7,9),true,(24159/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[224, 13, 295, 1, 18, 57],⟨areaIndex (1,5,7),true,(114117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[225, 14, 296, 2, 225],⟨areaIndex (3,5,7),false,(625583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[18, 12, 297, 299, 17, 19],⟨areaIndex (3,4,7),false,(517117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 14, 295, 298, 333, 330, 56],⟨areaIndex (0,1,7),true,(15613/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(15613/125000)⟩, ⟨areaIndex (3,4,7),false,(517117/1000000)⟩, ⟨areaIndex (3,5,7),false,(625583/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(114117/1000000)⟩, ⟨areaIndex (3,7,9),true,(24159/200000)⟩, ⟨areaIndex (2,3,7),true,(188417/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(103887/1000000)⟩, ⟨areaIndex (2,7,9),true,(4457/31250)⟩, ⟨areaIndex (1,3,7),true,(143529/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(329853/500000)⟩, ⟨areaIndex (0,5,8),true,(22969/125000)⟩, ⟨areaIndex (0,5,7),true,(24277/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 36, 16, 6, 62, 8],⟨areaIndex (1,3,8),true,(33631/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 37, 17, 7, 47, 61, 48],⟨areaIndex (1,8,9),true,(243651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 17, 18, 292, 305, 29, 9],⟨areaIndex (2,8,9),true,(37879/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[267, 283, 285, 43, 41, 14, 322],⟨areaIndex (0,7,8),true,(102629/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[310, 20],⟨areaIndex (1,3,4),true,(351263/500000)⟩⟩, .regular ⟨.polynomial 38,[311, 21],⟨areaIndex (1,3,5),true,(351263/500000)⟩⟩,
   .regular ⟨.polynomial 39,[312, 19],⟨areaIndex (1,4,9),true,(723677/1000000)⟩⟩, .regular ⟨.polynomial 40,[303, 23],⟨areaIndex (2,3,5),true,(351263/500000)⟩⟩,
   .regular ⟨.polynomial 41,[8, 47, 16],⟨areaIndex (0,1,3),true,(6017/15625)⟩⟩, .regular ⟨.polynomial 42,[9, 5, 315],⟨areaIndex (0,1,8),true,(320533/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[333, 20, 300],⟨areaIndex (0,3,5),true,(46219/125000)⟩⟩, .regular ⟨.polynomial 2,[280, 9, 293],⟨areaIndex (1,4,8),false,(278827/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(278827/500000)⟩, ⟨areaIndex (0,3,5),true,(46219/125000)⟩, ⟨areaIndex (0,1,8),true,(320533/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(6017/15625)⟩, ⟨areaIndex (2,3,5),true,(351263/500000)⟩, ⟨areaIndex (1,4,9),true,(723677/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(351263/500000)⟩, ⟨areaIndex (1,3,4),true,(351263/500000)⟩, ⟨areaIndex (0,7,8),true,(102629/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(37879/250000)⟩, ⟨areaIndex (1,8,9),true,(243651/1000000)⟩, ⟨areaIndex (1,3,8),true,(33631/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 46,[15, 318, 27],⟨areaIndex (1,5,8),true,(88453/250000)⟩⟩, .regular ⟨.polynomial 61,[16, 60, 47],⟨areaIndex (1,5,9),true,(443979/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[315, 313, 28],⟨areaIndex (2,4,5),true,(340209/1000000)⟩⟩, .regular ⟨.polynomial 48,[315, 12, 297],⟨areaIndex (2,4,9),true,(84379/250000)⟩⟩,
   .regular ⟨.polynomial 4,[334, 62, 331, 11, 285],⟨areaIndex (1,2,3),true,(27127/250000)⟩⟩, .regular ⟨.polynomial 51,[12, 323, 16, 327, 5],⟨areaIndex (1,3,7),true,(145203/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[328, 16, 11, 324, 6],⟨areaIndex (1,7,9),true,(161321/1000000)⟩⟩, .regular ⟨.polynomial 52,[2, 311, 14, 322, 38],⟨areaIndex (1,3,9),true,(114163/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[15, 36, 2, 26, 21],⟨areaIndex (1,3,8),true,(8433/50000)⟩⟩, .regular ⟨.polynomial 53,[13, 37, 26, 311, 23],⟨areaIndex (2,3,8),true,(71657/500000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 47, 344, 15, 294],⟨areaIndex (1,4,5),true,(63031/500000)⟩⟩, .regular ⟨.polynomial 11,[18, 305, 54, 315, 292],⟨areaIndex (3,4,8),true,(12997/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(12997/125000)⟩, ⟨areaIndex (1,4,5),true,(63031/500000)⟩, ⟨areaIndex (2,3,8),true,(71657/500000)⟩,
   ⟨areaIndex (1,3,8),true,(8433/50000)⟩, ⟨areaIndex (1,3,9),true,(114163/1000000)⟩, ⟨areaIndex (1,7,9),true,(161321/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(145203/1000000)⟩, ⟨areaIndex (1,2,3),true,(27127/250000)⟩, ⟨areaIndex (2,4,9),true,(84379/250000)⟩,
   ⟨areaIndex (2,4,5),true,(340209/1000000)⟩, ⟨areaIndex (1,5,9),true,(443979/1000000)⟩, ⟨areaIndex (1,5,8),true,(88453/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 12,[46, 41, 18, 323, 252],⟨areaIndex (1,5,7),true,(28551/250000)⟩⟩, .regular ⟨.polynomial 13,[56, 305, 12, 307, 55],⟨areaIndex (4,5,8),true,(30039/250000)⟩⟩,
   .regular ⟨.polynomial 54,[20, 345, 315, 26, 6, 37, 294],⟨areaIndex (0,3,7),true,(14637/125000)⟩⟩, .regular ⟨.polynomial 55,[4, 346, 52, 27, 20, 38, 295],⟨areaIndex (0,4,7),true,(4411/31250)⟩⟩,
   .regular ⟨.polynomial 63,[317, 18, 14, 351, 8, 38, 298],⟨areaIndex (0,8,9),true,(76601/500000)⟩⟩, .regular ⟨.polynomial 56,[339, 0, 335, 62, 60, 348, 305],⟨areaIndex (4,7,8),true,(22763/200000)⟩⟩,
   .regular ⟨.polynomial 21,[21, 4, 19, 61, 361, 6, 300],⟨areaIndex (0,4,8),true,(6701/40000)⟩⟩, .regular ⟨.polynomial 64,[14, 46, 23, 337, 53, 47, 301],⟨areaIndex (2,7,8),true,(93237/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[26, 351, 21, 13, 363, 36, 311],⟨areaIndex (5,7,9),true,(8639/50000)⟩⟩, .regular ⟨.polynomial 27,[2, 4, 315],⟨areaIndex (0,4,9),true,(413727/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[304, 13, 324],⟨areaIndex (1,5,8),false,(728511/1000000)⟩⟩, .regular ⟨.polynomial 57,[345, 341, 5],⟨areaIndex (1,4,8),true,(59963/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(59963/200000)⟩, ⟨areaIndex (1,5,8),false,(728511/1000000)⟩, ⟨areaIndex (0,4,9),true,(413727/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(8639/50000)⟩, ⟨areaIndex (2,7,8),true,(93237/1000000)⟩, ⟨areaIndex (0,4,8),true,(6701/40000)⟩,
   ⟨areaIndex (4,7,8),true,(22763/200000)⟩, ⟨areaIndex (0,8,9),true,(76601/500000)⟩, ⟨areaIndex (0,4,7),true,(4411/31250)⟩,
   ⟨areaIndex (0,3,7),true,(14637/125000)⟩, ⟨areaIndex (4,5,8),true,(30039/250000)⟩, ⟨areaIndex (1,5,7),true,(28551/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 29,[0, 305, 318],⟨areaIndex (1,8,9),false,(50149/100000)⟩⟩, .regular ⟨.polynomial 30,[12, 343, 52],⟨areaIndex (1,5,8),true,(353899/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[16, 338, 14],⟨areaIndex (2,3,4),true,(34029/100000)⟩⟩, .regular ⟨.polynomial 31,[338, 46, 6],⟨areaIndex (2,5,9),true,(102101/250000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 56, 10],⟨areaIndex (3,4,7),true,(320467/1000000)⟩⟩, .regular ⟨.polynomial 33,[15, 323, 321],⟨areaIndex (4,5,9),true,(76539/250000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 324, 55],⟨areaIndex (4,7,9),true,(165321/500000)⟩⟩, .support 60 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [33, 31] ⟨areaIndex (0,1,4),true,(29161/200000)⟩,
   .regular ⟨.polynomial 34,[27],⟨areaIndex (1,2,5),true,(27127/250000)⟩⟩, .regular ⟨.polynomial 35,[37],⟨areaIndex (3,4,5),false,(148737/500000)⟩⟩,
   .regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,5),false,(65971/100000)⟩⟩, .regular ⟨.polynomial 36,[32],⟨areaIndex (2,3,4),false,(659791/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(659791/1000000)⟩, ⟨areaIndex (2,4,5),false,(65971/100000)⟩, ⟨areaIndex (3,4,5),false,(148737/500000)⟩,
   ⟨areaIndex (1,2,5),true,(27127/250000)⟩, ⟨areaIndex (0,1,4),true,(29161/200000)⟩, ⟨areaIndex (4,7,9),true,(165321/500000)⟩,
   ⟨areaIndex (4,5,9),true,(76539/250000)⟩, ⟨areaIndex (3,4,7),true,(320467/1000000)⟩, ⟨areaIndex (2,5,9),true,(102101/250000)⟩,
   ⟨areaIndex (2,3,4),true,(34029/100000)⟩, ⟨areaIndex (1,5,8),true,(353899/1000000)⟩, ⟨areaIndex (1,8,9),false,(50149/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[324, 29, 367, 48, 37, 42, 337],⟨areaIndex (3,5,7),true,(35609/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[325, 30, 368, 49, 372, 28, 335],⟨areaIndex (3,7,8),true,(103039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[326, 31, 369, 50, 60, 12, 330],⟨areaIndex (5,7,8),true,(148509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[326, 58, 370, 378, 373, 36, 9],⟨areaIndex (4,5,7),true,(154691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[326, 28, 21, 375, 371, 56, 9],⟨areaIndex (7,8,9),true,(124521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[324, 12, 363, 35, 384, 42, 375],⟨areaIndex (0,5,7),true,(121779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[325, 30, 18, 33, 385, 43, 376],⟨areaIndex (0,5,8),true,(9289/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[325, 345, 17, 34, 10, 283],⟨areaIndex (2,5,8),false,(657127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[44, 26, 362, 366, 51, 35],⟨areaIndex (1,3,7),true,(145287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[45, 27, 363, 367, 372, 41, 54],⟨areaIndex (2,7,9),true,(8971/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[327, 340, 56, 22, 53, 350],⟨areaIndex (3,4,8),true,(52117/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[24, 8, 365, 34, 42, 51, 37],⟨areaIndex (2,3,7),true,(37959/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(37959/200000)⟩, ⟨areaIndex (3,4,8),true,(52117/500000)⟩, ⟨areaIndex (2,7,9),true,(8971/62500)⟩,
   ⟨areaIndex (1,3,7),true,(145287/1000000)⟩, ⟨areaIndex (2,5,8),false,(657127/1000000)⟩, ⟨areaIndex (0,5,8),true,(9289/50000)⟩,
   ⟨areaIndex (0,5,7),true,(121779/1000000)⟩, ⟨areaIndex (7,8,9),true,(124521/1000000)⟩, ⟨areaIndex (4,5,7),true,(154691/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(148509/1000000)⟩, ⟨areaIndex (3,7,8),true,(103039/1000000)⟩, ⟨areaIndex (3,5,7),true,(35609/100000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[25, 9, 366, 35, 40, 349, 346],⟨areaIndex (3,7,9),true,(60529/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[289, 12, 360, 1, 16, 55],⟨areaIndex (1,5,7),true,(57317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[290, 13, 361, 2, 290],⟨areaIndex (3,5,7),false,(124841/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 11, 362, 364, 15, 17],⟨areaIndex (3,4,7),false,(64463/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 13, 32, 363, 398, 395, 54],⟨areaIndex (0,1,7),true,(125201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 35, 15, 6, 60, 8],⟨areaIndex (1,3,8),true,(169731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 36, 16, 7, 46, 59, 47],⟨areaIndex (1,8,9),true,(245477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 16, 17, 357, 370, 27, 9],⟨areaIndex (2,8,9),true,(152593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[332, 348, 350, 42, 40, 14, 387],⟨areaIndex (0,7,8),true,(102917/1000000)⟩⟩, .regular ⟨.polynomial 37,[375, 19],⟨areaIndex (1,3,4),true,(702889/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[376, 20],⟨areaIndex (1,3,5),true,(702889/1000000)⟩⟩, .regular ⟨.polynomial 39,[377, 18],⟨areaIndex (1,4,9),true,(724371/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(724371/1000000)⟩, ⟨areaIndex (1,3,5),true,(702889/1000000)⟩, ⟨areaIndex (1,3,4),true,(702889/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(102917/1000000)⟩, ⟨areaIndex (2,8,9),true,(152593/1000000)⟩, ⟨areaIndex (1,8,9),true,(245477/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(169731/1000000)⟩, ⟨areaIndex (0,1,7),true,(125201/1000000)⟩, ⟨areaIndex (3,4,7),false,(64463/125000)⟩,
   ⟨areaIndex (3,5,7),false,(124841/200000)⟩, ⟨areaIndex (1,5,7),true,(57317/500000)⟩, ⟨areaIndex (3,7,9),true,(60529/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 40,[40, 22],⟨areaIndex (2,3,5),true,(351563/500000)⟩⟩, .regular ⟨.polynomial 41,[8, 46, 16],⟨areaIndex (0,1,3),true,(6056/15625)⟩⟩,
   .regular ⟨.polynomial 42,[9, 5, 380],⟨areaIndex (0,1,8),true,(160559/500000)⟩⟩, .regular ⟨.polynomial 45,[398, 20, 365],⟨areaIndex (0,3,5),true,(18589/50000)⟩⟩,
   .regular ⟨.polynomial 2,[345, 9, 358],⟨areaIndex (1,4,8),false,(138957/250000)⟩⟩, .regular ⟨.polynomial 46,[15, 383, 26],⟨areaIndex (1,5,8),true,(356143/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[16, 59, 45],⟨areaIndex (1,5,9),true,(89747/200000)⟩⟩, .regular ⟨.polynomial 47,[380, 378, 27],⟨areaIndex (2,4,5),true,(340691/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[380, 12, 362],⟨areaIndex (2,4,9),true,(338593/1000000)⟩⟩, .regular ⟨.polynomial 4,[399, 61, 396, 11, 350],⟨areaIndex (1,2,3),true,(10871/100000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 388, 16, 392, 5],⟨areaIndex (1,3,7),true,(36501/250000)⟩⟩, .regular ⟨.polynomial 6,[393, 16, 11, 389, 6],⟨areaIndex (1,7,9),true,(5071/31250)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(5071/31250)⟩, ⟨areaIndex (1,3,7),true,(36501/250000)⟩, ⟨areaIndex (1,2,3),true,(10871/100000)⟩,
   ⟨areaIndex (2,4,9),true,(338593/1000000)⟩, ⟨areaIndex (2,4,5),true,(340691/1000000)⟩, ⟨areaIndex (1,5,9),true,(89747/200000)⟩,
   ⟨areaIndex (1,5,8),true,(356143/1000000)⟩, ⟨areaIndex (1,4,8),false,(138957/250000)⟩, ⟨areaIndex (0,3,5),true,(18589/50000)⟩,
   ⟨areaIndex (0,1,8),true,(160559/500000)⟩, ⟨areaIndex (0,1,3),true,(6056/15625)⟩, ⟨areaIndex (2,3,5),true,(351563/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 52,[2, 376, 14, 387, 36],⟨areaIndex (1,3,9),true,(114397/1000000)⟩⟩, .regular ⟨.polynomial 62,[15, 35, 2, 26, 21],⟨areaIndex (1,3,8),true,(169949/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 36, 26, 376, 23],⟨areaIndex (2,3,8),true,(18043/125000)⟩⟩, .regular ⟨.polynomial 10,[43, 45, 409, 15, 359],⟨areaIndex (1,4,5),true,(127259/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 370, 52, 380, 357],⟨areaIndex (3,4,8),true,(6517/62500)⟩⟩, .regular ⟨.polynomial 12,[44, 40, 18, 388, 317],⟨areaIndex (1,5,7),true,(114671/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[54, 370, 12, 372, 53],⟨areaIndex (4,5,8),true,(24329/200000)⟩⟩, .regular ⟨.polynomial 54,[20, 410, 380, 26, 6, 37, 359],⟨areaIndex (0,3,7),true,(117291/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[4, 411, 50, 27, 20, 38, 360],⟨areaIndex (0,4,7),true,(71043/500000)⟩⟩, .regular ⟨.polynomial 63,[382, 18, 14, 416, 8, 38, 363],⟨areaIndex (0,8,9),true,(154091/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[404, 0, 400, 60, 58, 413, 370],⟨areaIndex (4,7,8),true,(28783/250000)⟩⟩, .regular ⟨.polynomial 21,[21, 4, 19, 59, 426, 6, 365],⟨areaIndex (0,4,8),true,(169981/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(169981/1000000)⟩, ⟨areaIndex (4,7,8),true,(28783/250000)⟩, ⟨areaIndex (0,8,9),true,(154091/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(71043/500000)⟩, ⟨areaIndex (0,3,7),true,(117291/1000000)⟩, ⟨areaIndex (4,5,8),true,(24329/200000)⟩,
   ⟨areaIndex (1,5,7),true,(114671/1000000)⟩, ⟨areaIndex (3,4,8),true,(6517/62500)⟩, ⟨areaIndex (1,4,5),true,(127259/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(18043/125000)⟩, ⟨areaIndex (1,3,8),true,(169949/1000000)⟩, ⟨areaIndex (1,3,9),true,(114397/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 64,[14, 45, 23, 402, 51, 46, 366],⟨areaIndex (2,7,8),true,(23409/250000)⟩⟩, .regular ⟨.polynomial 23,[26, 416, 21, 13, 428, 36, 376],⟨areaIndex (5,7,9),true,(173717/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 4, 380],⟨areaIndex (0,4,9),true,(26067/62500)⟩⟩, .regular ⟨.polynomial 28,[369, 13, 389],⟨areaIndex (1,5,8),false,(363611/500000)⟩⟩,
   .regular ⟨.polynomial 57,[410, 406, 5],⟨areaIndex (1,4,8),true,(75283/250000)⟩⟩, .regular ⟨.polynomial 29,[0, 370, 383],⟨areaIndex (1,8,9),false,(500173/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 408, 51],⟨areaIndex (1,5,8),true,(17809/50000)⟩⟩, .regular ⟨.polynomial 58,[16, 403, 14],⟨areaIndex (2,3,4),true,(21351/62500)⟩⟩,
   .regular ⟨.polynomial 31,[403, 46, 6],⟨areaIndex (2,5,9),true,(410253/1000000)⟩⟩, .regular ⟨.polynomial 32,[16, 55, 10],⟨areaIndex (3,4,7),true,(322443/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 388, 386],⟨areaIndex (4,5,9),true,(61529/200000)⟩⟩, .regular ⟨.polynomial 59,[12, 389, 54],⟨areaIndex (4,7,9),true,(332653/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(332653/1000000)⟩, ⟨areaIndex (4,5,9),true,(61529/200000)⟩, ⟨areaIndex (3,4,7),true,(322443/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(410253/1000000)⟩, ⟨areaIndex (2,3,4),true,(21351/62500)⟩, ⟨areaIndex (1,5,8),true,(17809/50000)⟩,
   ⟨areaIndex (1,8,9),false,(500173/1000000)⟩, ⟨areaIndex (1,4,8),true,(75283/250000)⟩, ⟨areaIndex (1,5,8),false,(363611/500000)⟩,
   ⟨areaIndex (0,4,9),true,(26067/62500)⟩, ⟨areaIndex (5,7,9),true,(173717/1000000)⟩, ⟨areaIndex (2,7,8),true,(23409/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.support 60 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [33, 31] ⟨areaIndex (0,1,4),true,(36661/250000)⟩, .regular ⟨.polynomial 34,[27],⟨areaIndex (1,2,5),true,(10871/100000)⟩⟩,
   .regular ⟨.polynomial 35,[37],⟨areaIndex (3,4,5),false,(148437/500000)⟩⟩, .regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,5),false,(41149/62500)⟩⟩,
   .regular ⟨.polynomial 36,[32],⟨areaIndex (2,3,4),false,(659309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[389, 29, 432, 48, 37, 42, 402],⟨areaIndex (3,5,7),true,(356731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[390, 30, 433, 49, 437, 28, 400],⟨areaIndex (3,7,8),true,(10321/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[391, 31, 434, 50, 60, 12, 395],⟨areaIndex (5,7,8),true,(29881/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[391, 58, 435, 443, 438, 36, 9],⟨areaIndex (4,5,7),true,(30991/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[391, 28, 21, 440, 436, 56, 9],⟨areaIndex (7,8,9),true,(999/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[389, 12, 428, 35, 449, 42, 440],⟨areaIndex (0,5,7),true,(12199/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[390, 30, 18, 33, 450, 43, 441],⟨areaIndex (0,5,8),true,(186871/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(186871/1000000)⟩, ⟨areaIndex (0,5,7),true,(12199/100000)⟩, ⟨areaIndex (7,8,9),true,(999/8000)⟩,
   ⟨areaIndex (4,5,7),true,(30991/200000)⟩, ⟨areaIndex (5,7,8),true,(29881/200000)⟩, ⟨areaIndex (3,7,8),true,(10321/100000)⟩,
   ⟨areaIndex (3,5,7),true,(356731/1000000)⟩, ⟨areaIndex (2,3,4),false,(659309/1000000)⟩, ⟨areaIndex (2,4,5),false,(41149/62500)⟩,
   ⟨areaIndex (3,4,5),false,(148437/500000)⟩, ⟨areaIndex (1,2,5),true,(10871/100000)⟩, ⟨areaIndex (0,1,4),true,(36661/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[390, 410, 17, 34, 10, 348],⟨areaIndex (2,5,8),false,(81991/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[44, 26, 427, 431, 51, 35],⟨areaIndex (1,3,7),true,(146041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[45, 27, 428, 432, 437, 41, 54],⟨areaIndex (2,7,9),true,(144063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[392, 405, 56, 22, 53, 415],⟨areaIndex (3,4,8),true,(104409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[24, 8, 430, 34, 42, 51, 37],⟨areaIndex (2,3,7),true,(38069/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[25, 9, 431, 35, 40, 414, 411],⟨areaIndex (3,7,9),true,(60591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[354, 12, 425, 1, 16, 55],⟨areaIndex (1,5,7),true,(114827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[355, 13, 426, 2, 355],⟨areaIndex (3,5,7),false,(124731/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 11, 427, 429, 15, 17],⟨areaIndex (3,4,7),false,(514983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 13, 32, 428, 463, 460, 54],⟨areaIndex (0,1,7),true,(125343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 35, 15, 6, 60, 8],⟨areaIndex (1,3,8),true,(170477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 36, 16, 7, 46, 59, 47],⟨areaIndex (1,8,9),true,(4927/20000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(4927/20000)⟩, ⟨areaIndex (1,3,8),true,(170477/1000000)⟩, ⟨areaIndex (0,1,7),true,(125343/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(514983/1000000)⟩, ⟨areaIndex (3,5,7),false,(124731/200000)⟩, ⟨areaIndex (1,5,7),true,(114827/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(60591/500000)⟩, ⟨areaIndex (2,3,7),true,(38069/200000)⟩, ⟨areaIndex (3,4,8),true,(104409/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(144063/1000000)⟩, ⟨areaIndex (1,3,7),true,(146041/1000000)⟩, ⟨areaIndex (2,5,8),false,(81991/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 16, 17, 422, 435, 27, 9],⟨areaIndex (2,8,9),true,(153117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[397, 413, 415, 42, 40, 14, 452],⟨areaIndex (0,7,8),true,(12883/125000)⟩⟩,
   .regular ⟨.polynomial 37,[440, 19],⟨areaIndex (1,3,4),true,(35153/50000)⟩⟩, .regular ⟨.polynomial 38,[441, 20],⟨areaIndex (1,3,5),true,(35153/50000)⟩⟩,
   .regular ⟨.polynomial 39,[442, 18],⟨areaIndex (1,4,9),true,(28989/40000)⟩⟩, .regular ⟨.polynomial 40,[40, 22],⟨areaIndex (2,3,5),true,(43981/62500)⟩⟩,
   .regular ⟨.polynomial 41,[8, 46, 16],⟨areaIndex (0,1,3),true,(15547/40000)⟩⟩, .regular ⟨.polynomial 42,[9, 5, 445],⟨areaIndex (0,1,8),true,(321407/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[463, 20, 430],⟨areaIndex (0,3,5),true,(372871/1000000)⟩⟩, .regular ⟨.polynomial 2,[410, 9, 423],⟨areaIndex (1,4,8),false,(110991/200000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 448, 26],⟨areaIndex (1,5,8),true,(22327/62500)⟩⟩, .regular ⟨.polynomial 61,[16, 59, 45],⟨areaIndex (1,5,9),true,(7044/15625)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(7044/15625)⟩, ⟨areaIndex (1,5,8),true,(22327/62500)⟩, ⟨areaIndex (1,4,8),false,(110991/200000)⟩,
   ⟨areaIndex (0,3,5),true,(372871/1000000)⟩, ⟨areaIndex (0,1,8),true,(321407/1000000)⟩, ⟨areaIndex (0,1,3),true,(15547/40000)⟩,
   ⟨areaIndex (2,3,5),true,(43981/62500)⟩, ⟨areaIndex (1,4,9),true,(28989/40000)⟩, ⟨areaIndex (1,3,5),true,(35153/50000)⟩,
   ⟨areaIndex (1,3,4),true,(35153/50000)⟩, ⟨areaIndex (0,7,8),true,(12883/125000)⟩, ⟨areaIndex (2,8,9),true,(153117/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 47,[445, 443, 27],⟨areaIndex (2,4,5),true,(68191/200000)⟩⟩, .regular ⟨.polynomial 48,[445, 12, 427],⟨areaIndex (2,4,9),true,(339117/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[464, 61, 461, 11, 415],⟨areaIndex (1,2,3),true,(108801/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 453, 16, 457, 5],⟨areaIndex (1,3,7),true,(36597/250000)⟩⟩,
   .regular ⟨.polynomial 6,[458, 16, 11, 454, 6],⟨areaIndex (1,7,9),true,(162733/1000000)⟩⟩, .regular ⟨.polynomial 52,[2, 441, 14, 452, 36],⟨areaIndex (1,3,9),true,(57259/500000)⟩⟩,
   .regular ⟨.polynomial 62,[15, 35, 2, 26, 21],⟨areaIndex (1,3,8),true,(85291/500000)⟩⟩, .regular ⟨.polynomial 53,[13, 36, 26, 441, 23],⟨areaIndex (2,3,8),true,(3621/25000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 45, 474, 15, 424],⟨areaIndex (1,4,5),true,(31959/250000)⟩⟩, .regular ⟨.polynomial 11,[18, 435, 52, 445, 422],⟨areaIndex (3,4,8),true,(104427/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[44, 40, 18, 453, 382],⟨areaIndex (1,5,7),true,(22969/200000)⟩⟩, .regular ⟨.polynomial 13,[54, 435, 12, 437, 53],⟨areaIndex (4,5,8),true,(122413/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(122413/1000000)⟩, ⟨areaIndex (1,5,7),true,(22969/200000)⟩, ⟨areaIndex (3,4,8),true,(104427/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(31959/250000)⟩, ⟨areaIndex (2,3,8),true,(3621/25000)⟩, ⟨areaIndex (1,3,8),true,(85291/500000)⟩,
   ⟨areaIndex (1,3,9),true,(57259/500000)⟩, ⟨areaIndex (1,7,9),true,(162733/1000000)⟩, ⟨areaIndex (1,3,7),true,(36597/250000)⟩,
   ⟨areaIndex (1,2,3),true,(108801/1000000)⟩, ⟨areaIndex (2,4,9),true,(339117/1000000)⟩, ⟨areaIndex (2,4,5),true,(68191/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 54,[20, 475, 445, 26, 6, 37, 424],⟨areaIndex (0,3,7),true,(29347/250000)⟩⟩, .regular ⟨.polynomial 55,[4, 476, 50, 27, 20, 38, 425],⟨areaIndex (0,4,7),true,(142579/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[447, 18, 14, 481, 8, 38, 428],⟨areaIndex (0,8,9),true,(154517/1000000)⟩⟩, .regular ⟨.polynomial 56,[469, 0, 465, 60, 58, 478, 435],⟨areaIndex (4,7,8),true,(115807/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[21, 4, 19, 59, 491, 6, 430],⟨areaIndex (0,4,8),true,(171257/1000000)⟩⟩, .regular ⟨.polynomial 64,[14, 45, 23, 467, 51, 46, 431],⟨areaIndex (2,7,8),true,(93841/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[26, 481, 21, 13, 493, 36, 441],⟨areaIndex (5,7,9),true,(87097/500000)⟩⟩, .regular ⟨.polynomial 27,[2, 4, 445],⟨areaIndex (0,4,9),true,(209387/500000)⟩⟩,
   .regular ⟨.polynomial 28,[434, 13, 454],⟨areaIndex (1,5,8),false,(726589/1000000)⟩⟩, .regular ⟨.polynomial 57,[475, 471, 5],⟨areaIndex (1,4,8),true,(301807/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 435, 448],⟨areaIndex (1,8,9),false,(249749/500000)⟩⟩, .regular ⟨.polynomial 30,[12, 473, 51],⟨areaIndex (1,5,8),true,(1429/4000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(1429/4000)⟩, ⟨areaIndex (1,8,9),false,(249749/500000)⟩, ⟨areaIndex (1,4,8),true,(301807/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(726589/1000000)⟩, ⟨areaIndex (0,4,9),true,(209387/500000)⟩, ⟨areaIndex (5,7,9),true,(87097/500000)⟩,
   ⟨areaIndex (2,7,8),true,(93841/1000000)⟩, ⟨areaIndex (0,4,8),true,(171257/1000000)⟩, ⟨areaIndex (4,7,8),true,(115807/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(154517/1000000)⟩, ⟨areaIndex (0,4,7),true,(142579/1000000)⟩, ⟨areaIndex (0,3,7),true,(29347/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 58,[16, 468, 14],⟨areaIndex (2,3,4),true,(342267/1000000)⟩⟩, .regular ⟨.polynomial 31,[468, 46, 6],⟨areaIndex (2,5,9),true,(411257/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 55, 10],⟨areaIndex (3,4,7),true,(80861/250000)⟩⟩, .regular ⟨.polynomial 33,[15, 453, 451],⟨areaIndex (4,5,9),true,(308413/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[12, 454, 54],⟨areaIndex (4,7,9),true,(166841/500000)⟩⟩, .support 60 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [33, 31] ⟨areaIndex (0,1,4),true,(2941/20000)⟩,
   .regular ⟨.polynomial 34,[27],⟨areaIndex (1,2,5),true,(108801/1000000)⟩⟩, .regular ⟨.polynomial 35,[37],⟨areaIndex (3,4,5),false,(18519/62500)⟩⟩,
   .regular ⟨.polynomial 36,[7],⟨areaIndex (2,4,5),false,(657733/1000000)⟩⟩, .regular ⟨.polynomial 36,[32],⟨areaIndex (2,3,4),false,(131809/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[454, 29, 497, 48, 37, 42, 467],⟨areaIndex (3,5,7),true,(89267/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[455, 30, 498, 49, 502, 28, 465],⟨areaIndex (3,7,8),true,(51647/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(51647/500000)⟩, ⟨areaIndex (3,5,7),true,(89267/250000)⟩, ⟨areaIndex (2,3,4),false,(131809/200000)⟩,
   ⟨areaIndex (2,4,5),false,(657733/1000000)⟩, ⟨areaIndex (3,4,5),false,(18519/62500)⟩, ⟨areaIndex (1,2,5),true,(108801/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(2941/20000)⟩, ⟨areaIndex (4,7,9),true,(166841/500000)⟩, ⟨areaIndex (4,5,9),true,(308413/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(80861/250000)⟩, ⟨areaIndex (2,5,9),true,(411257/1000000)⟩, ⟨areaIndex (2,3,4),true,(342267/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[456, 31, 499, 50, 60, 12, 460],⟨areaIndex (5,7,8),true,(149861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[456, 58, 500, 508, 503, 36, 9],⟨areaIndex (4,5,7),true,(155093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[456, 28, 21, 505, 501, 56, 9],⟨areaIndex (7,8,9),true,(25011/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[454, 12, 493, 35, 514, 42, 505],⟨areaIndex (0,5,7),true,(15263/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[455, 30, 18, 33, 515, 43, 506],⟨areaIndex (0,5,8),true,(187449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[455, 475, 17, 34, 10, 413],⟨areaIndex (2,5,8),false,(655339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[44, 26, 492, 496, 51, 35],⟨areaIndex (1,3,7),true,(29281/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[45, 27, 493, 497, 502, 41, 54],⟨areaIndex (2,7,9),true,(144319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[457, 470, 56, 22, 53, 480],⟨areaIndex (3,4,8),true,(104497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[24, 8, 495, 34, 42, 51, 37],⟨areaIndex (2,3,7),true,(190641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[25, 9, 496, 35, 40, 479, 476],⟨areaIndex (3,7,9),true,(24249/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[419, 12, 490, 1, 16, 55],⟨areaIndex (1,5,7),true,(114921/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(114921/1000000)⟩, ⟨areaIndex (3,7,9),true,(24249/200000)⟩, ⟨areaIndex (2,3,7),true,(190641/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(104497/1000000)⟩, ⟨areaIndex (2,7,9),true,(144319/1000000)⟩, ⟨areaIndex (1,3,7),true,(29281/200000)⟩,
   ⟨areaIndex (2,5,8),false,(655339/1000000)⟩, ⟨areaIndex (0,5,8),true,(187449/1000000)⟩, ⟨areaIndex (0,5,7),true,(15263/125000)⟩,
   ⟨areaIndex (7,8,9),true,(25011/200000)⟩, ⟨areaIndex (4,5,7),true,(155093/1000000)⟩, ⟨areaIndex (5,7,8),true,(149861/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[420, 13, 491, 2, 420],⟨areaIndex (3,5,7),false,(623359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 11, 492, 494, 15, 17],⟨areaIndex (3,4,7),false,(51457/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 13, 32, 493, 528, 525, 54],⟨areaIndex (0,1,7),true,(125413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 35, 15, 6, 60, 8],⟨areaIndex (1,3,8),true,(85431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 36, 16, 7, 46, 59, 47],⟨areaIndex (1,8,9),true,(246801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 16, 17, 487, 500, 27, 9],⟨areaIndex (2,8,9),true,(153393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[462, 478, 480, 42, 40, 14, 517],⟨areaIndex (0,7,8),true,(51571/500000)⟩⟩, .regular ⟨.polynomial 37,[505, 19],⟨areaIndex (1,3,4),true,(87893/125000)⟩⟩,
   .regular ⟨.polynomial 38,[506, 20],⟨areaIndex (1,3,5),true,(87893/125000)⟩⟩, .regular ⟨.polynomial 39,[507, 18],⟨areaIndex (1,4,9),true,(144981/200000)⟩⟩,
   .regular ⟨.polynomial 40,[40, 22],⟨areaIndex (2,3,5),true,(140797/200000)⟩⟩, .regular ⟨.polynomial 41,[8, 46, 16],⟨areaIndex (0,1,3),true,(194603/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(194603/500000)⟩, ⟨areaIndex (2,3,5),true,(140797/200000)⟩, ⟨areaIndex (1,4,9),true,(144981/200000)⟩,
   ⟨areaIndex (1,3,5),true,(87893/125000)⟩, ⟨areaIndex (1,3,4),true,(87893/125000)⟩, ⟨areaIndex (0,7,8),true,(51571/500000)⟩,
   ⟨areaIndex (2,8,9),true,(153393/1000000)⟩, ⟨areaIndex (1,8,9),true,(246801/1000000)⟩, ⟨areaIndex (1,3,8),true,(85431/500000)⟩,
   ⟨areaIndex (0,1,7),true,(125413/1000000)⟩, ⟨areaIndex (3,4,7),false,(51457/100000)⟩, ⟨areaIndex (3,5,7),false,(623359/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 42,[9, 5, 510],⟨areaIndex (0,1,8),true,(64311/200000)⟩⟩, .regular ⟨.polynomial 45,[528, 20, 495],⟨areaIndex (0,3,5),true,(373449/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[475, 9, 488],⟨areaIndex (1,4,8),false,(69313/125000)⟩⟩, .regular ⟨.polynomial 46,[15, 513, 26],⟨areaIndex (1,5,8),true,(178891/500000)⟩⟩,
   .regular ⟨.polynomial 61,[16, 59, 45],⟨areaIndex (1,5,9),true,(56481/125000)⟩⟩, .regular ⟨.polynomial 47,[510, 508, 27],⟨areaIndex (2,4,5),true,(341093/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[510, 12, 492],⟨areaIndex (2,4,9),true,(339393/1000000)⟩⟩, .regular ⟨.polynomial 4,[529, 61, 526, 11, 480],⟨areaIndex (1,2,3),true,(108847/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 518, 16, 522, 5],⟨areaIndex (1,3,7),true,(73293/500000)⟩⟩, .regular ⟨.polynomial 6,[523, 16, 11, 519, 6],⟨areaIndex (1,7,9),true,(40743/250000)⟩⟩,
   .regular ⟨.polynomial 52,[2, 506, 14, 517, 36],⟨areaIndex (1,3,9),true,(57291/500000)⟩⟩, .regular ⟨.polynomial 62,[15, 35, 2, 26, 21],⟨areaIndex (1,3,8),true,(42729/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(42729/250000)⟩, ⟨areaIndex (1,3,9),true,(57291/500000)⟩, ⟨areaIndex (1,7,9),true,(40743/250000)⟩,
   ⟨areaIndex (1,3,7),true,(73293/500000)⟩, ⟨areaIndex (1,2,3),true,(108847/1000000)⟩, ⟨areaIndex (2,4,9),true,(339393/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(341093/1000000)⟩, ⟨areaIndex (1,5,9),true,(56481/125000)⟩, ⟨areaIndex (1,5,8),true,(178891/500000)⟩,
   ⟨areaIndex (1,4,8),false,(69313/125000)⟩, ⟨areaIndex (0,3,5),true,(373449/1000000)⟩, ⟨areaIndex (0,1,8),true,(64311/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 53,[13, 36, 26, 506, 23],⟨areaIndex (2,3,8),true,(18137/125000)⟩⟩, .regular ⟨.polynomial 10,[43, 45, 539, 15, 489],⟨areaIndex (1,4,5),true,(41/320)⟩⟩,
   .regular ⟨.polynomial 11,[18, 500, 52, 510, 487],⟨areaIndex (3,4,8),true,(52253/500000)⟩⟩, .regular ⟨.polynomial 12,[44, 40, 18, 518, 447],⟨areaIndex (1,5,7),true,(11493/100000)⟩⟩,
   .regular ⟨.polynomial 13,[54, 500, 12, 502, 53],⟨areaIndex (4,5,8),true,(61403/500000)⟩⟩, .regular ⟨.polynomial 54,[20, 540, 510, 26, 6, 37, 489],⟨areaIndex (0,3,7),true,(117437/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[4, 541, 50, 27, 20, 38, 490],⟨areaIndex (0,4,7),true,(28567/200000)⟩⟩, .regular ⟨.polynomial 63,[512, 18, 14, 546, 8, 38, 493],⟨areaIndex (0,8,9),true,(77367/500000)⟩⟩,
   .regular ⟨.polynomial 56,[534, 0, 530, 60, 58, 543, 500],⟨areaIndex (4,7,8),true,(116151/1000000)⟩⟩, .regular ⟨.polynomial 21,[21, 4, 19, 59, 556, 6, 495],⟨areaIndex (0,4,8),true,(34383/200000)⟩⟩,
   .regular ⟨.polynomial 64,[14, 45, 23, 532, 51, 46, 496],⟨areaIndex (2,7,8),true,(11743/125000)⟩⟩, .regular ⟨.polynomial 23,[26, 546, 21, 13, 558, 36, 506],⟨areaIndex (5,7,9),true,(43611/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(43611/250000)⟩, ⟨areaIndex (2,7,8),true,(11743/125000)⟩, ⟨areaIndex (0,4,8),true,(34383/200000)⟩,
   ⟨areaIndex (4,7,8),true,(116151/1000000)⟩, ⟨areaIndex (0,8,9),true,(77367/500000)⟩, ⟨areaIndex (0,4,7),true,(28567/200000)⟩,
   ⟨areaIndex (0,3,7),true,(117437/1000000)⟩, ⟨areaIndex (4,5,8),true,(61403/500000)⟩, ⟨areaIndex (1,5,7),true,(11493/100000)⟩,
   ⟨areaIndex (3,4,8),true,(52253/500000)⟩, ⟨areaIndex (1,4,5),true,(41/320)⟩, ⟨areaIndex (2,3,8),true,(18137/125000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 27,[2, 4, 510],⟨areaIndex (0,4,9),true,(419649/1000000)⟩⟩, .regular ⟨.polynomial 28,[499, 13, 519],⟨areaIndex (1,5,8),false,(145251/200000)⟩⟩,
   .regular ⟨.polynomial 57,[540, 536, 5],⟨areaIndex (1,4,8),true,(302151/1000000)⟩⟩, .regular ⟨.polynomial 29,[0, 500, 513],⟨areaIndex (1,8,9),false,(249577/500000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 538, 51],⟨areaIndex (1,5,8),true,(357791/1000000)⟩⟩, .regular ⟨.polynomial 58,[16, 533, 14],⟨areaIndex (2,3,4),true,(171301/500000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 54, 9],⟨areaIndex (3,4,7),true,(323951/1000000)⟩⟩, .regular ⟨.polynomial 33,[14, 517, 515],⟨areaIndex (4,5,9),true,(154403/500000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 518, 53],⟨areaIndex (4,7,9),true,(167103/500000)⟩⟩, .support 60 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [32, 30] ⟨areaIndex (0,1,4),true,(7363/50000)⟩,
   .regular ⟨.polynomial 34,[26],⟨areaIndex (1,2,5),true,(108847/1000000)⟩⟩, .regular ⟨.polynomial 35,[36],⟨areaIndex (3,4,5),false,(59203/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(59203/200000)⟩, ⟨areaIndex (1,2,5),true,(108847/1000000)⟩, ⟨areaIndex (0,1,4),true,(7363/50000)⟩,
   ⟨areaIndex (4,7,9),true,(167103/500000)⟩, ⟨areaIndex (4,5,9),true,(154403/500000)⟩, ⟨areaIndex (3,4,7),true,(323951/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(171301/500000)⟩, ⟨areaIndex (1,5,8),true,(357791/1000000)⟩, ⟨areaIndex (1,8,9),false,(249577/500000)⟩,
   ⟨areaIndex (1,4,8),true,(302151/1000000)⟩, ⟨areaIndex (1,5,8),false,(145251/200000)⟩, ⟨areaIndex (0,4,9),true,(419649/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 36,[6],⟨areaIndex (2,4,5),false,(328699/500000)⟩⟩, .regular ⟨.polynomial 36,[31],⟨areaIndex (2,3,4),false,(658907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[518, 28, 561, 47, 36, 41, 531],⟨areaIndex (3,5,7),true,(71449/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[519, 29, 562, 48, 566, 27, 529],⟨areaIndex (3,7,8),true,(103339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[520, 30, 563, 49, 59, 11, 524],⟨areaIndex (5,7,8),true,(150099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[520, 57, 564, 572, 567, 35, 9],⟨areaIndex (4,5,7),true,(31033/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[520, 27, 20, 569, 565, 55, 9],⟨areaIndex (7,8,9),true,(125147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[518, 12, 557, 34, 578, 41, 569],⟨areaIndex (0,5,7),true,(30541/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[519, 29, 17, 32, 579, 42, 570],⟨areaIndex (0,5,8),true,(23469/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[519, 539, 16, 33, 10, 477],⟨areaIndex (2,5,8),false,(655029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[43, 25, 556, 560, 50, 34],⟨areaIndex (1,3,7),true,(29319/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[44, 26, 557, 561, 566, 40, 53],⟨areaIndex (2,7,9),true,(144453/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(144453/1000000)⟩, ⟨areaIndex (1,3,7),true,(29319/200000)⟩, ⟨areaIndex (2,5,8),false,(655029/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(23469/125000)⟩, ⟨areaIndex (0,5,7),true,(30541/250000)⟩, ⟨areaIndex (7,8,9),true,(125147/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(31033/200000)⟩, ⟨areaIndex (5,7,8),true,(150099/1000000)⟩, ⟨areaIndex (3,7,8),true,(103339/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(71449/200000)⟩, ⟨areaIndex (2,3,4),false,(658907/1000000)⟩, ⟨areaIndex (2,4,5),false,(328699/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[521, 534, 55, 21, 52, 544],⟨areaIndex (3,4,8),true,(52271/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[23, 8, 559, 33, 41, 50, 36],⟨areaIndex (2,3,7),true,(190793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[24, 9, 560, 34, 39, 543, 540],⟨areaIndex (3,7,9),true,(60639/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[483, 12, 554, 1, 16, 54],⟨areaIndex (1,5,7),true,(114969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[484, 13, 555, 2, 484],⟨areaIndex (3,5,7),false,(623207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 11, 556, 558, 15, 17],⟨areaIndex (3,4,7),false,(514357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 13, 31, 557, 592, 589, 53],⟨areaIndex (0,1,7),true,(125449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 34, 15, 6, 59, 8],⟨areaIndex (1,3,8),true,(171063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 35, 16, 7, 45, 58, 46],⟨areaIndex (1,8,9),true,(61759/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[525, 541, 543, 40, 38, 13, 580],⟨areaIndex (0,7,8),true,(103183/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[568, 18],⟨areaIndex (1,3,4),true,(703189/1000000)⟩⟩, .regular ⟨.polynomial 38,[569, 19],⟨areaIndex (1,3,5),true,(703189/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(703189/1000000)⟩, ⟨areaIndex (1,3,4),true,(703189/1000000)⟩, ⟨areaIndex (0,7,8),true,(103183/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(61759/250000)⟩, ⟨areaIndex (1,3,8),true,(171063/1000000)⟩, ⟨areaIndex (0,1,7),true,(125449/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(514357/1000000)⟩, ⟨areaIndex (3,5,7),false,(623207/1000000)⟩, ⟨areaIndex (1,5,7),true,(114969/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(60639/500000)⟩, ⟨areaIndex (2,3,7),true,(190793/1000000)⟩, ⟨areaIndex (3,4,8),true,(52271/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 39,[570, 17],⟨areaIndex (1,4,9),true,(724997/1000000)⟩⟩, .regular ⟨.polynomial 40,[38, 21],⟨areaIndex (2,3,5),true,(704133/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[7, 44, 15],⟨areaIndex (0,1,3),true,(389481/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 5, 573],⟨areaIndex (0,1,8),true,(10051/31250)⟩⟩,
   .regular ⟨.polynomial 45,[591, 19, 558],⟨areaIndex (0,3,5),true,(46719/125000)⟩⟩, .regular ⟨.polynomial 2,[538, 8, 551],⟨areaIndex (1,4,8),false,(554269/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 576, 25],⟨areaIndex (1,5,8),true,(89517/250000)⟩⟩, .regular ⟨.polynomial 61,[15, 57, 43],⟨areaIndex (1,5,9),true,(90477/200000)⟩⟩,
   .regular ⟨.polynomial 47,[573, 571, 26],⟨areaIndex (2,4,5),true,(68233/200000)⟩⟩, .regular ⟨.polynomial 4,[591, 58, 588, 10, 542],⟨areaIndex (1,2,3),true,(13609/125000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 580, 14, 584, 4],⟨areaIndex (1,3,7),true,(146689/1000000)⟩⟩, .regular ⟨.polynomial 6,[585, 14, 10, 581, 5],⟨areaIndex (1,7,9),true,(20387/125000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(20387/125000)⟩, ⟨areaIndex (1,3,7),true,(146689/1000000)⟩, ⟨areaIndex (1,2,3),true,(13609/125000)⟩,
   ⟨areaIndex (2,4,5),true,(68233/200000)⟩, ⟨areaIndex (1,5,9),true,(90477/200000)⟩, ⟨areaIndex (1,5,8),true,(89517/250000)⟩,
   ⟨areaIndex (1,4,8),false,(554269/1000000)⟩, ⟨areaIndex (0,3,5),true,(46719/125000)⟩, ⟨areaIndex (0,1,8),true,(10051/31250)⟩,
   ⟨areaIndex (0,1,3),true,(389481/1000000)⟩, ⟨areaIndex (2,3,5),true,(704133/1000000)⟩, ⟨areaIndex (1,4,9),true,(724997/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 52,[2, 568, 13, 579, 34],⟨areaIndex (1,3,9),true,(14327/125000)⟩⟩, .regular ⟨.polynomial 62,[14, 33, 2, 24, 19],⟨areaIndex (1,3,8),true,(171091/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[12, 34, 24, 568, 21],⟨areaIndex (2,3,8),true,(145229/1000000)⟩⟩, .regular ⟨.polynomial 10,[41, 43, 601, 14, 551],⟨areaIndex (1,4,5),true,(64137/500000)⟩⟩,
   .regular ⟨.polynomial 11,[17, 562, 49, 572, 549],⟨areaIndex (3,4,8),true,(52273/500000)⟩⟩, .regular ⟨.polynomial 12,[42, 38, 17, 580, 509],⟨areaIndex (1,5,7),true,(57487/500000)⟩⟩,
   .regular ⟨.polynomial 13,[51, 562, 11, 564, 50],⟨areaIndex (4,5,8),true,(1922/15625)⟩⟩, .regular ⟨.polynomial 54,[19, 602, 572, 24, 6, 35, 551],⟨areaIndex (0,3,7),true,(117463/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[4, 603, 48, 25, 19, 36, 552],⟨areaIndex (0,4,7),true,(142967/1000000)⟩⟩, .regular ⟨.polynomial 63,[574, 17, 13, 608, 8, 36, 555],⟨areaIndex (0,8,9),true,(4839/31250)⟩⟩,
   .regular ⟨.polynomial 56,[596, 0, 592, 57, 55, 605, 562],⟨areaIndex (4,7,8),true,(14541/125000)⟩⟩, .regular ⟨.polynomial 21,[20, 4, 18, 56, 618, 6, 557],⟨areaIndex (0,4,8),true,(86127/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(86127/500000)⟩, ⟨areaIndex (4,7,8),true,(14541/125000)⟩, ⟨areaIndex (0,8,9),true,(4839/31250)⟩,
   ⟨areaIndex (0,4,7),true,(142967/1000000)⟩, ⟨areaIndex (0,3,7),true,(117463/1000000)⟩, ⟨areaIndex (4,5,8),true,(1922/15625)⟩,
   ⟨areaIndex (1,5,7),true,(57487/500000)⟩, ⟨areaIndex (3,4,8),true,(52273/500000)⟩, ⟨areaIndex (1,4,5),true,(64137/500000)⟩,
   ⟨areaIndex (2,3,8),true,(145229/1000000)⟩, ⟨areaIndex (1,3,8),true,(171091/1000000)⟩, ⟨areaIndex (1,3,9),true,(14327/125000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 64,[14, 43, 22, 594, 49, 44, 558],⟨areaIndex (2,7,8),true,(46999/500000)⟩⟩, .regular ⟨.polynomial 23,[25, 608, 20, 13, 620, 34, 568],⟨areaIndex (5,7,9),true,(6983/40000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 4, 572],⟨areaIndex (0,4,9),true,(210051/500000)⟩⟩, .regular ⟨.polynomial 28,[561, 13, 581],⟨areaIndex (1,5,8),false,(2269/3125)⟩⟩,
   .regular ⟨.polynomial 57,[602, 598, 5],⟨areaIndex (1,4,8),true,(37791/125000)⟩⟩, .regular ⟨.polynomial 30,[11, 599, 48],⟨areaIndex (1,5,8),true,(358073/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[15, 594, 13],⟨areaIndex (2,3,4),true,(13711/40000)⟩⟩, .regular ⟨.polynomial 32,[14, 51, 8],⟨areaIndex (3,4,7),true,(324213/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 578, 576],⟨areaIndex (4,5,9),true,(19313/62500)⟩⟩, .regular ⟨.polynomial 59,[10, 579, 50],⟨areaIndex (4,7,9),true,(13379/40000)⟩⟩,
   .regular ⟨.polynomial 34,[24],⟨areaIndex (1,2,5),true,(13609/125000)⟩⟩, .regular ⟨.polynomial 35,[33],⟨areaIndex (3,4,5),false,(295867/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(295867/1000000)⟩, ⟨areaIndex (1,2,5),true,(13609/125000)⟩, ⟨areaIndex (4,7,9),true,(13379/40000)⟩,
   ⟨areaIndex (4,5,9),true,(19313/62500)⟩, ⟨areaIndex (3,4,7),true,(324213/1000000)⟩, ⟨areaIndex (2,3,4),true,(13711/40000)⟩,
   ⟨areaIndex (1,5,8),true,(358073/1000000)⟩, ⟨areaIndex (1,4,8),true,(37791/125000)⟩, ⟨areaIndex (1,5,8),false,(2269/3125)⟩,
   ⟨areaIndex (0,4,9),true,(210051/500000)⟩, ⟨areaIndex (5,7,9),true,(6983/40000)⟩, ⟨areaIndex (2,7,8),true,(46999/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 36,[5],⟨areaIndex (2,4,5),false,(26289/40000)⟩⟩, .regular ⟨.polynomial 36,[28],⟨areaIndex (2,3,4),false,(131767/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[578, 26, 621, 43, 33, 38, 591],⟨areaIndex (3,5,7),true,(178669/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[579, 27, 622, 44, 626, 25, 589],⟨areaIndex (3,7,8),true,(51681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[580, 28, 623, 45, 55, 10, 584],⟨areaIndex (5,7,8),true,(9389/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[580, 53, 624, 632, 627, 32, 8],⟨areaIndex (4,5,7),true,(155201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[580, 25, 18, 629, 625, 51, 8],⟨areaIndex (7,8,9),true,(62597/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[578, 11, 617, 32, 638, 38, 629],⟨areaIndex (0,5,7),true,(24439/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[579, 27, 15, 30, 639, 39, 630],⟨areaIndex (0,5,8),true,(18791/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[579, 599, 15, 31, 10, 537],⟨areaIndex (2,5,8),false,(327433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[40, 23, 616, 620, 47, 32],⟨areaIndex (1,3,7),true,(73347/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[580, 593, 50, 18, 48, 603],⟨areaIndex (3,4,8),true,(20913/200000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(20913/200000)⟩, ⟨areaIndex (1,3,7),true,(73347/500000)⟩, ⟨areaIndex (2,5,8),false,(327433/500000)⟩,
   ⟨areaIndex (0,5,8),true,(18791/100000)⟩, ⟨areaIndex (0,5,7),true,(24439/200000)⟩, ⟨areaIndex (7,8,9),true,(62597/500000)⟩,
   ⟨areaIndex (4,5,7),true,(155201/1000000)⟩, ⟨areaIndex (5,7,8),true,(9389/62500)⟩, ⟨areaIndex (3,7,8),true,(51681/500000)⟩,
   ⟨areaIndex (3,5,7),true,(178669/500000)⟩, ⟨areaIndex (2,3,4),false,(131767/200000)⟩, ⟨areaIndex (2,4,5),false,(26289/40000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[20, 7, 618, 30, 38, 46, 33],⟨areaIndex (2,3,7),true,(190873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[541, 10, 612, 0, 14, 49],⟨areaIndex (1,5,7),true,(22999/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[542, 11, 613, 1, 542],⟨areaIndex (3,5,7),false,(623127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 9, 614, 616, 13, 15],⟨areaIndex (3,4,7),false,(257123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 11, 27, 615, 650, 647, 48],⟨areaIndex (0,1,7),true,(31367/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 30, 13, 5, 54, 6],⟨areaIndex (1,3,8),true,(171167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 31, 14, 6, 41, 53, 42],⟨areaIndex (1,8,9),true,(123579/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[583, 599, 601, 36, 34, 11, 638],⟨areaIndex (0,7,8),true,(25801/250000)⟩⟩,
   .regular ⟨.polynomial 37,[626, 16],⟨areaIndex (1,3,4),true,(175803/250000)⟩⟩, .regular ⟨.polynomial 38,[627, 17],⟨areaIndex (1,3,5),true,(175803/250000)⟩⟩,
   .regular ⟨.polynomial 39,[628, 15],⟨areaIndex (1,4,9),true,(181261/250000)⟩⟩, .regular ⟨.polynomial 40,[34, 19],⟨areaIndex (2,3,5),true,(70421/100000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(70421/100000)⟩, ⟨areaIndex (1,4,9),true,(181261/250000)⟩, ⟨areaIndex (1,3,5),true,(175803/250000)⟩,
   ⟨areaIndex (1,3,4),true,(175803/250000)⟩, ⟨areaIndex (0,7,8),true,(25801/250000)⟩, ⟨areaIndex (1,8,9),true,(123579/500000)⟩,
   ⟨areaIndex (1,3,8),true,(171167/1000000)⟩, ⟨areaIndex (0,1,7),true,(31367/250000)⟩, ⟨areaIndex (3,4,7),false,(257123/500000)⟩,
   ⟨areaIndex (3,5,7),false,(623127/1000000)⟩, ⟨areaIndex (1,5,7),true,(22999/200000)⟩, ⟨areaIndex (2,3,7),true,(190873/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 42,[7, 4, 630],⟨areaIndex (0,1,8),true,(40209/125000)⟩⟩, .regular ⟨.polynomial 65,[652, 41, 12],⟨areaIndex (0,2,3),true,(50167/125000)⟩⟩,
   .regular ⟨.polynomial 45,[649, 17, 616],⟨areaIndex (0,3,5),true,(37391/100000)⟩⟩, .regular ⟨.polynomial 2,[596, 8, 609],⟨areaIndex (1,4,8),false,(554147/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 52, 38],⟨areaIndex (1,5,9),true,(226333/500000)⟩⟩, .regular ⟨.polynomial 4,[647, 52, 644, 8, 598],⟨areaIndex (1,2,3),true,(21777/200000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 636, 12, 640, 2],⟨areaIndex (1,3,7),true,(146743/1000000)⟩⟩, .regular ⟨.polynomial 6,[641, 12, 8, 637, 3],⟨areaIndex (1,7,9),true,(4079/25000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 621, 5, 635, 560],⟨areaIndex (0,3,9),true,(161793/1000000)⟩⟩, .regular ⟨.polynomial 52,[3, 625, 12, 636, 31],⟨areaIndex (1,3,9),true,(57317/500000)⟩⟩,
   .regular ⟨.polynomial 62,[13, 30, 3, 22, 18],⟨areaIndex (1,3,8),true,(171181/1000000)⟩⟩, .regular ⟨.polynomial 53,[11, 31, 22, 625, 20],⟨areaIndex (2,3,8),true,(145299/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(145299/1000000)⟩, ⟨areaIndex (1,3,8),true,(171181/1000000)⟩, ⟨areaIndex (1,3,9),true,(57317/500000)⟩,
   ⟨areaIndex (0,3,9),true,(161793/1000000)⟩, ⟨areaIndex (1,7,9),true,(4079/25000)⟩, ⟨areaIndex (1,3,7),true,(146743/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(21777/200000)⟩, ⟨areaIndex (1,5,9),true,(226333/500000)⟩, ⟨areaIndex (1,4,8),false,(554147/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(37391/100000)⟩, ⟨areaIndex (0,2,3),true,(50167/125000)⟩, ⟨areaIndex (0,1,8),true,(40209/125000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 12,[37, 33, 14, 635, 564],⟨areaIndex (1,5,7),true,(114997/1000000)⟩⟩, .regular ⟨.polynomial 63,[626, 12, 8, 660, 3, 28, 607],⟨areaIndex (0,8,9),true,(154907/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[648, 0, 644, 47, 45, 657, 614],⟨areaIndex (4,7,8),true,(5821/50000)⟩⟩, .regular ⟨.polynomial 28,[609, 4, 629],⟨areaIndex (1,5,8),false,(72599/100000)⟩⟩,
   .regular ⟨.polynomial 57,[650, 646, 1],⟨areaIndex (1,4,8),true,(15121/50000)⟩⟩, .regular ⟨.polynomial 30,[4, 647, 36],⟨areaIndex (1,5,8),true,(358221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[618, 10, 661, 25, 33, 0, 622],⟨areaIndex (5,7,8),true,(150289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 0, 649, 6, 13, 19, 7],⟨areaIndex (2,3,7),true,(95457/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(95457/500000)⟩, ⟨areaIndex (5,7,8),true,(150289/1000000)⟩, ⟨areaIndex (1,5,8),true,(358221/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(15121/50000)⟩, ⟨areaIndex (1,5,8),false,(72599/100000)⟩, ⟨areaIndex (4,7,8),true,(5821/50000)⟩,
   ⟨areaIndex (0,8,9),true,(154907/1000000)⟩, ⟨areaIndex (1,5,7),true,(114997/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(37391/100000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(161793/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(175803/250000)⟩, ⟨areaIndex (1,4,8),true,(15121/50000)⟩,
   ⟨areaIndex (1,4,9),true,(181261/250000)⟩, ⟨areaIndex (2,3,7),true,(95457/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩]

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
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmpmStage0
