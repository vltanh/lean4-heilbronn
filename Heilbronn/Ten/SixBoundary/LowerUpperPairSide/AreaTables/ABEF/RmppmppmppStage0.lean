module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmppStage0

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
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(45251555737/50000000000)⟩, ⟨areaIndex (2,3,5),false,(192844673/200000000)⟩, ⟨areaIndex (1,5,9),false,(48695364337/50000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,9),false,(175210836373/250000000000)⟩,
   ⟨areaIndex (0,1,5),false,(125189806743/250000000000)⟩, ⟨areaIndex (0,1,4),false,(142239/250000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (125189806743/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (1,5,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,5,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,1,2,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 3 1 4 8 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 9 2 4 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 4 0 3 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 0 5 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 4 3 5 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 8 2 5 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 5 1 3 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 5 1 7 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 4 1 5 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 9 0 1 3 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 5 9 0 1 4 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 5 9 0 2 3 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,1,7,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,2,7,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,5,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,4,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,1,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,1,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,1,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,9) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,5,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,3,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,5,8) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,4,5) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (3,4,7) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 0 4 2 3 5 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 7 1 3 4 5

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 0 7 1 3 4 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 0 8 1 3 4 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 0 9 1 2 5 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 0 9 1 4 7 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 0 9 1 5 7 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 4 7 0 1 3 5

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 5 9 2 3 7 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 8 9 1 3 4 5

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,4,8,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,5,8,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,3,4,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (1,4,7,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (5,7,8,9)

def clause69 : Clause := [(relation69.index facts false).getD []]

def terms70 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation71 : Relation := .fan (3,5,7) 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (4,7,9) 8

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (5,7,9) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 1 8 2 3 5 7

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 2 7 0 1 5 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 4 7 0 1 5 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (1,4,8,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (4,7,8,9)

def clause79 : Clause := [(relation79.index facts false).getD []]

def terms80 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation81 : Relation := .six 7 8 1 2 5 9

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (2,3,4) 8

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 8 9 2 3 4 5

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (0,2,3,7)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (0,2,7,8)

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 0 8 2 3 5 9

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .affine (2,3,5,7)

def clause87 : Clause := [(relation87.index facts true).getD []]

def terms88 : SignedPoly := [((-1),[(4,5,7),(1,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(1,4,5)])]

def clause88 : Clause := [(terms88.index facts).getD []]

theorem clause88_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause88).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms88 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms88,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation89 : Relation := .affine (0,3,4,7)

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .affine (1,5,8,9)

def clause91 : Clause := [(relation91.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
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
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   clause70_holds S hs,
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   clause80_holds S hs,
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   clause88_holds S hs,
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 37, 15],⟨areaIndex (1,5,8),false,(196977/250000)⟩⟩, .regular ⟨.polynomial 1,[1, 29, 16],⟨areaIndex (2,5,8),false,(89879/125000)⟩⟩,
   .regular ⟨.polynomial 2,[53, 47, 50, 49, 5],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 3,[73, 33, 65, 51, 13],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 4,[73, 30, 62, 51, 13],⟨areaIndex (1,3,8),true,(106603/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 21, 44, 36, 5],⟨areaIndex (1,5,7),true,(51913/500000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 30, 36, 33, 7],⟨areaIndex (4,5,9),true,(46923/500000)⟩⟩, .regular ⟨.polynomial 7,[49, 64, 25, 76, 48, 65, 16],⟨areaIndex (1,8,9),true,(13717/100000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 60, 39, 63, 41, 62, 18],⟨areaIndex (4,5,7),true,(56081/500000)⟩⟩, .regular ⟨.polynomial 9,[67, 50, 30, 77, 66, 51, 14],⟨areaIndex (0,8,9),true,(56087/500000)⟩⟩,
   .regular ⟨.polynomial 10,[25, 78, 0, 54, 64, 52, 13],⟨areaIndex (0,5,8),true,(111289/1000000)⟩⟩, .regular ⟨.polynomial 11,[26, 58, 32, 55, 35, 53, 14],⟨areaIndex (3,5,8),true,(56087/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(56087/500000)⟩, ⟨areaIndex (0,5,8),true,(111289/1000000)⟩, ⟨areaIndex (0,8,9),true,(56087/500000)⟩,
   ⟨areaIndex (4,5,7),true,(56081/500000)⟩, ⟨areaIndex (1,8,9),true,(13717/100000)⟩, ⟨areaIndex (4,5,9),true,(46923/500000)⟩,
   ⟨areaIndex (1,5,7),true,(51913/500000)⟩, ⟨areaIndex (1,3,8),true,(106603/1000000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (2,5,8),false,(89879/125000)⟩, ⟨areaIndex (1,5,8),false,(196977/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 4, 28, 61, 42, 50, 11],⟨areaIndex (2,7,9),true,(131037/1000000)⟩⟩, .regular ⟨.polynomial 13,[36, 9, 51, 49, 8, 44, 11],⟨areaIndex (1,3,7),true,(11719/100000)⟩⟩,
   .regular ⟨.polynomial 14,[52, 44, 28, 10, 6, 45, 12],⟨areaIndex (1,7,9),true,(15143/125000)⟩⟩, .regular ⟨.polynomial 15,[55, 40, 30, 62, 7, 42, 17],⟨areaIndex (3,4,8),true,(106011/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[85, 34, 74, 57, 81, 41, 23],⟨areaIndex (1,3,8),true,(132293/1000000)⟩⟩, .regular ⟨.polynomial 17,[85, 32, 59, 71, 82, 10, 19],⟨areaIndex (0,4,8),true,(14613/125000)⟩⟩,
   .regular ⟨.polynomial 18,[82, 33, 76, 48, 78, 42, 24],⟨areaIndex (2,3,8),true,(132293/1000000)⟩⟩, .regular ⟨.polynomial 19,[85, 71, 4],⟨areaIndex (0,1,9),true,(38393/125000)⟩⟩,
   .regular ⟨.polynomial 20,[81, 72, 7],⟨areaIndex (0,2,9),true,(317037/1000000)⟩⟩, .regular ⟨.polynomial 21,[79, 3, 5],⟨areaIndex (0,3,4),true,(63183/200000)⟩⟩,
   .regular ⟨.polynomial 22,[80, 11, 10],⟨areaIndex (0,3,5),true,(316463/1000000)⟩⟩, .regular ⟨.polynomial 23,[17, 61, 40],⟨areaIndex (1,5,8),true,(144913/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(144913/500000)⟩, ⟨areaIndex (0,3,5),true,(316463/1000000)⟩, ⟨areaIndex (0,3,4),true,(63183/200000)⟩,
   ⟨areaIndex (0,2,9),true,(317037/1000000)⟩, ⟨areaIndex (0,1,9),true,(38393/125000)⟩, ⟨areaIndex (2,3,8),true,(132293/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(14613/125000)⟩, ⟨areaIndex (1,3,8),true,(132293/1000000)⟩, ⟨areaIndex (3,4,8),true,(106011/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(15143/125000)⟩, ⟨areaIndex (1,3,7),true,(11719/100000)⟩, ⟨areaIndex (2,7,9),true,(131037/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[5, 56, 8],⟨areaIndex (2,3,4),true,(41413/125000)⟩⟩, .regular ⟨.polynomial 25,[58, 56, 16],⟨areaIndex (2,4,5),true,(149081/500000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 49, 46],⟨areaIndex (3,4,7),true,(292011/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 50, 44],⟨areaIndex (3,5,7),true,(149087/500000)⟩⟩,
   .regular ⟨.polynomial 28,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 28,[65],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,5),false,(83587/125000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,3,4),false,(350919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[42, 19, 84, 93, 90, 13, 53],⟨areaIndex (3,7,8),true,(19653/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[43, 20, 85, 94, 89, 7, 26],⟨areaIndex (4,5,7),true,(60303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[43, 18, 16, 92, 14, 79, 75],⟨areaIndex (1,8,9),true,(18559/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[44, 19, 17, 93, 87, 57, 54],⟨areaIndex (7,8,9),true,(56689/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(56689/500000)⟩, ⟨areaIndex (1,8,9),true,(18559/100000)⟩, ⟨areaIndex (4,5,7),true,(60303/500000)⟩,
   ⟨areaIndex (3,7,8),true,(19653/200000)⟩, ⟨areaIndex (2,3,4),false,(350919/500000)⟩, ⟨areaIndex (2,4,5),false,(83587/125000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,7),true,(149087/500000)⟩,
   ⟨areaIndex (3,4,7),true,(292011/1000000)⟩, ⟨areaIndex (2,4,5),true,(149081/500000)⟩, ⟨areaIndex (2,3,4),true,(41413/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[44, 24, 25, 94, 15, 71, 66],⟨areaIndex (2,8,9),true,(92529/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[43, 52, 27, 26, 104, 39],⟨areaIndex (1,5,8),false,(92131/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[44, 53, 28, 27, 16, 65, 63],⟨areaIndex (3,4,8),true,(58277/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[44, 12, 82, 25, 106, 16, 95],⟨areaIndex (0,5,7),true,(58119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[45, 1, 82, 23, 107, 17, 96],⟨areaIndex (0,5,8),true,(81357/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[46, 2, 83, 24, 46],⟨areaIndex (1,4,8),false,(322729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[0, 62, 80, 85, 89, 25],⟨areaIndex (1,3,7),true,(23811/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[1, 63, 81, 86, 84, 8],⟨areaIndex (1,7,9),true,(63367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[6, 61, 82, 38, 41, 80, 25],⟨areaIndex (2,3,7),true,(90183/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[7, 62, 83, 39, 93, 75, 8],⟨areaIndex (2,7,9),true,(181801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,0,1, true⟩,[48, 61, 11, 22, 58, 57],⟨areaIndex (0,1,8),false,(595791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[49, 62, 12, 23, 43, 47],⟨areaIndex (2,5,8),false,(636073/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(636073/1000000)⟩, ⟨areaIndex (0,1,8),false,(595791/1000000)⟩, ⟨areaIndex (2,7,9),true,(181801/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(90183/500000)⟩, ⟨areaIndex (1,7,9),true,(63367/500000)⟩, ⟨areaIndex (1,3,7),true,(23811/200000)⟩,
   ⟨areaIndex (1,4,8),false,(322729/500000)⟩, ⟨areaIndex (0,5,8),true,(81357/500000)⟩, ⟨areaIndex (0,5,7),true,(58119/500000)⟩,
   ⟨areaIndex (3,4,8),true,(58277/500000)⟩, ⟨areaIndex (1,5,8),false,(92131/125000)⟩, ⟨areaIndex (2,8,9),true,(92529/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[50, 63, 13, 24, 95, 75, 73],⟨areaIndex (3,4,8),true,(15039/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[20, 21, 80, 4, 45, 95],⟨areaIndex (1,5,7),true,(10583/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[21, 22, 81, 5, 21],⟨areaIndex (3,5,7),false,(316817/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[22, 23, 82, 6, 51, 75],⟨areaIndex (5,7,9),false,(622723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[21, 18, 83, 85, 20, 22],⟨areaIndex (3,4,7),false,(549177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 70, 82, 84, 123, 120, 118],⟨areaIndex (0,1,7),true,(60097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 74, 21, 5, 101, 11],⟨areaIndex (1,3,8),true,(156781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 75, 22, 6, 100, 96, 11],⟨areaIndex (1,8,9),true,(8391/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 73, 23, 44, 91, 86, 10],⟨areaIndex (2,8,9),true,(50481/250000)⟩⟩, .regular ⟨.polynomial 30,[95, 24],⟨areaIndex (1,3,4),true,(139623/200000)⟩⟩,
   .regular ⟨.polynomial 31,[96, 22],⟨areaIndex (1,4,9),true,(178307/250000)⟩⟩, .regular ⟨.polynomial 32,[97, 23],⟨areaIndex (1,5,9),true,(178307/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(178307/250000)⟩, ⟨areaIndex (1,4,9),true,(178307/250000)⟩, ⟨areaIndex (1,3,4),true,(139623/200000)⟩,
   ⟨areaIndex (2,8,9),true,(50481/250000)⟩, ⟨areaIndex (1,8,9),true,(8391/40000)⟩, ⟨areaIndex (1,3,8),true,(156781/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(60097/500000)⟩, ⟨areaIndex (3,4,7),false,(549177/1000000)⟩, ⟨areaIndex (5,7,9),false,(622723/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(316817/500000)⟩, ⟨areaIndex (1,5,7),true,(10583/100000)⟩, ⟨areaIndex (3,4,8),true,(15039/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[89, 27],⟨areaIndex (2,3,5),true,(139623/200000)⟩⟩, .regular ⟨.polynomial 34,[90, 25],⟨areaIndex (2,5,9),true,(178307/250000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 121, 19],⟨areaIndex (0,1,3),true,(332249/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 116, 101],⟨areaIndex (0,1,8),true,(153097/500000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 116, 20],⟨areaIndex (0,1,9),true,(42491/125000)⟩⟩, .regular ⟨.polynomial 38,[126, 124, 20],⟨areaIndex (0,2,3),true,(183183/500000)⟩⟩,
   .regular ⟨.polynomial 39,[127, 118, 20],⟨areaIndex (0,2,9),true,(367801/1000000)⟩⟩, .regular ⟨.polynomial 40,[125, 49, 18],⟨areaIndex (0,3,4),true,(180147/500000)⟩⟩,
   .regular ⟨.polynomial 40,[77, 126, 19],⟨areaIndex (0,4,8),false,(605451/1000000)⟩⟩, .regular ⟨.polynomial 41,[127, 28, 57],⟨areaIndex (0,3,5),true,(22993/62500)⟩⟩,
   .regular ⟨.polynomial 42,[29, 60, 85],⟨areaIndex (0,5,9),true,(22993/62500)⟩⟩, .regular ⟨.polynomial 43,[76, 113, 22],⟨areaIndex (1,3,8),false,(92983/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(92983/200000)⟩, ⟨areaIndex (0,5,9),true,(22993/62500)⟩, ⟨areaIndex (0,3,5),true,(22993/62500)⟩,
   ⟨areaIndex (0,4,8),false,(605451/1000000)⟩, ⟨areaIndex (0,3,4),true,(180147/500000)⟩, ⟨areaIndex (0,2,9),true,(367801/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(183183/500000)⟩, ⟨areaIndex (0,1,9),true,(42491/125000)⟩, ⟨areaIndex (0,1,8),true,(153097/500000)⟩,
   ⟨areaIndex (0,1,3),true,(332249/1000000)⟩, ⟨areaIndex (2,5,9),true,(178307/250000)⟩, ⟨areaIndex (2,3,5),true,(139623/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 43,[77, 17, 23],⟨areaIndex (1,4,8),false,(293567/500000)⟩⟩, .regular ⟨.polynomial 44,[23, 111, 90],⟨areaIndex (1,5,8),true,(29183/100000)⟩⟩,
   .regular ⟨.polynomial 0,[76, 18, 89],⟨areaIndex (1,5,8),false,(671133/1000000)⟩⟩, .regular ⟨.polynomial 45,[108, 106, 41],⟨areaIndex (2,4,5),true,(153303/500000)⟩⟩,
   .regular ⟨.polynomial 1,[76, 19, 91],⟨areaIndex (2,5,8),false,(152527/250000)⟩⟩, .regular ⟨.polynomial 46,[28, 44, 97],⟨areaIndex (3,4,7),true,(68331/200000)⟩⟩,
   .regular ⟨.polynomial 47,[148, 7, 145, 11, 89],⟨areaIndex (0,2,5),true,(97623/1000000)⟩⟩, .regular ⟨.polynomial 2,[130, 124, 127, 21, 82],⟨areaIndex (1,2,3),true,(101611/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 118, 25, 123, 7],⟨areaIndex (1,3,7),true,(33853/250000)⟩⟩, .regular ⟨.polynomial 3,[151, 19, 2, 129, 91],⟨areaIndex (1,2,5),true,(54329/500000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 107, 14, 117, 50],⟨areaIndex (0,3,9),true,(96289/1000000)⟩⟩, .regular ⟨.polynomial 50,[3, 108, 25, 118, 51],⟨areaIndex (1,3,9),true,(105971/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(105971/1000000)⟩, ⟨areaIndex (0,3,9),true,(96289/1000000)⟩, ⟨areaIndex (1,2,5),true,(54329/500000)⟩,
   ⟨areaIndex (1,3,7),true,(33853/250000)⟩, ⟨areaIndex (1,2,3),true,(101611/1000000)⟩, ⟨areaIndex (0,2,5),true,(97623/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(68331/200000)⟩, ⟨areaIndex (2,5,8),false,(152527/250000)⟩, ⟨areaIndex (2,4,5),true,(153303/500000)⟩,
   ⟨areaIndex (1,5,8),false,(671133/1000000)⟩, ⟨areaIndex (1,5,8),true,(29183/100000)⟩, ⟨areaIndex (1,4,8),false,(293567/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 51,[26, 51, 3, 35, 31],⟨areaIndex (1,3,8),true,(40499/250000)⟩⟩, .regular ⟨.polynomial 52,[24, 110, 120, 112, 53],⟨areaIndex (3,5,9),true,(10483/100000)⟩⟩,
   .regular ⟨.polynomial 53,[153, 24, 15, 4, 88],⟨areaIndex (0,2,5),true,(3411/31250)⟩⟩, .regular ⟨.polynomial 6,[11, 1, 25, 114, 58],⟨areaIndex (4,5,9),true,(13571/125000)⟩⟩,
   .regular ⟨.polynomial 54,[24, 39, 146, 130, 16],⟨areaIndex (0,4,8),true,(154857/1000000)⟩⟩, .regular ⟨.polynomial 55,[3, 152, 27, 21, 124, 145, 60],⟨areaIndex (0,4,9),true,(162551/500000)⟩⟩,
   .regular ⟨.polynomial 56,[32, 50, 117, 36, 134, 149, 94],⟨areaIndex (0,4,7),true,(103169/1000000)⟩⟩, .regular ⟨.polynomial 57,[33, 143, 116, 37, 7, 0, 94],⟨areaIndex (0,3,7),true,(48661/500000)⟩⟩,
   .regular ⟨.polynomial 58,[117, 28, 33, 150, 8, 3, 97],⟨areaIndex (0,8,9),true,(3109/25000)⟩⟩, .regular ⟨.polynomial 59,[11, 145, 124, 28, 143, 22, 103],⟨areaIndex (1,5,7),true,(27353/250000)⟩⟩,
   .regular ⟨.polynomial 60,[137, 1, 132, 4, 136, 146, 105],⟨areaIndex (4,7,8),true,(12083/125000)⟩⟩, .regular ⟨.polynomial 61,[1, 2, 133, 24, 21, 147, 106],⟨areaIndex (5,7,8),true,(106957/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(106957/1000000)⟩, ⟨areaIndex (4,7,8),true,(12083/125000)⟩, ⟨areaIndex (1,5,7),true,(27353/250000)⟩,
   ⟨areaIndex (0,8,9),true,(3109/25000)⟩, ⟨areaIndex (0,3,7),true,(48661/500000)⟩, ⟨areaIndex (0,4,7),true,(103169/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(162551/500000)⟩, ⟨areaIndex (0,4,8),true,(154857/1000000)⟩, ⟨areaIndex (4,5,9),true,(13571/125000)⟩,
   ⟨areaIndex (0,2,5),true,(3411/31250)⟩, ⟨areaIndex (3,5,9),true,(10483/100000)⟩, ⟨areaIndex (1,3,8),true,(40499/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 8,[20, 148, 127, 6, 129, 25, 106],⟨areaIndex (4,5,7),true,(133951/1000000)⟩⟩, .regular ⟨.polynomial 11,[112, 39, 118, 141, 11, 139, 100],⟨areaIndex (3,5,8),true,(116293/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[65, 16, 136, 37, 13, 129, 21],⟨areaIndex (1,3,7),true,(148609/1000000)⟩⟩, .regular ⟨.polynomial 14,[137, 37, 63, 17, 43, 130, 22],⟨areaIndex (1,7,9),true,(160887/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[37, 3, 30, 143, 167, 22, 104],⟨areaIndex (0,4,7),true,(111589/1000000)⟩⟩, .regular ⟨.polynomial 63,[56, 116, 68, 39, 130, 15, 49],⟨areaIndex (2,3,8),true,(77569/500000)⟩⟩,
   .regular ⟨.polynomial 64,[44, 117, 129, 46, 146, 123, 106],⟨areaIndex (4,8,9),true,(95199/1000000)⟩⟩, .regular ⟨.polynomial 19,[49, 155, 3],⟨areaIndex (0,1,9),true,(374081/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[15, 11, 1],⟨areaIndex (0,4,9),true,(23401/62500)⟩⟩, .regular ⟨.polynomial 66,[64, 12, 120],⟨areaIndex (0,5,9),true,(190037/500000)⟩⟩,
   .regular ⟨.polynomial 67,[111, 21, 57],⟨areaIndex (1,4,8),false,(581919/1000000)⟩⟩, .regular ⟨.polynomial 68,[150, 145, 12],⟨areaIndex (1,4,8),true,(35333/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(35333/125000)⟩, ⟨areaIndex (1,4,8),false,(581919/1000000)⟩, ⟨areaIndex (0,5,9),true,(190037/500000)⟩,
   ⟨areaIndex (0,4,9),true,(23401/62500)⟩, ⟨areaIndex (0,1,9),true,(374081/1000000)⟩, ⟨areaIndex (4,8,9),true,(95199/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(77569/500000)⟩, ⟨areaIndex (0,4,7),true,(111589/1000000)⟩, ⟨areaIndex (1,7,9),true,(160887/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(148609/1000000)⟩, ⟨areaIndex (3,5,8),true,(116293/1000000)⟩, ⟨areaIndex (4,5,7),true,(133951/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[14, 146, 12],⟨areaIndex (1,5,8),true,(309369/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 141, 60],⟨areaIndex (2,3,4),true,(6227/15625)⟩⟩,
   .regular ⟨.polynomial 25,[143, 141, 13],⟨areaIndex (2,4,5),true,(319951/1000000)⟩⟩, .regular ⟨.polynomial 69,[15, 126, 75],⟨areaIndex (5,7,9),true,(62667/200000)⟩⟩,
   .support 70 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [48, 5] ⟨areaIndex (0,1,4),true,(132019/1000000)⟩, .regular ⟨.polynomial 28,[52],⟨areaIndex (3,4,5),false,(60377/200000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (2,4,5),false,(9398/15625)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (2,3,4),false,(680049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[69, 154, 169, 62, 33, 32, 137],⟨areaIndex (3,7,9),true,(47769/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[128, 17, 169, 63, 175, 32, 138],⟨areaIndex (3,7,8),true,(20431/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[127, 69, 29, 176, 14, 34, 59],⟨areaIndex (1,8,9),true,(55001/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[127, 21, 78, 177, 171, 2, 7],⟨areaIndex (7,8,9),true,(467/4000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(467/4000)⟩, ⟨areaIndex (1,8,9),true,(55001/250000)⟩, ⟨areaIndex (3,7,8),true,(20431/200000)⟩,
   ⟨areaIndex (3,7,9),true,(47769/500000)⟩, ⟨areaIndex (2,3,4),false,(680049/1000000)⟩, ⟨areaIndex (2,4,5),false,(9398/15625)⟩,
   ⟨areaIndex (3,4,5),false,(60377/200000)⟩, ⟨areaIndex (0,1,4),true,(132019/1000000)⟩, ⟨areaIndex (5,7,9),true,(62667/200000)⟩,
   ⟨areaIndex (2,4,5),true,(319951/1000000)⟩, ⟨areaIndex (2,3,4),true,(6227/15625)⟩, ⟨areaIndex (1,5,8),true,(309369/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[13, 25, 158, 163, 133, 51],⟨areaIndex (0,4,7),false,(125657/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[124, 18, 2, 13, 188, 177, 15],⟨areaIndex (0,5,8),true,(36747/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[47, 26, 160, 28, 42, 61, 20],⟨areaIndex (2,3,7),true,(38599/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[48, 27, 161, 29, 171, 61, 66],⟨areaIndex (2,7,9),true,(196703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,0,1, true⟩,[126, 139, 5, 15, 136, 135],⟨areaIndex (0,1,8),false,(588721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[127, 140, 6, 16, 43, 125],⟨areaIndex (2,5,8),false,(150947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[128, 141, 7, 17, 68, 153, 151],⟨areaIndex (3,4,8),true,(150783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 30, 158, 160, 11, 13],⟨areaIndex (3,4,7),false,(129107/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 31, 159, 161, 99, 155],⟨areaIndex (3,5,7),false,(612139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[14, 32, 160, 162, 129, 41],⟨areaIndex (5,7,9),false,(152093/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 34, 159, 161, 200, 197, 66],⟨areaIndex (0,1,7),true,(125837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,5, true⟩,[131, 19, 7, 162, 49, 71],⟨areaIndex (1,5,7),true,(110909/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(110909/1000000)⟩, ⟨areaIndex (0,1,7),true,(125837/1000000)⟩, ⟨areaIndex (5,7,9),false,(152093/250000)⟩,
   ⟨areaIndex (3,5,7),false,(612139/1000000)⟩, ⟨areaIndex (3,4,7),false,(129107/250000)⟩, ⟨areaIndex (3,4,8),true,(150783/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(150947/250000)⟩, ⟨areaIndex (0,1,8),false,(588721/1000000)⟩, ⟨areaIndex (2,7,9),true,(196703/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(38599/200000)⟩, ⟨areaIndex (0,5,8),true,(36747/200000)⟩, ⟨areaIndex (0,4,7),false,(125657/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[4, 37, 14, 5, 141, 11],⟨areaIndex (0,4,8),false,(579847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[5, 38, 15, 6, 53, 184, 183],⟨areaIndex (1,2,8),true,(32851/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[6, 39, 16, 7, 50, 75, 34],⟨areaIndex (1,8,9),true,(121063/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[7, 40, 17, 8, 7],⟨areaIndex (4,7,8),false,(26349/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 40, 18, 38, 171, 74, 12],⟨areaIndex (2,8,9),true,(108103/500000)⟩⟩, .regular ⟨.polynomial 30,[175, 19],⟨areaIndex (1,3,4),true,(140401/200000)⟩⟩,
   .regular ⟨.polynomial 31,[176, 18],⟨areaIndex (1,4,9),true,(3583/5000)⟩⟩, .regular ⟨.polynomial 33,[168, 21],⟨areaIndex (2,3,5),true,(140401/200000)⟩⟩,
   .regular ⟨.polynomial 34,[169, 20],⟨areaIndex (2,5,9),true,(3583/5000)⟩⟩, .regular ⟨.polynomial 36,[10, 194, 179],⟨areaIndex (0,1,8),true,(311837/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 194, 42],⟨areaIndex (0,1,9),true,(94931/250000)⟩⟩, .regular ⟨.polynomial 38,[204, 51, 20],⟨areaIndex (0,2,3),true,(383317/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(383317/1000000)⟩, ⟨areaIndex (0,1,9),true,(94931/250000)⟩, ⟨areaIndex (0,1,8),true,(311837/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(3583/5000)⟩, ⟨areaIndex (2,3,5),true,(140401/200000)⟩, ⟨areaIndex (1,4,9),true,(3583/5000)⟩,
   ⟨areaIndex (1,3,4),true,(140401/200000)⟩, ⟨areaIndex (2,8,9),true,(108103/500000)⟩, ⟨areaIndex (4,7,8),false,(26349/100000)⟩,
   ⟨areaIndex (1,8,9),true,(121063/500000)⟩, ⟨areaIndex (1,2,8),true,(32851/250000)⟩, ⟨areaIndex (0,4,8),false,(579847/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 40,[202, 55, 17],⟨areaIndex (0,3,4),true,(4983/12500)⟩⟩, .regular ⟨.polynomial 42,[23, 52, 160],⟨areaIndex (0,5,9),true,(80219/200000)⟩⟩,
   .regular ⟨.polynomial 43,[151, 38, 19],⟨areaIndex (1,3,8),false,(230429/500000)⟩⟩, .regular ⟨.polynomial 44,[15, 185, 51],⟨areaIndex (1,5,8),true,(155433/500000)⟩⟩,
   .regular ⟨.polynomial 0,[150, 13, 163],⟨areaIndex (1,5,8),false,(319391/500000)⟩⟩, .regular ⟨.polynomial 1,[149, 12, 164],⟨areaIndex (2,5,8),false,(297913/500000)⟩⟩,
   .regular ⟨.polynomial 46,[23, 32, 55],⟨areaIndex (3,4,7),true,(174801/500000)⟩⟩, .regular ⟨.polynomial 71,[53, 33, 55],⟨areaIndex (3,5,7),true,(65081/200000)⟩⟩,
   .regular ⟨.polynomial 72,[57, 49, 32],⟨areaIndex (4,7,9),true,(308613/1000000)⟩⟩, .regular ⟨.polynomial 73,[57, 168, 33],⟨areaIndex (5,7,9),true,(316707/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[205, 70, 202, 16, 157],⟨areaIndex (1,2,3),true,(53031/500000)⟩⟩, .regular ⟨.polynomial 3,[225, 14, 68, 203, 165],⟨areaIndex (1,2,5),true,(22131/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(22131/200000)⟩, ⟨areaIndex (1,2,3),true,(53031/500000)⟩, ⟨areaIndex (5,7,9),true,(316707/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(308613/1000000)⟩, ⟨areaIndex (3,5,7),true,(65081/200000)⟩, ⟨areaIndex (3,4,7),true,(174801/500000)⟩,
   ⟨areaIndex (2,5,8),false,(297913/500000)⟩, ⟨areaIndex (1,5,8),false,(319391/500000)⟩, ⟨areaIndex (1,5,8),true,(155433/500000)⟩,
   ⟨areaIndex (1,3,8),false,(230429/500000)⟩, ⟨areaIndex (0,5,9),true,(80219/200000)⟩, ⟨areaIndex (0,3,4),true,(4983/12500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 49,[12, 181, 11, 191, 40],⟨areaIndex (0,3,9),true,(13367/125000)⟩⟩, .regular ⟨.polynomial 50,[2, 182, 19, 192, 41],⟨areaIndex (1,3,9),true,(110507/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[20, 40, 59, 31, 30],⟨areaIndex (1,3,8),true,(182253/1000000)⟩⟩, .regular ⟨.polynomial 52,[19, 184, 194, 186, 43],⟨areaIndex (3,5,9),true,(1359/12500)⟩⟩,
   .regular ⟨.polynomial 6,[49, 0, 19, 187, 131],⟨areaIndex (4,5,9),true,(27957/250000)⟩⟩, .regular ⟨.polynomial 74,[204, 43, 199, 10, 25],⟨areaIndex (1,3,7),true,(159449/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[20, 35, 220, 54, 15],⟨areaIndex (0,4,8),true,(159067/1000000)⟩⟩, .regular ⟨.polynomial 57,[25, 215, 188, 32, 5, 62, 166],⟨areaIndex (0,3,7),true,(99877/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[189, 22, 25, 222, 6, 1, 169],⟨areaIndex (0,8,9),true,(31651/250000)⟩⟩, .regular ⟨.polynomial 59,[9, 217, 196, 22, 215, 19, 175],⟨areaIndex (1,5,7),true,(59731/500000)⟩⟩,
   .regular ⟨.polynomial 60,[209, 1, 204, 61, 58, 218, 177],⟨areaIndex (4,7,8),true,(12999/125000)⟩⟩, .regular ⟨.polynomial 61,[1, 2, 205, 21, 19, 219, 178],⟨areaIndex (5,7,8),true,(23211/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(23211/200000)⟩, ⟨areaIndex (4,7,8),true,(12999/125000)⟩, ⟨areaIndex (1,5,7),true,(59731/500000)⟩,
   ⟨areaIndex (0,8,9),true,(31651/250000)⟩, ⟨areaIndex (0,3,7),true,(99877/1000000)⟩, ⟨areaIndex (0,4,8),true,(159067/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(159449/1000000)⟩, ⟨areaIndex (4,5,9),true,(27957/250000)⟩, ⟨areaIndex (3,5,9),true,(1359/12500)⟩,
   ⟨areaIndex (1,3,8),true,(182253/1000000)⟩, ⟨areaIndex (1,3,9),true,(110507/1000000)⟩, ⟨areaIndex (0,3,9),true,(13367/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 8,[57, 220, 199, 63, 201, 22, 178],⟨areaIndex (4,5,7),true,(73399/500000)⟩⟩, .regular ⟨.polynomial 11,[184, 31, 190, 213, 9, 61, 172],⟨areaIndex (3,5,8),true,(118357/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[30, 208, 18, 36, 201, 11, 21],⟨areaIndex (2,3,7),true,(195677/1000000)⟩⟩, .regular ⟨.polynomial 12,[202, 36, 17, 37, 30, 209, 22],⟨areaIndex (2,7,9),true,(20473/100000)⟩⟩,
   .regular ⟨.polynomial 14,[210, 31, 52, 16, 37, 203, 22],⟨areaIndex (1,7,9),true,(85663/500000)⟩⟩, .regular ⟨.polynomial 76,[240, 1, 27, 223, 30, 204, 175],⟨areaIndex (0,2,7),true,(94111/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[241, 21, 28, 217, 31, 5, 176],⟨areaIndex (0,4,7),true,(125007/1000000)⟩⟩, .regular ⟨.polynomial 17,[62, 190, 67, 29, 33, 14, 177],⟨areaIndex (0,4,8),true,(6593/40000)⟩⟩,
   .regular ⟨.polynomial 63,[5, 191, 58, 35, 205, 16, 46],⟨areaIndex (2,3,8),true,(8343/50000)⟩⟩, .regular ⟨.polynomial 64,[39, 192, 204, 42, 221, 198, 181],⟨areaIndex (4,8,9),true,(98603/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[2, 13, 0],⟨areaIndex (0,4,9),true,(24377/62500)⟩⟩, .regular ⟨.polynomial 66,[57, 14, 194],⟨areaIndex (0,5,9),true,(403339/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(403339/1000000)⟩, ⟨areaIndex (0,4,9),true,(24377/62500)⟩, ⟨areaIndex (4,8,9),true,(98603/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(8343/50000)⟩, ⟨areaIndex (0,4,8),true,(6593/40000)⟩, ⟨areaIndex (0,4,7),true,(125007/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(94111/1000000)⟩, ⟨areaIndex (1,7,9),true,(85663/500000)⟩, ⟨areaIndex (2,7,9),true,(20473/100000)⟩,
   ⟨areaIndex (2,3,7),true,(195677/1000000)⟩, ⟨areaIndex (3,5,8),true,(118357/1000000)⟩, ⟨areaIndex (4,5,7),true,(73399/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 68,[223, 218, 13],⟨areaIndex (1,4,8),true,(36249/125000)⟩⟩, .regular ⟨.polynomial 78,[184, 46, 3],⟨areaIndex (1,4,8),false,(69197/125000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 220, 14],⟨areaIndex (1,5,8),true,(328517/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 215, 56],⟨areaIndex (2,3,4),true,(410643/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[217, 215, 15],⟨areaIndex (2,4,5),true,(166399/500000)⟩⟩, .regular ⟨.polynomial 27,[15, 67, 17],⟨areaIndex (3,5,7),true,(336567/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[19, 8, 66],⟨areaIndex (4,7,9),true,(63869/200000)⟩⟩, .support 80 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [238, 72] ⟨areaIndex (1,2,5),true,(57481/500000)⟩,
   .support 70 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [46, 6] ⟨areaIndex (0,1,4),true,(35773/250000)⟩, .regular ⟨.polynomial 28,[49],⟨areaIndex (3,4,5),false,(59599/200000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (2,4,5),false,(589357/1000000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(333601/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(333601/500000)⟩, ⟨areaIndex (2,4,5),false,(589357/1000000)⟩, ⟨areaIndex (3,4,5),false,(59599/200000)⟩,
   ⟨areaIndex (0,1,4),true,(35773/250000)⟩, ⟨areaIndex (1,2,5),true,(57481/500000)⟩, ⟨areaIndex (4,7,9),true,(63869/200000)⟩,
   ⟨areaIndex (3,5,7),true,(336567/1000000)⟩, ⟨areaIndex (2,4,5),true,(166399/500000)⟩, ⟨areaIndex (2,3,4),true,(410643/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(328517/1000000)⟩, ⟨areaIndex (1,4,8),false,(69197/125000)⟩, ⟨areaIndex (1,4,8),true,(36249/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[67, 230, 245, 61, 35, 34, 213],⟨areaIndex (3,7,9),true,(97967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[204, 20, 245, 62, 251, 34, 214],⟨areaIndex (3,7,8),true,(104843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[203, 67, 18, 252, 246, 1, 7],⟨areaIndex (7,8,9),true,(118763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[198, 17, 60, 14, 262, 251, 15],⟨areaIndex (0,5,8),true,(6051/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,4, false⟩,[47, 28, 234, 30, 209, 252, 63],⟨areaIndex (0,4,7),false,(479909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[48, 29, 235, 31, 42, 57, 20],⟨areaIndex (2,3,7),true,(40839/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,0,1, true⟩,[200, 213, 63, 15, 210, 209],⟨areaIndex (0,1,8),false,(36511/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[201, 214, 64, 16, 11, 199],⟨areaIndex (2,5,8),false,(145657/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[202, 215, 65, 17, 62, 227, 225],⟨areaIndex (3,4,8),true,(75577/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[172, 15, 232, 3, 201, 41],⟨areaIndex (5,7,9),false,(298667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 33, 233, 235, 10, 12],⟨areaIndex (3,4,7),false,(251829/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 35, 232, 234, 273, 270, 61],⟨areaIndex (0,1,7),true,(127931/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(127931/1000000)⟩, ⟨areaIndex (3,4,7),false,(251829/500000)⟩, ⟨areaIndex (5,7,9),false,(298667/500000)⟩,
   ⟨areaIndex (3,4,8),true,(75577/500000)⟩, ⟨areaIndex (2,5,8),false,(145657/250000)⟩, ⟨areaIndex (0,1,8),false,(36511/62500)⟩,
   ⟨areaIndex (2,3,7),true,(40839/200000)⟩, ⟨areaIndex (0,4,7),false,(479909/1000000)⟩, ⟨areaIndex (0,5,8),true,(6051/31250)⟩,
   ⟨areaIndex (7,8,9),true,(118763/1000000)⟩, ⟨areaIndex (3,7,8),true,(104843/1000000)⟩, ⟨areaIndex (3,7,9),true,(97967/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 37, 10, 3, 213, 7],⟨areaIndex (0,4,8),false,(561423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[2, 38, 11, 4, 50, 256, 255],⟨areaIndex (1,2,8),true,(26883/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[3, 39, 12, 5, 48, 67, 33],⟨areaIndex (1,8,9),true,(10197/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[4, 40, 13, 6, 4],⟨areaIndex (4,7,8),false,(247661/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[246, 14],⟨areaIndex (1,3,4),true,(704693/1000000)⟩⟩, .regular ⟨.polynomial 31,[247, 14],⟨areaIndex (1,4,9),true,(718613/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[239, 16],⟨areaIndex (2,3,5),true,(704693/1000000)⟩⟩, .regular ⟨.polynomial 34,[240, 16],⟨areaIndex (2,5,9),true,(718613/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[8, 265, 250],⟨areaIndex (0,1,8),true,(313931/1000000)⟩⟩, .regular ⟨.polynomial 37,[9, 265, 40],⟨areaIndex (0,1,9),true,(392257/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[40, 50, 16],⟨areaIndex (0,2,3),true,(398183/1000000)⟩⟩, .regular ⟨.polynomial 40,[273, 39, 14],⟨areaIndex (0,3,4),true,(408979/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(408979/1000000)⟩, ⟨areaIndex (0,2,3),true,(398183/1000000)⟩, ⟨areaIndex (0,1,9),true,(392257/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(313931/1000000)⟩, ⟨areaIndex (2,5,9),true,(718613/1000000)⟩, ⟨areaIndex (2,3,5),true,(704693/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(718613/1000000)⟩, ⟨areaIndex (1,3,4),true,(704693/1000000)⟩, ⟨areaIndex (4,7,8),false,(247661/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(10197/40000)⟩, ⟨areaIndex (1,2,8),true,(26883/200000)⟩, ⟨areaIndex (0,4,8),false,(561423/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 42,[20, 51, 231],⟨areaIndex (0,5,9),true,(103309/250000)⟩⟩, .regular ⟨.polynomial 0,[219, 10, 232],⟨areaIndex (1,5,8),false,(625983/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 24, 51],⟨areaIndex (3,4,7),true,(359989/1000000)⟩⟩, .regular ⟨.polynomial 71,[49, 25, 51],⟨areaIndex (3,5,7),true,(67851/200000)⟩⟩,
   .regular ⟨.polynomial 72,[53, 42, 25],⟨areaIndex (4,7,9),true,(160679/500000)⟩⟩, .regular ⟨.polynomial 73,[53, 236, 26],⟨areaIndex (5,7,9),true,(163909/500000)⟩⟩,
   .regular ⟨.polynomial 2,[273, 64, 270, 13, 225],⟨areaIndex (1,2,3),true,(107757/1000000)⟩⟩, .regular ⟨.polynomial 49,[8, 248, 7, 258, 31],⟨areaIndex (0,3,9),true,(28127/250000)⟩⟩,
   .regular ⟨.polynomial 50,[1, 249, 15, 259, 32],⟨areaIndex (1,3,9),true,(22649/200000)⟩⟩, .regular ⟨.polynomial 51,[16, 31, 63, 24, 22],⟨areaIndex (1,3,8),true,(194543/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[15, 251, 261, 253, 34],⟨areaIndex (3,5,9),true,(27797/250000)⟩⟩, .regular ⟨.polynomial 6,[42, 0, 15, 254, 198],⟨areaIndex (4,5,9),true,(1431/12500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(1431/12500)⟩, ⟨areaIndex (3,5,9),true,(27797/250000)⟩, ⟨areaIndex (1,3,8),true,(194543/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(22649/200000)⟩, ⟨areaIndex (0,3,9),true,(28127/250000)⟩, ⟨areaIndex (1,2,3),true,(107757/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(163909/500000)⟩, ⟨areaIndex (4,7,9),true,(160679/500000)⟩, ⟨areaIndex (3,5,7),true,(67851/200000)⟩,
   ⟨areaIndex (3,4,7),true,(359989/1000000)⟩, ⟨areaIndex (1,5,8),false,(625983/1000000)⟩, ⟨areaIndex (0,5,9),true,(103309/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 74,[271, 34, 266, 9, 20],⟨areaIndex (1,3,7),true,(3491/20000)⟩⟩, .regular ⟨.polynomial 57,[20, 281, 254, 25, 4, 54, 232],⟨areaIndex (0,3,7),true,(20483/200000)⟩⟩,
   .regular ⟨.polynomial 58,[255, 17, 20, 288, 5, 54, 235],⟨areaIndex (0,8,9),true,(128247/1000000)⟩⟩, .regular ⟨.polynomial 59,[43, 283, 262, 17, 281, 14, 241],⟨areaIndex (1,5,7),true,(61673/500000)⟩⟩,
   .regular ⟨.polynomial 60,[275, 1, 270, 53, 51, 284, 243],⟨areaIndex (4,7,8),true,(21451/200000)⟩⟩, .regular ⟨.polynomial 61,[1, 2, 271, 16, 50, 285, 244],⟨areaIndex (5,7,8),true,(120999/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 286, 265, 55, 267, 17, 244],⟨areaIndex (4,5,7),true,(152239/1000000)⟩⟩, .regular ⟨.polynomial 11,[250, 26, 256, 279, 8, 54, 238],⟨areaIndex (3,5,8),true,(120327/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[25, 274, 16, 30, 267, 10, 18],⟨areaIndex (2,3,7),true,(206443/1000000)⟩⟩, .regular ⟨.polynomial 12,[268, 30, 15, 31, 25, 275, 19],⟨areaIndex (2,7,9),true,(107513/500000)⟩⟩,
   .regular ⟨.polynomial 14,[276, 26, 43, 50, 31, 269, 38],⟨areaIndex (1,7,9),true,(178831/1000000)⟩⟩, .regular ⟨.polynomial 76,[306, 1, 22, 289, 25, 270, 241],⟨areaIndex (0,2,7),true,(97451/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(97451/1000000)⟩, ⟨areaIndex (1,7,9),true,(178831/1000000)⟩, ⟨areaIndex (2,7,9),true,(107513/500000)⟩,
   ⟨areaIndex (2,3,7),true,(206443/1000000)⟩, ⟨areaIndex (3,5,8),true,(120327/1000000)⟩, ⟨areaIndex (4,5,7),true,(152239/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(120999/1000000)⟩, ⟨areaIndex (4,7,8),true,(21451/200000)⟩, ⟨areaIndex (1,5,7),true,(61673/500000)⟩,
   ⟨areaIndex (0,8,9),true,(128247/1000000)⟩, ⟨areaIndex (0,3,7),true,(20483/200000)⟩, ⟨areaIndex (1,3,7),true,(3491/20000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 77,[307, 19, 23, 283, 26, 5, 242],⟨areaIndex (0,4,7),true,(16433/125000)⟩⟩, .regular ⟨.polynomial 17,[52, 256, 60, 24, 28, 13, 243],⟨areaIndex (0,4,8),true,(173611/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[5, 257, 48, 30, 271, 15, 40],⟨areaIndex (2,3,8),true,(87791/500000)⟩⟩, .regular ⟨.polynomial 81,[55, 48, 31, 281, 291, 9, 245],⟨areaIndex (2,7,8),true,(47097/500000)⟩⟩,
   .regular ⟨.polynomial 64,[35, 259, 271, 37, 288, 265, 248],⟨areaIndex (4,8,9),true,(100057/1000000)⟩⟩, .regular ⟨.polynomial 65,[3, 14, 0],⟨areaIndex (0,4,9),true,(80383/200000)⟩⟩,
   .regular ⟨.polynomial 66,[50, 15, 261],⟨areaIndex (0,5,9),true,(414879/1000000)⟩⟩, .regular ⟨.polynomial 68,[290, 285, 14],⟨areaIndex (1,4,8),true,(58651/200000)⟩⟩,
   .regular ⟨.polynomial 78,[251, 41, 3],⟨areaIndex (1,4,8),false,(539323/1000000)⟩⟩, .regular ⟨.polynomial 23,[17, 287, 15],⟨areaIndex (1,5,8),true,(67469/200000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 282, 49],⟨areaIndex (2,3,4),true,(52467/125000)⟩⟩, .regular ⟨.polynomial 25,[284, 282, 16],⟨areaIndex (2,4,5),true,(338239/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(338239/1000000)⟩, ⟨areaIndex (2,3,4),true,(52467/125000)⟩, ⟨areaIndex (1,5,8),true,(67469/200000)⟩,
   ⟨areaIndex (1,4,8),false,(539323/1000000)⟩, ⟨areaIndex (1,4,8),true,(58651/200000)⟩, ⟨areaIndex (0,5,9),true,(414879/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(80383/200000)⟩, ⟨areaIndex (4,8,9),true,(100057/1000000)⟩, ⟨areaIndex (2,7,8),true,(47097/500000)⟩,
   ⟨areaIndex (2,3,8),true,(87791/500000)⟩, ⟨areaIndex (0,4,8),true,(173611/1000000)⟩, ⟨areaIndex (0,4,7),true,(16433/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 27,[16, 58, 18],⟨areaIndex (3,5,7),true,(346169/1000000)⟩⟩, .regular ⟨.polynomial 79,[20, 8, 58],⟨areaIndex (4,7,9),true,(13043/40000)⟩⟩,
   .support 80 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [305, 63] ⟨areaIndex (1,2,5),true,(59133/500000)⟩, .support 70 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [42, 6] ⟨areaIndex (0,1,4),true,(148427/1000000)⟩,
   .regular ⟨.polynomial 28,[45],⟨areaIndex (3,4,5),false,(295307/1000000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (2,4,5),false,(72533/125000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(661761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[60, 297, 312, 55, 35, 34, 280],⟨areaIndex (3,7,9),true,(1552/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[271, 21, 312, 56, 318, 34, 281],⟨areaIndex (3,7,8),true,(53237/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[270, 60, 19, 319, 313, 1, 7],⟨areaIndex (7,8,9),true,(11983/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[265, 17, 55, 14, 329, 318, 15],⟨areaIndex (0,5,8),true,(49637/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,4, false⟩,[45, 29, 301, 31, 276, 319, 58],⟨areaIndex (0,4,7),false,(58641/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(58641/125000)⟩, ⟨areaIndex (0,5,8),true,(49637/250000)⟩, ⟨areaIndex (7,8,9),true,(11983/100000)⟩,
   ⟨areaIndex (3,7,8),true,(53237/500000)⟩, ⟨areaIndex (3,7,9),true,(1552/15625)⟩, ⟨areaIndex (2,3,4),false,(661761/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(72533/125000)⟩, ⟨areaIndex (3,4,5),false,(295307/1000000)⟩, ⟨areaIndex (0,1,4),true,(148427/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(59133/500000)⟩, ⟨areaIndex (4,7,9),true,(13043/40000)⟩, ⟨areaIndex (3,5,7),true,(346169/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[46, 30, 302, 32, 41, 53, 21],⟨areaIndex (2,3,7),true,(104903/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,0,1, true⟩,[267, 280, 58, 15, 277, 276],⟨areaIndex (0,1,8),false,(290773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[268, 281, 59, 16, 11, 266],⟨areaIndex (2,5,8),false,(570419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[269, 282, 60, 17, 58, 294, 292],⟨areaIndex (3,4,8),true,(151411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[239, 15, 299, 3, 268, 41],⟨areaIndex (5,7,9),false,(295741/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 34, 300, 302, 10, 12],⟨areaIndex (3,4,7),false,(62121/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 35, 301, 303, 241, 297],⟨areaIndex (3,5,7),false,(300681/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 37, 27, 302, 341, 338, 58],⟨areaIndex (0,1,7),true,(6451/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[2, 39, 11, 4, 281, 8],⟨areaIndex (0,4,8),false,(137823/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[3, 40, 12, 5, 50, 324, 323],⟨areaIndex (1,2,8),true,(68017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[4, 41, 13, 6, 49, 64, 35],⟨areaIndex (1,8,9),true,(10517/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[5, 42, 14, 7, 5],⟨areaIndex (4,7,8),false,(239083/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(239083/1000000)⟩, ⟨areaIndex (1,8,9),true,(10517/40000)⟩, ⟨areaIndex (1,2,8),true,(68017/500000)⟩,
   ⟨areaIndex (0,4,8),false,(137823/250000)⟩, ⟨areaIndex (0,1,7),true,(6451/50000)⟩, ⟨areaIndex (3,5,7),false,(300681/500000)⟩,
   ⟨areaIndex (3,4,7),false,(62121/125000)⟩, ⟨areaIndex (5,7,9),false,(295741/500000)⟩, ⟨areaIndex (3,4,8),true,(151411/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(570419/1000000)⟩, ⟨areaIndex (0,1,8),false,(290773/500000)⟩, ⟨areaIndex (2,3,7),true,(104903/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 42, 15, 40, 311, 64, 38],⟨areaIndex (2,8,9),true,(28523/125000)⟩⟩, .regular ⟨.polynomial 30,[315, 16],⟨areaIndex (1,3,4),true,(176581/250000)⟩⟩,
   .regular ⟨.polynomial 31,[316, 16],⟨areaIndex (1,4,9),true,(2249/3125)⟩⟩, .regular ⟨.polynomial 33,[35, 18],⟨areaIndex (2,3,5),true,(353759/500000)⟩⟩,
   .regular ⟨.polynomial 34,[36, 18],⟨areaIndex (2,5,9),true,(360437/500000)⟩⟩, .regular ⟨.polynomial 35,[9, 51, 52],⟨areaIndex (0,1,3),true,(81197/200000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 335, 320],⟨areaIndex (0,1,8),true,(15751/50000)⟩⟩, .regular ⟨.polynomial 37,[11, 335, 44],⟨areaIndex (0,1,9),true,(400851/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[44, 54, 19],⟨areaIndex (0,2,3),true,(51209/125000)⟩⟩, .regular ⟨.polynomial 40,[343, 43, 17],⟨areaIndex (0,3,4),true,(209011/500000)⟩⟩,
   .regular ⟨.polynomial 41,[344, 23, 50],⟨areaIndex (0,3,5),true,(659/1600)⟩⟩, .regular ⟨.polynomial 42,[24, 56, 302],⟨areaIndex (0,5,9),true,(83959/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(83959/200000)⟩, ⟨areaIndex (0,3,5),true,(659/1600)⟩, ⟨areaIndex (0,3,4),true,(209011/500000)⟩,
   ⟨areaIndex (0,2,3),true,(51209/125000)⟩, ⟨areaIndex (0,1,9),true,(400851/1000000)⟩, ⟨areaIndex (0,1,8),true,(15751/50000)⟩,
   ⟨areaIndex (0,1,3),true,(81197/200000)⟩, ⟨areaIndex (2,5,9),true,(360437/500000)⟩, ⟨areaIndex (2,3,5),true,(353759/500000)⟩,
   ⟨areaIndex (1,4,9),true,(2249/3125)⟩, ⟨areaIndex (1,3,4),true,(176581/250000)⟩, ⟨areaIndex (2,8,9),true,(28523/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 0,[290, 13, 303],⟨areaIndex (1,5,8),false,(617983/1000000)⟩⟩, .regular ⟨.polynomial 82,[46, 321, 21],⟨areaIndex (2,3,4),true,(419993/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 29, 57],⟨areaIndex (3,4,7),true,(18257/50000)⟩⟩, .regular ⟨.polynomial 71,[55, 30, 57],⟨areaIndex (3,5,7),true,(1739/5000)⟩⟩,
   .regular ⟨.polynomial 73,[58, 307, 30],⟨areaIndex (5,7,9),true,(333829/1000000)⟩⟩, .regular ⟨.polynomial 2,[344, 68, 341, 15, 296],⟨areaIndex (1,2,3),true,(108781/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 319, 8, 329, 35],⟨areaIndex (0,3,9),true,(116319/1000000)⟩⟩, .regular ⟨.polynomial 50,[1, 320, 17, 330, 36],⟨areaIndex (1,3,9),true,(2291/20000)⟩⟩,
   .regular ⟨.polynomial 51,[18, 35, 67, 28, 26],⟨areaIndex (1,3,8),true,(204507/1000000)⟩⟩, .regular ⟨.polynomial 52,[17, 322, 332, 324, 38],⟨areaIndex (3,5,9),true,(9/80)⟩⟩,
   .regular ⟨.polynomial 6,[46, 0, 17, 325, 269],⟨areaIndex (4,5,9),true,(28967/250000)⟩⟩, .regular ⟨.polynomial 74,[342, 38, 337, 8, 23],⟨areaIndex (1,3,7),true,(183451/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(183451/1000000)⟩, ⟨areaIndex (4,5,9),true,(28967/250000)⟩, ⟨areaIndex (3,5,9),true,(9/80)⟩,
   ⟨areaIndex (1,3,8),true,(204507/1000000)⟩, ⟨areaIndex (1,3,9),true,(2291/20000)⟩, ⟨areaIndex (0,3,9),true,(116319/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(108781/1000000)⟩, ⟨areaIndex (5,7,9),true,(333829/1000000)⟩, ⟨areaIndex (3,5,7),true,(1739/5000)⟩,
   ⟨areaIndex (3,4,7),true,(18257/50000)⟩, ⟨areaIndex (2,3,4),true,(419993/1000000)⟩, ⟨areaIndex (1,5,8),false,(617983/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 57,[22, 352, 325, 28, 4, 59, 303],⟨areaIndex (0,3,7),true,(103707/1000000)⟩⟩, .regular ⟨.polynomial 58,[326, 18, 22, 359, 5, 59, 306],⟨areaIndex (0,8,9),true,(129837/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[47, 354, 333, 18, 352, 14, 312],⟨areaIndex (1,5,7),true,(125819/1000000)⟩⟩, .regular ⟨.polynomial 60,[346, 1, 341, 57, 55, 355, 314],⟨areaIndex (4,7,8),true,(27369/250000)⟩⟩,
   .regular ⟨.polynomial 61,[1, 2, 342, 16, 54, 356, 315],⟨areaIndex (5,7,8),true,(123779/1000000)⟩⟩, .regular ⟨.polynomial 8,[53, 357, 336, 59, 338, 17, 315],⟨areaIndex (4,5,7),true,(155439/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[321, 28, 327, 350, 8, 58, 309],⟨areaIndex (3,5,8),true,(121333/1000000)⟩⟩, .regular ⟨.polynomial 75,[27, 345, 15, 33, 338, 10, 18],⟨areaIndex (2,3,7),true,(21381/100000)⟩⟩,
   .regular ⟨.polynomial 12,[339, 33, 15, 34, 27, 346, 19],⟨areaIndex (2,7,9),true,(44307/200000)⟩⟩, .regular ⟨.polynomial 14,[347, 28, 47, 54, 34, 340, 42],⟨areaIndex (1,7,9),true,(185241/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[377, 1, 22, 360, 26, 341, 312],⟨areaIndex (0,2,7),true,(99519/1000000)⟩⟩, .regular ⟨.polynomial 62,[29, 5, 24, 354, 378, 20, 315],⟨areaIndex (0,4,7),true,(17089/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(17089/125000)⟩, ⟨areaIndex (0,2,7),true,(99519/1000000)⟩, ⟨areaIndex (1,7,9),true,(185241/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(44307/200000)⟩, ⟨areaIndex (2,3,7),true,(21381/100000)⟩, ⟨areaIndex (3,5,8),true,(121333/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(155439/1000000)⟩, ⟨areaIndex (5,7,8),true,(123779/1000000)⟩, ⟨areaIndex (4,7,8),true,(27369/250000)⟩,
   ⟨areaIndex (1,5,7),true,(125819/1000000)⟩, ⟨areaIndex (0,8,9),true,(129837/1000000)⟩, ⟨areaIndex (0,3,7),true,(103707/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 17,[56, 327, 64, 24, 29, 13, 314],⟨areaIndex (0,4,8),true,(178057/1000000)⟩⟩, .regular ⟨.polynomial 63,[5, 328, 52, 32, 69, 15, 44],⟨areaIndex (2,3,8),true,(181299/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[59, 52, 33, 352, 362, 9, 316],⟨areaIndex (2,7,8),true,(11901/125000)⟩⟩, .regular ⟨.polynomial 83,[25, 330, 342, 38, 63, 336, 286],⟨areaIndex (4,8,9),true,(50571/500000)⟩⟩,
   .regular ⟨.polynomial 84,[5, 15, 8],⟨areaIndex (0,2,3),true,(104259/250000)⟩⟩, .regular ⟨.polynomial 85,[6, 370, 2],⟨areaIndex (0,2,8),true,(287727/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[5, 16, 2],⟨areaIndex (0,4,9),true,(102259/250000)⟩⟩, .regular ⟨.polynomial 66,[56, 17, 334],⟨areaIndex (0,5,9),true,(84277/200000)⟩⟩,
   .regular ⟨.polynomial 68,[363, 358, 16],⟨areaIndex (1,4,8),true,(73869/250000)⟩⟩, .regular ⟨.polynomial 78,[324, 46, 5],⟨areaIndex (1,4,8),false,(265119/500000)⟩⟩,
   .regular ⟨.polynomial 23,[19, 360, 17],⟨areaIndex (1,5,8),true,(171299/500000)⟩⟩, .regular ⟨.polynomial 24,[9, 355, 55],⟨areaIndex (2,3,4),true,(42571/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(42571/100000)⟩, ⟨areaIndex (1,5,8),true,(171299/500000)⟩, ⟨areaIndex (1,4,8),false,(265119/500000)⟩,
   ⟨areaIndex (1,4,8),true,(73869/250000)⟩, ⟨areaIndex (0,5,9),true,(84277/200000)⟩, ⟨areaIndex (0,4,9),true,(102259/250000)⟩,
   ⟨areaIndex (0,2,8),true,(287727/1000000)⟩, ⟨areaIndex (0,2,3),true,(104259/250000)⟩, ⟨areaIndex (4,8,9),true,(50571/500000)⟩,
   ⟨areaIndex (2,7,8),true,(11901/125000)⟩, ⟨areaIndex (2,3,8),true,(181299/1000000)⟩, ⟨areaIndex (0,4,8),true,(178057/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 25,[357, 355, 18],⟨areaIndex (2,4,5),true,(341439/1000000)⟩⟩, .regular ⟨.polynomial 27,[18, 64, 20],⟨areaIndex (3,5,7),true,(175793/500000)⟩⟩,
   .regular ⟨.polynomial 79,[22, 10, 64],⟨areaIndex (4,7,9),true,(20653/62500)⟩⟩, .support 80 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [378, 69] ⟨areaIndex (1,2,5),true,(60373/500000)⟩,
   .support 70 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [45, 6] ⟨areaIndex (0,1,4),true,(151739/1000000)⟩, .regular ⟨.polynomial 28,[49],⟨areaIndex (3,4,5),false,(146241/500000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (2,4,5),false,(57429/100000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (2,3,4),false,(658561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[66, 370, 385, 60, 37, 36, 353],⟨areaIndex (3,7,9),true,(4007/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[344, 23, 385, 61, 391, 36, 354],⟨areaIndex (3,7,8),true,(26949/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[343, 66, 21, 392, 386, 1, 7],⟨areaIndex (7,8,9),true,(3013/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,4, false⟩,[13, 31, 373, 378, 13],⟨areaIndex (1,4,7),false,(163881/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(163881/500000)⟩, ⟨areaIndex (7,8,9),true,(3013/25000)⟩, ⟨areaIndex (3,7,8),true,(26949/250000)⟩,
   ⟨areaIndex (3,7,9),true,(4007/40000)⟩, ⟨areaIndex (2,3,4),false,(658561/1000000)⟩, ⟨areaIndex (2,4,5),false,(57429/100000)⟩,
   ⟨areaIndex (3,4,5),false,(146241/500000)⟩, ⟨areaIndex (0,1,4),true,(151739/1000000)⟩, ⟨areaIndex (1,2,5),true,(60373/500000)⟩,
   ⟨areaIndex (4,7,9),true,(20653/62500)⟩, ⟨areaIndex (3,5,7),true,(175793/500000)⟩, ⟨areaIndex (2,4,5),true,(341439/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[339, 20, 61, 15, 403, 392, 16],⟨areaIndex (0,5,8),true,(201497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,4, false⟩,[48, 32, 375, 34, 350, 393, 64],⟨areaIndex (0,4,7),false,(465743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,0,1, true⟩,[340, 353, 63, 15, 350, 349],⟨areaIndex (0,1,8),false,(579903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[341, 354, 64, 16, 11, 339],⟨areaIndex (2,5,8),false,(140687/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[342, 355, 65, 17, 62, 367, 365],⟨areaIndex (3,4,8),true,(151567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[312, 15, 372, 33, 341, 43],⟨areaIndex (5,7,9),false,(73419/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 36, 373, 375, 10, 12],⟨areaIndex (3,4,7),false,(61579/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 37, 374, 376, 314, 370],⟨areaIndex (3,5,7),false,(598183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 39, 29, 375, 414, 411, 61],⟨areaIndex (0,1,7),true,(129691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[2, 41, 11, 4, 354, 7],⟨areaIndex (0,4,8),false,(272617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[3, 42, 12, 5, 52, 397, 396],⟨areaIndex (1,2,8),true,(68603/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, false⟩,[4, 43, 13, 6, 352, 11],⟨areaIndex (1,4,8),false,(52431/100000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(52431/100000)⟩, ⟨areaIndex (1,2,8),true,(68603/500000)⟩, ⟨areaIndex (0,4,8),false,(272617/500000)⟩,
   ⟨areaIndex (0,1,7),true,(129691/1000000)⟩, ⟨areaIndex (3,5,7),false,(598183/1000000)⟩, ⟨areaIndex (3,4,7),false,(61579/125000)⟩,
   ⟨areaIndex (5,7,9),false,(73419/125000)⟩, ⟨areaIndex (3,4,8),true,(151567/1000000)⟩, ⟨areaIndex (2,5,8),false,(140687/250000)⟩,
   ⟨areaIndex (0,1,8),false,(579903/1000000)⟩, ⟨areaIndex (0,4,7),false,(465743/1000000)⟩, ⟨areaIndex (0,5,8),true,(201497/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[5, 44, 14, 7, 52, 69, 38],⟨areaIndex (1,8,9),true,(268711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[6, 45, 15, 8, 6],⟨areaIndex (4,7,8),false,(233269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 45, 16, 43, 385, 69, 41],⟨areaIndex (2,8,9),true,(116109/500000)⟩⟩, .regular ⟨.polynomial 30,[389, 17],⟨areaIndex (1,3,4),true,(353823/500000)⟩⟩,
   .regular ⟨.polynomial 31,[390, 17],⟨areaIndex (1,4,9),true,(72037/100000)⟩⟩, .regular ⟨.polynomial 33,[38, 19],⟨areaIndex (2,3,5),true,(354927/500000)⟩⟩,
   .regular ⟨.polynomial 34,[39, 19],⟨areaIndex (2,5,9),true,(361289/500000)⟩⟩, .regular ⟨.polynomial 35,[10, 54, 55],⟨areaIndex (0,1,3),true,(416849/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 409, 394],⟨areaIndex (0,1,8),true,(315691/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 409, 47],⟨areaIndex (0,1,9),true,(101983/250000)⟩⟩,
   .regular ⟨.polynomial 40,[416, 45, 17],⟨areaIndex (0,3,4),true,(13207/31250)⟩⟩, .regular ⟨.polynomial 41,[417, 22, 52],⟨areaIndex (0,3,5),true,(41583/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(41583/100000)⟩, ⟨areaIndex (0,3,4),true,(13207/31250)⟩, ⟨areaIndex (0,1,9),true,(101983/250000)⟩,
   ⟨areaIndex (0,1,8),true,(315691/1000000)⟩, ⟨areaIndex (0,1,3),true,(416849/1000000)⟩, ⟨areaIndex (2,5,9),true,(361289/500000)⟩,
   ⟨areaIndex (2,3,5),true,(354927/500000)⟩, ⟨areaIndex (1,4,9),true,(72037/100000)⟩, ⟨areaIndex (1,3,4),true,(353823/500000)⟩,
   ⟨areaIndex (2,8,9),true,(116109/500000)⟩, ⟨areaIndex (4,7,8),false,(233269/1000000)⟩, ⟨areaIndex (1,8,9),true,(268711/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 42,[23, 58, 375],⟨areaIndex (0,5,9),true,(212167/500000)⟩⟩, .regular ⟨.polynomial 0,[363, 12, 376],⟨areaIndex (1,5,8),false,(612197/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[48, 394, 21],⟨areaIndex (2,3,4),true,(212933/500000)⟩⟩, .regular ⟨.polynomial 46,[22, 29, 59],⟨areaIndex (3,4,7),true,(368839/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[57, 30, 59],⟨areaIndex (3,5,7),true,(88227/250000)⟩⟩, .regular ⟨.polynomial 73,[60, 380, 30],⟨areaIndex (5,7,9),true,(337299/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[417, 70, 414, 14, 369],⟨areaIndex (1,2,3),true,(4373/40000)⟩⟩, .regular ⟨.polynomial 49,[50, 392, 8, 402, 35],⟨areaIndex (0,3,9),true,(59287/500000)⟩⟩,
   .regular ⟨.polynomial 50,[1, 393, 16, 403, 36],⟨areaIndex (1,3,9),true,(11537/100000)⟩⟩, .regular ⟨.polynomial 51,[17, 35, 69, 28, 26],⟨areaIndex (1,3,8),true,(105643/500000)⟩⟩,
   .regular ⟨.polynomial 52,[16, 395, 405, 397, 38],⟨areaIndex (3,5,9),true,(3543/31250)⟩⟩, .regular ⟨.polynomial 6,[46, 0, 16, 398, 342],⟨areaIndex (4,5,9),true,(11677/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(11677/100000)⟩, ⟨areaIndex (3,5,9),true,(3543/31250)⟩, ⟨areaIndex (1,3,8),true,(105643/500000)⟩,
   ⟨areaIndex (1,3,9),true,(11537/100000)⟩, ⟨areaIndex (0,3,9),true,(59287/500000)⟩, ⟨areaIndex (1,2,3),true,(4373/40000)⟩,
   ⟨areaIndex (5,7,9),true,(337299/1000000)⟩, ⟨areaIndex (3,5,7),true,(88227/250000)⟩, ⟨areaIndex (3,4,7),true,(368839/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(212933/500000)⟩, ⟨areaIndex (1,5,8),false,(612197/1000000)⟩, ⟨areaIndex (0,5,9),true,(212167/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 74,[415, 38, 410, 8, 22],⟨areaIndex (1,3,7),true,(7601/40000)⟩⟩, .regular ⟨.polynomial 57,[21, 425, 398, 28, 4, 61, 376],⟨areaIndex (0,3,7),true,(13089/125000)⟩⟩,
   .regular ⟨.polynomial 86,[3, 56, 19, 432, 409, 37, 345],⟨areaIndex (0,8,9),true,(32679/250000)⟩⟩, .regular ⟨.polynomial 59,[47, 427, 406, 17, 425, 14, 385],⟨areaIndex (1,5,7),true,(127709/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[419, 1, 414, 57, 55, 428, 387],⟨areaIndex (4,7,8),true,(6927/62500)⟩⟩, .regular ⟨.polynomial 61,[1, 2, 415, 16, 54, 429, 388],⟨areaIndex (5,7,8),true,(125589/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 430, 409, 59, 411, 17, 388],⟨areaIndex (4,5,7),true,(157431/1000000)⟩⟩, .regular ⟨.polynomial 11,[394, 27, 400, 423, 8, 58, 382],⟨areaIndex (3,5,8),true,(122039/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[26, 418, 15, 33, 411, 10, 18],⟨areaIndex (2,3,7),true,(109513/500000)⟩⟩, .regular ⟨.polynomial 12,[412, 32, 15, 34, 26, 419, 19],⟨areaIndex (2,7,9),true,(28273/125000)⟩⟩,
   .regular ⟨.polynomial 14,[420, 27, 47, 54, 33, 413, 42],⟨areaIndex (1,7,9),true,(2371/12500)⟩⟩, .regular ⟨.polynomial 76,[450, 1, 22, 433, 25, 414, 385],⟨areaIndex (0,2,7),true,(101073/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(101073/1000000)⟩, ⟨areaIndex (1,7,9),true,(2371/12500)⟩, ⟨areaIndex (2,7,9),true,(28273/125000)⟩,
   ⟨areaIndex (2,3,7),true,(109513/500000)⟩, ⟨areaIndex (3,5,8),true,(122039/1000000)⟩, ⟨areaIndex (4,5,7),true,(157431/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(125589/1000000)⟩, ⟨areaIndex (4,7,8),true,(6927/62500)⟩, ⟨areaIndex (1,5,7),true,(127709/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(32679/250000)⟩, ⟨areaIndex (0,3,7),true,(13089/125000)⟩, ⟨areaIndex (1,3,7),true,(7601/40000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 62,[28, 5, 24, 427, 451, 20, 388],⟨areaIndex (0,4,7),true,(5599/40000)⟩⟩, .regular ⟨.polynomial 17,[56, 400, 64, 24, 28, 13, 387],⟨areaIndex (0,4,8),true,(4527/25000)⟩⟩,
   .regular ⟨.polynomial 63,[5, 401, 52, 31, 71, 15, 44],⟨areaIndex (2,3,8),true,(185671/1000000)⟩⟩, .regular ⟨.polynomial 81,[59, 52, 32, 425, 435, 9, 389],⟨areaIndex (2,7,8),true,(19187/200000)⟩⟩,
   .regular ⟨.polynomial 83,[25, 403, 415, 37, 63, 409, 359],⟨areaIndex (4,8,9),true,(51243/500000)⟩⟩, .regular ⟨.polynomial 84,[5, 15, 8],⟨areaIndex (0,2,3),true,(424811/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[6, 443, 2],⟨areaIndex (0,2,8),true,(36251/125000)⟩⟩, .regular ⟨.polynomial 65,[5, 16, 2],⟨areaIndex (0,4,9),true,(207141/500000)⟩⟩,
   .regular ⟨.polynomial 66,[55, 17, 407],⟨areaIndex (0,5,9),true,(425213/1000000)⟩⟩, .regular ⟨.polynomial 68,[45, 431, 16],⟨areaIndex (1,4,7),false,(160239/500000)⟩⟩,
   .regular ⟨.polynomial 68,[437, 432, 17],⟨areaIndex (1,4,8),true,(4638/15625)⟩⟩, .regular ⟨.polynomial 78,[398, 46, 6],⟨areaIndex (1,4,8),false,(130777/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(130777/250000)⟩, ⟨areaIndex (1,4,8),true,(4638/15625)⟩, ⟨areaIndex (1,4,7),false,(160239/500000)⟩,
   ⟨areaIndex (0,5,9),true,(425213/1000000)⟩, ⟨areaIndex (0,4,9),true,(207141/500000)⟩, ⟨areaIndex (0,2,8),true,(36251/125000)⟩,
   ⟨areaIndex (0,2,3),true,(424811/1000000)⟩, ⟨areaIndex (4,8,9),true,(51243/500000)⟩, ⟨areaIndex (2,7,8),true,(19187/200000)⟩,
   ⟨areaIndex (2,3,8),true,(185671/1000000)⟩, ⟨areaIndex (0,4,8),true,(4527/25000)⟩, ⟨areaIndex (0,4,7),true,(5599/40000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 23,[20, 434, 18],⟨areaIndex (1,5,8),true,(173149/500000)⟩⟩, .regular ⟨.polynomial 24,[10, 429, 56],⟨areaIndex (2,3,4),true,(215119/500000)⟩⟩,
   .regular ⟨.polynomial 87,[369, 17, 429],⟨areaIndex (3,5,7),false,(297487/500000)⟩⟩, .regular ⟨.polynomial 25,[432, 430, 20],⟨areaIndex (2,4,5),true,(343431/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 66, 22],⟨areaIndex (3,5,7),true,(11107/31250)⟩⟩, .regular ⟨.polynomial 79,[24, 12, 66],⟨areaIndex (4,7,9),true,(166919/500000)⟩⟩,
   .support 80 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [453, 71] ⟨areaIndex (1,2,5),true,(979/8000)⟩, .support 88 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [24, 9] ⟨areaIndex (1,4,5),true,(6757/62500)⟩,
   .support 70 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [47, 8] ⟨areaIndex (0,1,4),true,(154263/1000000)⟩, .regular ⟨.polynomial 28,[51],⟨areaIndex (3,4,5),false,(145073/500000)⟩⟩,
   .regular ⟨.polynomial 29,[8],⟨areaIndex (2,4,5),false,(284881/500000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (2,3,4),false,(656569/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(656569/1000000)⟩, ⟨areaIndex (2,4,5),false,(284881/500000)⟩, ⟨areaIndex (3,4,5),false,(145073/500000)⟩,
   ⟨areaIndex (0,1,4),true,(154263/1000000)⟩, ⟨areaIndex (1,4,5),true,(6757/62500)⟩, ⟨areaIndex (1,2,5),true,(979/8000)⟩,
   ⟨areaIndex (4,7,9),true,(166919/500000)⟩, ⟨areaIndex (3,5,7),true,(11107/31250)⟩, ⟨areaIndex (2,4,5),true,(343431/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(297487/500000)⟩, ⟨areaIndex (2,3,4),true,(215119/500000)⟩, ⟨areaIndex (1,5,8),true,(173149/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[69, 446, 461, 63, 40, 39, 429],⟨areaIndex (3,7,9),true,(6293/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[420, 26, 461, 64, 467, 39, 430],⟨areaIndex (3,7,8),true,(13587/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[419, 69, 24, 468, 462, 1, 8],⟨areaIndex (7,8,9),true,(60513/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,4, false⟩,[15, 34, 449, 454, 15],⟨areaIndex (1,4,7),false,(79819/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[415, 23, 63, 17, 479, 468, 19],⟨areaIndex (0,5,8),true,(101633/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,4, false⟩,[51, 35, 451, 37, 426, 469, 67],⟨areaIndex (0,4,7),false,(463449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,0,1, true⟩,[416, 429, 65, 17, 426, 425],⟨areaIndex (0,1,8),false,(289357/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[417, 430, 66, 18, 12, 415],⟨areaIndex (2,5,8),false,(17413/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[418, 431, 67, 19, 64, 443, 441],⟨areaIndex (3,4,8),true,(151693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[388, 16, 448, 36, 417, 46],⟨areaIndex (5,7,9),false,(291029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 39, 449, 451, 10, 12],⟨areaIndex (3,4,7),false,(489591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 41, 31, 450, 489, 486, 62],⟨areaIndex (0,1,7),true,(130167/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(130167/1000000)⟩, ⟨areaIndex (3,4,7),false,(489591/1000000)⟩, ⟨areaIndex (5,7,9),false,(291029/500000)⟩,
   ⟨areaIndex (3,4,8),true,(151693/1000000)⟩, ⟨areaIndex (2,5,8),false,(17413/31250)⟩, ⟨areaIndex (0,1,8),false,(289357/500000)⟩,
   ⟨areaIndex (0,4,7),false,(463449/1000000)⟩, ⟨areaIndex (0,5,8),true,(101633/500000)⟩, ⟨areaIndex (1,4,7),false,(79819/250000)⟩,
   ⟨areaIndex (7,8,9),true,(60513/500000)⟩, ⟨areaIndex (3,7,8),true,(13587/125000)⟩, ⟨areaIndex (3,7,9),true,(6293/62500)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 43, 10, 3, 429, 6],⟨areaIndex (0,4,8),false,(270489/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[2, 44, 11, 4, 54, 472, 471],⟨areaIndex (1,2,8),true,(13799/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, false⟩,[3, 45, 12, 5, 427, 10],⟨areaIndex (1,4,8),false,(517593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[4, 46, 13, 6, 54, 70, 40],⟨areaIndex (1,8,9),true,(34089/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[5, 47, 14, 7, 5],⟨areaIndex (4,7,8),false,(114601/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[26, 47, 15, 45, 460, 70, 43],⟨areaIndex (2,8,9),true,(29417/125000)⟩⟩,
   .regular ⟨.polynomial 30,[464, 16],⟨areaIndex (1,3,4),true,(354273/500000)⟩⟩, .regular ⟨.polynomial 31,[465, 16],⟨areaIndex (1,4,9),true,(180219/250000)⟩⟩,
   .regular ⟨.polynomial 33,[40, 18],⟨areaIndex (2,3,5),true,(711481/1000000)⟩⟩, .regular ⟨.polynomial 34,[41, 18],⟨areaIndex (2,5,9),true,(723811/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 56, 57],⟨areaIndex (0,1,3),true,(53113/125000)⟩⟩, .regular ⟨.polynomial 36,[11, 484, 469],⟨areaIndex (0,1,8),true,(316167/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(316167/1000000)⟩, ⟨areaIndex (0,1,3),true,(53113/125000)⟩, ⟨areaIndex (2,5,9),true,(723811/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(711481/1000000)⟩, ⟨areaIndex (1,4,9),true,(180219/250000)⟩, ⟨areaIndex (1,3,4),true,(354273/500000)⟩,
   ⟨areaIndex (2,8,9),true,(29417/125000)⟩, ⟨areaIndex (4,7,8),false,(114601/500000)⟩, ⟨areaIndex (1,8,9),true,(34089/125000)⟩,
   ⟨areaIndex (1,4,8),false,(517593/1000000)⟩, ⟨areaIndex (1,2,8),true,(13799/100000)⟩, ⟨areaIndex (0,4,8),false,(270489/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 37,[12, 484, 49],⟨areaIndex (0,1,9),true,(412847/1000000)⟩⟩, .regular ⟨.polynomial 40,[491, 47, 16],⟨areaIndex (0,3,4),true,(425773/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[492, 21, 54],⟨areaIndex (0,3,5),true,(83661/200000)⟩⟩, .regular ⟨.polynomial 42,[22, 60, 450],⟨areaIndex (0,5,9),true,(213491/500000)⟩⟩,
   .regular ⟨.polynomial 0,[438, 12, 451],⟨areaIndex (1,5,8),false,(152049/250000)⟩⟩, .regular ⟨.polynomial 82,[50, 469, 20],⟨areaIndex (2,3,4),true,(107591/250000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 28, 61],⟨areaIndex (3,4,7),true,(371221/1000000)⟩⟩, .regular ⟨.polynomial 71,[59, 29, 61],⟨areaIndex (3,5,7),true,(89081/250000)⟩⟩,
   .regular ⟨.polynomial 73,[62, 455, 29],⟨areaIndex (5,7,9),true,(67923/200000)⟩⟩, .regular ⟨.polynomial 2,[492, 72, 489, 14, 444],⟨areaIndex (1,2,3),true,(4387/40000)⟩⟩,
   .regular ⟨.polynomial 49,[52, 467, 8, 477, 34],⟨areaIndex (0,3,9),true,(120481/1000000)⟩⟩, .regular ⟨.polynomial 50,[1, 468, 16, 478, 35],⟨areaIndex (1,3,9),true,(115897/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(115897/1000000)⟩, ⟨areaIndex (0,3,9),true,(120481/1000000)⟩, ⟨areaIndex (1,2,3),true,(4387/40000)⟩,
   ⟨areaIndex (5,7,9),true,(67923/200000)⟩, ⟨areaIndex (3,5,7),true,(89081/250000)⟩, ⟨areaIndex (3,4,7),true,(371221/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(107591/250000)⟩, ⟨areaIndex (1,5,8),false,(152049/250000)⟩, ⟨areaIndex (0,5,9),true,(213491/500000)⟩,
   ⟨areaIndex (0,3,5),true,(83661/200000)⟩, ⟨areaIndex (0,3,4),true,(425773/1000000)⟩, ⟨areaIndex (0,1,9),true,(412847/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 51,[17, 34, 71, 27, 25],⟨areaIndex (1,3,8),true,(216183/1000000)⟩⟩, .regular ⟨.polynomial 52,[16, 470, 480, 472, 37],⟨areaIndex (3,5,9),true,(113951/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 0, 16, 473, 417],⟨areaIndex (4,5,9),true,(117363/1000000)⟩⟩, .regular ⟨.polynomial 74,[490, 37, 485, 8, 22],⟨areaIndex (1,3,7),true,(194729/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[21, 500, 473, 28, 4, 63, 451],⟨areaIndex (0,3,7),true,(52679/500000)⟩⟩, .regular ⟨.polynomial 86,[3, 58, 19, 507, 484, 36, 420],⟨areaIndex (0,8,9),true,(131493/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[47, 502, 481, 17, 500, 14, 460],⟨areaIndex (1,5,7),true,(6447/50000)⟩⟩, .regular ⟨.polynomial 60,[494, 1, 489, 59, 56, 503, 462],⟨areaIndex (4,7,8),true,(111811/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[1, 2, 490, 16, 55, 504, 463],⟨areaIndex (5,7,8),true,(31701/250000)⟩⟩, .regular ⟨.polynomial 8,[53, 505, 484, 61, 486, 17, 463],⟨areaIndex (4,5,7),true,(31751/200000)⟩⟩,
   .regular ⟨.polynomial 11,[469, 27, 475, 50, 8, 59, 457],⟨areaIndex (3,5,8),true,(122747/1000000)⟩⟩, .regular ⟨.polynomial 75,[26, 493, 15, 33, 486, 10, 18],⟨areaIndex (2,3,7),true,(111347/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(111347/500000)⟩, ⟨areaIndex (3,5,8),true,(122747/1000000)⟩, ⟨areaIndex (4,5,7),true,(31751/200000)⟩,
   ⟨areaIndex (5,7,8),true,(31701/250000)⟩, ⟨areaIndex (4,7,8),true,(111811/1000000)⟩, ⟨areaIndex (1,5,7),true,(6447/50000)⟩,
   ⟨areaIndex (0,8,9),true,(131493/1000000)⟩, ⟨areaIndex (0,3,7),true,(52679/500000)⟩, ⟨areaIndex (1,3,7),true,(194729/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(117363/1000000)⟩, ⟨areaIndex (3,5,9),true,(113951/1000000)⟩, ⟨areaIndex (1,3,8),true,(216183/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 12,[487, 32, 15, 34, 26, 494, 19],⟨areaIndex (2,7,9),true,(28679/125000)⟩⟩, .regular ⟨.polynomial 14,[495, 27, 46, 54, 33, 488, 41],⟨areaIndex (1,7,9),true,(1929/10000)⟩⟩,
   .regular ⟨.polynomial 76,[525, 1, 22, 508, 25, 489, 460],⟨areaIndex (0,2,7),true,(20421/200000)⟩⟩, .regular ⟨.polynomial 62,[28, 5, 24, 502, 526, 20, 463],⟨areaIndex (0,4,7),true,(3557/25000)⟩⟩,
   .regular ⟨.polynomial 17,[55, 475, 65, 24, 28, 13, 462],⟨areaIndex (0,4,8),true,(22871/125000)⟩⟩, .regular ⟨.polynomial 63,[5, 476, 51, 31, 73, 15, 43],⟨areaIndex (2,3,8),true,(18953/100000)⟩⟩,
   .regular ⟨.polynomial 81,[59, 51, 32, 500, 510, 9, 464],⟨areaIndex (2,7,8),true,(96433/1000000)⟩⟩, .regular ⟨.polynomial 83,[25, 478, 490, 37, 63, 484, 434],⟨areaIndex (4,8,9),true,(6467/62500)⟩⟩,
   .regular ⟨.polynomial 84,[5, 15, 8],⟨areaIndex (0,2,3),true,(430157/1000000)⟩⟩, .regular ⟨.polynomial 85,[6, 518, 2],⟨areaIndex (0,2,8),true,(145769/500000)⟩⟩,
   .regular ⟨.polynomial 89,[17, 52, 47],⟨areaIndex (0,3,4),false,(423841/500000)⟩⟩, .regular ⟨.polynomial 65,[6, 17, 3],⟨areaIndex (0,4,9),true,(417933/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(417933/1000000)⟩, ⟨areaIndex (0,3,4),false,(423841/500000)⟩, ⟨areaIndex (0,2,8),true,(145769/500000)⟩,
   ⟨areaIndex (0,2,3),true,(430157/1000000)⟩, ⟨areaIndex (4,8,9),true,(6467/62500)⟩, ⟨areaIndex (2,7,8),true,(96433/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(18953/100000)⟩, ⟨areaIndex (0,4,8),true,(22871/125000)⟩, ⟨areaIndex (0,4,7),true,(3557/25000)⟩,
   ⟨areaIndex (0,2,7),true,(20421/200000)⟩, ⟨areaIndex (1,7,9),true,(1929/10000)⟩, ⟨areaIndex (2,7,9),true,(28679/125000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 66,[55, 18, 483],⟨areaIndex (0,5,9),true,(427759/1000000)⟩⟩, .regular ⟨.polynomial 68,[46, 507, 17],⟨areaIndex (1,4,7),false,(156391/500000)⟩⟩,
   .regular ⟨.polynomial 68,[513, 508, 18],⟨areaIndex (1,4,8),true,(297811/1000000)⟩⟩, .regular ⟨.polynomial 23,[20, 509, 18],⟨areaIndex (1,5,8),true,(43593/125000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 504, 55],⟨areaIndex (2,3,4),true,(434223/1000000)⟩⟩, .regular ⟨.polynomial 87,[444, 17, 504],⟨areaIndex (3,5,7),false,(295653/500000)⟩⟩,
   .regular ⟨.polynomial 25,[507, 505, 20],⟨areaIndex (2,4,5),true,(68951/200000)⟩⟩, .regular ⟨.polynomial 27,[20, 65, 22],⟨areaIndex (3,5,7),true,(358247/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[24, 12, 65],⟨areaIndex (4,7,9),true,(336309/1000000)⟩⟩, .support 80 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [528, 70] ⟨areaIndex (1,2,5),true,(12361/100000)⟩,
   .support 88 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [24, 8] ⟨areaIndex (1,4,5),true,(22043/200000)⟩, .support 70 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [47, 56] ⟨areaIndex (0,1,4),true,(781/5000)⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(781/5000)⟩, ⟨areaIndex (1,4,5),true,(22043/200000)⟩, ⟨areaIndex (1,2,5),true,(12361/100000)⟩,
   ⟨areaIndex (4,7,9),true,(336309/1000000)⟩, ⟨areaIndex (3,5,7),true,(358247/1000000)⟩, ⟨areaIndex (2,4,5),true,(68951/200000)⟩,
   ⟨areaIndex (3,5,7),false,(295653/500000)⟩, ⟨areaIndex (2,3,4),true,(434223/1000000)⟩, ⟨areaIndex (1,5,8),true,(43593/125000)⟩,
   ⟨areaIndex (1,4,8),true,(297811/1000000)⟩, ⟨areaIndex (1,4,7),false,(156391/500000)⟩, ⟨areaIndex (0,5,9),true,(427759/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 28,[51],⟨areaIndex (3,4,5),false,(288519/1000000)⟩⟩, .regular ⟨.polynomial 29,[8],⟨areaIndex (2,4,5),false,(565777/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7],⟨areaIndex (2,3,4),false,(131049/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[68, 521, 536, 63, 40, 39, 504],⟨areaIndex (3,7,9),true,(20219/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[495, 26, 536, 64, 542, 39, 505],⟨areaIndex (3,7,8),true,(54673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[18, 68, 24, 543, 537, 1, 8],⟨areaIndex (7,8,9),true,(759/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[63, 34, 524, 529, 499, 65],⟨areaIndex (0,4,7),false,(461701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[490, 23, 63, 16, 554, 543, 18],⟨areaIndex (0,5,8),true,(204477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,0,1, true⟩,[490, 503, 64, 16, 500, 499],⟨areaIndex (0,1,8),false,(144473/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[491, 504, 65, 17, 11, 489],⟨areaIndex (2,5,8),false,(27669/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[492, 505, 66, 18, 63, 517, 515],⟨areaIndex (3,4,8),true,(151779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[462, 15, 522, 35, 491, 45],⟨areaIndex (5,7,9),false,(578339/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(578339/1000000)⟩, ⟨areaIndex (3,4,8),true,(151779/1000000)⟩, ⟨areaIndex (2,5,8),false,(27669/50000)⟩,
   ⟨areaIndex (0,1,8),false,(144473/250000)⟩, ⟨areaIndex (0,5,8),true,(204477/1000000)⟩, ⟨areaIndex (0,4,7),false,(461701/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(759/6250)⟩, ⟨areaIndex (3,7,8),true,(54673/500000)⟩, ⟨areaIndex (3,7,9),true,(20219/200000)⟩,
   ⟨areaIndex (2,3,4),false,(131049/200000)⟩, ⟨areaIndex (2,4,5),false,(565777/1000000)⟩, ⟨areaIndex (3,4,5),false,(288519/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 38, 523, 525, 9, 11],⟨areaIndex (3,4,7),false,(243629/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 40, 30, 524, 563, 560, 61],⟨areaIndex (0,1,7),true,(26101/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 42, 9, 3, 27, 7],⟨areaIndex (0,4,8),false,(268611/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[2, 43, 10, 4, 53, 546, 545],⟨areaIndex (1,2,8),true,(69283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, false⟩,[3, 44, 11, 5, 501, 26],⟨areaIndex (1,4,8),false,(64059/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[4, 45, 12, 6, 53, 69, 39],⟨areaIndex (1,8,9),true,(275647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[5, 46, 13, 7, 5],⟨areaIndex (4,7,8),false,(226133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[25, 46, 14, 44, 534, 69, 42],⟨areaIndex (2,8,9),true,(59493/250000)⟩⟩,
   .regular ⟨.polynomial 30,[538, 15],⟨areaIndex (1,3,4),true,(177299/250000)⟩⟩, .regular ⟨.polynomial 31,[539, 15],⟨areaIndex (1,4,9),true,(72129/100000)⟩⟩,
   .regular ⟨.polynomial 33,[39, 17],⟨areaIndex (2,3,5),true,(712629/1000000)⟩⟩, .regular ⟨.polynomial 34,[40, 17],⟨areaIndex (2,5,9),true,(724723/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(724723/1000000)⟩, ⟨areaIndex (2,3,5),true,(712629/1000000)⟩, ⟨areaIndex (1,4,9),true,(72129/100000)⟩,
   ⟨areaIndex (1,3,4),true,(177299/250000)⟩, ⟨areaIndex (2,8,9),true,(59493/250000)⟩, ⟨areaIndex (4,7,8),false,(226133/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(275647/1000000)⟩, ⟨areaIndex (1,4,8),false,(64059/125000)⟩, ⟨areaIndex (1,2,8),true,(69283/500000)⟩,
   ⟨areaIndex (0,4,8),false,(268611/500000)⟩, ⟨areaIndex (0,1,7),true,(26101/200000)⟩, ⟨areaIndex (3,4,7),false,(243629/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 35,[10, 55, 56],⟨areaIndex (0,1,3),true,(6728/15625)⟩⟩, .regular ⟨.polynomial 36,[11, 558, 543],⟨areaIndex (0,1,8),true,(63301/200000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 558, 48],⟨areaIndex (0,1,9),true,(83281/200000)⟩⟩, .regular ⟨.polynomial 40,[565, 46, 16],⟨areaIndex (0,3,4),true,(427747/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[566, 20, 53],⟨areaIndex (0,3,5),true,(6566/15625)⟩⟩, .regular ⟨.polynomial 42,[21, 59, 524],⟨areaIndex (0,5,9),true,(42897/100000)⟩⟩,
   .regular ⟨.polynomial 0,[512, 12, 525],⟨areaIndex (1,5,8),false,(605261/1000000)⟩⟩, .regular ⟨.polynomial 82,[49, 543, 20],⟨areaIndex (2,3,4),true,(434309/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 27, 60],⟨areaIndex (3,4,7),true,(46617/125000)⟩⟩, .regular ⟨.polynomial 71,[58, 28, 60],⟨areaIndex (3,5,7),true,(358897/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[61, 529, 28],⟨areaIndex (5,7,9),true,(85311/250000)⟩⟩, .regular ⟨.polynomial 2,[566, 71, 563, 14, 518],⟨areaIndex (1,2,3),true,(109907/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(109907/1000000)⟩, ⟨areaIndex (5,7,9),true,(85311/250000)⟩, ⟨areaIndex (3,5,7),true,(358897/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(46617/125000)⟩, ⟨areaIndex (2,3,4),true,(434309/1000000)⟩, ⟨areaIndex (1,5,8),false,(605261/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(42897/100000)⟩, ⟨areaIndex (0,3,5),true,(6566/15625)⟩, ⟨areaIndex (0,3,4),true,(427747/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(83281/200000)⟩, ⟨areaIndex (0,1,8),true,(63301/200000)⟩, ⟨areaIndex (0,1,3),true,(6728/15625)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 49,[51, 541, 8, 551, 33],⟨areaIndex (0,3,9),true,(121763/1000000)⟩⟩, .regular ⟨.polynomial 50,[1, 542, 16, 552, 34],⟨areaIndex (1,3,9),true,(3633/31250)⟩⟩,
   .regular ⟨.polynomial 51,[17, 33, 70, 27, 25],⟨areaIndex (1,3,8),true,(6869/31250)⟩⟩, .regular ⟨.polynomial 52,[16, 544, 554, 546, 36],⟨areaIndex (3,5,9),true,(14293/125000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 0, 16, 547, 491],⟨areaIndex (4,5,9),true,(29443/250000)⟩⟩, .regular ⟨.polynomial 90,[73, 67, 564, 7, 28],⟨areaIndex (1,5,7),true,(26389/200000)⟩⟩,
   .regular ⟨.polynomial 74,[565, 37, 560, 9, 23],⟨areaIndex (1,3,7),true,(24793/125000)⟩⟩, .regular ⟨.polynomial 57,[22, 575, 548, 29, 5, 63, 526],⟨areaIndex (0,3,7),true,(105817/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[4, 58, 20, 582, 559, 36, 495],⟨areaIndex (0,8,9),true,(13203/100000)⟩⟩, .regular ⟨.polynomial 60,[568, 0, 563, 57, 54, 577, 536],⟨areaIndex (4,7,8),true,(112497/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[4, 1, 564, 16, 54, 578, 537],⟨areaIndex (5,7,8),true,(128057/1000000)⟩⟩, .regular ⟨.polynomial 8,[52, 579, 558, 59, 560, 17, 537],⟨areaIndex (4,5,7),true,(159689/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(159689/1000000)⟩, ⟨areaIndex (5,7,8),true,(128057/1000000)⟩, ⟨areaIndex (4,7,8),true,(112497/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(13203/100000)⟩, ⟨areaIndex (0,3,7),true,(105817/1000000)⟩, ⟨areaIndex (1,3,7),true,(24793/125000)⟩,
   ⟨areaIndex (1,5,7),true,(26389/200000)⟩, ⟨areaIndex (4,5,9),true,(29443/250000)⟩, ⟨areaIndex (3,5,9),true,(14293/125000)⟩,
   ⟨areaIndex (1,3,8),true,(6869/31250)⟩, ⟨areaIndex (1,3,9),true,(3633/31250)⟩, ⟨areaIndex (0,3,9),true,(121763/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 11,[543, 27, 549, 49, 8, 57, 531],⟨areaIndex (3,5,8),true,(123289/1000000)⟩⟩, .regular ⟨.polynomial 75,[26, 567, 15, 33, 560, 10, 18],⟨areaIndex (2,3,7),true,(45087/200000)⟩⟩,
   .regular ⟨.polynomial 12,[561, 32, 15, 34, 26, 568, 19],⟨areaIndex (2,7,9),true,(28979/125000)⟩⟩, .regular ⟨.polynomial 14,[569, 27, 45, 53, 33, 562, 41],⟨areaIndex (1,7,9),true,(97623/500000)⟩⟩,
   .regular ⟨.polynomial 76,[599, 1, 22, 582, 25, 563, 534],⟨areaIndex (0,2,7),true,(6429/62500)⟩⟩, .regular ⟨.polynomial 62,[28, 5, 24, 576, 600, 20, 537],⟨areaIndex (0,4,7),true,(143939/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[54, 549, 63, 24, 28, 13, 536],⟨areaIndex (0,4,8),true,(46091/250000)⟩⟩, .regular ⟨.polynomial 63,[5, 550, 50, 31, 72, 15, 43],⟨areaIndex (2,3,8),true,(192339/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[58, 50, 32, 574, 584, 9, 538],⟨areaIndex (2,7,8),true,(48423/500000)⟩⟩, .regular ⟨.polynomial 83,[25, 552, 564, 37, 62, 558, 508],⟨areaIndex (4,8,9),true,(52141/500000)⟩⟩,
   .regular ⟨.polynomial 84,[5, 14, 8],⟨areaIndex (0,2,3),true,(108529/250000)⟩⟩, .regular ⟨.polynomial 85,[6, 592, 2],⟨areaIndex (0,2,8),true,(29271/100000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(29271/100000)⟩, ⟨areaIndex (0,2,3),true,(108529/250000)⟩, ⟨areaIndex (4,8,9),true,(52141/500000)⟩,
   ⟨areaIndex (2,7,8),true,(48423/500000)⟩, ⟨areaIndex (2,3,8),true,(192339/1000000)⟩, ⟨areaIndex (0,4,8),true,(46091/250000)⟩,
   ⟨areaIndex (0,4,7),true,(143939/1000000)⟩, ⟨areaIndex (0,2,7),true,(6429/62500)⟩, ⟨areaIndex (1,7,9),true,(97623/500000)⟩,
   ⟨areaIndex (2,7,9),true,(28979/125000)⟩, ⟨areaIndex (2,3,7),true,(45087/200000)⟩, ⟨areaIndex (3,5,8),true,(123289/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 89,[16, 53, 47],⟨areaIndex (0,3,4),false,(421571/500000)⟩⟩, .regular ⟨.polynomial 65,[6, 16, 3],⟨areaIndex (0,4,9),true,(105169/250000)⟩⟩,
   .regular ⟨.polynomial 66,[54, 17, 557],⟨areaIndex (0,5,9),true,(429507/1000000)⟩⟩, .regular ⟨.polynomial 68,[46, 581, 17],⟨areaIndex (1,4,7),false,(12279/40000)⟩⟩,
   .regular ⟨.polynomial 68,[587, 582, 18],⟨areaIndex (1,4,8),true,(298497/1000000)⟩⟩, .regular ⟨.polynomial 23,[23, 583, 18],⟨areaIndex (1,5,8),true,(176501/500000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 578, 55],⟨areaIndex (2,3,4),true,(218559/500000)⟩⟩, .regular ⟨.polynomial 87,[518, 17, 578],⟨areaIndex (3,5,7),false,(117713/200000)⟩⟩,
   .regular ⟨.polynomial 25,[581, 579, 20],⟨areaIndex (2,4,5),true,(345689/1000000)⟩⟩, .regular ⟨.polynomial 27,[20, 64, 22],⟨areaIndex (3,5,7),true,(90173/250000)⟩⟩,
   .regular ⟨.polynomial 79,[24, 12, 64],⟨areaIndex (4,7,9),true,(338219/1000000)⟩⟩, .support 80 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [602, 69] ⟨areaIndex (1,2,5),true,(124697/1000000)⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(124697/1000000)⟩, ⟨areaIndex (4,7,9),true,(338219/1000000)⟩, ⟨areaIndex (3,5,7),true,(90173/250000)⟩,
   ⟨areaIndex (2,4,5),true,(345689/1000000)⟩, ⟨areaIndex (3,5,7),false,(117713/200000)⟩, ⟨areaIndex (2,3,4),true,(218559/500000)⟩,
   ⟨areaIndex (1,5,8),true,(176501/500000)⟩, ⟨areaIndex (1,4,8),true,(298497/1000000)⟩, ⟨areaIndex (1,4,7),false,(12279/40000)⟩,
   ⟨areaIndex (0,5,9),true,(429507/1000000)⟩, ⟨areaIndex (0,4,9),true,(105169/250000)⟩, ⟨areaIndex (0,3,4),false,(421571/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.support 88 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [24, 8] ⟨areaIndex (1,4,5),true,(11177/100000)⟩, .support 70 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [47, 56] ⟨areaIndex (0,1,4),true,(157951/1000000)⟩,
   .regular ⟨.polynomial 28,[51],⟨areaIndex (3,4,5),false,(287371/1000000)⟩⟩, .regular ⟨.polynomial 29,[8],⟨areaIndex (2,4,5),false,(281441/500000)⟩⟩,
   .regular ⟨.polynomial 29,[7],⟨areaIndex (2,3,4),false,(654311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[68, 595, 610, 63, 40, 39, 578],⟨areaIndex (3,7,9),true,(101371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[569, 26, 610, 64, 616, 39, 579],⟨areaIndex (3,7,8),true,(109827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[18, 68, 24, 617, 611, 1, 8],⟨areaIndex (7,8,9),true,(60939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[63, 34, 598, 603, 573, 65],⟨areaIndex (0,4,7),false,(459947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[564, 23, 63, 16, 628, 617, 18],⟨areaIndex (0,5,8),true,(205317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,0,1, true⟩,[564, 577, 64, 16, 574, 573],⟨areaIndex (0,1,8),false,(577289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[565, 578, 65, 17, 11, 563],⟨areaIndex (2,5,8),false,(137637/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(137637/250000)⟩, ⟨areaIndex (0,1,8),false,(577289/1000000)⟩, ⟨areaIndex (0,5,8),true,(205317/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(459947/1000000)⟩, ⟨areaIndex (7,8,9),true,(60939/500000)⟩, ⟨areaIndex (3,7,8),true,(109827/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(101371/1000000)⟩, ⟨areaIndex (2,3,4),false,(654311/1000000)⟩, ⟨areaIndex (2,4,5),false,(281441/500000)⟩,
   ⟨areaIndex (3,4,5),false,(287371/1000000)⟩, ⟨areaIndex (0,1,4),true,(157951/1000000)⟩, ⟨areaIndex (1,4,5),true,(11177/100000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[566, 579, 66, 18, 63, 591, 589],⟨areaIndex (3,4,8),true,(151841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[536, 15, 596, 35, 565, 45],⟨areaIndex (5,7,9),false,(143891/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 38, 597, 599, 9, 11],⟨areaIndex (3,4,7),false,(485579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 40, 30, 598, 637, 634, 61],⟨areaIndex (0,1,7),true,(26151/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[1, 42, 9, 3, 52, 619, 618],⟨areaIndex (1,2,8),true,(27797/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, false⟩,[2, 43, 10, 4, 574, 25],⟨areaIndex (1,4,8),false,(4067/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[3, 44, 11, 5, 52, 68, 38],⟨areaIndex (1,8,9),true,(277801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[4, 45, 12, 6, 4],⟨areaIndex (4,7,8),false,(223911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[24, 45, 13, 43, 607, 68, 41],⟨areaIndex (2,8,9),true,(119981/500000)⟩⟩, .regular ⟨.polynomial 30,[611, 14],⟨areaIndex (1,3,4),true,(709677/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[612, 14],⟨areaIndex (1,4,9),true,(11277/15625)⟩⟩, .regular ⟨.polynomial 33,[38, 16],⟨areaIndex (2,3,5),true,(713523/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(713523/1000000)⟩, ⟨areaIndex (1,4,9),true,(11277/15625)⟩, ⟨areaIndex (1,3,4),true,(709677/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(119981/500000)⟩, ⟨areaIndex (4,7,8),false,(223911/1000000)⟩, ⟨areaIndex (1,8,9),true,(277801/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(4067/8000)⟩, ⟨areaIndex (1,2,8),true,(27797/200000)⟩, ⟨areaIndex (0,1,7),true,(26151/200000)⟩,
   ⟨areaIndex (3,4,7),false,(485579/1000000)⟩, ⟨areaIndex (5,7,9),false,(143891/250000)⟩, ⟨areaIndex (3,4,8),true,(151841/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 34,[39, 16],⟨areaIndex (2,5,9),true,(362787/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 630, 615],⟨areaIndex (0,1,8),true,(63351/200000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 630, 46],⟨areaIndex (0,1,9),true,(419001/1000000)⟩⟩, .regular ⟨.polynomial 40,[637, 44, 14],⟨areaIndex (0,3,4),true,(85841/200000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 55, 595],⟨areaIndex (0,5,9),true,(430347/1000000)⟩⟩, .regular ⟨.polynomial 0,[583, 10, 596],⟨areaIndex (1,5,8),false,(603107/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[46, 614, 17],⟨areaIndex (2,3,4),true,(21859/50000)⟩⟩, .regular ⟨.polynomial 46,[18, 24, 57],⟨areaIndex (3,4,7),true,(74833/200000)⟩⟩,
   .regular ⟨.polynomial 71,[55, 25, 57],⟨areaIndex (3,5,7),true,(361173/1000000)⟩⟩, .regular ⟨.polynomial 73,[58, 600, 25],⟨areaIndex (5,7,9),true,(68587/200000)⟩⟩,
   .regular ⟨.polynomial 2,[637, 68, 634, 12, 589],⟨areaIndex (1,2,3),true,(110069/1000000)⟩⟩, .regular ⟨.polynomial 49,[48, 612, 7, 622, 30],⟨areaIndex (0,3,9),true,(122707/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(122707/1000000)⟩, ⟨areaIndex (1,2,3),true,(110069/1000000)⟩, ⟨areaIndex (5,7,9),true,(68587/200000)⟩,
   ⟨areaIndex (3,5,7),true,(361173/1000000)⟩, ⟨areaIndex (3,4,7),true,(74833/200000)⟩, ⟨areaIndex (2,3,4),true,(21859/50000)⟩,
   ⟨areaIndex (1,5,8),false,(603107/1000000)⟩, ⟨areaIndex (0,5,9),true,(430347/1000000)⟩, ⟨areaIndex (0,3,4),true,(85841/200000)⟩,
   ⟨areaIndex (0,1,9),true,(419001/1000000)⟩, ⟨areaIndex (0,1,8),true,(63351/200000)⟩, ⟨areaIndex (2,5,9),true,(362787/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 50,[1, 613, 14, 623, 31],⟨areaIndex (1,3,9),true,(116513/1000000)⟩⟩, .regular ⟨.polynomial 51,[15, 30, 66, 24, 22],⟨areaIndex (1,3,8),true,(44507/200000)⟩⟩,
   .regular ⟨.polynomial 52,[14, 615, 625, 617, 33],⟨areaIndex (3,5,9),true,(57317/500000)⟩⟩, .regular ⟨.polynomial 6,[42, 0, 14, 618, 562],⟨areaIndex (4,5,9),true,(14761/125000)⟩⟩,
   .regular ⟨.polynomial 90,[69, 64, 635, 7, 25],⟨areaIndex (1,5,7),true,(134401/1000000)⟩⟩, .regular ⟨.polynomial 74,[636, 34, 631, 9, 21],⟨areaIndex (1,3,7),true,(100511/500000)⟩⟩,
   .regular ⟨.polynomial 57,[20, 646, 619, 26, 5, 60, 597],⟨areaIndex (0,3,7),true,(2123/20000)⟩⟩, .regular ⟨.polynomial 86,[4, 55, 18, 653, 630, 33, 566],⟨areaIndex (0,8,9),true,(33111/250000)⟩⟩,
   .regular ⟨.polynomial 60,[639, 0, 634, 54, 51, 648, 607],⟨areaIndex (4,7,8),true,(113007/1000000)⟩⟩, .regular ⟨.polynomial 61,[4, 1, 635, 16, 51, 649, 608],⟨areaIndex (5,7,8),true,(129347/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 650, 629, 56, 631, 17, 608],⟨areaIndex (4,5,7),true,(80183/500000)⟩⟩, .regular ⟨.polynomial 11,[614, 25, 620, 46, 8, 54, 602],⟨areaIndex (3,5,8),true,(24737/200000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(24737/200000)⟩, ⟨areaIndex (4,5,7),true,(80183/500000)⟩, ⟨areaIndex (5,7,8),true,(129347/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(113007/1000000)⟩, ⟨areaIndex (0,8,9),true,(33111/250000)⟩, ⟨areaIndex (0,3,7),true,(2123/20000)⟩,
   ⟨areaIndex (1,3,7),true,(100511/500000)⟩, ⟨areaIndex (1,5,7),true,(134401/1000000)⟩, ⟨areaIndex (4,5,9),true,(14761/125000)⟩,
   ⟨areaIndex (3,5,9),true,(57317/500000)⟩, ⟨areaIndex (1,3,8),true,(44507/200000)⟩, ⟨areaIndex (1,3,9),true,(116513/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 75,[24, 638, 15, 31, 631, 10, 18],⟨areaIndex (2,3,7),true,(227573/1000000)⟩⟩, .regular ⟨.polynomial 12,[632, 30, 15, 32, 24, 639, 19],⟨areaIndex (2,7,9),true,(187/800)⟩⟩,
   .regular ⟨.polynomial 14,[640, 25, 42, 50, 31, 633, 38],⟨areaIndex (1,7,9),true,(197097/1000000)⟩⟩, .regular ⟨.polynomial 76,[670, 1, 22, 653, 24, 634, 605],⟨areaIndex (0,2,7),true,(51713/500000)⟩⟩,
   .regular ⟨.polynomial 17,[50, 619, 59, 23, 26, 12, 606],⟨areaIndex (0,4,8),true,(46347/250000)⟩⟩, .regular ⟨.polynomial 63,[4, 620, 46, 28, 68, 14, 39],⟨areaIndex (2,3,8),true,(194511/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[54, 46, 29, 644, 654, 8, 608],⟨areaIndex (2,7,8),true,(48621/500000)⟩⟩, .regular ⟨.polynomial 83,[24, 622, 634, 34, 58, 628, 578],⟨areaIndex (4,8,9),true,(26219/250000)⟩⟩,
   .regular ⟨.polynomial 84,[4, 13, 7],⟨areaIndex (0,2,3),true,(437149/1000000)⟩⟩, .regular ⟨.polynomial 85,[5, 662, 2],⟨areaIndex (0,2,8),true,(73417/250000)⟩⟩,
   .regular ⟨.polynomial 89,[15, 49, 43],⟨areaIndex (0,3,4),false,(52461/62500)⟩⟩, .regular ⟨.polynomial 65,[6, 15, 3],⟨areaIndex (0,4,9),true,(105677/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(105677/250000)⟩, ⟨areaIndex (0,3,4),false,(52461/62500)⟩, ⟨areaIndex (0,2,8),true,(73417/250000)⟩,
   ⟨areaIndex (0,2,3),true,(437149/1000000)⟩, ⟨areaIndex (4,8,9),true,(26219/250000)⟩, ⟨areaIndex (2,7,8),true,(48621/500000)⟩,
   ⟨areaIndex (2,3,8),true,(194511/1000000)⟩, ⟨areaIndex (0,4,8),true,(46347/250000)⟩, ⟨areaIndex (0,2,7),true,(51713/500000)⟩,
   ⟨areaIndex (1,7,9),true,(197097/1000000)⟩, ⟨areaIndex (2,7,9),true,(187/800)⟩, ⟨areaIndex (2,3,7),true,(227573/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 66,[50, 16, 627],⟨areaIndex (0,5,9),true,(430761/1000000)⟩⟩, .regular ⟨.polynomial 68,[43, 651, 16],⟨areaIndex (1,4,7),false,(9449/31250)⟩⟩,
   .regular ⟨.polynomial 68,[657, 652, 17],⟨areaIndex (1,4,8),true,(299007/1000000)⟩⟩, .regular ⟨.polynomial 23,[22, 653, 17],⟨areaIndex (1,5,8),true,(89187/250000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 648, 51],⟨areaIndex (2,3,4),true,(54919/125000)⟩⟩, .regular ⟨.polynomial 25,[650, 648, 18],⟨areaIndex (2,4,5),true,(173183/500000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 59, 20],⟨areaIndex (3,5,7),true,(362859/1000000)⟩⟩, .regular ⟨.polynomial 79,[22, 11, 59],⟨areaIndex (4,7,9),true,(339761/1000000)⟩⟩,
   .support 80 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [671, 64] ⟨areaIndex (1,2,5),true,(62743/500000)⟩, .support 88 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [22, 7] ⟨areaIndex (1,4,5),true,(56483/500000)⟩,
   .support 70 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [44, 52] ⟨areaIndex (0,1,4),true,(31869/200000)⟩, .regular ⟨.polynomial 28,[47],⟨areaIndex (3,4,5),false,(286477/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(286477/1000000)⟩, ⟨areaIndex (0,1,4),true,(31869/200000)⟩, ⟨areaIndex (1,4,5),true,(56483/500000)⟩,
   ⟨areaIndex (1,2,5),true,(62743/500000)⟩, ⟨areaIndex (4,7,9),true,(339761/1000000)⟩, ⟨areaIndex (3,5,7),true,(362859/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(173183/500000)⟩, ⟨areaIndex (2,3,4),true,(54919/125000)⟩, ⟨areaIndex (1,5,8),true,(89187/250000)⟩,
   ⟨areaIndex (1,4,8),true,(299007/1000000)⟩, ⟨areaIndex (1,4,7),false,(9449/31250)⟩, ⟨areaIndex (0,5,9),true,(430761/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 29,[7],⟨areaIndex (2,4,5),false,(70081/125000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (2,3,4),false,(326817/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[63, 664, 679, 58, 38, 37, 647],⟨areaIndex (3,7,9),true,(101573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[638, 24, 679, 59, 685, 37, 648],⟨areaIndex (3,7,8),true,(27547/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[17, 63, 23, 686, 680, 1, 8],⟨areaIndex (7,8,9),true,(122233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[632, 21, 58, 14, 696, 685, 16],⟨areaIndex (0,5,8),true,(25741/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[632, 645, 59, 14, 9, 630],⟨areaIndex (2,5,8),false,(548471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[633, 646, 60, 15, 57, 658, 656],⟨areaIndex (3,4,8),true,(151887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[603, 13, 663, 31, 632, 41],⟨areaIndex (5,7,9),false,(2867/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 34, 664, 666, 7, 9],⟨areaIndex (3,4,7),false,(242153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 36, 27, 665, 704, 701, 56],⟨areaIndex (0,1,7),true,(6547/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[1, 38, 7, 3, 48, 686, 685],⟨areaIndex (1,2,8),true,(139301/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(139301/1000000)⟩, ⟨areaIndex (0,1,7),true,(6547/50000)⟩, ⟨areaIndex (3,4,7),false,(242153/500000)⟩,
   ⟨areaIndex (5,7,9),false,(2867/5000)⟩, ⟨areaIndex (3,4,8),true,(151887/1000000)⟩, ⟨areaIndex (2,5,8),false,(548471/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(25741/125000)⟩, ⟨areaIndex (7,8,9),true,(122233/1000000)⟩, ⟨areaIndex (3,7,8),true,(27547/250000)⟩,
   ⟨areaIndex (3,7,9),true,(101573/1000000)⟩, ⟨areaIndex (2,3,4),false,(326817/500000)⟩, ⟨areaIndex (2,4,5),false,(70081/125000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[2, 39, 8, 4, 47, 61, 33],⟨areaIndex (1,8,9),true,(139741/500000)⟩⟩, .regular ⟨.polynomial 30,[675, 9],⟨areaIndex (1,3,4),true,(355019/500000)⟩⟩,
   .regular ⟨.polynomial 31,[676, 9],⟨areaIndex (1,4,9),true,(722083/1000000)⟩⟩, .regular ⟨.polynomial 33,[32, 11],⟨areaIndex (2,3,5),true,(17857/25000)⟩⟩,
   .regular ⟨.polynomial 34,[33, 11],⟨areaIndex (2,5,9),true,(29053/40000)⟩⟩, .regular ⟨.polynomial 40,[699, 36, 9],⟨areaIndex (0,3,4),true,(17211/40000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 46, 657],⟨areaIndex (0,5,9),true,(107843/250000)⟩⟩, .regular ⟨.polynomial 0,[645, 6, 658],⟨areaIndex (1,5,8),false,(300713/500000)⟩⟩,
   .regular ⟨.polynomial 71,[44, 16, 46],⟨areaIndex (3,5,7),true,(18161/50000)⟩⟩, .regular ⟨.polynomial 2,[696, 56, 693, 7, 648],⟨areaIndex (1,2,3),true,(55093/500000)⟩⟩,
   .regular ⟨.polynomial 49,[37, 671, 4, 681, 20],⟨areaIndex (0,3,9),true,(61709/500000)⟩⟩, .regular ⟨.polynomial 50,[1, 672, 9, 682, 21],⟨areaIndex (1,3,9),true,(58351/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(58351/500000)⟩, ⟨areaIndex (0,3,9),true,(61709/500000)⟩, ⟨areaIndex (1,2,3),true,(55093/500000)⟩,
   ⟨areaIndex (3,5,7),true,(18161/50000)⟩, ⟨areaIndex (1,5,8),false,(300713/500000)⟩, ⟨areaIndex (0,5,9),true,(107843/250000)⟩,
   ⟨areaIndex (0,3,4),true,(17211/40000)⟩, ⟨areaIndex (2,5,9),true,(29053/40000)⟩, ⟨areaIndex (2,3,5),true,(17857/25000)⟩,
   ⟨areaIndex (1,4,9),true,(722083/1000000)⟩, ⟨areaIndex (1,3,4),true,(355019/500000)⟩, ⟨areaIndex (1,8,9),true,(139741/500000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 51,[10, 20, 54, 16, 14],⟨areaIndex (1,3,8),true,(22459/100000)⟩⟩, .regular ⟨.polynomial 52,[9, 674, 684, 676, 23],⟨areaIndex (3,5,9),true,(5743/50000)⟩⟩,
   .regular ⟨.polynomial 90,[56, 51, 693, 5, 16],⟨areaIndex (1,5,7),true,(136311/1000000)⟩⟩, .regular ⟨.polynomial 86,[1, 41, 10, 709, 686, 21, 622],⟨areaIndex (0,8,9),true,(66389/500000)⟩⟩,
   .regular ⟨.polynomial 60,[695, 0, 690, 40, 37, 704, 663],⟨areaIndex (4,7,8),true,(28347/250000)⟩⟩, .regular ⟨.polynomial 61,[2, 1, 691, 10, 37, 705, 664],⟨areaIndex (5,7,8),true,(65203/500000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 706, 685, 42, 687, 11, 664],⟨areaIndex (4,5,7),true,(80433/500000)⟩⟩, .regular ⟨.polynomial 9,[713, 16, 676, 32, 8, 40, 660],⟨areaIndex (0,8,9),true,(5317/40000)⟩⟩,
   .regular ⟨.polynomial 11,[671, 18, 677, 34, 6, 41, 659],⟨areaIndex (3,5,8),true,(30997/250000)⟩⟩, .regular ⟨.polynomial 75,[17, 695, 12, 21, 688, 8, 13],⟨areaIndex (2,3,7),true,(57327/250000)⟩⟩,
   .regular ⟨.polynomial 14,[696, 17, 29, 37, 21, 689, 27],⟨areaIndex (1,7,9),true,(12407/62500)⟩⟩, .regular ⟨.polynomial 63,[1, 674, 31, 18, 52, 9, 26],⟨areaIndex (2,3,8),true,(39249/200000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(39249/200000)⟩, ⟨areaIndex (1,7,9),true,(12407/62500)⟩, ⟨areaIndex (2,3,7),true,(57327/250000)⟩,
   ⟨areaIndex (3,5,8),true,(30997/250000)⟩, ⟨areaIndex (0,8,9),true,(5317/40000)⟩, ⟨areaIndex (4,5,7),true,(80433/500000)⟩,
   ⟨areaIndex (5,7,8),true,(65203/500000)⟩, ⟨areaIndex (4,7,8),true,(28347/250000)⟩, ⟨areaIndex (0,8,9),true,(66389/500000)⟩,
   ⟨areaIndex (1,5,7),true,(136311/1000000)⟩, ⟨areaIndex (3,5,9),true,(5743/50000)⟩, ⟨areaIndex (1,3,8),true,(22459/100000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 66,[30, 4, 675],⟨areaIndex (0,5,9),true,(431853/1000000)⟩⟩, .regular ⟨.polynomial 68,[704, 699, 8],⟨areaIndex (1,4,8),true,(74847/250000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 700, 8],⟨areaIndex (1,5,8),true,(359717/1000000)⟩⟩, .regular ⟨.polynomial 91,[0, 26, 678],⟨areaIndex (1,5,9),true,(732199/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 696, 32],⟨areaIndex (2,3,4),true,(110283/250000)⟩⟩, .regular ⟨.polynomial 25,[698, 696, 10],⟨areaIndex (2,4,5),true,(173433/500000)⟩⟩,
   .regular ⟨.polynomial 26,[34, 38, 13],⟨areaIndex (3,4,7),true,(375463/1000000)⟩⟩, .regular ⟨.polynomial 69,[13, 682, 38],⟨areaIndex (5,7,9),true,(345639/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[28],⟨areaIndex (3,4,5),false,(7143/25000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (2,4,5),false,(139717/250000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (2,3,4),false,(326567/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[682, 12, 723, 36, 729, 22, 692],⟨areaIndex (3,7,8),true,(110461/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(110461/1000000)⟩, ⟨areaIndex (2,3,4),false,(326567/500000)⟩, ⟨areaIndex (2,4,5),false,(139717/250000)⟩,
   ⟨areaIndex (3,4,5),false,(7143/25000)⟩, ⟨areaIndex (5,7,9),true,(345639/1000000)⟩, ⟨areaIndex (3,4,7),true,(375463/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(173433/500000)⟩, ⟨areaIndex (2,3,4),true,(110283/250000)⟩, ⟨areaIndex (1,5,9),true,(732199/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(359717/1000000)⟩, ⟨areaIndex (1,4,8),true,(74847/250000)⟩, ⟨areaIndex (0,5,9),true,(431853/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[674, 687, 35, 9, 34, 699, 697],⟨areaIndex (3,4,8),true,(151921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[3, 18, 704, 706, 2, 4],⟨areaIndex (3,4,7),false,(483307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,9, false⟩,[0, 21, 2, 1, 26, 35, 15],⟨areaIndex (1,8,9),true,(280779/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(280779/1000000)⟩, ⟨areaIndex (3,4,7),false,(483307/1000000)⟩, ⟨areaIndex (3,4,8),true,(151921/1000000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(431853/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(355019/500000)⟩,
   ⟨areaIndex (1,3,9),true,(58351/500000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(74847/250000)⟩,
   ⟨areaIndex (1,4,9),true,(722083/1000000)⟩, ⟨areaIndex (1,5,9),true,(732199/1000000)⟩, ⟨areaIndex (1,8,9),true,(280779/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(57327/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(173433/500000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(29053/40000)⟩, ⟨areaIndex (3,4,7),true,(375463/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(151921/1000000)⟩, ⟨areaIndex (3,5,8),true,(30997/250000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(345639/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hsub : exported.all (state56.contains) = true := by decide +kernel
  intro e he
  exact hb57 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmppStage0
