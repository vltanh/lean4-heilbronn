module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmppppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpppppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(680387/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((109869/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(170969/250000)), ((119863/1000000),(641089/1000000)), ((45827/200000),(907/1000)), ((28071/100000),(442847/500000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,4,9),false,(26065194889/31400000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,5,9),false,(30599867711/31400000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,4),false,(19708487391/25000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (26065194889/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (30599867711/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (19708487391/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,5,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,1,2,7,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 3 2 5 8 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 8 2 3 5 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 9 2 4 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 2 5 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 4 0 5 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 5 0 3 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 5 1 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 5 1 4 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 7 1 2 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 5 9 0 1 3 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 5 9 0 2 3 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,1,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,2,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,2,7,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,5,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,8,9)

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

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,2,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,5,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,3,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,4,9) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,3,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,5) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,5,8) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,4,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,5,7) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (4,7,9) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (5,7,9) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 4 2 3 5 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 7 2 3 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 9 2 5 7 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 4 0 3 5 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 5 0 3 4 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 9 1 3 5 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 4 8 1 2 3 5

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 5 9 0 2 4 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 5 9 1 2 3 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 5 9 2 3 7 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,1,4,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,3,4,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (2,5,7,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (5,7,8,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (0,1,8) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (0,1,9) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (0,2,3) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (0,4,9) 8

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .fan (1,5,9) 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 0 9 1 2 5 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 2 5 0 3 7 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 2 7 0 1 5 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 3 7 1 2 5 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 5 9 1 3 7 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 8 9 2 3 4 5

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (0,5,8,9)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 2 4 3 5 7 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def terms79 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms80 : SignedPoly := [((1),[(2,3,4),(3,4,7)]), ((-1023/1000),[(2,3,4)]), ((1023/1000),[(2,3,7)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 2) (c := 1) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation81 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 3 8 2 4 5 7

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 7 8 2 3 5 9

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (1,3,5,7)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (0,2,4) 7

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (1,3,5) 7

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .fan (1,5,8) 7

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .fan (2,4,9) 8

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 1 5 0 3 7 9

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 2 4 0 3 8 9

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 3 7 1 5 8 9

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 3 7 2 5 8 9

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .six 8 9 3 4 5 7

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .affine (1,5,8,9)

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .fan (2,3,5) 7

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .plucker ⟨3,2,7,8,9⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .six 5 9 1 2 4 7

def clause106 : Clause := [(relation106.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   clause79_holds S hs,
   clause80_holds S hs,
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 28, 12],⟨areaIndex (2,8,9),false,(107663/200000)⟩⟩, .regular ⟨.polynomial 1,[68, 28, 61, 43, 11],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 2,[67, 29, 52, 0, 6],⟨areaIndex (0,2,5),true,(48211/500000)⟩⟩, .regular ⟨.polynomial 3,[1, 16, 39, 32, 3],⟨areaIndex (1,5,7),true,(103223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 26, 31, 30, 7],⟨areaIndex (4,5,9),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 5,[39, 17, 33, 27, 5],⟨areaIndex (3,5,8),true,(24851/250000)⟩⟩,
   .regular ⟨.polynomial 6,[64, 18, 53, 34, 5],⟨areaIndex (0,5,8),true,(241/2500)⟩⟩, .regular ⟨.polynomial 7,[35, 63, 19, 69, 34, 64, 15],⟨areaIndex (2,8,9),true,(132293/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[30, 66, 35, 65, 41, 1, 11],⟨areaIndex (0,8,9),true,(51509/500000)⟩⟩, .regular ⟨.polynomial 9,[41, 57, 38, 61, 40, 59, 19],⟨areaIndex (4,5,7),true,(56081/500000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 47, 23, 55, 37, 49, 15],⟨areaIndex (2,7,9),true,(33019/250000)⟩⟩, .regular ⟨.polynomial 11,[23, 72, 2, 43, 61, 41, 12],⟨areaIndex (0,5,8),true,(97139/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(97139/1000000)⟩, ⟨areaIndex (2,7,9),true,(33019/250000)⟩, ⟨areaIndex (4,5,7),true,(56081/500000)⟩,
   ⟨areaIndex (0,8,9),true,(51509/500000)⟩, ⟨areaIndex (2,8,9),true,(132293/1000000)⟩, ⟨areaIndex (0,5,8),true,(241/2500)⟩,
   ⟨areaIndex (3,5,8),true,(24851/250000)⟩, ⟨areaIndex (4,5,9),true,(93731/1000000)⟩, ⟨areaIndex (1,5,7),true,(103223/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(48211/500000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (2,8,9),false,(107663/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[69, 39, 31, 9, 68, 40, 15],⟨areaIndex (0,8,9),true,(5151/50000)⟩⟩, .regular ⟨.polynomial 13,[54, 42, 38, 11, 52, 47, 15],⟨areaIndex (1,3,7),true,(6801/50000)⟩⟩,
   .regular ⟨.polynomial 14,[53, 41, 30, 12, 51, 43, 16],⟨areaIndex (1,7,9),true,(6801/50000)⟩⟩, .regular ⟨.polynomial 15,[13, 31, 42, 54, 57, 5, 19],⟨areaIndex (2,4,7),true,(53563/500000)⟩⟩,
   .regular ⟨.polynomial 16,[82, 28, 73, 52, 79, 38, 23],⟨areaIndex (1,3,8),true,(132293/1000000)⟩⟩, .regular ⟨.polynomial 17,[79, 29, 74, 44, 75, 39, 24],⟨areaIndex (2,3,8),true,(132293/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[82, 66, 3],⟨areaIndex (0,1,9),true,(16101/50000)⟩⟩, .regular ⟨.polynomial 19,[78, 73, 3],⟨areaIndex (0,2,4),true,(146563/500000)⟩⟩,
   .regular ⟨.polynomial 20,[79, 68, 9],⟨areaIndex (0,2,9),true,(79519/250000)⟩⟩, .regular ⟨.polynomial 21,[78, 9, 15],⟨areaIndex (0,3,5),true,(289543/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 60, 46],⟨areaIndex (1,3,4),true,(318293/1000000)⟩⟩, .regular ⟨.polynomial 23,[19, 58, 37],⟨areaIndex (1,5,8),true,(289223/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(289223/1000000)⟩, ⟨areaIndex (1,3,4),true,(318293/1000000)⟩, ⟨areaIndex (0,3,5),true,(289543/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(79519/250000)⟩, ⟨areaIndex (0,2,4),true,(146563/500000)⟩, ⟨areaIndex (0,1,9),true,(16101/50000)⟩,
   ⟨areaIndex (2,3,8),true,(132293/1000000)⟩, ⟨areaIndex (1,3,8),true,(132293/1000000)⟩, ⟨areaIndex (2,4,7),true,(53563/500000)⟩,
   ⟨areaIndex (1,7,9),true,(6801/50000)⟩, ⟨areaIndex (1,3,7),true,(6801/50000)⟩, ⟨areaIndex (0,8,9),true,(5151/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[6, 54, 48],⟨areaIndex (2,3,4),true,(318293/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 54, 15],⟨areaIndex (2,4,5),true,(9759/31250)⟩⟩,
   .regular ⟨.polynomial 26,[56, 18, 41],⟨areaIndex (2,4,9),true,(318293/1000000)⟩⟩, .regular ⟨.polynomial 27,[21, 48, 41],⟨areaIndex (3,5,7),true,(71351/250000)⟩⟩,
   .regular ⟨.polynomial 28,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 28,[63],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,5),false,(681707/1000000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,3,4),false,(21491/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[43, 71, 86, 96, 90, 75, 62],⟨areaIndex (2,7,8),true,(57471/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[44, 72, 87, 97, 12, 75, 6],⟨areaIndex (2,7,9),true,(146129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[44, 0, 82, 93, 91, 16, 53],⟨areaIndex (3,7,8),true,(19653/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[45, 1, 83, 94, 90, 9, 30],⟨areaIndex (4,5,7),true,(122483/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(122483/1000000)⟩, ⟨areaIndex (3,7,8),true,(19653/200000)⟩, ⟨areaIndex (2,7,9),true,(146129/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(57471/500000)⟩, ⟨areaIndex (2,3,4),false,(21491/31250)⟩, ⟨areaIndex (2,4,5),false,(681707/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,7),true,(71351/250000)⟩,
   ⟨areaIndex (2,4,9),true,(318293/1000000)⟩, ⟨areaIndex (2,4,5),true,(9759/31250)⟩, ⟨areaIndex (2,3,4),true,(318293/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[45, 60, 89, 93, 84, 56, 52],⟨areaIndex (7,8,9),true,(56689/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[45, 31, 25, 94, 18, 77, 73],⟨areaIndex (1,8,9),true,(18237/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[46, 32, 26, 95, 17, 71, 65],⟨areaIndex (2,8,9),true,(7277/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[44, 3, 35, 78, 85, 14, 73],⟨areaIndex (2,3,7),true,(9139/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[45, 4, 36, 79, 82, 13, 67],⟨areaIndex (2,7,9),true,(9139/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,2,5, false⟩,[45, 53, 3, 17, 39, 41],⟨areaIndex (2,5,8),false,(643023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[46, 54, 4, 18, 19, 68, 65],⟨areaIndex (3,4,8),true,(229/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[11, 0, 73, 25, 87, 29, 82],⟨areaIndex (1,7,8),true,(98817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[15, 16, 73, 4, 44, 66],⟨areaIndex (5,7,9),false,(77999/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 9, 74, 29, 13, 15],⟨areaIndex (3,4,7),false,(53391/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 10, 75, 30, 17, 72],⟨areaIndex (3,5,7),false,(628049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 61, 14, 76, 114, 112, 110],⟨areaIndex (0,1,7),true,(119901/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(119901/1000000)⟩, ⟨areaIndex (3,5,7),false,(628049/1000000)⟩, ⟨areaIndex (3,4,7),false,(53391/100000)⟩,
   ⟨areaIndex (5,7,9),false,(77999/125000)⟩, ⟨areaIndex (1,7,8),true,(98817/1000000)⟩, ⟨areaIndex (3,4,8),true,(229/2000)⟩,
   ⟨areaIndex (2,5,8),false,(643023/1000000)⟩, ⟨areaIndex (2,7,9),true,(9139/50000)⟩, ⟨areaIndex (2,3,7),true,(9139/50000)⟩,
   ⟨areaIndex (2,8,9),true,(7277/40000)⟩, ⟨areaIndex (1,8,9),true,(18237/100000)⟩, ⟨areaIndex (7,8,9),true,(56689/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[48, 60, 9, 76, 23, 74, 71],⟨areaIndex (3,4,8),true,(7251/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 66, 14, 0, 27, 104, 100],⟨areaIndex (0,5,8),true,(25447/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[3, 64, 15, 44, 90, 86, 35],⟨areaIndex (1,8,9),true,(193841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 65, 16, 45, 84, 78, 10],⟨areaIndex (2,8,9),true,(100621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[7, 15, 64, 66, 50, 96, 94],⟨areaIndex (1,2,8),true,(2977/31250)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[8, 16, 65, 67, 79, 78, 76],⟨areaIndex (3,4,8),true,(120721/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 19],⟨areaIndex (1,3,5),true,(175983/250000)⟩⟩, .regular ⟨.polynomial 31,[11, 18],⟨areaIndex (1,5,9),true,(143809/200000)⟩⟩,
   .regular ⟨.polynomial 32,[23, 21],⟨areaIndex (2,3,5),true,(720057/1000000)⟩⟩, .regular ⟨.polynomial 33,[24, 20],⟨areaIndex (2,5,9),true,(73517/100000)⟩⟩,
   .regular ⟨.polynomial 34,[117, 107, 25],⟨areaIndex (0,2,8),true,(150471/500000)⟩⟩, .regular ⟨.polynomial 35,[116, 112, 5],⟨areaIndex (0,3,4),true,(306721/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(306721/1000000)⟩, ⟨areaIndex (0,2,8),true,(150471/500000)⟩, ⟨areaIndex (2,5,9),true,(73517/100000)⟩,
   ⟨areaIndex (2,3,5),true,(720057/1000000)⟩, ⟨areaIndex (1,5,9),true,(143809/200000)⟩, ⟨areaIndex (1,3,5),true,(175983/250000)⟩,
   ⟨areaIndex (3,4,8),true,(120721/1000000)⟩, ⟨areaIndex (1,2,8),true,(2977/31250)⟩, ⟨areaIndex (2,8,9),true,(100621/500000)⟩,
   ⟨areaIndex (1,8,9),true,(193841/1000000)⟩, ⟨areaIndex (0,5,8),true,(25447/200000)⟩, ⟨areaIndex (3,4,8),true,(7251/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[117, 10, 54],⟨areaIndex (0,3,5),true,(319639/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 48, 73],⟨areaIndex (0,5,9),true,(64651/200000)⟩⟩,
   .regular ⟨.polynomial 38,[45, 100, 8],⟨areaIndex (1,3,4),true,(173007/500000)⟩⟩, .regular ⟨.polynomial 39,[101, 12, 78],⟨areaIndex (1,4,9),true,(379841/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[32, 94, 10],⟨areaIndex (2,3,8),false,(473991/1000000)⟩⟩, .regular ⟨.polynomial 41,[49, 94, 29],⟨areaIndex (2,4,5),true,(322609/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[95, 33, 80],⟨areaIndex (2,5,8),true,(150471/500000)⟩⟩, .regular ⟨.polynomial 0,[67, 15, 79],⟨areaIndex (2,5,8),false,(616073/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 33, 85],⟨areaIndex (3,4,7),true,(155993/500000)⟩⟩, .regular ⟨.polynomial 44,[63, 34, 83],⟨areaIndex (3,5,7),true,(290669/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[87, 85, 33],⟨areaIndex (4,7,9),true,(149689/500000)⟩⟩, .regular ⟨.polynomial 46,[85, 83, 34],⟨areaIndex (5,7,9),true,(149689/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(149689/500000)⟩, ⟨areaIndex (4,7,9),true,(149689/500000)⟩, ⟨areaIndex (3,5,7),true,(290669/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(155993/500000)⟩, ⟨areaIndex (2,5,8),false,(616073/1000000)⟩, ⟨areaIndex (2,5,8),true,(150471/500000)⟩,
   ⟨areaIndex (2,4,5),true,(322609/1000000)⟩, ⟨areaIndex (2,3,8),false,(473991/1000000)⟩, ⟨areaIndex (1,4,9),true,(379841/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(173007/500000)⟩, ⟨areaIndex (0,5,9),true,(64651/200000)⟩, ⟨areaIndex (0,3,5),true,(319639/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 1,[139, 14, 69, 114, 82],⟨areaIndex (1,2,5),true,(55719/500000)⟩⟩, .regular ⟨.polynomial 47,[16, 96, 106, 99, 41],⟨areaIndex (3,5,9),true,(2199/20000)⟩⟩,
   .regular ⟨.polynomial 2,[139, 16, 12, 1, 78],⟨areaIndex (0,2,5),true,(107123/1000000)⟩⟩, .regular ⟨.polynomial 3,[2, 3, 19, 104, 75],⟨areaIndex (1,5,7),true,(27527/250000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 2, 18, 102, 47],⟨areaIndex (4,5,9),true,(114489/1000000)⟩⟩, .regular ⟨.polynomial 5,[20, 89, 10, 3, 77],⟨areaIndex (3,5,8),true,(109911/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[19, 0, 135, 11, 13],⟨areaIndex (0,5,8),true,(12883/100000)⟩⟩, .regular ⟨.polynomial 49,[5, 59, 21, 19, 112, 134, 50],⟨areaIndex (0,4,9),true,(146841/500000)⟩⟩,
   .regular ⟨.polynomial 50,[23, 128, 6, 139, 113, 131, 80],⟨areaIndex (0,3,7),true,(11787/125000)⟩⟩, .regular ⟨.polynomial 8,[7, 22, 23, 138, 114, 2, 52],⟨areaIndex (0,8,9),true,(7817/62500)⟩⟩,
   .regular ⟨.polynomial 9,[16, 130, 111, 2, 66, 20, 92],⟨areaIndex (4,5,7),true,(33121/250000)⟩⟩, .regular ⟨.polynomial 51,[112, 1, 50, 21, 16, 131, 93],⟨areaIndex (5,7,8),true,(55313/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(55313/500000)⟩, ⟨areaIndex (4,5,7),true,(33121/250000)⟩, ⟨areaIndex (0,8,9),true,(7817/62500)⟩,
   ⟨areaIndex (0,3,7),true,(11787/125000)⟩, ⟨areaIndex (0,4,9),true,(146841/500000)⟩, ⟨areaIndex (0,5,8),true,(12883/100000)⟩,
   ⟨areaIndex (3,5,8),true,(109911/1000000)⟩, ⟨areaIndex (4,5,9),true,(114489/1000000)⟩, ⟨areaIndex (1,5,7),true,(27527/250000)⟩,
   ⟨areaIndex (0,2,5),true,(107123/1000000)⟩, ⟨areaIndex (3,5,9),true,(2199/20000)⟩, ⟨areaIndex (1,2,5),true,(55719/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 52,[23, 114, 6, 64, 141, 18, 52],⟨areaIndex (0,5,8),true,(133699/1000000)⟩⟩, .regular ⟨.polynomial 53,[25, 114, 16, 10, 4, 19, 56],⟨areaIndex (0,4,7),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[23, 115, 17, 13, 125, 29, 55],⟨areaIndex (1,3,7),true,(39287/200000)⟩⟩, .regular ⟨.polynomial 14,[126, 29, 16, 14, 23, 116, 56],⟨areaIndex (1,7,9),true,(201051/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 130, 12, 121, 1, 30, 94],⟨areaIndex (2,7,9),true,(183489/1000000)⟩⟩, .regular ⟨.polynomial 15,[16, 18, 31, 128, 131, 6, 93],⟨areaIndex (2,4,7),true,(29259/250000)⟩⟩,
   .regular ⟨.polynomial 55,[136, 108, 35, 120, 17, 36, 61],⟨areaIndex (1,4,8),true,(48273/500000)⟩⟩, .regular ⟨.polynomial 56,[71, 103, 121, 29, 32, 14, 91],⟨areaIndex (0,4,8),true,(5041/50000)⟩⟩,
   .regular ⟨.polynomial 57,[138, 20, 5, 34, 136, 18, 96],⟨areaIndex (2,3,7),true,(46813/250000)⟩⟩, .regular ⟨.polynomial 58,[0, 105, 58, 35, 60, 19, 48],⟨areaIndex (2,3,8),true,(81967/500000)⟩⟩,
   .regular ⟨.polynomial 59,[46, 8, 133],⟨areaIndex (0,1,4),true,(157369/500000)⟩⟩, .regular ⟨.polynomial 19,[154, 9, 5],⟨areaIndex (0,2,4),true,(311873/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(311873/1000000)⟩, ⟨areaIndex (0,1,4),true,(157369/500000)⟩, ⟨areaIndex (2,3,8),true,(81967/500000)⟩,
   ⟨areaIndex (2,3,7),true,(46813/250000)⟩, ⟨areaIndex (0,4,8),true,(5041/50000)⟩, ⟨areaIndex (1,4,8),true,(48273/500000)⟩,
   ⟨areaIndex (2,4,7),true,(29259/250000)⟩, ⟨areaIndex (2,7,9),true,(183489/1000000)⟩, ⟨areaIndex (1,7,9),true,(201051/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(39287/200000)⟩, ⟨areaIndex (0,4,7),true,(101837/1000000)⟩, ⟨areaIndex (0,5,8),true,(133699/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 60,[153, 4, 42],⟨areaIndex (0,3,4),true,(314541/1000000)⟩⟩, .regular ⟨.polynomial 21,[154, 12, 19],⟨areaIndex (0,3,5),true,(33661/100000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 128, 44],⟨areaIndex (2,3,4),true,(75531/200000)⟩⟩, .regular ⟨.polynomial 25,[9, 128, 16],⟨areaIndex (2,4,5),true,(8563/25000)⟩⟩,
   .regular ⟨.polynomial 61,[129, 67, 16],⟨areaIndex (2,5,8),true,(39821/125000)⟩⟩, .regular ⟨.polynomial 27,[23, 66, 17],⟨areaIndex (3,5,7),true,(159401/500000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 114, 65],⟨areaIndex (5,7,9),true,(79251/250000)⟩⟩, .regular ⟨.polynomial 28,[46],⟨areaIndex (3,4,5),false,(279943/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,5),false,(124469/200000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,3,4),false,(16437/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[117, 145, 20, 58, 47, 53, 136],⟨areaIndex (2,7,8),true,(117823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[117, 18, 155, 166, 164, 13, 126],⟨areaIndex (3,7,8),true,(20501/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(20501/200000)⟩, ⟨areaIndex (2,7,8),true,(117823/1000000)⟩, ⟨areaIndex (2,3,4),false,(16437/25000)⟩,
   ⟨areaIndex (2,4,5),false,(124469/200000)⟩, ⟨areaIndex (3,4,5),false,(279943/1000000)⟩, ⟨areaIndex (5,7,9),true,(79251/250000)⟩,
   ⟨areaIndex (3,5,7),true,(159401/500000)⟩, ⟨areaIndex (2,5,8),true,(39821/125000)⟩, ⟨areaIndex (2,4,5),true,(8563/25000)⟩,
   ⟨areaIndex (2,3,4),true,(75531/200000)⟩, ⟨areaIndex (0,3,5),true,(33661/100000)⟩, ⟨areaIndex (0,3,4),true,(314541/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[116, 30, 23, 165, 156, 128, 5],⟨areaIndex (7,8,9),true,(116669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[115, 7, 33, 22, 151, 142, 51],⟨areaIndex (2,7,9),true,(55099/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[115, 27, 34, 149, 156, 11, 53],⟨areaIndex (2,3,7),true,(194703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[5, 57, 141, 17, 15, 14],⟨areaIndex (0,4,8),true,(20351/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 58, 142, 18, 156, 25, 151],⟨areaIndex (1,7,8),true,(10763/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[8, 30, 142, 23, 180, 18, 178],⟨areaIndex (0,1,7),true,(25227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 31, 143, 24, 8, 10],⟨areaIndex (3,4,7),false,(61029/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 32, 144, 25, 86, 141],⟨areaIndex (3,5,7),false,(293499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[11, 33, 145, 26, 116, 39],⟨areaIndex (5,7,9),false,(585983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[49, 33, 10, 146, 150, 43, 136],⟨areaIndex (3,7,9),true,(96241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[118, 130, 66, 17, 19, 144, 141],⟨areaIndex (3,4,8),true,(122081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[119, 131, 67, 18, 62, 45],⟨areaIndex (3,5,8),true,(2801/25000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(2801/25000)⟩, ⟨areaIndex (3,4,8),true,(122081/1000000)⟩, ⟨areaIndex (3,7,9),true,(96241/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(585983/1000000)⟩, ⟨areaIndex (3,5,7),false,(293499/500000)⟩, ⟨areaIndex (3,4,7),false,(61029/125000)⟩,
   ⟨areaIndex (0,1,7),true,(25227/200000)⟩, ⟨areaIndex (1,7,8),true,(10763/100000)⟩, ⟨areaIndex (0,4,8),true,(20351/200000)⟩,
   ⟨areaIndex (2,3,7),true,(194703/1000000)⟩, ⟨areaIndex (2,7,9),true,(55099/250000)⟩, ⟨areaIndex (7,8,9),true,(116669/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 137, 12, 1, 22, 175, 171],⟨areaIndex (0,5,8),true,(139403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 37, 13, 1, 66, 34],⟨areaIndex (1,3,8),true,(80209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[6, 38, 14, 2, 162, 66, 34],⟨areaIndex (1,8,9),true,(222947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 39, 15, 3, 156, 65, 13],⟨areaIndex (2,8,9),true,(45891/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[7, 15, 136, 40, 51, 168, 166],⟨areaIndex (1,2,8),true,(9667/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[8, 16, 137, 41, 151, 56, 148],⟨areaIndex (3,4,8),true,(63877/500000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 18],⟨areaIndex (1,3,5),true,(143397/200000)⟩⟩, .regular ⟨.polynomial 31,[14, 18],⟨areaIndex (1,5,9),true,(731149/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 20],⟨areaIndex (2,3,5),true,(363589/500000)⟩⟩, .regular ⟨.polynomial 33,[22, 20],⟨areaIndex (2,5,9),true,(370671/500000)⟩⟩,
   .regular ⟨.polynomial 63,[16, 179, 17],⟨areaIndex (0,1,8),true,(65353/200000)⟩⟩, .regular ⟨.polynomial 64,[17, 179, 43],⟨areaIndex (0,1,9),true,(210093/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(210093/500000)⟩, ⟨areaIndex (0,1,8),true,(65353/200000)⟩, ⟨areaIndex (2,5,9),true,(370671/500000)⟩,
   ⟨areaIndex (2,3,5),true,(363589/500000)⟩, ⟨areaIndex (1,5,9),true,(731149/1000000)⟩, ⟨areaIndex (1,3,5),true,(143397/200000)⟩,
   ⟨areaIndex (3,4,8),true,(63877/500000)⟩, ⟨areaIndex (1,2,8),true,(9667/100000)⟩, ⟨areaIndex (2,8,9),true,(45891/200000)⟩,
   ⟨areaIndex (1,8,9),true,(222947/1000000)⟩, ⟨areaIndex (1,3,8),true,(80209/500000)⟩, ⟨areaIndex (0,5,8),true,(139403/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 65,[191, 51, 21],⟨areaIndex (0,2,3),true,(381999/1000000)⟩⟩, .regular ⟨.polynomial 34,[192, 182, 26],⟨areaIndex (0,2,8),true,(303823/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[191, 22, 8],⟨areaIndex (0,3,4),true,(322509/1000000)⟩⟩, .regular ⟨.polynomial 36,[192, 14, 15],⟨areaIndex (0,3,5),true,(344443/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[24, 54, 151],⟨areaIndex (0,4,9),true,(319827/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 55, 149],⟨areaIndex (0,5,9),true,(14299/40000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 47, 12],⟨areaIndex (1,3,4),true,(192359/500000)⟩⟩, .regular ⟨.polynomial 39,[48, 16, 154],⟨areaIndex (1,4,9),true,(412493/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[144, 17, 152],⟨areaIndex (1,5,8),false,(164643/250000)⟩⟩, .regular ⟨.polynomial 40,[47, 171, 15],⟨areaIndex (2,3,4),true,(24043/62500)⟩⟩,
   .regular ⟨.polynomial 40,[36, 172, 16],⟨areaIndex (2,3,8),false,(218363/500000)⟩⟩, .regular ⟨.polynomial 42,[172, 36, 59],⟨areaIndex (2,5,8),true,(321449/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(321449/1000000)⟩, ⟨areaIndex (2,3,8),false,(218363/500000)⟩, ⟨areaIndex (2,3,4),true,(24043/62500)⟩,
   ⟨areaIndex (1,5,8),false,(164643/250000)⟩, ⟨areaIndex (1,4,9),true,(412493/1000000)⟩, ⟨areaIndex (1,3,4),true,(192359/500000)⟩,
   ⟨areaIndex (0,5,9),true,(14299/40000)⟩, ⟨areaIndex (0,4,9),true,(319827/1000000)⟩, ⟨areaIndex (0,3,5),true,(344443/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(322509/1000000)⟩, ⟨areaIndex (0,2,8),true,(303823/1000000)⟩, ⟨areaIndex (0,2,3),true,(381999/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 0,[144, 20, 156],⟨areaIndex (2,5,8),false,(29393/50000)⟩⟩, .regular ⟨.polynomial 43,[19, 37, 162],⟨areaIndex (3,4,7),true,(323259/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[26, 38, 62],⟨areaIndex (3,5,7),true,(325171/1000000)⟩⟩, .regular ⟨.polynomial 45,[164, 162, 38],⟨areaIndex (4,7,9),true,(302669/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[215, 18, 73, 190, 158],⟨areaIndex (1,2,5),true,(113699/1000000)⟩⟩, .regular ⟨.polynomial 68,[16, 168, 206, 182, 6],⟨areaIndex (0,3,9),true,(2023/20000)⟩⟩,
   .regular ⟨.polynomial 47,[21, 173, 183, 176, 44],⟨areaIndex (3,5,9),true,(116013/1000000)⟩⟩, .regular ⟨.polynomial 2,[216, 21, 13, 2, 155],⟨areaIndex (0,2,5),true,(56227/500000)⟩⟩,
   .regular ⟨.polynomial 69,[156, 47, 3, 75, 22],⟨areaIndex (1,4,5),false,(400267/500000)⟩⟩, .regular ⟨.polynomial 4,[53, 2, 23, 179, 124],⟨areaIndex (4,5,9),true,(4793/40000)⟩⟩,
   .regular ⟨.polynomial 5,[25, 166, 10, 3, 154],⟨areaIndex (3,5,8),true,(14407/125000)⟩⟩, .regular ⟨.polynomial 70,[21, 29, 212, 185, 12],⟨areaIndex (0,4,8),true,(2717/25000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(2717/25000)⟩, ⟨areaIndex (3,5,8),true,(14407/125000)⟩, ⟨areaIndex (4,5,9),true,(4793/40000)⟩,
   ⟨areaIndex (1,4,5),false,(400267/500000)⟩, ⟨areaIndex (0,2,5),true,(56227/500000)⟩, ⟨areaIndex (3,5,9),true,(116013/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(2023/20000)⟩, ⟨areaIndex (1,2,5),true,(113699/1000000)⟩, ⟨areaIndex (4,7,9),true,(302669/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(325171/1000000)⟩, ⟨areaIndex (3,4,7),true,(323259/1000000)⟩, ⟨areaIndex (2,5,8),false,(29393/50000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 48,[22, 1, 213, 12, 13],⟨areaIndex (0,5,8),true,(148633/1000000)⟩⟩, .regular ⟨.polynomial 50,[28, 205, 6, 216, 190, 208, 157],⟨areaIndex (0,3,7),true,(95643/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 24, 28, 215, 191, 1, 129],⟨areaIndex (0,8,9),true,(26023/200000)⟩⟩, .regular ⟨.polynomial 71,[10, 207, 188, 27, 203, 21, 169],⟨areaIndex (1,5,7),true,(119447/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[60, 208, 189, 23, 70, 22, 170],⟨areaIndex (4,5,7),true,(74521/500000)⟩⟩, .regular ⟨.polynomial 51,[190, 2, 54, 23, 17, 209, 171],⟨areaIndex (5,7,8),true,(60601/500000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 192, 7, 66, 219, 62, 56],⟨areaIndex (0,5,8),true,(151841/1000000)⟩⟩, .regular ⟨.polynomial 53,[28, 192, 17, 11, 5, 63, 134],⟨areaIndex (0,4,7),true,(54633/500000)⟩⟩,
   .regular ⟨.polynomial 72,[46, 12, 212, 35, 14, 193, 164],⟨areaIndex (0,3,7),true,(1508/15625)⟩⟩, .regular ⟨.polynomial 13,[26, 194, 19, 16, 204, 36, 60],⟨areaIndex (1,3,7),true,(225213/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[205, 36, 18, 17, 26, 195, 61],⟨areaIndex (1,7,9),true,(227719/1000000)⟩⟩, .regular ⟨.polynomial 73,[232, 57, 29, 211, 35, 196, 171],⟨areaIndex (0,2,7),true,(47623/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(47623/500000)⟩, ⟨areaIndex (1,7,9),true,(227719/1000000)⟩, ⟨areaIndex (1,3,7),true,(225213/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(1508/15625)⟩, ⟨areaIndex (0,4,7),true,(54633/500000)⟩, ⟨areaIndex (0,5,8),true,(151841/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(60601/500000)⟩, ⟨areaIndex (4,5,7),true,(74521/500000)⟩, ⟨areaIndex (1,5,7),true,(119447/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(26023/200000)⟩, ⟨areaIndex (0,3,7),true,(95643/1000000)⟩, ⟨areaIndex (0,5,8),true,(148633/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 74,[19, 50, 38, 2, 210, 21, 172],⟨areaIndex (2,3,7),true,(42717/200000)⟩⟩, .regular ⟨.polynomial 15,[20, 21, 39, 208, 211, 8, 173],⟨areaIndex (2,4,7),true,(120283/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[216, 188, 43, 200, 21, 44, 141],⟨areaIndex (1,4,8),true,(99067/1000000)⟩⟩, .regular ⟨.polynomial 75,[5, 183, 63, 43, 58, 20, 54],⟨areaIndex (1,3,8),true,(3699/20000)⟩⟩,
   .regular ⟨.polynomial 58,[3, 184, 64, 42, 65, 21, 55],⟨areaIndex (2,3,8),true,(37381/200000)⟩⟩, .regular ⟨.polynomial 76,[31, 185, 199, 49, 73, 192, 144],⟨areaIndex (4,8,9),true,(24523/250000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 10, 4],⟨areaIndex (0,2,4),true,(64959/200000)⟩⟩, .regular ⟨.polynomial 60,[232, 19, 49],⟨areaIndex (0,3,4),true,(164717/500000)⟩⟩,
   .regular ⟨.polynomial 77,[13, 17, 188],⟨areaIndex (0,5,9),true,(93739/250000)⟩⟩, .regular ⟨.polynomial 24,[4, 207, 51],⟨areaIndex (2,3,4),true,(407659/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 207, 17],⟨areaIndex (2,4,5),true,(14493/40000)⟩⟩, .regular ⟨.polynomial 61,[208, 72, 17],⟨areaIndex (2,5,8),true,(13281/40000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(13281/40000)⟩, ⟨areaIndex (2,4,5),true,(14493/40000)⟩, ⟨areaIndex (2,3,4),true,(407659/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(93739/250000)⟩, ⟨areaIndex (0,3,4),true,(164717/500000)⟩, ⟨areaIndex (0,2,4),true,(64959/200000)⟩,
   ⟨areaIndex (4,8,9),true,(24523/250000)⟩, ⟨areaIndex (2,3,8),true,(37381/200000)⟩, ⟨areaIndex (1,3,8),true,(3699/20000)⟩,
   ⟨areaIndex (1,4,8),true,(99067/1000000)⟩, ⟨areaIndex (2,4,7),true,(120283/1000000)⟩, ⟨areaIndex (2,3,7),true,(42717/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 27,[25, 72, 18],⟨areaIndex (3,5,7),true,(338963/1000000)⟩⟩, .regular ⟨.polynomial 62,[19, 193, 72],⟨areaIndex (5,7,9),true,(330871/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[53],⟨areaIndex (3,4,5),false,(136411/500000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (2,4,5),false,(592341/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5],⟨areaIndex (2,3,4),false,(25507/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[195, 75, 233, 17, 242, 12, 204],⟨areaIndex (3,7,8),true,(105583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[194, 31, 23, 243, 234, 68, 4],⟨areaIndex (7,8,9),true,(118693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[193, 6, 27, 21, 229, 220, 57],⟨areaIndex (2,7,9),true,(15029/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[35, 27, 28, 227, 63, 218, 8],⟨areaIndex (2,7,8),true,(121451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[48, 27, 76, 29, 235, 60, 16],⟨areaIndex (2,3,7),true,(8547/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[5, 64, 220, 17, 15, 14],⟨areaIndex (0,4,8),true,(22623/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 65, 221, 18, 235, 25, 230],⟨areaIndex (1,7,8),true,(56141/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(56141/500000)⟩, ⟨areaIndex (0,4,8),true,(22623/200000)⟩, ⟨areaIndex (2,3,7),true,(8547/40000)⟩,
   ⟨areaIndex (2,7,8),true,(121451/1000000)⟩, ⟨areaIndex (2,7,9),true,(15029/62500)⟩, ⟨areaIndex (7,8,9),true,(118693/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(105583/1000000)⟩, ⟨areaIndex (2,3,4),false,(25507/40000)⟩, ⟨areaIndex (2,4,5),false,(592341/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(136411/500000)⟩, ⟨areaIndex (5,7,9),true,(330871/1000000)⟩, ⟨areaIndex (3,5,7),true,(338963/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 31, 221, 22, 7, 9],⟨areaIndex (3,4,7),false,(463469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 32, 222, 23, 164, 219],⟨areaIndex (3,5,7),false,(565817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[10, 33, 223, 24, 194, 40],⟨areaIndex (5,7,9),false,(563727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[50, 33, 6, 224, 262, 260, 64],⟨areaIndex (0,1,7),true,(129981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[51, 34, 7, 225, 229, 45, 215],⟨areaIndex (3,7,9),true,(48877/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[197, 209, 73, 17, 68, 46],⟨areaIndex (3,5,8),true,(29151/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[4, 36, 12, 0, 238, 70, 31],⟨areaIndex (1,8,9),true,(239843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 37, 13, 1, 232, 69, 11],⟨areaIndex (2,8,9),true,(244371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[5, 13, 212, 38, 51, 244, 242],⟨areaIndex (1,2,8),true,(48679/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[6, 14, 213, 39, 227, 55, 224],⟨areaIndex (3,4,8),true,(65493/500000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 16],⟨areaIndex (1,3,5),true,(144943/200000)⟩⟩, .regular ⟨.polynomial 31,[11, 16],⟨areaIndex (1,5,9),true,(29513/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(29513/40000)⟩, ⟨areaIndex (1,3,5),true,(144943/200000)⟩, ⟨areaIndex (3,4,8),true,(65493/500000)⟩,
   ⟨areaIndex (1,2,8),true,(48679/500000)⟩, ⟨areaIndex (2,8,9),true,(244371/1000000)⟩, ⟨areaIndex (1,8,9),true,(239843/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(29151/250000)⟩, ⟨areaIndex (3,7,9),true,(48877/500000)⟩, ⟨areaIndex (0,1,7),true,(129981/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(563727/1000000)⟩, ⟨areaIndex (3,5,7),false,(565817/1000000)⟩, ⟨areaIndex (3,4,7),false,(463469/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 32,[15, 18],⟨areaIndex (2,3,5),true,(183471/250000)⟩⟩, .regular ⟨.polynomial 33,[16, 18],⟨areaIndex (2,5,9),true,(373497/500000)⟩⟩,
   .regular ⟨.polynomial 64,[10, 254, 39],⟨areaIndex (0,1,9),true,(4507/10000)⟩⟩, .regular ⟨.polynomial 65,[39, 42, 17],⟨areaIndex (0,2,3),true,(405433/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[40, 257, 19],⟨areaIndex (0,2,8),true,(309697/1000000)⟩⟩, .regular ⟨.polynomial 35,[266, 18, 7],⟨areaIndex (0,3,4),true,(337101/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[267, 47, 12],⟨areaIndex (0,3,5),true,(72289/200000)⟩⟩, .regular ⟨.polynomial 66,[20, 52, 37],⟨areaIndex (0,4,9),true,(170661/500000)⟩⟩,
   .regular ⟨.polynomial 38,[40, 41, 10],⟨areaIndex (1,3,4),true,(415003/1000000)⟩⟩, .regular ⟨.polynomial 39,[42, 14, 39],⟨areaIndex (1,4,9),true,(218501/500000)⟩⟩,
   .regular ⟨.polynomial 40,[41, 244, 12],⟨areaIndex (2,3,4),true,(410891/1000000)⟩⟩, .regular ⟨.polynomial 40,[30, 245, 13],⟨areaIndex (2,3,8),false,(413689/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(413689/1000000)⟩, ⟨areaIndex (2,3,4),true,(410891/1000000)⟩, ⟨areaIndex (1,4,9),true,(218501/500000)⟩,
   ⟨areaIndex (1,3,4),true,(415003/1000000)⟩, ⟨areaIndex (0,4,9),true,(170661/500000)⟩, ⟨areaIndex (0,3,5),true,(72289/200000)⟩,
   ⟨areaIndex (0,3,4),true,(337101/1000000)⟩, ⟨areaIndex (0,2,8),true,(309697/1000000)⟩, ⟨areaIndex (0,2,3),true,(405433/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(4507/10000)⟩, ⟨areaIndex (2,5,9),true,(373497/500000)⟩, ⟨areaIndex (2,3,5),true,(183471/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 42,[245, 27, 54],⟨areaIndex (2,5,8),true,(335653/1000000)⟩⟩, .regular ⟨.polynomial 0,[217, 17, 229],⟨areaIndex (2,5,8),false,(35809/62500)⟩⟩,
   .regular ⟨.polynomial 43,[16, 32, 235],⟨areaIndex (3,4,7),true,(329569/1000000)⟩⟩, .regular ⟨.polynomial 44,[21, 33, 57],⟨areaIndex (3,5,7),true,(343389/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[237, 46, 33],⟨areaIndex (4,7,9),true,(61957/200000)⟩⟩, .regular ⟨.polynomial 1,[288, 15, 69, 263, 231],⟨areaIndex (1,2,5),true,(11517/100000)⟩⟩,
   .regular ⟨.polynomial 68,[14, 241, 279, 255, 6],⟨areaIndex (0,3,9),true,(112051/1000000)⟩⟩, .regular ⟨.polynomial 47,[18, 246, 256, 249, 38],⟨areaIndex (3,5,9),true,(60297/500000)⟩⟩,
   .regular ⟨.polynomial 2,[289, 18, 47, 2, 228],⟨areaIndex (0,2,5),true,(115599/1000000)⟩⟩, .regular ⟨.polynomial 69,[229, 41, 3, 71, 19],⟨areaIndex (1,4,5),false,(377143/500000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 2, 20, 252, 197],⟨areaIndex (4,5,9),true,(3899/31250)⟩⟩, .regular ⟨.polynomial 5,[22, 239, 10, 3, 227],⟨areaIndex (3,5,8),true,(119441/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(119441/1000000)⟩, ⟨areaIndex (4,5,9),true,(3899/31250)⟩, ⟨areaIndex (1,4,5),false,(377143/500000)⟩,
   ⟨areaIndex (0,2,5),true,(115599/1000000)⟩, ⟨areaIndex (3,5,9),true,(60297/500000)⟩, ⟨areaIndex (0,3,9),true,(112051/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(11517/100000)⟩, ⟨areaIndex (4,7,9),true,(61957/200000)⟩, ⟨areaIndex (3,5,7),true,(343389/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(329569/1000000)⟩, ⟨areaIndex (2,5,8),false,(35809/62500)⟩, ⟨areaIndex (2,5,8),true,(335653/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 70,[19, 26, 285, 258, 12],⟨areaIndex (0,4,8),true,(59483/500000)⟩⟩, .regular ⟨.polynomial 48,[20, 1, 286, 12, 13],⟨areaIndex (0,5,8),true,(164873/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[25, 278, 6, 62, 263, 281, 230],⟨areaIndex (0,3,7),true,(48547/500000)⟩⟩, .regular ⟨.polynomial 8,[7, 22, 25, 288, 264, 1, 202],⟨areaIndex (0,8,9),true,(33669/250000)⟩⟩,
   .regular ⟨.polynomial 71,[10, 280, 261, 25, 276, 55, 242],⟨areaIndex (1,5,7),true,(31519/250000)⟩⟩, .regular ⟨.polynomial 9,[54, 281, 262, 21, 63, 56, 243],⟨areaIndex (4,5,7),true,(159279/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[23, 264, 6, 59, 291, 55, 49],⟨areaIndex (0,5,8),true,(20799/125000)⟩⟩, .regular ⟨.polynomial 78,[15, 265, 49, 56, 7, 65, 50],⟨areaIndex (5,7,8),true,(66301/500000)⟩⟩,
   .regular ⟨.polynomial 53,[26, 265, 17, 11, 5, 57, 207],⟨areaIndex (0,4,7),true,(23071/200000)⟩⟩, .regular ⟨.polynomial 72,[40, 12, 285, 32, 14, 266, 237],⟨areaIndex (0,3,7),true,(24709/250000)⟩⟩,
   .regular ⟨.polynomial 13,[25, 267, 19, 16, 277, 33, 54],⟨areaIndex (1,3,7),true,(122229/500000)⟩⟩, .regular ⟨.polynomial 14,[278, 33, 18, 17, 25, 268, 55],⟨areaIndex (1,7,9),true,(61531/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(61531/250000)⟩, ⟨areaIndex (1,3,7),true,(122229/500000)⟩, ⟨areaIndex (0,3,7),true,(24709/250000)⟩,
   ⟨areaIndex (0,4,7),true,(23071/200000)⟩, ⟨areaIndex (5,7,8),true,(66301/500000)⟩, ⟨areaIndex (0,5,8),true,(20799/125000)⟩,
   ⟨areaIndex (4,5,7),true,(159279/1000000)⟩, ⟨areaIndex (1,5,7),true,(31519/250000)⟩, ⟨areaIndex (0,8,9),true,(33669/250000)⟩,
   ⟨areaIndex (0,3,7),true,(48547/500000)⟩, ⟨areaIndex (0,5,8),true,(164873/1000000)⟩, ⟨areaIndex (0,4,8),true,(59483/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 73,[305, 52, 63, 284, 33, 269, 244],⟨areaIndex (0,2,7),true,(101741/1000000)⟩⟩, .regular ⟨.polynomial 74,[19, 44, 35, 2, 283, 21, 245],⟨areaIndex (2,3,7),true,(115853/500000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 21, 36, 281, 284, 8, 246],⟨areaIndex (2,4,7),true,(61549/500000)⟩⟩, .regular ⟨.polynomial 55,[289, 261, 40, 273, 21, 41, 214],⟨areaIndex (1,4,8),true,(100477/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[5, 256, 58, 40, 52, 20, 49],⟨areaIndex (1,3,8),true,(202539/1000000)⟩⟩, .regular ⟨.polynomial 58,[3, 257, 59, 39, 56, 21, 50],⟨areaIndex (2,3,8),true,(102057/500000)⟩⟩,
   .regular ⟨.polynomial 76,[31, 258, 272, 46, 67, 265, 217],⟨areaIndex (4,8,9),true,(104339/1000000)⟩⟩, .regular ⟨.polynomial 59,[51, 10, 286],⟨areaIndex (0,1,4),true,(10573/31250)⟩⟩,
   .regular ⟨.polynomial 19,[7, 11, 5],⟨areaIndex (0,2,4),true,(170097/500000)⟩⟩, .regular ⟨.polynomial 60,[306, 20, 47],⟨areaIndex (0,3,4),true,(42869/125000)⟩⟩,
   .regular ⟨.polynomial 77,[15, 18, 262],⟨areaIndex (0,5,9),true,(98517/250000)⟩⟩, .regular ⟨.polynomial 24,[5, 281, 49],⟨areaIndex (2,3,4),true,(4281/10000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(4281/10000)⟩, ⟨areaIndex (0,5,9),true,(98517/250000)⟩, ⟨areaIndex (0,3,4),true,(42869/125000)⟩,
   ⟨areaIndex (0,2,4),true,(170097/500000)⟩, ⟨areaIndex (0,1,4),true,(10573/31250)⟩, ⟨areaIndex (4,8,9),true,(104339/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(102057/500000)⟩, ⟨areaIndex (1,3,8),true,(202539/1000000)⟩, ⟨areaIndex (1,4,8),true,(100477/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(61549/500000)⟩, ⟨areaIndex (2,3,7),true,(115853/500000)⟩, ⟨areaIndex (0,2,7),true,(101741/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 25,[9, 281, 18],⟨areaIndex (2,4,5),true,(375377/1000000)⟩⟩, .regular ⟨.polynomial 61,[282, 64, 17],⟨areaIndex (2,5,8),true,(347053/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[26, 68, 18],⟨areaIndex (3,5,7),true,(178813/500000)⟩⟩, .regular ⟨.polynomial 62,[19, 267, 68],⟨areaIndex (5,7,9),true,(68859/200000)⟩⟩,
   .support 79 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [37, 71] ⟨areaIndex (2,4,7),true,(15517/125000)⟩, .support 80 ⟨areaIndex (2,3,4), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [5, 64] ⟨areaIndex (2,3,7),true,(234149/1000000)⟩,
   .regular ⟨.polynomial 28,[53],⟨areaIndex (3,4,5),false,(66529/250000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (2,4,5),false,(5719/10000)⟩⟩,
   .regular ⟨.polynomial 29,[7],⟨areaIndex (2,3,4),false,(624623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[271, 73, 309, 20, 318, 15, 280],⟨areaIndex (3,7,8),true,(107889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[270, 34, 27, 319, 310, 65, 6],⟨areaIndex (7,8,9),true,(120451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[269, 8, 30, 24, 305, 296, 57],⟨areaIndex (2,7,9),true,(254461/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(254461/1000000)⟩, ⟨areaIndex (7,8,9),true,(120451/1000000)⟩, ⟨areaIndex (3,7,8),true,(107889/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(624623/1000000)⟩, ⟨areaIndex (2,4,5),false,(5719/10000)⟩, ⟨areaIndex (3,4,5),false,(66529/250000)⟩,
   ⟨areaIndex (2,3,7),true,(234149/1000000)⟩, ⟨areaIndex (2,4,7),true,(15517/125000)⟩, ⟨areaIndex (5,7,9),true,(68859/200000)⟩,
   ⟨areaIndex (3,5,7),true,(178813/500000)⟩, ⟨areaIndex (2,5,8),true,(347053/1000000)⟩, ⟨areaIndex (2,4,5),true,(375377/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[38, 30, 31, 303, 63, 294, 10],⟨areaIndex (2,7,8),true,(125243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[4, 63, 295, 19, 16, 15],⟨areaIndex (0,4,8),true,(61201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 64, 296, 20, 310, 27, 305],⟨areaIndex (1,7,8),true,(2311/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[7, 33, 296, 10, 334, 19, 332],⟨areaIndex (0,1,7),true,(26579/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 34, 297, 11, 7, 9],⟨areaIndex (3,4,7),false,(445233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 35, 298, 12, 240, 295],⟨areaIndex (3,5,7),false,(68439/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[10, 36, 299, 13, 270, 43],⟨areaIndex (5,7,9),false,(544403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[53, 35, 6, 300, 304, 47, 290],⟨areaIndex (3,7,9),true,(99031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[272, 284, 72, 18, 67, 48],⟨areaIndex (3,5,8),true,(120951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[3, 37, 11, 0, 313, 69, 33],⟨areaIndex (1,8,9),true,(253891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 38, 12, 1, 307, 68, 10],⟨areaIndex (2,8,9),true,(12877/50000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[4, 12, 287, 39, 53, 319, 317],⟨areaIndex (1,2,8),true,(19581/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(19581/200000)⟩, ⟨areaIndex (2,8,9),true,(12877/50000)⟩, ⟨areaIndex (1,8,9),true,(253891/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(120951/1000000)⟩, ⟨areaIndex (3,7,9),true,(99031/1000000)⟩, ⟨areaIndex (5,7,9),false,(544403/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(68439/125000)⟩, ⟨areaIndex (3,4,7),false,(445233/1000000)⟩, ⟨areaIndex (0,1,7),true,(26579/200000)⟩,
   ⟨areaIndex (1,7,8),true,(2311/20000)⟩, ⟨areaIndex (0,4,8),true,(61201/500000)⟩, ⟨areaIndex (2,7,8),true,(125243/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[5, 13, 288, 40, 302, 57, 299],⟨areaIndex (3,4,8),true,(33353/250000)⟩⟩, .regular ⟨.polynomial 30,[10, 15],⟨areaIndex (1,3,5),true,(730289/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 15],⟨areaIndex (1,5,9),true,(742851/1000000)⟩⟩, .regular ⟨.polynomial 32,[14, 17],⟨areaIndex (2,3,5),true,(369991/500000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 17],⟨areaIndex (2,5,9),true,(23517/31250)⟩⟩, .regular ⟨.polynomial 64,[13, 329, 41],⟨areaIndex (0,1,9),true,(472019/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[41, 44, 24],⟨areaIndex (0,2,3),true,(217363/500000)⟩⟩, .regular ⟨.polynomial 34,[42, 332, 18],⟨areaIndex (0,2,8),true,(19999/62500)⟩⟩,
   .regular ⟨.polynomial 35,[341, 18, 7],⟨areaIndex (0,3,4),true,(174407/500000)⟩⟩, .regular ⟨.polynomial 38,[40, 41, 8],⟨areaIndex (1,3,4),true,(109107/250000)⟩⟩,
   .regular ⟨.polynomial 39,[42, 12, 39],⟨areaIndex (1,4,9),true,(458707/1000000)⟩⟩, .regular ⟨.polynomial 40,[41, 317, 10],⟨areaIndex (2,3,4),true,(215263/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(215263/500000)⟩, ⟨areaIndex (1,4,9),true,(458707/1000000)⟩, ⟨areaIndex (1,3,4),true,(109107/250000)⟩,
   ⟨areaIndex (0,3,4),true,(174407/500000)⟩, ⟨areaIndex (0,2,8),true,(19999/62500)⟩, ⟨areaIndex (0,2,3),true,(217363/500000)⟩,
   ⟨areaIndex (0,1,9),true,(472019/1000000)⟩, ⟨areaIndex (2,5,9),true,(23517/31250)⟩, ⟨areaIndex (2,3,5),true,(369991/500000)⟩,
   ⟨areaIndex (1,5,9),true,(742851/1000000)⟩, ⟨areaIndex (1,3,5),true,(730289/1000000)⟩, ⟨areaIndex (3,4,8),true,(33353/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 40,[27, 318, 11],⟨areaIndex (2,3,8),false,(398211/1000000)⟩⟩, .regular ⟨.polynomial 41,[32, 318, 55],⟨areaIndex (2,4,5),true,(75283/200000)⟩⟩,
   .regular ⟨.polynomial 42,[319, 25, 54],⟨areaIndex (2,5,8),true,(70169/200000)⟩⟩, .regular ⟨.polynomial 43,[14, 29, 308],⟨areaIndex (3,4,7),true,(334301/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 30, 56],⟨areaIndex (3,5,7),true,(180721/500000)⟩⟩, .regular ⟨.polynomial 45,[310, 46, 30],⟨areaIndex (4,7,9),true,(31779/100000)⟩⟩,
   .regular ⟨.polynomial 1,[361, 13, 69, 336, 304],⟨areaIndex (1,2,5),true,(7271/62500)⟩⟩, .regular ⟨.polynomial 68,[12, 314, 352, 328, 6],⟨areaIndex (0,3,9),true,(123247/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[16, 319, 329, 322, 35],⟨areaIndex (3,5,9),true,(62011/500000)⟩⟩, .regular ⟨.polynomial 81,[7, 20, 327, 323, 36],⟨areaIndex (4,5,8),true,(23561/250000)⟩⟩,
   .regular ⟨.polynomial 2,[363, 17, 47, 3, 302],⟨areaIndex (0,2,5),true,(118859/1000000)⟩⟩, .regular ⟨.polynomial 69,[303, 39, 4, 72, 18],⟨areaIndex (1,4,5),false,(721303/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(721303/1000000)⟩, ⟨areaIndex (0,2,5),true,(118859/1000000)⟩, ⟨areaIndex (4,5,8),true,(23561/250000)⟩,
   ⟨areaIndex (3,5,9),true,(62011/500000)⟩, ⟨areaIndex (0,3,9),true,(123247/1000000)⟩, ⟨areaIndex (1,2,5),true,(7271/62500)⟩,
   ⟨areaIndex (4,7,9),true,(31779/100000)⟩, ⟨areaIndex (3,5,7),true,(180721/500000)⟩, ⟨areaIndex (3,4,7),true,(334301/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(70169/200000)⟩, ⟨areaIndex (2,4,5),true,(75283/200000)⟩, ⟨areaIndex (2,3,8),false,(398211/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 4,[10, 3, 19, 326, 271],⟨areaIndex (4,5,9),true,(128633/1000000)⟩⟩, .regular ⟨.polynomial 5,[21, 313, 10, 4, 301],⟨areaIndex (3,5,8),true,(123397/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[18, 25, 359, 332, 13],⟨areaIndex (0,4,8),true,(128923/1000000)⟩⟩, .regular ⟨.polynomial 48,[19, 1, 360, 12, 14],⟨areaIndex (0,5,8),true,(90547/500000)⟩⟩,
   .regular ⟨.polynomial 50,[24, 352, 7, 63, 337, 355, 304],⟨areaIndex (0,3,7),true,(1237/12500)⟩⟩, .regular ⟨.polynomial 8,[8, 21, 24, 362, 338, 1, 276],⟨areaIndex (0,8,9),true,(27897/200000)⟩⟩,
   .regular ⟨.polynomial 71,[11, 354, 335, 24, 350, 55, 316],⟨areaIndex (1,5,7),true,(2633/20000)⟩⟩, .regular ⟨.polynomial 78,[14, 337, 45, 17, 5, 50, 46],⟨areaIndex (5,7,8),true,(28671/200000)⟩⟩,
   .regular ⟨.polynomial 53,[23, 337, 16, 9, 3, 18, 279],⟨areaIndex (0,4,7),true,(30161/250000)⟩⟩, .regular ⟨.polynomial 72,[37, 10, 357, 29, 13, 338, 309],⟨areaIndex (0,3,7),true,(101119/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 339, 18, 15, 349, 30, 50],⟨areaIndex (1,3,7),true,(129653/500000)⟩⟩, .regular ⟨.polynomial 14,[350, 30, 17, 16, 24, 340, 51],⟨areaIndex (1,7,9),true,(261613/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(261613/1000000)⟩, ⟨areaIndex (1,3,7),true,(129653/500000)⟩, ⟨areaIndex (0,3,7),true,(101119/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(30161/250000)⟩, ⟨areaIndex (5,7,8),true,(28671/200000)⟩, ⟨areaIndex (1,5,7),true,(2633/20000)⟩,
   ⟨areaIndex (0,8,9),true,(27897/200000)⟩, ⟨areaIndex (0,3,7),true,(1237/12500)⟩, ⟨areaIndex (0,5,8),true,(90547/500000)⟩,
   ⟨areaIndex (0,4,8),true,(128923/1000000)⟩, ⟨areaIndex (3,5,8),true,(123397/1000000)⟩, ⟨areaIndex (4,5,9),true,(128633/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 73,[377, 48, 61, 356, 30, 341, 316],⟨areaIndex (0,2,7),true,(21387/200000)⟩⟩, .regular ⟨.polynomial 74,[18, 41, 32, 2, 355, 20, 317],⟨areaIndex (2,3,7),true,(61639/250000)⟩⟩,
   .regular ⟨.polynomial 82,[24, 52, 343, 37, 57, 12, 25],⟨areaIndex (4,5,7),true,(21451/125000)⟩⟩, .regular ⟨.polynomial 15,[20, 21, 34, 354, 357, 0, 319],⟨areaIndex (2,4,7),true,(12613/100000)⟩⟩,
   .regular ⟨.polynomial 55,[362, 18, 38, 346, 21, 39, 287],⟨areaIndex (1,4,8),true,(12707/125000)⟩⟩, .regular ⟨.polynomial 58,[3, 329, 55, 36, 52, 20, 46],⟨areaIndex (2,3,8),true,(219789/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[21, 53, 37, 56, 351, 10, 289],⟨areaIndex (7,8,9),true,(6067/50000)⟩⟩, .regular ⟨.polynomial 76,[31, 331, 345, 44, 29, 338, 290],⟨areaIndex (4,8,9),true,(109147/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[52, 11, 359],⟨areaIndex (0,1,4),true,(346539/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 12, 5],⟨areaIndex (0,2,4),true,(353709/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[379, 19, 45],⟨areaIndex (0,3,4),true,(71067/200000)⟩⟩, .regular ⟨.polynomial 77,[19, 17, 335],⟨areaIndex (0,5,9),true,(413579/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(413579/1000000)⟩, ⟨areaIndex (0,3,4),true,(71067/200000)⟩, ⟨areaIndex (0,2,4),true,(353709/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(346539/1000000)⟩, ⟨areaIndex (4,8,9),true,(109147/1000000)⟩, ⟨areaIndex (7,8,9),true,(6067/50000)⟩,
   ⟨areaIndex (2,3,8),true,(219789/1000000)⟩, ⟨areaIndex (1,4,8),true,(12707/125000)⟩, ⟨areaIndex (2,4,7),true,(12613/100000)⟩,
   ⟨areaIndex (4,5,7),true,(21451/125000)⟩, ⟨areaIndex (2,3,7),true,(61639/250000)⟩, ⟨areaIndex (0,2,7),true,(21387/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 84,[13, 17, 31],⟨areaIndex (1,3,5),true,(376199/500000)⟩⟩, .regular ⟨.polynomial 24,[7, 355, 48],⟨areaIndex (2,3,4),true,(446201/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 355, 11],⟨areaIndex (2,4,5),true,(195369/500000)⟩⟩, .regular ⟨.polynomial 61,[356, 62, 19],⟨areaIndex (2,5,8),true,(180799/500000)⟩⟩,
   .regular ⟨.polynomial 27,[26, 66, 20],⟨areaIndex (3,5,7),true,(374641/1000000)⟩⟩, .regular ⟨.polynomial 62,[21, 341, 10],⟨areaIndex (5,7,9),true,(71539/200000)⟩⟩,
   .support 79 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [38, 69] ⟨areaIndex (2,4,7),true,(130183/1000000)⟩, .support 80 ⟨areaIndex (2,3,4), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [5, 62] ⟨areaIndex (2,3,7),true,(63001/250000)⟩,
   .regular ⟨.polynomial 28,[52],⟨areaIndex (3,4,5),false,(130009/500000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (2,4,5),false,(553799/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7],⟨areaIndex (2,3,4),false,(304631/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[345, 71, 383, 22, 392, 17, 354],⟨areaIndex (3,7,8),true,(10999/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(10999/100000)⟩, ⟨areaIndex (2,3,4),false,(304631/500000)⟩, ⟨areaIndex (2,4,5),false,(553799/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(130009/500000)⟩, ⟨areaIndex (2,3,7),true,(63001/250000)⟩, ⟨areaIndex (2,4,7),true,(130183/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(71539/200000)⟩, ⟨areaIndex (3,5,7),true,(374641/1000000)⟩, ⟨areaIndex (2,5,8),true,(180799/500000)⟩,
   ⟨areaIndex (2,4,5),true,(195369/500000)⟩, ⟨areaIndex (2,3,4),true,(446201/1000000)⟩, ⟨areaIndex (1,3,5),true,(376199/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[344, 34, 32, 393, 384, 64, 6],⟨areaIndex (7,8,9),true,(12221/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[343, 8, 30, 26, 379, 370, 56],⟨areaIndex (2,7,9),true,(265721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[38, 23, 31, 377, 62, 368, 10],⟨areaIndex (2,7,8),true,(64399/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[4, 62, 369, 21, 17, 16],⟨areaIndex (0,4,8),true,(32923/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[5, 63, 370, 22, 384, 29, 379],⟨areaIndex (1,7,8),true,(23677/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[7, 26, 370, 10, 408, 20, 406],⟨areaIndex (0,1,7),true,(135577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 27, 371, 11, 7, 9],⟨areaIndex (3,4,7),false,(424851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 28, 372, 12, 314, 369],⟨areaIndex (3,5,7),false,(525859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 29, 373, 13, 377, 367, 47],⟨areaIndex (3,7,9),true,(25073/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[11, 30, 374, 14, 345, 44],⟨areaIndex (5,7,9),false,(260927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[346, 358, 71, 18, 66, 49],⟨areaIndex (3,5,8),true,(62431/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[3, 39, 11, 0, 22, 36],⟨areaIndex (1,3,8),true,(3421/15625)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(3421/15625)⟩, ⟨areaIndex (3,5,8),true,(62431/500000)⟩, ⟨areaIndex (5,7,9),false,(260927/500000)⟩,
   ⟨areaIndex (3,7,9),true,(25073/250000)⟩, ⟨areaIndex (3,5,7),false,(525859/1000000)⟩, ⟨areaIndex (3,4,7),false,(424851/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(135577/1000000)⟩, ⟨areaIndex (1,7,8),true,(23677/200000)⟩, ⟨areaIndex (0,4,8),true,(32923/250000)⟩,
   ⟨areaIndex (2,7,8),true,(64399/500000)⟩, ⟨areaIndex (2,7,9),true,(265721/1000000)⟩, ⟨areaIndex (7,8,9),true,(12221/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[4, 40, 12, 1, 388, 69, 36],⟨areaIndex (1,8,9),true,(1681/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 41, 13, 2, 382, 68, 11],⟨areaIndex (2,8,9),true,(271963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[4, 13, 362, 42, 55, 394, 392],⟨areaIndex (1,2,8),true,(3077/31250)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[5, 14, 363, 43, 377, 59, 374],⟨areaIndex (3,4,8),true,(68001/500000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 16],⟨areaIndex (2,3,5),true,(372819/500000)⟩⟩, .regular ⟨.polynomial 33,[14, 16],⟨areaIndex (2,5,9),true,(378929/500000)⟩⟩,
   .regular ⟨.polynomial 64,[12, 402, 42],⟨areaIndex (0,1,9),true,(49019/100000)⟩⟩, .regular ⟨.polynomial 65,[42, 45, 23],⟨areaIndex (0,2,3),true,(230029/500000)⟩⟩,
   .regular ⟨.polynomial 85,[43, 47, 25],⟨areaIndex (0,2,4),true,(178881/500000)⟩⟩, .regular ⟨.polynomial 34,[44, 406, 18],⟨areaIndex (0,2,8),true,(328733/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[415, 18, 6],⟨areaIndex (0,3,4),true,(180347/500000)⟩⟩, .regular ⟨.polynomial 38,[11, 42, 7],⟨areaIndex (1,3,4),true,(228301/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(228301/500000)⟩, ⟨areaIndex (0,3,4),true,(180347/500000)⟩, ⟨areaIndex (0,2,8),true,(328733/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(178881/500000)⟩, ⟨areaIndex (0,2,3),true,(230029/500000)⟩, ⟨areaIndex (0,1,9),true,(49019/100000)⟩,
   ⟨areaIndex (2,5,9),true,(378929/500000)⟩, ⟨areaIndex (2,3,5),true,(372819/500000)⟩, ⟨areaIndex (3,4,8),true,(68001/500000)⟩,
   ⟨areaIndex (1,2,8),true,(3077/31250)⟩, ⟨areaIndex (2,8,9),true,(271963/1000000)⟩, ⟨areaIndex (1,8,9),true,(1681/6250)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 86,[49, 53, 31],⟨areaIndex (1,3,5),true,(765597/1000000)⟩⟩, .regular ⟨.polynomial 39,[44, 12, 41],⟨areaIndex (1,4,9),true,(479763/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[55, 21, 54],⟨areaIndex (1,5,8),true,(39339/100000)⟩⟩, .regular ⟨.polynomial 67,[0, 14, 375],⟨areaIndex (1,5,9),true,(15107/20000)⟩⟩,
   .regular ⟨.polynomial 40,[29, 394, 12],⟨areaIndex (2,3,8),false,(19013/50000)⟩⟩, .regular ⟨.polynomial 41,[34, 394, 50],⟨areaIndex (2,4,5),true,(394791/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[396, 16, 46],⟨areaIndex (2,4,9),true,(47411/100000)⟩⟩, .regular ⟨.polynomial 42,[396, 28, 59],⟨areaIndex (2,5,8),true,(365153/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[16, 32, 385],⟨areaIndex (3,4,7),true,(21187/62500)⟩⟩, .regular ⟨.polynomial 44,[22, 33, 61],⟨areaIndex (3,5,7),true,(378207/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[387, 50, 33],⟨areaIndex (4,7,9),true,(324357/1000000)⟩⟩, .regular ⟨.polynomial 1,[438, 17, 72, 413, 381],⟨areaIndex (1,2,5),true,(23497/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(23497/200000)⟩, ⟨areaIndex (4,7,9),true,(324357/1000000)⟩, ⟨areaIndex (3,5,7),true,(378207/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(21187/62500)⟩, ⟨areaIndex (2,5,8),true,(365153/1000000)⟩, ⟨areaIndex (2,4,9),true,(47411/100000)⟩,
   ⟨areaIndex (2,4,5),true,(394791/1000000)⟩, ⟨areaIndex (2,3,8),false,(19013/50000)⟩, ⟨areaIndex (1,5,9),true,(15107/20000)⟩,
   ⟨areaIndex (1,5,8),true,(39339/100000)⟩, ⟨areaIndex (1,4,9),true,(479763/1000000)⟩, ⟨areaIndex (1,3,5),true,(765597/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 68,[16, 391, 429, 405, 7],⟨areaIndex (0,3,9),true,(135261/1000000)⟩⟩, .regular ⟨.polynomial 47,[20, 396, 406, 399, 38],⟨areaIndex (3,5,9),true,(32003/250000)⟩⟩,
   .regular ⟨.polynomial 81,[8, 22, 404, 400, 39],⟨areaIndex (4,5,8),true,(51161/500000)⟩⟩, .regular ⟨.polynomial 89,[9, 398, 8, 401, 40],⟨areaIndex (4,5,9),true,(16579/125000)⟩⟩,
   .regular ⟨.polynomial 2,[441, 22, 52, 4, 380],⟨areaIndex (0,2,5),true,(122183/1000000)⟩⟩, .regular ⟨.polynomial 69,[381, 43, 5, 1, 23],⟨areaIndex (1,4,5),false,(691561/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 4, 24, 404, 349],⟨areaIndex (4,5,9),true,(133427/1000000)⟩⟩, .regular ⟨.polynomial 5,[26, 391, 11, 5, 379],⟨areaIndex (3,5,8),true,(5101/40000)⟩⟩,
   .regular ⟨.polynomial 48,[22, 0, 437, 12, 15],⟨areaIndex (0,5,8),true,(3991/20000)⟩⟩, .regular ⟨.polynomial 71,[9, 429, 410, 26, 425, 57, 391],⟨areaIndex (1,5,7),true,(136853/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[37, 447, 430, 21, 9, 0, 386],⟨areaIndex (0,3,7),true,(25407/250000)⟩⟩, .regular ⟨.polynomial 91,[440, 16, 402, 26, 10, 413, 48],⟨areaIndex (0,8,9),true,(73813/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(73813/500000)⟩, ⟨areaIndex (0,3,7),true,(25407/250000)⟩, ⟨areaIndex (1,5,7),true,(136853/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(3991/20000)⟩, ⟨areaIndex (3,5,8),true,(5101/40000)⟩, ⟨areaIndex (4,5,9),true,(133427/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(691561/1000000)⟩, ⟨areaIndex (0,2,5),true,(122183/1000000)⟩, ⟨areaIndex (4,5,9),true,(16579/125000)⟩,
   ⟨areaIndex (4,5,8),true,(51161/500000)⟩, ⟨areaIndex (3,5,9),true,(32003/250000)⟩, ⟨areaIndex (0,3,9),true,(135261/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 78,[14, 414, 48, 18, 4, 53, 49],⟨areaIndex (5,7,8),true,(156251/1000000)⟩⟩, .regular ⟨.polynomial 53,[26, 414, 16, 8, 2, 19, 356],⟨areaIndex (0,4,7),true,(25377/200000)⟩⟩,
   .regular ⟨.polynomial 13,[26, 415, 17, 14, 425, 33, 52],⟨areaIndex (1,3,7),true,(17113/62500)⟩⟩, .regular ⟨.polynomial 14,[426, 33, 16, 15, 25, 416, 53],⟨areaIndex (1,7,9),true,(55329/200000)⟩⟩,
   .regular ⟨.polynomial 73,[453, 50, 64, 432, 33, 417, 392],⟨areaIndex (0,2,7),true,(55803/500000)⟩⟩, .regular ⟨.polynomial 74,[17, 44, 35, 2, 431, 19, 393],⟨areaIndex (2,3,7),true,(261117/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[27, 45, 402, 3, 26, 54, 46],⟨areaIndex (1,8,9),true,(140721/500000)⟩⟩, .regular ⟨.polynomial 93,[23, 46, 403, 1, 37, 55, 47],⟨areaIndex (2,8,9),true,(274337/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[26, 56, 421, 40, 61, 12, 27],⟨areaIndex (4,5,7),true,(191113/1000000)⟩⟩, .regular ⟨.polynomial 55,[439, 18, 32, 423, 21, 41, 364],⟨areaIndex (1,4,8),true,(106609/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[4, 406, 58, 40, 55, 20, 48],⟨areaIndex (2,3,8),true,(11893/50000)⟩⟩, .regular ⟨.polynomial 83,[21, 56, 41, 59, 428, 10, 366],⟨areaIndex (7,8,9),true,(126103/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(126103/1000000)⟩, ⟨areaIndex (2,3,8),true,(11893/50000)⟩, ⟨areaIndex (1,4,8),true,(106609/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(191113/1000000)⟩, ⟨areaIndex (2,8,9),true,(274337/1000000)⟩, ⟨areaIndex (1,8,9),true,(140721/500000)⟩,
   ⟨areaIndex (2,3,7),true,(261117/1000000)⟩, ⟨areaIndex (0,2,7),true,(55803/500000)⟩, ⟨areaIndex (1,7,9),true,(55329/200000)⟩,
   ⟨areaIndex (1,3,7),true,(17113/62500)⟩, ⟨areaIndex (0,4,7),true,(25377/200000)⟩, ⟨areaIndex (5,7,8),true,(156251/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 94,[422, 0, 3, 415, 27, 408, 52],⟨areaIndex (4,8,9),true,(29013/250000)⟩⟩, .regular ⟨.polynomial 59,[55, 11, 436],⟨areaIndex (0,1,4),true,(177731/500000)⟩⟩,
   .regular ⟨.polynomial 77,[17, 14, 410],⟨areaIndex (0,5,9),true,(27511/62500)⟩⟩, .regular ⟨.polynomial 84,[12, 17, 29],⟨areaIndex (1,3,5),true,(197217/250000)⟩⟩,
   .regular ⟨.polynomial 23,[18, 59, 15],⟨areaIndex (1,5,8),true,(411489/1000000)⟩⟩, .regular ⟨.polynomial 95,[0, 10, 413],⟨areaIndex (1,5,9),true,(785931/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 432, 50],⟨areaIndex (2,3,4),true,(233431/500000)⟩⟩, .regular ⟨.polynomial 25,[72, 432, 10],⟨areaIndex (2,4,5),true,(51787/125000)⟩⟩,
   .regular ⟨.polynomial 26,[434, 12, 7],⟨areaIndex (2,4,9),true,(483389/1000000)⟩⟩, .regular ⟨.polynomial 61,[434, 66, 20],⟨areaIndex (2,5,8),true,(378049/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[26, 70, 21],⟨areaIndex (3,5,7),true,(196883/500000)⟩⟩, .regular ⟨.polynomial 62,[22, 419, 11],⟨areaIndex (5,7,9),true,(187677/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(187677/500000)⟩, ⟨areaIndex (3,5,7),true,(196883/500000)⟩, ⟨areaIndex (2,5,8),true,(378049/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(483389/1000000)⟩, ⟨areaIndex (2,4,5),true,(51787/125000)⟩, ⟨areaIndex (2,3,4),true,(233431/500000)⟩,
   ⟨areaIndex (1,5,9),true,(785931/1000000)⟩, ⟨areaIndex (1,5,8),true,(411489/1000000)⟩, ⟨areaIndex (1,3,5),true,(197217/250000)⟩,
   ⟨areaIndex (0,5,9),true,(27511/62500)⟩, ⟨areaIndex (0,1,4),true,(177731/500000)⟩, ⟨areaIndex (4,8,9),true,(29013/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.support 79 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [39, 73] ⟨areaIndex (2,4,7),true,(1371/10000)⟩, .support 80 ⟨areaIndex (2,3,4), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [6, 66] ⟨areaIndex (2,3,7),true,(136487/500000)⟩,
   .regular ⟨.polynomial 29,[7],⟨areaIndex (2,4,5),false,(266569/500000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (2,3,4),false,(73213/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[422, 74, 460, 23, 469, 17, 431],⟨areaIndex (3,7,8),true,(28103/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[35, 20, 31, 452, 62, 443, 7],⟨areaIndex (2,7,8),true,(66421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[2, 62, 444, 19, 458, 27, 453],⟨areaIndex (1,7,8),true,(121709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, true⟩,[386, 8, 444, 5, 461, 421],⟨areaIndex (1,3,7),false,(209197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[387, 9, 445, 6, 387],⟨areaIndex (2,3,7),false,(210117/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[388, 10, 446, 7, 14, 6],⟨areaIndex (2,4,7),false,(99573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[7, 25, 447, 9, 485, 20, 483],⟨areaIndex (0,1,7),true,(138783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 26, 448, 10, 16, 66],⟨areaIndex (2,3,7),true,(8537/31250)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(8537/31250)⟩, ⟨areaIndex (0,1,7),true,(138783/1000000)⟩, ⟨areaIndex (2,4,7),false,(99573/500000)⟩,
   ⟨areaIndex (2,3,7),false,(210117/500000)⟩, ⟨areaIndex (1,3,7),false,(209197/500000)⟩, ⟨areaIndex (1,7,8),true,(121709/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(66421/500000)⟩, ⟨areaIndex (3,7,8),true,(28103/250000)⟩, ⟨areaIndex (2,3,4),false,(73213/125000)⟩,
   ⟨areaIndex (2,4,5),false,(266569/500000)⟩, ⟨areaIndex (2,3,7),true,(136487/500000)⟩, ⟨areaIndex (2,4,7),true,(1371/10000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[9, 27, 449, 11, 15, 66],⟨areaIndex (2,7,9),true,(27921/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[10, 28, 450, 12, 392, 447],⟨areaIndex (3,5,7),false,(12483/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[11, 29, 451, 13, 11],⟨areaIndex (4,5,7),false,(151519/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[12, 30, 452, 14, 423, 44],⟨areaIndex (5,7,9),false,(494153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[424, 436, 32, 18, 466, 428],⟨areaIndex (1,8,9),false,(230373/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[425, 437, 33, 19, 72, 51],⟨areaIndex (3,5,8),true,(64669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[4, 41, 13, 0, 26, 39],⟨areaIndex (1,3,8),true,(124261/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[5, 42, 14, 1, 467, 25, 39],⟨areaIndex (1,8,9),true,(37071/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 43, 15, 2, 75, 8],⟨areaIndex (2,3,8),true,(238627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 44, 16, 3, 462, 75, 8],⟨areaIndex (2,8,9),true,(290913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[6, 34, 442, 45, 456, 61, 453],⟨areaIndex (3,4,8),true,(27859/200000)⟩⟩, .regular ⟨.polynomial 64,[12, 479, 43],⟨areaIndex (0,1,9),true,(127107/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(127107/250000)⟩, ⟨areaIndex (3,4,8),true,(27859/200000)⟩, ⟨areaIndex (2,8,9),true,(290913/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(238627/1000000)⟩, ⟨areaIndex (1,8,9),true,(37071/125000)⟩, ⟨areaIndex (1,3,8),true,(124261/500000)⟩,
   ⟨areaIndex (3,5,8),true,(64669/500000)⟩, ⟨areaIndex (1,8,9),false,(230373/500000)⟩, ⟨areaIndex (5,7,9),false,(494153/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(151519/500000)⟩, ⟨areaIndex (3,5,7),false,(12483/25000)⟩, ⟨areaIndex (2,7,9),true,(27921/100000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 38,[5, 38, 1],⟨areaIndex (1,3,4),true,(247213/500000)⟩⟩, .regular ⟨.polynomial 86,[46, 51, 26],⟨areaIndex (1,3,5),true,(804427/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[52, 19, 49],⟨areaIndex (1,5,8),true,(414813/1000000)⟩⟩, .regular ⟨.polynomial 67,[0, 7, 447],⟨areaIndex (1,5,9),true,(804381/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 466, 5],⟨areaIndex (2,3,4),true,(235461/500000)⟩⟩, .regular ⟨.polynomial 40,[25, 467, 6],⟨areaIndex (2,3,8),false,(353409/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[18, 467, 31],⟨areaIndex (2,3,5),true,(15199/20000)⟩⟩, .regular ⟨.polynomial 41,[30, 468, 46],⟨areaIndex (2,4,5),true,(421213/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[470, 10, 43],⟨areaIndex (2,4,9),true,(99993/200000)⟩⟩, .regular ⟨.polynomial 42,[470, 27, 56],⟨areaIndex (2,5,8),true,(382093/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[0, 12, 454],⟨areaIndex (2,5,9),true,(383003/500000)⟩⟩, .regular ⟨.polynomial 43,[12, 30, 460],⟨areaIndex (3,4,7),true,(344707/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(344707/1000000)⟩, ⟨areaIndex (2,5,9),true,(383003/500000)⟩, ⟨areaIndex (2,5,8),true,(382093/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(99993/200000)⟩, ⟨areaIndex (2,4,5),true,(421213/1000000)⟩, ⟨areaIndex (2,3,5),true,(15199/20000)⟩,
   ⟨areaIndex (2,3,8),false,(353409/1000000)⟩, ⟨areaIndex (2,3,4),true,(235461/500000)⟩, ⟨areaIndex (1,5,9),true,(804381/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(414813/1000000)⟩, ⟨areaIndex (1,3,5),true,(804427/1000000)⟩, ⟨areaIndex (1,3,4),true,(247213/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 44,[18, 31, 59],⟨areaIndex (3,5,7),true,(398001/1000000)⟩⟩, .regular ⟨.polynomial 1,[512, 2, 68, 487, 455],⟨areaIndex (1,2,5),true,(59511/500000)⟩⟩,
   .regular ⟨.polynomial 97,[492, 37, 490, 9, 29],⟨areaIndex (1,2,4),true,(67279/500000)⟩⟩, .regular ⟨.polynomial 98,[10, 476, 8, 38, 36],⟨areaIndex (2,3,7),true,(277573/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[39, 5, 7, 477, 37],⟨areaIndex (2,7,9),true,(71049/250000)⟩⟩, .regular ⟨.polynomial 100,[15, 36, 62, 23, 27],⟨areaIndex (1,3,8),true,(31503/125000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 473, 483, 476, 38],⟨areaIndex (3,5,9),true,(67717/500000)⟩⟩, .regular ⟨.polynomial 101,[3, 470, 484, 38, 13],⟨areaIndex (3,7,9),true,(821/8000)⟩⟩,
   .regular ⟨.polynomial 89,[12, 475, 11, 478, 40],⟨areaIndex (4,5,9),true,(146267/1000000)⟩⟩, .regular ⟨.polynomial 102,[497, 9, 492, 5, 35],⟨areaIndex (1,3,7),true,(290601/1000000)⟩⟩,
   .regular ⟨.polynomial 102,[498, 10, 493, 6, 38],⟨areaIndex (2,4,7),true,(138319/1000000)⟩⟩, .regular ⟨.polynomial 103,[499, 10, 1, 484, 38],⟨areaIndex (1,5,7),true,(152391/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(152391/1000000)⟩, ⟨areaIndex (2,4,7),true,(138319/1000000)⟩, ⟨areaIndex (1,3,7),true,(290601/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(146267/1000000)⟩, ⟨areaIndex (3,7,9),true,(821/8000)⟩, ⟨areaIndex (3,5,9),true,(67717/500000)⟩,
   ⟨areaIndex (1,3,8),true,(31503/125000)⟩, ⟨areaIndex (2,7,9),true,(71049/250000)⟩, ⟨areaIndex (2,3,7),true,(277573/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(67279/500000)⟩, ⟨areaIndex (1,2,5),true,(59511/500000)⟩, ⟨areaIndex (3,5,7),true,(398001/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 104,[1, 11, 485, 12, 33],⟨areaIndex (2,3,7),true,(287451/1000000)⟩⟩, .regular ⟨.polynomial 105,[7, 469, 22, 476, 32],⟨areaIndex (3,5,8),true,(67299/500000)⟩⟩,
   .regular ⟨.polynomial 78,[13, 488, 45, 18, 0, 3, 46],⟨areaIndex (5,7,8),true,(10989/62500)⟩⟩, .regular ⟨.polynomial 13,[26, 488, 15, 13, 498, 20, 48],⟨areaIndex (1,3,7),true,(295767/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[525, 11, 61, 504, 28, 489, 464],⟨areaIndex (0,2,7),true,(7353/62500)⟩⟩, .regular ⟨.polynomial 92,[26, 9, 473, 1, 25, 48, 39],⟨areaIndex (1,8,9),true,(160717/500000)⟩⟩,
   .regular ⟨.polynomial 82,[22, 49, 491, 31, 7, 4, 24],⟨areaIndex (4,5,7),true,(111657/500000)⟩⟩, .regular ⟨.polynomial 106,[16, 55, 502, 20, 507, 10, 467],⟨areaIndex (2,4,7),true,(138887/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[7, 476, 51, 21, 50, 13, 40],⟨areaIndex (2,3,8),true,(264761/1000000)⟩⟩, .regular ⟨.polynomial 84,[5, 9, 20],⟨areaIndex (1,3,5),true,(846159/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 51, 7],⟨areaIndex (1,5,8),true,(112481/250000)⟩⟩, .regular ⟨.polynomial 24,[2, 497, 36],⟨areaIndex (2,3,4),true,(15533/31250)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(15533/31250)⟩, ⟨areaIndex (1,5,8),true,(112481/250000)⟩, ⟨areaIndex (1,3,5),true,(846159/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(264761/1000000)⟩, ⟨areaIndex (2,4,7),true,(138887/1000000)⟩, ⟨areaIndex (4,5,7),true,(111657/500000)⟩,
   ⟨areaIndex (1,8,9),true,(160717/500000)⟩, ⟨areaIndex (0,2,7),true,(7353/62500)⟩, ⟨areaIndex (1,3,7),true,(295767/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(10989/62500)⟩, ⟨areaIndex (3,5,8),true,(67299/500000)⟩, ⟨areaIndex (2,3,7),true,(287451/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 25,[4, 497, 5],⟨areaIndex (2,4,5),true,(455201/1000000)⟩⟩, .support 79 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [25, 57] ⟨areaIndex (2,4,7),true,(147349/1000000)⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (2,4,5),false,(15717/31250)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (2,3,4),false,(544799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[482, 23, 520, 11, 529, 7, 491],⟨areaIndex (3,7,8),true,(7251/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,5, false⟩,[477, 485, 11, 6, 7, 22],⟨areaIndex (3,5,8),true,(71639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[2, 43, 504, 9, 2],⟨areaIndex (2,3,8),false,(39063/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,8, true⟩,[4, 12, 504, 5, 0, 44, 1],⟨areaIndex (3,7,8),false,(9543/100000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(9543/100000)⟩, ⟨areaIndex (2,3,8),false,(39063/125000)⟩, ⟨areaIndex (3,5,8),true,(71639/500000)⟩,
   ⟨areaIndex (3,7,8),true,(7251/62500)⟩, ⟨areaIndex (2,3,4),false,(544799/1000000)⟩, ⟨areaIndex (2,4,5),false,(15717/31250)⟩,
   ⟨areaIndex (2,4,7),true,(147349/1000000)⟩, ⟨areaIndex (2,4,5),true,(455201/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 3) (u := 0)
    (index := areaIndex (3,7,8)) (low := (7251/62500))
    (high := (9543/100000)) hb40
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpppppStage0
