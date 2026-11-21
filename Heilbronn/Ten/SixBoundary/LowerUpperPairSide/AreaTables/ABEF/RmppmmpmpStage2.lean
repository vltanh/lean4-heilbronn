module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmpmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmpmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(835461/1000000)), ((21139/200000),(565213/1000000)), ((76939/200000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(565213/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(750657/1000000)), ((119863/1000000),(363323/500000)), ((76939/200000),(907/1000)), ((101793/200000),(907/1000)), ((840743/1000000),(1)), ((119863/1000000),(151173/200000))]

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
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (0,2,8) true,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(375697849863/500000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (1,5,9),false,(38967846047/40000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(565213/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(58646204793/100000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,9),false,(41352405039/50000000000)⟩, ⟨areaIndex (0,1,8),false,(798197899807/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(565213/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(875895772807/1000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (375697849863/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (38967846047/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (565213/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (58646204793/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (41352405039/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (798197899807/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (565213/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (875895772807/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (3,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 7 1 4 5 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 4 0 3 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 4 3 5 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 7 3 4 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 7 4 5 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 5 1 4 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 2 4 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 9 2 3 5 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,5,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,4,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (4,5,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,1,9) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,2,9) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,4,9) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,5,8) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,3,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,4,5) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,4,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,5,8) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (4,7,9) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨0,1,4,5,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨1,4,7,8,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,2,5,8,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 0 7 1 3 4 5

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 7 1 3 4 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 7 2 3 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 5 8 1 3 4 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 7 9 0 1 4 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,1,3,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,5,7,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨8,1,4,5,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨9,0,1,3,8⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def terms57 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 2 5 1 3 4 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,1,7,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (0,2,4,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,4,7,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def terms63 : SignedPoly := [((1),[(5,7,9),(5,7,8)]), ((-1023/1000),[(5,7,9)]), ((-1023/1000),[(7,8,9)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 9) (c := 3) (d := 8) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   clause63_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 42],⟨areaIndex (7,8,9),false,(58891/200000)⟩⟩, .regular ⟨.polynomial 1,[7, 47, 31],⟨areaIndex (1,3,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 48, 22],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 3,[4, 33, 31],⟨areaIndex (4,5,8),false,(79607/200000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 32, 53, 34, 5],⟨areaIndex (1,3,8),true,(176747/1000000)⟩⟩, .regular ⟨.polynomial 5,[73, 36, 63, 55, 18],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 26, 52, 35, 9],⟨areaIndex (3,4,8),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 7,[74, 38, 65, 56, 11],⟨areaIndex (0,3,5),true,(114349/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[73, 1, 68, 54, 6],⟨areaIndex (0,4,8),true,(51863/500000)⟩⟩, .regular ⟨.polynomial 9,[55, 37, 52, 2, 7],⟨areaIndex (4,5,8),true,(51863/500000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 63, 33, 76, 55, 67, 12],⟨areaIndex (0,4,7),true,(5173/50000)⟩⟩, .regular ⟨.polynomial 11,[71, 56, 35, 79, 70, 57, 17],⟨areaIndex (0,8,9),true,(56087/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(56087/500000)⟩, ⟨areaIndex (0,4,7),true,(5173/50000)⟩, ⟨areaIndex (4,5,8),true,(51863/500000)⟩,
   ⟨areaIndex (0,4,8),true,(51863/500000)⟩, ⟨areaIndex (0,3,5),true,(114349/1000000)⟩, ⟨areaIndex (3,4,8),true,(101183/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (1,3,8),true,(176747/1000000)⟩, ⟨areaIndex (4,5,8),false,(79607/200000)⟩,
   ⟨areaIndex (1,8,9),false,(104461/200000)⟩, ⟨areaIndex (1,3,8),false,(104461/200000)⟩, ⟨areaIndex (7,8,9),false,(58891/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 57, 36, 6, 39, 58, 18],⟨areaIndex (5,8,9),true,(112703/1000000)⟩⟩, .regular ⟨.polynomial 13,[44, 55, 41, 60, 6, 57, 9],⟨areaIndex (1,3,7),true,(55279/500000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 61, 34, 58, 37, 56, 10],⟨areaIndex (1,7,9),true,(113249/1000000)⟩⟩, .regular ⟨.polynomial 15,[61, 42, 35, 64, 60, 43, 16],⟨areaIndex (1,8,9),true,(110587/500000)⟩⟩,
   .regular ⟨.polynomial 16,[53, 43, 36, 57, 52, 44, 17],⟨areaIndex (2,8,9),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 17,[58, 37, 45, 53, 51, 46, 17],⟨areaIndex (2,3,8),true,(120547/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 6, 38],⟨areaIndex (0,4,9),true,(3089/10000)⟩⟩, .regular ⟨.polynomial 19,[22, 3, 39],⟨areaIndex (1,4,8),false,(580131/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 5, 39],⟨areaIndex (1,5,9),true,(299249/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 58, 14],⟨areaIndex (2,3,4),true,(31473/100000)⟩⟩,
   .regular ⟨.polynomial 22,[59, 5, 42],⟨areaIndex (2,4,9),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 51, 13],⟨areaIndex (3,4,5),true,(297909/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(297909/1000000)⟩, ⟨areaIndex (2,4,9),true,(311473/1000000)⟩, ⟨areaIndex (2,3,4),true,(31473/100000)⟩,
   ⟨areaIndex (1,5,9),true,(299249/1000000)⟩, ⟨areaIndex (1,4,8),false,(580131/1000000)⟩, ⟨areaIndex (0,4,9),true,(3089/10000)⟩,
   ⟨areaIndex (2,3,8),true,(120547/1000000)⟩, ⟨areaIndex (2,8,9),true,(125473/1000000)⟩, ⟨areaIndex (1,8,9),true,(110587/500000)⟩,
   ⟨areaIndex (1,7,9),true,(113249/1000000)⟩, ⟨areaIndex (1,3,7),true,(55279/500000)⟩, ⟨areaIndex (5,8,9),true,(112703/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[17, 50, 46],⟨areaIndex (3,4,7),true,(287183/1000000)⟩⟩, .regular ⟨.polynomial 25,[15, 45, 12],⟨areaIndex (4,5,9),true,(309429/1000000)⟩⟩,
   .support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [91, 6] ⟨areaIndex (0,1,4),true,(60391/500000)⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,5),false,(702091/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,5),false,(68527/100000)⟩⟩, .regular ⟨.polynomial 28,[68],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[46, 72, 84, 96, 92, 81, 13],⟨areaIndex (2,7,9),true,(59227/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[46, 16, 84, 97, 91, 26, 55],⟨areaIndex (3,7,8),true,(102417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[46, 1, 85, 95, 90, 71, 6],⟨areaIndex (4,5,7),true,(146927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[47, 2, 86, 96, 89, 67, 20],⟨areaIndex (5,7,8),true,(24113/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[47, 27, 25, 94, 96, 74, 11],⟨areaIndex (2,8,9),true,(139107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[41, 10, 82, 21, 102, 27, 93],⟨areaIndex (0,5,7),true,(4761/50000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(4761/50000)⟩, ⟨areaIndex (2,8,9),true,(139107/1000000)⟩, ⟨areaIndex (5,7,8),true,(24113/200000)⟩,
   ⟨areaIndex (4,5,7),true,(146927/1000000)⟩, ⟨areaIndex (3,7,8),true,(102417/1000000)⟩, ⟨areaIndex (2,7,9),true,(59227/500000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(68527/100000)⟩, ⟨areaIndex (2,3,5),false,(702091/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(60391/500000)⟩, ⟨areaIndex (4,5,9),true,(309429/1000000)⟩, ⟨areaIndex (3,4,7),true,(287183/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[42, 29, 82, 31, 103, 28, 94],⟨areaIndex (0,5,8),true,(4983/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[17, 59, 79, 84, 82, 21],⟨areaIndex (1,7,9),true,(14671/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[18, 60, 80, 85, 89, 15, 3],⟨areaIndex (2,7,9),true,(67707/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[42, 59, 23, 85, 56, 54],⟨areaIndex (0,1,8),false,(676287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[43, 60, 24, 86, 13, 21],⟨areaIndex (0,4,8),true,(108929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[44, 61, 25, 87, 47, 89],⟨areaIndex (1,3,8),false,(123323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[45, 62, 26, 88, 52, 12, 82],⟨areaIndex (2,3,8),false,(232123/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[46, 63, 27, 89, 37, 17],⟨areaIndex (4,5,8),true,(108053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[14, 37, 81, 26, 16, 15],⟨areaIndex (2,5,8),false,(2403/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 11, 77, 80, 114, 112, 110],⟨areaIndex (0,1,7),true,(60897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[47, 2, 74, 39, 107, 35, 10],⟨areaIndex (0,7,8),true,(1901/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[48, 3, 75, 40, 106, 28, 102],⟨areaIndex (0,8,9),true,(127379/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(127379/1000000)⟩, ⟨areaIndex (0,7,8),true,(1901/20000)⟩, ⟨areaIndex (0,1,7),true,(60897/500000)⟩,
   ⟨areaIndex (2,5,8),false,(2403/4000)⟩, ⟨areaIndex (4,5,8),true,(108053/1000000)⟩, ⟨areaIndex (2,3,8),false,(232123/500000)⟩,
   ⟨areaIndex (1,3,8),false,(123323/250000)⟩, ⟨areaIndex (0,4,8),true,(108929/1000000)⟩, ⟨areaIndex (0,1,8),false,(676287/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(67707/500000)⟩, ⟨areaIndex (1,7,9),true,(14671/100000)⟩, ⟨areaIndex (0,5,8),true,(4983/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[49, 4, 76, 41, 98, 97],⟨areaIndex (1,3,8),true,(7303/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[50, 5, 77, 42, 54, 53],⟨areaIndex (1,5,8),false,(750957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[51, 6, 78, 43, 98, 95, 29],⟨areaIndex (1,8,9),true,(224433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[52, 7, 79, 44, 29, 92],⟨areaIndex (2,3,8),true,(122181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[53, 8, 80, 45, 92, 29, 85],⟨areaIndex (2,8,9),true,(160013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[54, 9, 81, 46, 78, 74, 72],⟨areaIndex (7,8,9),true,(61309/500000)⟩⟩,
   .regular ⟨.polynomial 29,[96, 22],⟨areaIndex (1,3,4),true,(702267/1000000)⟩⟩, .regular ⟨.polynomial 0,[97, 1],⟨areaIndex (1,4,9),true,(180617/250000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 9, 98],⟨areaIndex (0,1,8),true,(77461/250000)⟩⟩, .regular ⟨.polynomial 31,[11, 110, 19],⟨areaIndex (0,1,9),true,(11297/31250)⟩⟩,
   .regular ⟨.polynomial 32,[121, 111, 19],⟨areaIndex (0,2,9),true,(160707/500000)⟩⟩, .regular ⟨.polynomial 33,[18, 11, 79],⟨areaIndex (0,4,9),true,(82327/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(82327/250000)⟩, ⟨areaIndex (0,2,9),true,(160707/500000)⟩, ⟨areaIndex (0,1,9),true,(11297/31250)⟩,
   ⟨areaIndex (0,1,8),true,(77461/250000)⟩, ⟨areaIndex (1,4,9),true,(180617/250000)⟩, ⟨areaIndex (1,3,4),true,(702267/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(61309/500000)⟩, ⟨areaIndex (2,8,9),true,(160013/1000000)⟩, ⟨areaIndex (2,3,8),true,(122181/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(224433/1000000)⟩, ⟨areaIndex (1,5,8),false,(750957/1000000)⟩, ⟨areaIndex (1,3,8),true,(7303/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[63, 9, 80],⟨areaIndex (1,4,8),false,(72109/125000)⟩⟩, .regular ⟨.polynomial 34,[105, 103, 27],⟨areaIndex (1,5,8),true,(61313/200000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 99, 55],⟨areaIndex (2,3,4),true,(79091/250000)⟩⟩, .regular ⟨.polynomial 36,[101, 98, 30],⟨areaIndex (2,4,5),true,(332927/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[101, 11, 84],⟨areaIndex (2,4,9),true,(346013/1000000)⟩⟩, .regular ⟨.polynomial 38,[100, 97, 31],⟨areaIndex (2,5,8),true,(61313/200000)⟩⟩,
   .regular ⟨.polynomial 3,[59, 94, 22],⟨areaIndex (3,4,5),true,(75559/250000)⟩⟩, .regular ⟨.polynomial 39,[89, 87, 13],⟨areaIndex (4,7,9),true,(154309/500000)⟩⟩,
   .regular ⟨.polynomial 40,[135, 8, 10, 126, 85],⟨areaIndex (0,5,9),true,(56833/500000)⟩⟩, .regular ⟨.polynomial 41,[121, 117, 120, 14, 72],⟨areaIndex (1,2,3),true,(102043/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 112, 21, 117, 9],⟨areaIndex (1,3,7),true,(142649/1000000)⟩⟩, .regular ⟨.polynomial 43,[118, 20, 15, 113, 10],⟨areaIndex (1,7,9),true,(152653/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(152653/1000000)⟩, ⟨areaIndex (1,3,7),true,(142649/1000000)⟩, ⟨areaIndex (1,2,3),true,(102043/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(56833/500000)⟩, ⟨areaIndex (4,7,9),true,(154309/500000)⟩, ⟨areaIndex (3,4,5),true,(75559/250000)⟩,
   ⟨areaIndex (2,5,8),true,(61313/200000)⟩, ⟨areaIndex (2,4,9),true,(346013/1000000)⟩, ⟨areaIndex (2,4,5),true,(332927/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(79091/250000)⟩, ⟨areaIndex (1,5,8),true,(61313/200000)⟩, ⟨areaIndex (1,4,8),false,(72109/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[2, 101, 17, 112, 42],⟨areaIndex (1,3,9),true,(20749/200000)⟩⟩, .regular ⟨.polynomial 4,[18, 101, 122, 66, 74],⟨areaIndex (1,3,8),true,(45973/250000)⟩⟩,
   .regular ⟨.polynomial 45,[115, 98, 114, 102, 31],⟨areaIndex (3,5,9),true,(50979/500000)⟩⟩, .regular ⟨.polynomial 5,[48, 8, 133, 20, 88],⟨areaIndex (1,4,5),true,(59973/500000)⟩⟩,
   .regular ⟨.polynomial 6,[21, 96, 122, 105, 79],⟨areaIndex (3,4,8),true,(102043/1000000)⟩⟩, .regular ⟨.polynomial 7,[144, 10, 135, 126, 81],⟨areaIndex (0,3,5),true,(29543/250000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 98, 30, 124, 75],⟨areaIndex (0,4,8),true,(123211/1000000)⟩⟩, .regular ⟨.polynomial 9,[125, 107, 17, 2, 37],⟨areaIndex (4,5,8),true,(7251/62500)⟩⟩,
   .regular ⟨.polynomial 47,[25, 44, 13, 34, 4, 141, 85],⟨areaIndex (0,4,7),true,(4639/40000)⟩⟩, .regular ⟨.polynomial 48,[26, 134, 110, 35, 8, 0, 84],⟨areaIndex (0,3,7),true,(99149/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[19, 46, 15, 145, 18, 0, 54],⟨areaIndex (0,4,7),true,(32489/250000)⟩⟩, .regular ⟨.polynomial 15,[129, 8, 103, 132, 27, 111, 84],⟨areaIndex (1,8,9),true,(229987/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(229987/1000000)⟩, ⟨areaIndex (0,4,7),true,(32489/250000)⟩, ⟨areaIndex (0,3,7),true,(99149/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(4639/40000)⟩, ⟨areaIndex (4,5,8),true,(7251/62500)⟩, ⟨areaIndex (0,4,8),true,(123211/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(29543/250000)⟩, ⟨areaIndex (3,4,8),true,(102043/1000000)⟩, ⟨areaIndex (1,4,5),true,(59973/500000)⟩,
   ⟨areaIndex (3,5,9),true,(50979/500000)⟩, ⟨areaIndex (1,3,8),true,(45973/250000)⟩, ⟨areaIndex (1,3,9),true,(20749/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[125, 104, 112, 19, 18, 113, 84],⟨areaIndex (2,3,8),true,(132253/1000000)⟩⟩, .regular ⟨.polynomial 50,[114, 23, 29, 113, 12, 5, 91],⟨areaIndex (5,8,9),true,(120469/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 139, 144, 14, 153, 18, 103],⟨areaIndex (5,7,9),true,(95633/1000000)⟩⟩, .regular ⟨.polynomial 52,[41, 5, 16],⟨areaIndex (0,1,3),true,(45449/125000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 40, 108],⟨areaIndex (0,4,9),true,(34359/100000)⟩⟩, .regular ⟨.polynomial 19,[92, 5, 109],⟨areaIndex (1,4,8),false,(285659/500000)⟩⟩,
   .regular ⟨.polynomial 20,[134, 18, 3],⟨areaIndex (1,5,9),true,(170643/500000)⟩⟩, .regular ⟨.polynomial 21,[6, 128, 14],⟨areaIndex (2,3,4),true,(5114/15625)⟩⟩,
   .regular ⟨.polynomial 53,[127, 53, 5],⟨areaIndex (2,5,9),true,(324047/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 121, 13],⟨areaIndex (3,4,5),true,(311059/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[17, 62, 116],⟨areaIndex (3,4,7),true,(14873/50000)⟩⟩, .regular ⟨.polynomial 25,[15, 115, 9],⟨areaIndex (4,5,9),true,(65897/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(65897/200000)⟩, ⟨areaIndex (3,4,7),true,(14873/50000)⟩, ⟨areaIndex (3,4,5),true,(311059/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(324047/1000000)⟩, ⟨areaIndex (2,3,4),true,(5114/15625)⟩, ⟨areaIndex (1,5,9),true,(170643/500000)⟩,
   ⟨areaIndex (1,4,8),false,(285659/500000)⟩, ⟨areaIndex (0,4,9),true,(34359/100000)⟩, ⟨areaIndex (0,1,3),true,(45449/125000)⟩,
   ⟨areaIndex (5,7,9),true,(95633/1000000)⟩, ⟨areaIndex (5,8,9),true,(120469/1000000)⟩, ⟨areaIndex (2,3,8),true,(132253/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [39, 6] ⟨areaIndex (0,1,4),true,(34201/250000)⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,5),false,(688941/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[34],⟨areaIndex (2,3,4),false,(667073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[59, 141, 52, 53, 40, 150, 46],⟨areaIndex (2,7,9),true,(136479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[115, 28, 153, 54, 160, 26, 124],⟨areaIndex (3,7,8),true,(5161/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[115, 1, 154, 164, 23, 142, 26],⟨areaIndex (3,5,7),true,(5889/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[116, 2, 155, 165, 160, 38, 6],⟨areaIndex (4,5,7),true,(156841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[117, 3, 156, 166, 66, 37, 17],⟨areaIndex (5,7,8),true,(65087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[110, 9, 151, 33, 171, 26, 162],⟨areaIndex (0,5,7),true,(95617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[111, 28, 151, 31, 172, 27, 163],⟨areaIndex (0,5,8),true,(100853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[16, 128, 148, 153, 50, 22],⟨areaIndex (1,7,9),true,(77521/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[17, 129, 149, 154, 158, 42, 54],⟨areaIndex (2,7,9),true,(72547/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(72547/500000)⟩, ⟨areaIndex (1,7,9),true,(77521/500000)⟩, ⟨areaIndex (0,5,8),true,(100853/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(95617/1000000)⟩, ⟨areaIndex (5,7,8),true,(65087/500000)⟩, ⟨areaIndex (4,5,7),true,(156841/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(5889/40000)⟩, ⟨areaIndex (3,7,8),true,(5161/50000)⟩, ⟨areaIndex (2,7,9),true,(136479/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(667073/1000000)⟩, ⟨areaIndex (2,3,5),false,(688941/1000000)⟩, ⟨areaIndex (0,1,4),true,(34201/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[111, 128, 24, 154, 118, 9, 148],⟨areaIndex (2,3,8),false,(27597/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[59, 5, 151, 153, 39, 150, 24],⟨areaIndex (2,3,7),true,(7233/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[60, 6, 152, 154, 37, 35, 134],⟨areaIndex (3,7,9),true,(95971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 9, 146, 1, 180, 23, 178],⟨areaIndex (0,1,7),true,(129527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[113, 32, 140, 35, 30, 29, 7],⟨areaIndex (0,7,8),true,(50893/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[114, 33, 141, 36, 172, 24, 44],⟨areaIndex (0,8,9),true,(136513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[115, 34, 142, 37, 59, 163],⟨areaIndex (1,3,8),true,(23063/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[116, 35, 143, 38, 120, 119],⟨areaIndex (1,5,8),false,(749499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[117, 36, 144, 39, 43, 60, 25],⟨areaIndex (1,8,9),true,(243771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[118, 37, 145, 40, 157, 52, 24],⟨areaIndex (2,8,9),true,(173657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[119, 38, 146, 41, 7, 50, 31],⟨areaIndex (7,8,9),true,(25923/200000)⟩⟩, .regular ⟨.polynomial 29,[161, 18],⟨areaIndex (1,3,4),true,(70307/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(70307/100000)⟩, ⟨areaIndex (7,8,9),true,(25923/200000)⟩, ⟨areaIndex (2,8,9),true,(173657/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(243771/1000000)⟩, ⟨areaIndex (1,5,8),false,(749499/1000000)⟩, ⟨areaIndex (1,3,8),true,(23063/125000)⟩,
   ⟨areaIndex (0,8,9),true,(136513/1000000)⟩, ⟨areaIndex (0,7,8),true,(50893/500000)⟩, ⟨areaIndex (0,1,7),true,(129527/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(95971/1000000)⟩, ⟨areaIndex (2,3,7),true,(7233/50000)⟩, ⟨areaIndex (2,3,8),false,(27597/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 0,[162, 1],⟨areaIndex (1,4,9),true,(145893/200000)⟩⟩, .regular ⟨.polynomial 30,[9, 8, 163],⟨areaIndex (0,1,8),true,(324313/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 175, 15],⟨areaIndex (0,1,9),true,(377569/1000000)⟩⟩, .regular ⟨.polynomial 33,[44, 9, 143],⟨areaIndex (0,4,9),true,(88181/250000)⟩⟩,
   .regular ⟨.polynomial 2,[127, 7, 144],⟨areaIndex (1,4,8),false,(278767/500000)⟩⟩, .regular ⟨.polynomial 34,[169, 167, 21],⟨areaIndex (1,5,8),true,(158087/500000)⟩⟩,
   .regular ⟨.polynomial 36,[164, 161, 23],⟨areaIndex (2,4,5),true,(342841/1000000)⟩⟩, .regular ⟨.polynomial 37,[164, 9, 147],⟨areaIndex (2,4,9),true,(359657/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[163, 160, 24],⟨areaIndex (2,5,8),true,(158087/500000)⟩⟩, .regular ⟨.polynomial 39,[151, 149, 10],⟨areaIndex (4,7,9),true,(63123/200000)⟩⟩,
   .regular ⟨.polynomial 40,[197, 6, 7, 188, 147],⟨areaIndex (0,5,9),true,(60081/500000)⟩⟩, .regular ⟨.polynomial 41,[183, 58, 182, 11, 134],⟨areaIndex (1,2,3),true,(52739/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(52739/500000)⟩, ⟨areaIndex (0,5,9),true,(60081/500000)⟩, ⟨areaIndex (4,7,9),true,(63123/200000)⟩,
   ⟨areaIndex (2,5,8),true,(158087/500000)⟩, ⟨areaIndex (2,4,9),true,(359657/1000000)⟩, ⟨areaIndex (2,4,5),true,(342841/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(158087/500000)⟩, ⟨areaIndex (1,4,8),false,(278767/500000)⟩, ⟨areaIndex (0,4,9),true,(88181/250000)⟩,
   ⟨areaIndex (0,1,9),true,(377569/1000000)⟩, ⟨areaIndex (0,1,8),true,(324313/1000000)⟩, ⟨areaIndex (1,4,9),true,(145893/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[12, 174, 17, 179, 7],⟨areaIndex (1,3,7),true,(37013/250000)⟩⟩, .regular ⟨.polynomial 43,[180, 16, 12, 175, 8],⟨areaIndex (1,7,9),true,(162341/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 163, 14, 174, 35],⟨areaIndex (1,3,9),true,(112723/1000000)⟩⟩, .regular ⟨.polynomial 4,[15, 163, 184, 58, 136],⟨areaIndex (1,3,8),true,(23079/125000)⟩⟩,
   .regular ⟨.polynomial 45,[177, 160, 176, 164, 27],⟨areaIndex (3,5,9),true,(53599/500000)⟩⟩, .regular ⟨.polynomial 54,[40, 41, 195, 16, 149],⟨areaIndex (1,4,5),true,(32073/250000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 158, 184, 167, 141],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 7,[206, 45, 197, 188, 143],⟨areaIndex (0,3,5),true,(14953/125000)⟩⟩,
   .regular ⟨.polynomial 46,[18, 160, 26, 186, 137],⟨areaIndex (0,4,8),true,(130667/1000000)⟩⟩, .regular ⟨.polynomial 55,[187, 55, 15, 161, 138],⟨areaIndex (4,5,8),true,(120647/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[19, 166, 28, 7, 139],⟨areaIndex (0,3,9),true,(9669/100000)⟩⟩, .regular ⟨.polynomial 48,[23, 196, 172, 31, 8, 60, 146],⟨areaIndex (0,3,7),true,(102963/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(102963/1000000)⟩, ⟨areaIndex (0,3,9),true,(9669/100000)⟩, ⟨areaIndex (4,5,8),true,(120647/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(130667/1000000)⟩, ⟨areaIndex (0,3,5),true,(14953/125000)⟩, ⟨areaIndex (3,4,8),true,(51063/500000)⟩,
   ⟨areaIndex (1,4,5),true,(32073/250000)⟩, ⟨areaIndex (3,5,9),true,(53599/500000)⟩, ⟨areaIndex (1,3,8),true,(23079/125000)⟩,
   ⟨areaIndex (1,3,9),true,(112723/1000000)⟩, ⟨areaIndex (1,7,9),true,(162341/1000000)⟩, ⟨areaIndex (1,3,7),true,(37013/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 49,[52, 39, 50, 207, 17, 0, 46],⟨areaIndex (0,4,7),true,(34663/250000)⟩⟩, .regular ⟨.polynomial 17,[186, 165, 173, 17, 16, 174, 145],⟨areaIndex (2,3,8),true,(135131/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[175, 20, 25, 174, 11, 4, 152],⟨areaIndex (5,8,9),true,(15493/125000)⟩⟩, .regular ⟨.polynomial 51,[9, 200, 205, 13, 214, 17, 164],⟨areaIndex (5,7,9),true,(99751/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[36, 4, 15],⟨areaIndex (0,1,3),true,(190271/500000)⟩⟩, .regular ⟨.polynomial 18,[8, 35, 169],⟨areaIndex (0,4,9),true,(18009/50000)⟩⟩,
   .regular ⟨.polynomial 20,[194, 16, 2],⟨areaIndex (1,5,9),true,(88773/250000)⟩⟩, .regular ⟨.polynomial 21,[5, 188, 12],⟨areaIndex (2,3,4),true,(330257/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[187, 44, 4],⟨areaIndex (2,5,9),true,(67569/200000)⟩⟩, .regular ⟨.polynomial 23,[14, 181, 11],⟨areaIndex (3,4,5),true,(315773/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 174, 7],⟨areaIndex (4,5,9),true,(337591/1000000)⟩⟩, .support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [33, 30] ⟨areaIndex (0,1,4),true,(73781/500000)⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(73781/500000)⟩, ⟨areaIndex (4,5,9),true,(337591/1000000)⟩, ⟨areaIndex (3,4,5),true,(315773/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(67569/200000)⟩, ⟨areaIndex (2,3,4),true,(330257/1000000)⟩, ⟨areaIndex (1,5,9),true,(88773/250000)⟩,
   ⟨areaIndex (0,4,9),true,(18009/50000)⟩, ⟨areaIndex (0,1,3),true,(190271/500000)⟩, ⟨areaIndex (5,7,9),true,(99751/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(15493/125000)⟩, ⟨areaIndex (2,3,8),true,(135131/1000000)⟩, ⟨areaIndex (0,4,7),true,(34663/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[2],⟨areaIndex (2,3,5),false,(684227/1000000)⟩⟩, .regular ⟨.polynomial 28,[30],⟨areaIndex (2,3,4),false,(657159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[173, 24, 211, 46, 218, 22, 182],⟨areaIndex (3,7,8),true,(103303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[173, 51, 212, 222, 19, 200, 22],⟨areaIndex (3,5,7),true,(37793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[174, 52, 213, 223, 218, 33, 5],⟨areaIndex (4,5,7),true,(19907/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[175, 53, 214, 224, 55, 32, 14],⟨areaIndex (5,7,8),true,(132801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[37, 184, 204, 209, 30, 10, 16],⟨areaIndex (2,3,7),true,(73959/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[38, 185, 205, 210, 214, 35, 45],⟨areaIndex (2,7,9),true,(75467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[167, 34, 30, 211, 231, 222, 33],⟨areaIndex (0,5,7),true,(5989/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[168, 185, 48, 211, 232, 223, 34],⟨areaIndex (0,5,8),true,(101473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[169, 186, 49, 212, 176, 8, 206],⟨areaIndex (2,3,8),false,(87687/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[51, 5, 209, 211, 32, 30, 191],⟨areaIndex (3,7,9),true,(6141/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(6141/62500)⟩, ⟨areaIndex (2,3,8),false,(87687/200000)⟩, ⟨areaIndex (0,5,8),true,(101473/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(5989/62500)⟩, ⟨areaIndex (2,7,9),true,(75467/500000)⟩, ⟨areaIndex (2,3,7),true,(73959/500000)⟩,
   ⟨areaIndex (5,7,8),true,(132801/1000000)⟩, ⟨areaIndex (4,5,7),true,(19907/125000)⟩, ⟨areaIndex (3,5,7),true,(37793/250000)⟩,
   ⟨areaIndex (3,7,8),true,(103303/1000000)⟩, ⟨areaIndex (2,3,4),false,(657159/1000000)⟩, ⟨areaIndex (2,3,5),false,(684227/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 8, 203, 5, 237, 19, 235],⟨areaIndex (0,1,7),true,(66041/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[170, 27, 197, 30, 25, 24, 4],⟨areaIndex (0,7,8),true,(52059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[171, 28, 198, 31, 27, 20, 39],⟨areaIndex (0,8,9),true,(142751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[172, 29, 199, 32, 51, 220],⟨areaIndex (1,3,8),true,(184691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[173, 30, 200, 33, 177, 176],⟨areaIndex (1,5,8),false,(374679/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[174, 31, 201, 34, 38, 52, 22],⟨areaIndex (1,8,9),true,(3958/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[175, 32, 202, 35, 214, 46, 21],⟨areaIndex (2,8,9),true,(7131/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[176, 33, 203, 36, 7, 45, 27],⟨areaIndex (7,8,9),true,(133129/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[218, 17],⟨areaIndex (1,3,4),true,(703153/1000000)⟩⟩, .regular ⟨.polynomial 0,[219, 1],⟨areaIndex (1,4,9),true,(732979/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 8, 220],⟨areaIndex (0,1,8),true,(823/2500)⟩⟩, .regular ⟨.polynomial 31,[10, 232, 45],⟨areaIndex (0,1,9),true,(387423/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(387423/1000000)⟩, ⟨areaIndex (0,1,8),true,(823/2500)⟩, ⟨areaIndex (1,4,9),true,(732979/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(703153/1000000)⟩, ⟨areaIndex (7,8,9),true,(133129/1000000)⟩, ⟨areaIndex (2,8,9),true,(7131/40000)⟩,
   ⟨areaIndex (1,8,9),true,(3958/15625)⟩, ⟨areaIndex (1,5,8),false,(374679/500000)⟩, ⟨areaIndex (1,3,8),true,(184691/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(142751/1000000)⟩, ⟨areaIndex (0,7,8),true,(52059/500000)⟩, ⟨areaIndex (0,1,7),true,(66041/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 33,[39, 9, 200],⟨areaIndex (0,4,9),true,(183209/500000)⟩⟩, .regular ⟨.polynomial 2,[184, 7, 201],⟨areaIndex (1,4,8),false,(547993/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[226, 224, 20],⟨areaIndex (1,5,8),true,(318801/1000000)⟩⟩, .regular ⟨.polynomial 36,[221, 218, 22],⟨areaIndex (2,4,5),true,(43157/125000)⟩⟩,
   .regular ⟨.polynomial 37,[221, 9, 204],⟨areaIndex (2,4,9),true,(14571/40000)⟩⟩, .regular ⟨.polynomial 38,[220, 217, 23],⟨areaIndex (2,5,8),true,(318801/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[208, 206, 10],⟨areaIndex (4,7,9),true,(319129/1000000)⟩⟩, .regular ⟨.polynomial 40,[254, 6, 7, 245, 204],⟨areaIndex (0,5,9),true,(31009/250000)⟩⟩,
   .regular ⟨.polynomial 41,[240, 53, 239, 11, 191],⟨areaIndex (1,2,3),true,(1692/15625)⟩⟩, .regular ⟨.polynomial 42,[12, 231, 17, 236, 7],⟨areaIndex (1,3,7),true,(37669/250000)⟩⟩,
   .regular ⟨.polynomial 43,[237, 16, 12, 232, 8],⟨areaIndex (1,7,9),true,(167383/1000000)⟩⟩, .regular ⟨.polynomial 44,[2, 220, 14, 231, 33],⟨areaIndex (1,3,9),true,(114833/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(114833/1000000)⟩, ⟨areaIndex (1,7,9),true,(167383/1000000)⟩, ⟨areaIndex (1,3,7),true,(37669/250000)⟩,
   ⟨areaIndex (1,2,3),true,(1692/15625)⟩, ⟨areaIndex (0,5,9),true,(31009/250000)⟩, ⟨areaIndex (4,7,9),true,(319129/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(318801/1000000)⟩, ⟨areaIndex (2,4,9),true,(14571/40000)⟩, ⟨areaIndex (2,4,5),true,(43157/125000)⟩,
   ⟨areaIndex (1,5,8),true,(318801/1000000)⟩, ⟨areaIndex (1,4,8),false,(547993/1000000)⟩, ⟨areaIndex (0,4,9),true,(183209/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 4,[15, 220, 241, 53, 193],⟨areaIndex (1,3,8),true,(2886/15625)⟩⟩, .regular ⟨.polynomial 45,[234, 217, 233, 221, 26],⟨areaIndex (3,5,9),true,(2699/25000)⟩⟩,
   .regular ⟨.polynomial 54,[38, 39, 252, 16, 206],⟨areaIndex (1,4,5),true,(2681/20000)⟩⟩, .regular ⟨.polynomial 6,[18, 215, 241, 224, 198],⟨areaIndex (3,4,8),true,(20427/200000)⟩⟩,
   .regular ⟨.polynomial 7,[263, 42, 254, 245, 200],⟨areaIndex (0,3,5),true,(120399/1000000)⟩⟩, .regular ⟨.polynomial 46,[18, 217, 26, 243, 194],⟨areaIndex (0,4,8),true,(134869/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[244, 51, 15, 218, 195],⟨areaIndex (4,5,8),true,(122971/1000000)⟩⟩, .regular ⟨.polynomial 56,[19, 223, 28, 7, 196],⟨areaIndex (0,3,9),true,(6273/62500)⟩⟩,
   .regular ⟨.polynomial 48,[23, 253, 229, 31, 8, 55, 203],⟨areaIndex (0,3,7),true,(5233/50000)⟩⟩, .regular ⟨.polynomial 49,[49, 36, 47, 264, 17, 0, 44],⟨areaIndex (0,4,7),true,(70991/500000)⟩⟩,
   .regular ⟨.polynomial 17,[243, 222, 230, 17, 16, 231, 202],⟨areaIndex (2,3,8),true,(136027/1000000)⟩⟩, .regular ⟨.polynomial 50,[232, 20, 25, 231, 11, 4, 209],⟨areaIndex (5,8,9),true,(62583/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(62583/500000)⟩, ⟨areaIndex (2,3,8),true,(136027/1000000)⟩, ⟨areaIndex (0,4,7),true,(70991/500000)⟩,
   ⟨areaIndex (0,3,7),true,(5233/50000)⟩, ⟨areaIndex (0,3,9),true,(6273/62500)⟩, ⟨areaIndex (4,5,8),true,(122971/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(134869/1000000)⟩, ⟨areaIndex (0,3,5),true,(120399/1000000)⟩, ⟨areaIndex (3,4,8),true,(20427/200000)⟩,
   ⟨areaIndex (1,4,5),true,(2681/20000)⟩, ⟨areaIndex (3,5,9),true,(2699/25000)⟩, ⟨areaIndex (1,3,8),true,(2886/15625)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 51,[9, 257, 262, 13, 271, 17, 221],⟨areaIndex (5,7,9),true,(102107/1000000)⟩⟩, .regular ⟨.polynomial 52,[36, 4, 15],⟨areaIndex (0,1,3),true,(193709/500000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 35, 226],⟨areaIndex (0,4,9),true,(18531/50000)⟩⟩, .regular ⟨.polynomial 20,[251, 16, 2],⟨areaIndex (1,5,9),true,(36249/100000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 245, 12],⟨areaIndex (2,3,4),true,(165581/500000)⟩⟩, .regular ⟨.polynomial 53,[244, 45, 4],⟨areaIndex (2,5,9),true,(346041/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 238, 11],⟨areaIndex (3,4,5),true,(159053/500000)⟩⟩, .regular ⟨.polynomial 25,[12, 231, 7],⟨areaIndex (4,5,9),true,(341137/1000000)⟩⟩,
   .support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [33, 30] ⟨areaIndex (0,1,4),true,(19107/125000)⟩, .regular ⟨.polynomial 27,[2],⟨areaIndex (2,3,5),false,(340947/500000)⟩⟩,
   .regular ⟨.polynomial 28,[30],⟨areaIndex (2,3,4),false,(81843/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[230, 24, 268, 46, 275, 22, 239],⟨areaIndex (3,7,8),true,(103311/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(103311/1000000)⟩, ⟨areaIndex (2,3,4),false,(81843/125000)⟩, ⟨areaIndex (2,3,5),false,(340947/500000)⟩,
   ⟨areaIndex (0,1,4),true,(19107/125000)⟩, ⟨areaIndex (4,5,9),true,(341137/1000000)⟩, ⟨areaIndex (3,4,5),true,(159053/500000)⟩,
   ⟨areaIndex (2,5,9),true,(346041/1000000)⟩, ⟨areaIndex (2,3,4),true,(165581/500000)⟩, ⟨areaIndex (1,5,9),true,(36249/100000)⟩,
   ⟨areaIndex (0,4,9),true,(18531/50000)⟩, ⟨areaIndex (0,1,3),true,(193709/500000)⟩, ⟨areaIndex (5,7,9),true,(102107/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[230, 52, 269, 279, 19, 257, 22],⟨areaIndex (3,5,7),true,(151939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[231, 53, 270, 280, 275, 33, 5],⟨areaIndex (4,5,7),true,(32011/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[232, 54, 271, 281, 52, 32, 14],⟨areaIndex (5,7,8),true,(133771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[37, 241, 261, 266, 30, 10, 16],⟨areaIndex (2,3,7),true,(150819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[38, 242, 262, 267, 271, 35, 45],⟨areaIndex (2,7,9),true,(15351/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[224, 34, 30, 268, 288, 279, 33],⟨areaIndex (0,5,7),true,(96227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[225, 242, 48, 268, 289, 280, 34],⟨areaIndex (0,5,8),true,(51341/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[226, 243, 49, 269, 233, 8, 263],⟨areaIndex (2,3,8),false,(218679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[51, 5, 266, 268, 32, 30, 248],⟨areaIndex (3,7,9),true,(49377/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 8, 260, 5, 294, 19, 292],⟨areaIndex (0,1,7),true,(66577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[227, 27, 254, 30, 25, 24, 4],⟨areaIndex (0,7,8),true,(13161/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[228, 28, 255, 31, 27, 20, 39],⟨areaIndex (0,8,9),true,(147541/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(147541/1000000)⟩, ⟨areaIndex (0,7,8),true,(13161/125000)⟩, ⟨areaIndex (0,1,7),true,(66577/500000)⟩,
   ⟨areaIndex (3,7,9),true,(49377/500000)⟩, ⟨areaIndex (2,3,8),false,(218679/500000)⟩, ⟨areaIndex (0,5,8),true,(51341/500000)⟩,
   ⟨areaIndex (0,5,7),true,(96227/1000000)⟩, ⟨areaIndex (2,7,9),true,(15351/100000)⟩, ⟨areaIndex (2,3,7),true,(150819/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(133771/1000000)⟩, ⟨areaIndex (4,5,7),true,(32011/200000)⟩, ⟨areaIndex (3,5,7),true,(151939/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[229, 29, 256, 32, 51, 277],⟨areaIndex (1,3,8),true,(184711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[230, 30, 257, 33, 234, 233],⟨areaIndex (1,5,8),false,(749343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[231, 31, 258, 34, 38, 52, 22],⟨areaIndex (1,8,9),true,(128287/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[232, 32, 259, 35, 271, 46, 21],⟨areaIndex (2,8,9),true,(5639/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[233, 33, 260, 36, 7, 45, 27],⟨areaIndex (7,8,9),true,(4201/31250)⟩⟩, .regular ⟨.polynomial 29,[275, 17],⟨areaIndex (1,3,4),true,(703161/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[276, 1],⟨areaIndex (1,4,9),true,(367141/500000)⟩⟩, .regular ⟨.polynomial 30,[9, 8, 277],⟨areaIndex (0,1,8),true,(165721/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 289, 45],⟨areaIndex (0,1,9),true,(393537/1000000)⟩⟩, .regular ⟨.polynomial 33,[39, 9, 257],⟨areaIndex (0,4,9),true,(37541/100000)⟩⟩,
   .regular ⟨.polynomial 2,[241, 7, 258],⟨areaIndex (1,4,8),false,(544731/1000000)⟩⟩, .regular ⟨.polynomial 34,[283, 281, 20],⟨areaIndex (1,5,8),true,(319771/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(319771/1000000)⟩, ⟨areaIndex (1,4,8),false,(544731/1000000)⟩, ⟨areaIndex (0,4,9),true,(37541/100000)⟩,
   ⟨areaIndex (0,1,9),true,(393537/1000000)⟩, ⟨areaIndex (0,1,8),true,(165721/500000)⟩, ⟨areaIndex (1,4,9),true,(367141/500000)⟩,
   ⟨areaIndex (1,3,4),true,(703161/1000000)⟩, ⟨areaIndex (7,8,9),true,(4201/31250)⟩, ⟨areaIndex (2,8,9),true,(5639/31250)⟩,
   ⟨areaIndex (1,8,9),true,(128287/500000)⟩, ⟨areaIndex (1,5,8),false,(749343/1000000)⟩, ⟨areaIndex (1,3,8),true,(184711/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 36,[278, 275, 22],⟨areaIndex (2,4,5),true,(69211/200000)⟩⟩, .regular ⟨.polynomial 37,[278, 9, 261],⟨areaIndex (2,4,9),true,(22903/62500)⟩⟩,
   .regular ⟨.polynomial 38,[277, 274, 23],⟨areaIndex (2,5,8),true,(319771/1000000)⟩⟩, .regular ⟨.polynomial 39,[265, 263, 10],⟨areaIndex (4,7,9),true,(20027/62500)⟩⟩,
   .regular ⟨.polynomial 40,[311, 6, 7, 302, 261],⟨areaIndex (0,5,9),true,(63261/500000)⟩⟩, .regular ⟨.polynomial 41,[297, 53, 296, 11, 248],⟨areaIndex (1,2,3),true,(108947/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 288, 17, 293, 7],⟨areaIndex (1,3,7),true,(151583/1000000)⟩⟩, .regular ⟨.polynomial 43,[294, 16, 12, 289, 8],⟨areaIndex (1,7,9),true,(33833/200000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 277, 14, 288, 33],⟨areaIndex (1,3,9),true,(14419/125000)⟩⟩, .regular ⟨.polynomial 4,[15, 277, 298, 53, 250],⟨areaIndex (1,3,8),true,(23089/125000)⟩⟩,
   .regular ⟨.polynomial 45,[291, 274, 290, 278, 26],⟨areaIndex (3,5,9),true,(54113/500000)⟩⟩, .regular ⟨.polynomial 54,[38, 39, 309, 16, 263],⟨areaIndex (1,4,5),true,(68417/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(68417/500000)⟩, ⟨areaIndex (3,5,9),true,(54113/500000)⟩, ⟨areaIndex (1,3,8),true,(23089/125000)⟩,
   ⟨areaIndex (1,3,9),true,(14419/125000)⟩, ⟨areaIndex (1,7,9),true,(33833/200000)⟩, ⟨areaIndex (1,3,7),true,(151583/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(108947/1000000)⟩, ⟨areaIndex (0,5,9),true,(63261/500000)⟩, ⟨areaIndex (4,7,9),true,(20027/62500)⟩,
   ⟨areaIndex (2,5,8),true,(319771/1000000)⟩, ⟨areaIndex (2,4,9),true,(22903/62500)⟩, ⟨areaIndex (2,4,5),true,(69211/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 6,[18, 272, 298, 281, 255],⟨areaIndex (3,4,8),true,(12767/125000)⟩⟩, .regular ⟨.polynomial 7,[320, 42, 311, 302, 257],⟨areaIndex (0,3,5),true,(120783/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[18, 274, 26, 300, 251],⟨areaIndex (0,4,8),true,(137827/1000000)⟩⟩, .regular ⟨.polynomial 55,[301, 51, 15, 275, 252],⟨areaIndex (4,5,8),true,(123797/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[19, 280, 28, 7, 253],⟨areaIndex (0,3,9),true,(1604/15625)⟩⟩, .regular ⟨.polynomial 48,[23, 310, 286, 31, 8, 55, 260],⟨areaIndex (0,3,7),true,(105283/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[49, 36, 47, 321, 17, 0, 44],⟨areaIndex (0,4,7),true,(143547/1000000)⟩⟩, .regular ⟨.polynomial 17,[300, 279, 287, 17, 16, 288, 259],⟨areaIndex (2,3,8),true,(4263/31250)⟩⟩,
   .regular ⟨.polynomial 50,[289, 20, 25, 288, 11, 4, 266],⟨areaIndex (5,8,9),true,(6279/50000)⟩⟩, .regular ⟨.polynomial 51,[9, 314, 319, 13, 328, 17, 278],⟨areaIndex (5,7,9),true,(3221/31250)⟩⟩,
   .regular ⟨.polynomial 52,[36, 4, 15],⟨areaIndex (0,1,3),true,(19501/50000)⟩⟩, .regular ⟨.polynomial 18,[8, 35, 283],⟨areaIndex (0,4,9),true,(5912/15625)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(5912/15625)⟩, ⟨areaIndex (0,1,3),true,(19501/50000)⟩, ⟨areaIndex (5,7,9),true,(3221/31250)⟩,
   ⟨areaIndex (5,8,9),true,(6279/50000)⟩, ⟨areaIndex (2,3,8),true,(4263/31250)⟩, ⟨areaIndex (0,4,7),true,(143547/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(105283/1000000)⟩, ⟨areaIndex (0,3,9),true,(1604/15625)⟩, ⟨areaIndex (4,5,8),true,(123797/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(137827/1000000)⟩, ⟨areaIndex (0,3,5),true,(120783/1000000)⟩, ⟨areaIndex (3,4,8),true,(12767/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 20,[308, 16, 2],⟨areaIndex (1,5,9),true,(365237/1000000)⟩⟩, .regular ⟨.polynomial 21,[5, 302, 12],⟨areaIndex (2,3,4),true,(10361/31250)⟩⟩,
   .regular ⟨.polynomial 53,[301, 45, 4],⟨areaIndex (2,5,9),true,(174791/500000)⟩⟩, .regular ⟨.polynomial 23,[14, 295, 11],⟨areaIndex (3,4,5),true,(318933/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[269, 15, 296],⟨areaIndex (4,5,8),false,(388899/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 289, 8],⟨areaIndex (4,5,9),true,(342377/1000000)⟩⟩,
   .support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [34, 31] ⟨areaIndex (0,1,4),true,(77477/500000)⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,5),false,(681067/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[31],⟨areaIndex (2,3,4),false,(130789/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[288, 25, 326, 47, 333, 23, 297],⟨areaIndex (3,7,8),true,(6457/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[288, 53, 327, 337, 20, 315, 23],⟨areaIndex (3,5,7),true,(76121/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[289, 54, 328, 338, 333, 34, 5],⟨areaIndex (4,5,7),true,(20041/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(20041/125000)⟩, ⟨areaIndex (3,5,7),true,(76121/500000)⟩, ⟨areaIndex (3,7,8),true,(6457/62500)⟩,
   ⟨areaIndex (2,3,4),false,(130789/200000)⟩, ⟨areaIndex (2,3,5),false,(681067/1000000)⟩, ⟨areaIndex (0,1,4),true,(77477/500000)⟩,
   ⟨areaIndex (4,5,9),true,(342377/1000000)⟩, ⟨areaIndex (4,5,8),false,(388899/1000000)⟩, ⟨areaIndex (3,4,5),true,(318933/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(174791/500000)⟩, ⟨areaIndex (2,3,4),true,(10361/31250)⟩, ⟨areaIndex (1,5,9),true,(365237/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[290, 55, 329, 339, 53, 33, 15],⟨areaIndex (5,7,8),true,(134841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[38, 299, 319, 324, 31, 11, 17],⟨areaIndex (2,3,7),true,(151641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[39, 300, 320, 325, 329, 36, 46],⟨areaIndex (2,7,9),true,(77307/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[282, 35, 31, 326, 346, 337, 34],⟨areaIndex (0,5,7),true,(19297/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[283, 300, 49, 326, 347, 338, 35],⟨areaIndex (0,5,8),true,(103457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[284, 301, 50, 327, 291, 8, 321],⟨areaIndex (2,3,8),false,(87397/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[52, 5, 324, 326, 33, 31, 306],⟨areaIndex (3,7,9),true,(98911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 8, 318, 5, 352, 20, 350],⟨areaIndex (0,1,7),true,(66779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,4, false⟩,[285, 28, 312, 31, 297, 342],⟨areaIndex (0,4,8),false,(109793/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[286, 29, 313, 32, 27, 26, 5],⟨areaIndex (0,7,8),true,(105843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[287, 30, 314, 33, 29, 22, 41],⟨areaIndex (0,8,9),true,(150733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[288, 31, 315, 34, 53, 336],⟨areaIndex (1,3,8),true,(184713/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(184713/1000000)⟩, ⟨areaIndex (0,8,9),true,(150733/1000000)⟩, ⟨areaIndex (0,7,8),true,(105843/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(109793/200000)⟩, ⟨areaIndex (0,1,7),true,(66779/500000)⟩, ⟨areaIndex (3,7,9),true,(98911/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(87397/200000)⟩, ⟨areaIndex (0,5,8),true,(103457/1000000)⟩, ⟨areaIndex (0,5,7),true,(19297/200000)⟩,
   ⟨areaIndex (2,7,9),true,(77307/500000)⟩, ⟨areaIndex (2,3,7),true,(151641/1000000)⟩, ⟨areaIndex (5,7,8),true,(134841/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[289, 32, 316, 35, 293, 292],⟨areaIndex (1,5,8),false,(749341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[290, 33, 317, 36, 40, 54, 24],⟨areaIndex (1,8,9),true,(32201/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[291, 34, 318, 37, 330, 48, 23],⟨areaIndex (2,8,9),true,(90707/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[292, 35, 319, 38, 8, 47, 29],⟨areaIndex (7,8,9),true,(134913/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[334, 18],⟨areaIndex (1,3,4),true,(351581/500000)⟩⟩, .regular ⟨.polynomial 0,[335, 1],⟨areaIndex (1,4,9),true,(734763/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 8, 336],⟨areaIndex (0,1,8),true,(332401/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 348, 47],⟨areaIndex (0,1,9),true,(395723/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[41, 9, 316],⟨areaIndex (0,4,9),true,(9539/25000)⟩⟩, .regular ⟨.polynomial 2,[300, 7, 317],⟨areaIndex (1,4,8),false,(543697/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[342, 340, 21],⟨areaIndex (1,5,8),true,(320841/1000000)⟩⟩, .regular ⟨.polynomial 36,[337, 334, 23],⟨areaIndex (2,4,5),true,(43291/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(43291/125000)⟩, ⟨areaIndex (1,5,8),true,(320841/1000000)⟩, ⟨areaIndex (1,4,8),false,(543697/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(9539/25000)⟩, ⟨areaIndex (0,1,9),true,(395723/1000000)⟩, ⟨areaIndex (0,1,8),true,(332401/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(734763/1000000)⟩, ⟨areaIndex (1,3,4),true,(351581/500000)⟩, ⟨areaIndex (7,8,9),true,(134913/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(90707/500000)⟩, ⟨areaIndex (1,8,9),true,(32201/125000)⟩, ⟨areaIndex (1,5,8),false,(749341/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 37,[337, 9, 320],⟨areaIndex (2,4,9),true,(183707/500000)⟩⟩, .regular ⟨.polynomial 38,[336, 333, 24],⟨areaIndex (2,5,8),true,(320841/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[324, 322, 10],⟨areaIndex (4,7,9),true,(320913/1000000)⟩⟩, .regular ⟨.polynomial 40,[370, 6, 7, 361, 320],⟨areaIndex (0,5,9),true,(127893/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[356, 55, 355, 11, 307],⟨areaIndex (1,2,3),true,(109109/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 347, 17, 352, 7],⟨areaIndex (1,3,7),true,(2373/15625)⟩⟩,
   .regular ⟨.polynomial 43,[353, 16, 12, 348, 8],⟨areaIndex (1,7,9),true,(84873/500000)⟩⟩, .regular ⟨.polynomial 44,[2, 336, 14, 347, 34],⟨areaIndex (1,3,9),true,(28879/250000)⟩⟩,
   .regular ⟨.polynomial 45,[349, 332, 348, 336, 26],⟨areaIndex (3,5,9),true,(54159/500000)⟩⟩, .regular ⟨.polynomial 54,[38, 39, 367, 15, 321],⟨areaIndex (1,4,5),true,(34479/250000)⟩⟩,
   .regular ⟨.polynomial 7,[377, 42, 368, 359, 314],⟨areaIndex (0,3,5),true,(120919/1000000)⟩⟩, .regular ⟨.polynomial 46,[16, 331, 24, 357, 308],⟨areaIndex (0,4,8),true,(139703/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(139703/1000000)⟩, ⟨areaIndex (0,3,5),true,(120919/1000000)⟩, ⟨areaIndex (1,4,5),true,(34479/250000)⟩,
   ⟨areaIndex (3,5,9),true,(54159/500000)⟩, ⟨areaIndex (1,3,9),true,(28879/250000)⟩, ⟨areaIndex (1,7,9),true,(84873/500000)⟩,
   ⟨areaIndex (1,3,7),true,(2373/15625)⟩, ⟨areaIndex (1,2,3),true,(109109/1000000)⟩, ⟨areaIndex (0,5,9),true,(127893/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(320913/1000000)⟩, ⟨areaIndex (2,5,8),true,(320841/1000000)⟩, ⟨areaIndex (2,4,9),true,(183707/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 55,[358, 51, 13, 332, 309],⟨areaIndex (4,5,8),true,(124209/1000000)⟩⟩, .regular ⟨.polynomial 56,[17, 337, 26, 5, 310],⟨areaIndex (0,3,9),true,(51899/500000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 367, 343, 30, 6, 55, 317],⟨areaIndex (0,3,7),true,(105553/1000000)⟩⟩, .regular ⟨.polynomial 49,[49, 35, 47, 378, 15, 0, 43],⟨areaIndex (0,4,7),true,(28839/200000)⟩⟩,
   .regular ⟨.polynomial 17,[357, 336, 344, 15, 14, 345, 316],⟨areaIndex (2,3,8),true,(34167/250000)⟩⟩, .regular ⟨.polynomial 50,[346, 18, 23, 345, 9, 4, 323],⟨areaIndex (5,8,9),true,(125817/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[8, 371, 376, 11, 385, 15, 335],⟨areaIndex (5,7,9),true,(4137/40000)⟩⟩, .regular ⟨.polynomial 52,[35, 4, 13],⟨areaIndex (0,1,3),true,(390983/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 33, 340],⟨areaIndex (0,4,9),true,(95859/250000)⟩⟩, .regular ⟨.polynomial 20,[365, 14, 2],⟨areaIndex (1,5,9),true,(366171/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 359, 69],⟨areaIndex (2,3,4),true,(82951/250000)⟩⟩, .regular ⟨.polynomial 53,[358, 44, 4],⟨areaIndex (2,5,9),true,(351039/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(351039/1000000)⟩, ⟨areaIndex (2,3,4),true,(82951/250000)⟩, ⟨areaIndex (1,5,9),true,(366171/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(95859/250000)⟩, ⟨areaIndex (0,1,3),true,(390983/1000000)⟩, ⟨areaIndex (5,7,9),true,(4137/40000)⟩,
   ⟨areaIndex (5,8,9),true,(125817/1000000)⟩, ⟨areaIndex (2,3,8),true,(34167/250000)⟩, ⟨areaIndex (0,4,7),true,(28839/200000)⟩,
   ⟨areaIndex (0,3,7),true,(105553/1000000)⟩, ⟨areaIndex (0,3,9),true,(51899/500000)⟩, ⟨areaIndex (4,5,8),true,(124209/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 23,[71, 352, 11],⟨areaIndex (3,4,5),true,(63869/200000)⟩⟩, .regular ⟨.polynomial 25,[12, 345, 7],⟨areaIndex (4,5,9),true,(171513/500000)⟩⟩,
   .support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [31, 28] ⟨areaIndex (0,1,4),true,(77869/500000)⟩, .regular ⟨.polynomial 27,[2],⟨areaIndex (2,3,5),false,(136131/200000)⟩⟩,
   .regular ⟨.polynomial 28,[28],⟨areaIndex (2,3,4),false,(81709/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[343, 50, 382, 392, 18, 370, 20],⟨areaIndex (3,5,7),true,(152351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[344, 51, 383, 393, 388, 30, 4],⟨areaIndex (4,5,7),true,(40113/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[345, 52, 384, 394, 50, 29, 13],⟨areaIndex (5,7,8),true,(4237/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[34, 354, 374, 379, 27, 9, 15],⟨areaIndex (2,3,7),true,(30383/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[35, 355, 375, 380, 384, 32, 42],⟨areaIndex (2,7,9),true,(77531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[337, 31, 27, 381, 401, 392, 30],⟨areaIndex (0,5,7),true,(24157/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[338, 355, 45, 381, 402, 393, 31],⟨areaIndex (0,5,8),true,(20777/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(20777/200000)⟩, ⟨areaIndex (0,5,7),true,(24157/250000)⟩, ⟨areaIndex (2,7,9),true,(77531/500000)⟩,
   ⟨areaIndex (2,3,7),true,(30383/200000)⟩, ⟨areaIndex (5,7,8),true,(4237/31250)⟩, ⟨areaIndex (4,5,7),true,(40113/250000)⟩,
   ⟨areaIndex (3,5,7),true,(152351/1000000)⟩, ⟨areaIndex (2,3,4),false,(81709/125000)⟩, ⟨areaIndex (2,3,5),false,(136131/200000)⟩,
   ⟨areaIndex (0,1,4),true,(77869/500000)⟩, ⟨areaIndex (4,5,9),true,(171513/500000)⟩, ⟨areaIndex (3,4,5),true,(63869/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[339, 356, 46, 382, 346, 7, 376],⟨areaIndex (2,3,8),false,(21843/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[48, 5, 379, 381, 29, 28, 361],⟨areaIndex (3,7,9),true,(3959/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 8, 373, 5, 407, 18, 405],⟨areaIndex (0,1,7),true,(66857/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[340, 26, 367, 86, 24, 23, 4],⟨areaIndex (0,7,8),true,(1061/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[341, 27, 368, 87, 26, 19, 36],⟨areaIndex (0,8,9),true,(7627/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[342, 28, 369, 88, 33, 47, 19],⟨areaIndex (1,8,9),true,(257957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[343, 29, 370, 89, 382, 41, 18],⟨areaIndex (2,8,9),true,(90911/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[344, 30, 371, 90, 5, 40, 24],⟨areaIndex (7,8,9),true,(135093/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[386, 0],⟨areaIndex (1,4,9),true,(734943/1000000)⟩⟩, .regular ⟨.polynomial 30,[6, 5, 387],⟨areaIndex (0,1,8),true,(166407/500000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 399, 39],⟨areaIndex (0,1,9),true,(19823/50000)⟩⟩, .regular ⟨.polynomial 33,[35, 6, 367],⟨areaIndex (0,4,9),true,(385243/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(385243/1000000)⟩, ⟨areaIndex (0,1,9),true,(19823/50000)⟩, ⟨areaIndex (0,1,8),true,(166407/500000)⟩,
   ⟨areaIndex (1,4,9),true,(734943/1000000)⟩, ⟨areaIndex (7,8,9),true,(135093/1000000)⟩, ⟨areaIndex (2,8,9),true,(90911/500000)⟩,
   ⟨areaIndex (1,8,9),true,(257957/1000000)⟩, ⟨areaIndex (0,8,9),true,(7627/50000)⟩, ⟨areaIndex (0,7,8),true,(1061/10000)⟩,
   ⟨areaIndex (0,1,7),true,(66857/500000)⟩, ⟨areaIndex (3,7,9),true,(3959/40000)⟩, ⟨areaIndex (2,3,8),false,(21843/50000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 2,[351, 6, 368],⟨areaIndex (1,4,8),false,(135837/250000)⟩⟩, .regular ⟨.polynomial 34,[393, 391, 17],⟨areaIndex (1,5,8),true,(20099/62500)⟩⟩,
   .regular ⟨.polynomial 36,[388, 385, 19],⟨areaIndex (2,4,5),true,(86613/250000)⟩⟩, .regular ⟨.polynomial 37,[388, 8, 371],⟨areaIndex (2,4,9),true,(183911/500000)⟩⟩,
   .regular ⟨.polynomial 38,[387, 384, 20],⟨areaIndex (2,5,8),true,(20099/62500)⟩⟩, .regular ⟨.polynomial 39,[375, 373, 9],⟨areaIndex (4,7,9),true,(321093/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[421, 6, 7, 412, 371],⟨areaIndex (0,5,9),true,(128621/1000000)⟩⟩, .regular ⟨.polynomial 41,[407, 47, 406, 62, 358],⟨areaIndex (1,2,3),true,(2729/25000)⟩⟩,
   .regular ⟨.polynomial 42,[63, 398, 68, 403, 7],⟨areaIndex (1,3,7),true,(151969/1000000)⟩⟩, .regular ⟨.polynomial 43,[404, 15, 12, 399, 8],⟨areaIndex (1,7,9),true,(33989/200000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 387, 65, 398, 29],⟨areaIndex (1,3,9),true,(115571/1000000)⟩⟩, .regular ⟨.polynomial 45,[400, 383, 399, 387, 22],⟨areaIndex (3,5,9),true,(108349/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(108349/1000000)⟩, ⟨areaIndex (1,3,9),true,(115571/1000000)⟩, ⟨areaIndex (1,7,9),true,(33989/200000)⟩,
   ⟨areaIndex (1,3,7),true,(151969/1000000)⟩, ⟨areaIndex (1,2,3),true,(2729/25000)⟩, ⟨areaIndex (0,5,9),true,(128621/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(321093/1000000)⟩, ⟨areaIndex (2,5,8),true,(20099/62500)⟩, ⟨areaIndex (2,4,9),true,(183911/500000)⟩,
   ⟨areaIndex (2,4,5),true,(86613/250000)⟩, ⟨areaIndex (1,5,8),true,(20099/62500)⟩, ⟨areaIndex (1,4,8),false,(135837/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 54,[33, 34, 418, 15, 372],⟨areaIndex (1,4,5),true,(27671/200000)⟩⟩, .regular ⟨.polynomial 7,[428, 36, 419, 410, 365],⟨areaIndex (0,3,5),true,(120987/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 382, 21, 408, 359],⟨areaIndex (0,4,8),true,(70371/500000)⟩⟩, .regular ⟨.polynomial 55,[409, 45, 13, 383, 360],⟨areaIndex (4,5,8),true,(124467/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[17, 388, 23, 5, 361],⟨areaIndex (0,3,9),true,(20869/200000)⟩⟩, .regular ⟨.polynomial 48,[72, 418, 394, 26, 6, 49, 368],⟨areaIndex (0,3,7),true,(52831/500000)⟩⟩,
   .regular ⟨.polynomial 49,[43, 31, 41, 429, 15, 0, 38],⟨areaIndex (0,4,7),true,(72259/500000)⟩⟩, .regular ⟨.polynomial 17,[408, 387, 395, 15, 14, 396, 367],⟨areaIndex (2,3,8),true,(136811/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[397, 18, 23, 396, 9, 4, 374],⟨areaIndex (5,8,9),true,(62977/500000)⟩⟩, .regular ⟨.polynomial 51,[8, 422, 427, 11, 436, 15, 386],⟨areaIndex (5,7,9),true,(2589/25000)⟩⟩,
   .regular ⟨.polynomial 52,[31, 4, 13],⟨areaIndex (0,1,3),true,(78269/200000)⟩⟩, .regular ⟨.polynomial 18,[8, 30, 391],⟨areaIndex (0,4,9),true,(193141/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(193141/500000)⟩, ⟨areaIndex (0,1,3),true,(78269/200000)⟩, ⟨areaIndex (5,7,9),true,(2589/25000)⟩,
   ⟨areaIndex (5,8,9),true,(62977/500000)⟩, ⟨areaIndex (2,3,8),true,(136811/1000000)⟩, ⟨areaIndex (0,4,7),true,(72259/500000)⟩,
   ⟨areaIndex (0,3,7),true,(52831/500000)⟩, ⟨areaIndex (0,3,9),true,(20869/200000)⟩, ⟨areaIndex (4,5,8),true,(124467/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(70371/500000)⟩, ⟨areaIndex (0,3,5),true,(120987/1000000)⟩, ⟨areaIndex (1,4,5),true,(27671/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 20,[416, 14, 2],⟨areaIndex (1,5,9),true,(73301/200000)⟩⟩, .regular ⟨.polynomial 21,[5, 410, 120],⟨areaIndex (2,3,4),true,(331947/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[409, 40, 4],⟨areaIndex (2,5,9),true,(175811/500000)⟩⟩, .regular ⟨.polynomial 23,[122, 403, 11],⟨areaIndex (3,4,5),true,(319603/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 396, 7],⟨areaIndex (4,5,9),true,(343421/1000000)⟩⟩, .support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [31, 28] ⟨areaIndex (0,1,4),true,(31209/200000)⟩,
   .regular ⟨.polynomial 27,[2],⟨areaIndex (2,3,5),false,(680397/1000000)⟩⟩, .regular ⟨.polynomial 28,[28],⟨areaIndex (2,3,4),false,(163387/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[394, 46, 433, 443, 18, 421, 20],⟨areaIndex (3,5,7),true,(30479/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[395, 47, 434, 444, 439, 30, 4],⟨areaIndex (4,5,7),true,(160521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[396, 48, 435, 445, 46, 29, 13],⟨areaIndex (5,7,8),true,(27203/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[34, 405, 425, 430, 27, 9, 15],⟨areaIndex (2,3,7),true,(6081/40000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(6081/40000)⟩, ⟨areaIndex (5,7,8),true,(27203/200000)⟩, ⟨areaIndex (4,5,7),true,(160521/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(30479/200000)⟩, ⟨areaIndex (2,3,4),false,(163387/250000)⟩, ⟨areaIndex (2,3,5),false,(680397/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(31209/200000)⟩, ⟨areaIndex (4,5,9),true,(343421/1000000)⟩, ⟨areaIndex (3,4,5),true,(319603/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(175811/500000)⟩, ⟨areaIndex (2,3,4),true,(331947/1000000)⟩, ⟨areaIndex (1,5,9),true,(73301/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[35, 406, 426, 431, 435, 32, 41],⟨areaIndex (2,7,9),true,(155241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[388, 31, 27, 432, 452, 443, 30],⟨areaIndex (0,5,7),true,(1511/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[389, 406, 44, 432, 453, 444, 31],⟨areaIndex (0,5,8),true,(6507/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[390, 407, 45, 433, 397, 7, 427],⟨areaIndex (2,3,8),false,(436809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[99, 5, 430, 432, 29, 28, 412],⟨areaIndex (3,7,9),true,(99001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 8, 424, 5, 458, 18, 456],⟨areaIndex (0,1,7),true,(133779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[391, 26, 418, 137, 24, 23, 4],⟨areaIndex (0,7,8),true,(53113/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[392, 27, 419, 138, 26, 19, 36],⟨areaIndex (0,8,9),true,(30697/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[393, 28, 420, 139, 33, 47, 19],⟨areaIndex (1,8,9),true,(258081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[394, 29, 421, 140, 433, 41, 18],⟨areaIndex (2,8,9),true,(181989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[395, 30, 422, 141, 5, 40, 24],⟨areaIndex (7,8,9),true,(135163/1000000)⟩⟩, .regular ⟨.polynomial 0,[437, 0],⟨areaIndex (1,4,9),true,(735013/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(735013/1000000)⟩, ⟨areaIndex (7,8,9),true,(135163/1000000)⟩, ⟨areaIndex (2,8,9),true,(181989/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(258081/1000000)⟩, ⟨areaIndex (0,8,9),true,(30697/200000)⟩, ⟨areaIndex (0,7,8),true,(53113/500000)⟩,
   ⟨areaIndex (0,1,7),true,(133779/1000000)⟩, ⟨areaIndex (3,7,9),true,(99001/1000000)⟩, ⟨areaIndex (2,3,8),false,(436809/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(6507/62500)⟩, ⟨areaIndex (0,5,7),true,(1511/15625)⟩, ⟨areaIndex (2,7,9),true,(155241/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 30,[6, 5, 438],⟨areaIndex (0,1,8),true,(66601/200000)⟩⟩, .regular ⟨.polynomial 31,[7, 450, 39],⟨areaIndex (0,1,9),true,(99181/250000)⟩⟩,
   .regular ⟨.polynomial 33,[35, 6, 418],⟨areaIndex (0,4,9),true,(387227/1000000)⟩⟩, .regular ⟨.polynomial 2,[402, 6, 419],⟨areaIndex (1,4,8),false,(67903/125000)⟩⟩,
   .regular ⟨.polynomial 34,[444, 442, 17],⟨areaIndex (1,5,8),true,(64403/200000)⟩⟩, .regular ⟨.polynomial 36,[439, 436, 19],⟨areaIndex (2,4,5),true,(346521/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[439, 8, 422],⟨areaIndex (2,4,9),true,(367989/1000000)⟩⟩, .regular ⟨.polynomial 38,[438, 435, 20],⟨areaIndex (2,5,8),true,(64403/200000)⟩⟩,
   .regular ⟨.polynomial 39,[426, 424, 9],⟨areaIndex (4,7,9),true,(321163/1000000)⟩⟩, .regular ⟨.polynomial 40,[472, 6, 7, 463, 422],⟨areaIndex (0,5,9),true,(128991/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[458, 47, 457, 113, 409],⟨areaIndex (1,2,3),true,(109177/1000000)⟩⟩, .regular ⟨.polynomial 42,[114, 449, 119, 454, 7],⟨areaIndex (1,3,7),true,(38001/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(38001/250000)⟩, ⟨areaIndex (1,2,3),true,(109177/1000000)⟩, ⟨areaIndex (0,5,9),true,(128991/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(321163/1000000)⟩, ⟨areaIndex (2,5,8),true,(64403/200000)⟩, ⟨areaIndex (2,4,9),true,(367989/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(346521/1000000)⟩, ⟨areaIndex (1,5,8),true,(64403/200000)⟩, ⟨areaIndex (1,4,8),false,(67903/125000)⟩,
   ⟨areaIndex (0,4,9),true,(387227/1000000)⟩, ⟨areaIndex (0,1,9),true,(99181/250000)⟩, ⟨areaIndex (0,1,8),true,(66601/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 43,[455, 15, 12, 450, 8],⟨areaIndex (1,7,9),true,(170017/1000000)⟩⟩, .regular ⟨.polynomial 44,[2, 438, 116, 449, 29],⟨areaIndex (1,3,9),true,(23119/200000)⟩⟩,
   .regular ⟨.polynomial 45,[451, 434, 450, 438, 22],⟨areaIndex (3,5,9),true,(54181/500000)⟩⟩, .regular ⟨.polynomial 54,[33, 34, 469, 15, 423],⟨areaIndex (1,4,5),true,(17319/125000)⟩⟩,
   .regular ⟨.polynomial 7,[479, 36, 470, 461, 416],⟨areaIndex (0,3,5),true,(12103/100000)⟩⟩, .regular ⟨.polynomial 46,[16, 433, 21, 459, 410],⟨areaIndex (0,4,8),true,(141281/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[460, 45, 13, 434, 411],⟨areaIndex (4,5,8),true,(124617/1000000)⟩⟩, .regular ⟨.polynomial 56,[17, 439, 23, 5, 412],⟨areaIndex (0,3,9),true,(3269/31250)⟩⟩,
   .regular ⟨.polynomial 48,[123, 469, 445, 26, 6, 49, 419],⟨areaIndex (0,3,7),true,(52857/500000)⟩⟩, .regular ⟨.polynomial 49,[43, 31, 41, 480, 15, 0, 38],⟨areaIndex (0,4,7),true,(144703/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[459, 438, 446, 15, 14, 447, 418],⟨areaIndex (2,3,8),true,(27377/200000)⟩⟩, .regular ⟨.polynomial 50,[448, 18, 23, 447, 9, 4, 425],⟨areaIndex (5,8,9),true,(126029/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(126029/1000000)⟩, ⟨areaIndex (2,3,8),true,(27377/200000)⟩, ⟨areaIndex (0,4,7),true,(144703/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(52857/500000)⟩, ⟨areaIndex (0,3,9),true,(3269/31250)⟩, ⟨areaIndex (4,5,8),true,(124617/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(141281/1000000)⟩, ⟨areaIndex (0,3,5),true,(12103/100000)⟩, ⟨areaIndex (1,4,5),true,(17319/125000)⟩,
   ⟨areaIndex (3,5,9),true,(54181/500000)⟩, ⟨areaIndex (1,3,9),true,(23119/200000)⟩, ⟨areaIndex (1,7,9),true,(170017/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 51,[8, 473, 478, 11, 487, 15, 437],⟨areaIndex (5,7,9),true,(20723/200000)⟩⟩, .regular ⟨.polynomial 52,[31, 4, 13],⟨areaIndex (0,1,3),true,(391497/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 30, 442],⟨areaIndex (0,4,9),true,(193883/500000)⟩⟩, .regular ⟨.polynomial 20,[467, 14, 2],⟨areaIndex (1,5,9),true,(45829/125000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 461, 171],⟨areaIndex (2,3,4),true,(332021/1000000)⟩⟩, .regular ⟨.polynomial 53,[460, 40, 4],⟨areaIndex (2,5,9),true,(21991/62500)⟩⟩,
   .regular ⟨.polynomial 23,[173, 454, 11],⟨areaIndex (3,4,5),true,(319753/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 447, 7],⟨areaIndex (4,5,9),true,(171823/500000)⟩⟩,
   .support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [31, 28] ⟨areaIndex (0,1,4),true,(6247/40000)⟩, .regular ⟨.polynomial 27,[2],⟨areaIndex (2,3,5),false,(680247/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[28],⟨areaIndex (2,3,4),false,(653479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[445, 46, 484, 494, 18, 472, 20],⟨areaIndex (3,5,7),true,(4763/31250)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(4763/31250)⟩, ⟨areaIndex (2,3,4),false,(653479/1000000)⟩, ⟨areaIndex (2,3,5),false,(680247/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(6247/40000)⟩, ⟨areaIndex (4,5,9),true,(171823/500000)⟩, ⟨areaIndex (3,4,5),true,(319753/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(21991/62500)⟩, ⟨areaIndex (2,3,4),true,(332021/1000000)⟩, ⟨areaIndex (1,5,9),true,(45829/125000)⟩,
   ⟨areaIndex (0,4,9),true,(193883/500000)⟩, ⟨areaIndex (0,1,3),true,(391497/1000000)⟩, ⟨areaIndex (5,7,9),true,(20723/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[446, 47, 485, 495, 490, 30, 4],⟨areaIndex (4,5,7),true,(160561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[447, 48, 486, 496, 46, 29, 13],⟨areaIndex (5,7,8),true,(136249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[34, 456, 476, 481, 27, 9, 15],⟨areaIndex (2,3,7),true,(152071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[35, 457, 477, 482, 486, 32, 41],⟨areaIndex (2,7,9),true,(155313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[439, 31, 27, 483, 503, 494, 30],⟨areaIndex (0,5,7),true,(48371/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[440, 457, 44, 483, 504, 495, 31],⟨areaIndex (0,5,8),true,(26057/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[441, 458, 45, 484, 448, 7, 478],⟨areaIndex (2,3,8),false,(436783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[150, 5, 481, 483, 29, 28, 463],⟨areaIndex (3,7,9),true,(49507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 8, 475, 5, 509, 18, 507],⟨areaIndex (0,1,7),true,(133809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[11, 9, 476, 6, 11],⟨areaIndex (3,5,7),false,(54397/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[443, 27, 470, 189, 25, 24, 5],⟨areaIndex (0,7,8),true,(106293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[444, 28, 471, 190, 27, 20, 37],⟨areaIndex (0,8,9),true,(153961/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(153961/1000000)⟩, ⟨areaIndex (0,7,8),true,(106293/1000000)⟩, ⟨areaIndex (3,5,7),false,(54397/125000)⟩,
   ⟨areaIndex (0,1,7),true,(133809/1000000)⟩, ⟨areaIndex (3,7,9),true,(49507/500000)⟩, ⟨areaIndex (2,3,8),false,(436783/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(26057/250000)⟩, ⟨areaIndex (0,5,7),true,(48371/500000)⟩, ⟨areaIndex (2,7,9),true,(155313/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(152071/1000000)⟩, ⟨areaIndex (5,7,8),true,(136249/1000000)⟩, ⟨areaIndex (4,5,7),true,(160561/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[445, 29, 472, 191, 34, 48, 20],⟨areaIndex (1,8,9),true,(25813/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[446, 30, 473, 192, 485, 42, 19],⟨areaIndex (2,8,9),true,(182057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[447, 31, 474, 193, 6, 41, 25],⟨areaIndex (7,8,9),true,(16899/125000)⟩⟩, .regular ⟨.polynomial 0,[489, 0],⟨areaIndex (1,4,9),true,(367521/500000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 5, 490],⟨areaIndex (0,1,8),true,(166551/500000)⟩⟩, .regular ⟨.polynomial 31,[8, 502, 40],⟨areaIndex (0,1,9),true,(198413/500000)⟩⟩,
   .regular ⟨.polynomial 33,[36, 6, 470],⟨areaIndex (0,4,9),true,(194121/500000)⟩⟩, .regular ⟨.polynomial 2,[454, 6, 471],⟨areaIndex (1,4,8),false,(21727/40000)⟩⟩,
   .regular ⟨.polynomial 34,[496, 494, 18],⟨areaIndex (1,5,8),true,(322249/1000000)⟩⟩, .regular ⟨.polynomial 36,[491, 488, 20],⟨areaIndex (2,4,5),true,(346561/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[491, 8, 474],⟨areaIndex (2,4,9),true,(368057/1000000)⟩⟩, .regular ⟨.polynomial 38,[490, 487, 21],⟨areaIndex (2,5,8),true,(322249/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(322249/1000000)⟩, ⟨areaIndex (2,4,9),true,(368057/1000000)⟩, ⟨areaIndex (2,4,5),true,(346561/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(322249/1000000)⟩, ⟨areaIndex (1,4,8),false,(21727/40000)⟩, ⟨areaIndex (0,4,9),true,(194121/500000)⟩,
   ⟨areaIndex (0,1,9),true,(198413/500000)⟩, ⟨areaIndex (0,1,8),true,(166551/500000)⟩, ⟨areaIndex (1,4,9),true,(367521/500000)⟩,
   ⟨areaIndex (7,8,9),true,(16899/125000)⟩, ⟨areaIndex (2,8,9),true,(182057/1000000)⟩, ⟨areaIndex (1,8,9),true,(25813/100000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 39,[478, 476, 9],⟨areaIndex (4,7,9),true,(40149/125000)⟩⟩, .regular ⟨.polynomial 40,[524, 6, 7, 515, 474],⟨areaIndex (0,5,9),true,(64587/500000)⟩⟩,
   .regular ⟨.polynomial 41,[510, 48, 509, 165, 461],⟨areaIndex (1,2,3),true,(21837/200000)⟩⟩, .regular ⟨.polynomial 42,[166, 501, 171, 506, 7],⟨areaIndex (1,3,7),true,(152017/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[507, 15, 12, 502, 8],⟨areaIndex (1,7,9),true,(85023/500000)⟩⟩, .regular ⟨.polynomial 44,[2, 490, 168, 501, 30],⟨areaIndex (1,3,9),true,(115609/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[503, 486, 502, 490, 23],⟨areaIndex (3,5,9),true,(108369/1000000)⟩⟩, .regular ⟨.polynomial 54,[34, 35, 521, 15, 475],⟨areaIndex (1,4,5),true,(69323/500000)⟩⟩,
   .regular ⟨.polynomial 7,[531, 37, 522, 513, 468],⟨areaIndex (0,3,5),true,(60527/500000)⟩⟩, .regular ⟨.polynomial 46,[16, 485, 21, 511, 462],⟨areaIndex (0,4,8),true,(8847/62500)⟩⟩,
   .regular ⟨.polynomial 55,[512, 46, 13, 486, 463],⟨areaIndex (4,5,8),true,(124699/1000000)⟩⟩, .regular ⟨.polynomial 56,[17, 491, 23, 5, 464],⟨areaIndex (0,3,9),true,(20947/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(20947/200000)⟩, ⟨areaIndex (4,5,8),true,(124699/1000000)⟩, ⟨areaIndex (0,4,8),true,(8847/62500)⟩,
   ⟨areaIndex (0,3,5),true,(60527/500000)⟩, ⟨areaIndex (1,4,5),true,(69323/500000)⟩, ⟨areaIndex (3,5,9),true,(108369/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(115609/1000000)⟩, ⟨areaIndex (1,7,9),true,(85023/500000)⟩, ⟨areaIndex (1,3,7),true,(152017/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(21837/200000)⟩, ⟨areaIndex (0,5,9),true,(64587/500000)⟩, ⟨areaIndex (4,7,9),true,(40149/125000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 48,[175, 521, 497, 27, 6, 50, 471],⟨areaIndex (0,3,7),true,(105743/1000000)⟩⟩, .regular ⟨.polynomial 49,[44, 32, 42, 532, 15, 0, 39],⟨areaIndex (0,4,7),true,(28961/200000)⟩⟩,
   .regular ⟨.polynomial 17,[511, 490, 498, 15, 14, 499, 470],⟨areaIndex (2,3,8),true,(68461/500000)⟩⟩, .regular ⟨.polynomial 50,[500, 18, 23, 499, 9, 4, 477],⟨areaIndex (5,8,9),true,(126069/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[8, 525, 530, 11, 539, 15, 489],⟨areaIndex (5,7,9),true,(2591/25000)⟩⟩, .regular ⟨.polynomial 52,[32, 4, 13],⟨areaIndex (0,1,3),true,(391569/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 30, 494],⟨areaIndex (0,4,9),true,(388513/1000000)⟩⟩, .regular ⟨.polynomial 20,[519, 14, 2],⟨areaIndex (1,5,9),true,(183343/500000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 513, 223],⟨areaIndex (2,3,4),true,(166029/500000)⟩⟩, .regular ⟨.polynomial 53,[512, 41, 4],⟨areaIndex (2,5,9),true,(351953/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[225, 506, 11],⟨areaIndex (3,4,5),true,(63967/200000)⟩⟩, .regular ⟨.polynomial 25,[12, 499, 7],⟨areaIndex (4,5,9),true,(42971/125000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(42971/125000)⟩, ⟨areaIndex (3,4,5),true,(63967/200000)⟩, ⟨areaIndex (2,5,9),true,(351953/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(166029/500000)⟩, ⟨areaIndex (1,5,9),true,(183343/500000)⟩, ⟨areaIndex (0,4,9),true,(388513/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(391569/1000000)⟩, ⟨areaIndex (5,7,9),true,(2591/25000)⟩, ⟨areaIndex (5,8,9),true,(126069/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(68461/500000)⟩, ⟨areaIndex (0,4,7),true,(28961/200000)⟩, ⟨areaIndex (0,3,7),true,(105743/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [31, 28] ⟨areaIndex (0,1,4),true,(156237/1000000)⟩, .regular ⟨.polynomial 57,[22],⟨areaIndex (1,2,5),true,(21837/200000)⟩⟩,
   .regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,5),false,(136033/200000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,5),false,(333971/500000)⟩⟩,
   .regular ⟨.polynomial 28,[30],⟨areaIndex (2,3,4),false,(653439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[499, 49, 538, 548, 20, 526, 22],⟨areaIndex (3,5,7),true,(152427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[500, 50, 539, 549, 544, 32, 6],⟨areaIndex (4,5,7),true,(80291/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[501, 51, 540, 550, 49, 31, 15],⟨areaIndex (5,7,8),true,(13637/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[36, 510, 530, 535, 505, 203],⟨areaIndex (0,4,7),false,(232829/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[37, 511, 531, 536, 30, 12, 18],⟨areaIndex (2,3,7),true,(152093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[38, 512, 532, 537, 541, 35, 44],⟨areaIndex (2,7,9),true,(155341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[39, 513, 533, 538, 495, 222],⟨areaIndex (4,5,7),false,(438253/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(438253/1000000)⟩, ⟨areaIndex (2,7,9),true,(155341/1000000)⟩, ⟨areaIndex (2,3,7),true,(152093/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(232829/500000)⟩, ⟨areaIndex (5,7,8),true,(13637/100000)⟩, ⟨areaIndex (4,5,7),true,(80291/500000)⟩,
   ⟨areaIndex (3,5,7),true,(152427/1000000)⟩, ⟨areaIndex (2,3,4),false,(653439/1000000)⟩, ⟨areaIndex (2,4,5),false,(333971/500000)⟩,
   ⟨areaIndex (2,3,5),false,(136033/200000)⟩, ⟨areaIndex (1,2,5),true,(21837/200000)⟩, ⟨areaIndex (0,1,4),true,(156237/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[495, 35, 31, 539, 559, 550, 34],⟨areaIndex (0,5,7),true,(96761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[496, 513, 48, 539, 510, 508],⟨areaIndex (0,1,8),false,(665467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[497, 514, 49, 540, 561, 552, 36],⟨areaIndex (0,5,8),true,(20857/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[498, 515, 50, 541, 505, 10, 535],⟨areaIndex (2,3,8),false,(436769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[207, 8, 538, 540, 34, 33, 520],⟨areaIndex (3,7,9),true,(99021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,7, true⟩,[12, 244, 534, 26, 532, 55, 5],⟨areaIndex (5,7,8),false,(177389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[15, 12, 533, 8, 567, 24, 565],⟨areaIndex (0,1,7),true,(133823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[500, 32, 527, 246, 30, 29, 6],⟨areaIndex (0,7,8),true,(106329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[501, 33, 528, 247, 32, 25, 42],⟨areaIndex (0,8,9),true,(38549/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[502, 34, 529, 248, 39, 53, 25],⟨areaIndex (1,8,9),true,(129077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[503, 35, 530, 249, 17, 48],⟨areaIndex (2,4,8),false,(93627/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[504, 36, 531, 250, 20, 19],⟨areaIndex (2,5,8),false,(69909/125000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(69909/125000)⟩, ⟨areaIndex (2,4,8),false,(93627/250000)⟩, ⟨areaIndex (1,8,9),true,(129077/500000)⟩,
   ⟨areaIndex (0,8,9),true,(38549/250000)⟩, ⟨areaIndex (0,7,8),true,(106329/1000000)⟩, ⟨areaIndex (0,1,7),true,(133823/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(177389/500000)⟩, ⟨areaIndex (3,7,9),true,(99021/1000000)⟩, ⟨areaIndex (2,3,8),false,(436769/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(20857/200000)⟩, ⟨areaIndex (0,1,8),false,(665467/1000000)⟩, ⟨areaIndex (0,5,7),true,(96761/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[505, 37, 532, 251, 544, 49, 26],⟨areaIndex (2,8,9),true,(45521/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[506, 38, 533, 252, 8, 48, 32],⟨areaIndex (7,8,9),true,(67603/500000)⟩⟩,
   .regular ⟨.polynomial 0,[548, 0],⟨areaIndex (1,4,9),true,(45941/62500)⟩⟩, .regular ⟨.polynomial 30,[8, 7, 549],⟨areaIndex (0,1,8),true,(10411/31250)⟩⟩,
   .regular ⟨.polynomial 31,[9, 561, 47],⟨areaIndex (0,1,9),true,(396869/1000000)⟩⟩, .regular ⟨.polynomial 33,[43, 8, 529],⟨areaIndex (0,4,9),true,(97187/250000)⟩⟩,
   .regular ⟨.polynomial 2,[513, 8, 530],⟨areaIndex (1,4,8),false,(543151/1000000)⟩⟩, .regular ⟨.polynomial 34,[555, 553, 23],⟨areaIndex (1,5,8),true,(32237/100000)⟩⟩,
   .regular ⟨.polynomial 36,[550, 547, 25],⟨areaIndex (2,4,5),true,(173291/500000)⟩⟩, .regular ⟨.polynomial 37,[550, 8, 533],⟨areaIndex (2,4,9),true,(92021/250000)⟩⟩,
   .regular ⟨.polynomial 38,[549, 546, 26],⟨areaIndex (2,5,8),true,(32237/100000)⟩⟩, .regular ⟨.polynomial 39,[537, 535, 9],⟨areaIndex (4,7,9),true,(160603/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(160603/500000)⟩, ⟨areaIndex (2,5,8),true,(32237/100000)⟩, ⟨areaIndex (2,4,9),true,(92021/250000)⟩,
   ⟨areaIndex (2,4,5),true,(173291/500000)⟩, ⟨areaIndex (1,5,8),true,(32237/100000)⟩, ⟨areaIndex (1,4,8),false,(543151/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(97187/250000)⟩, ⟨areaIndex (0,1,9),true,(396869/1000000)⟩, ⟨areaIndex (0,1,8),true,(10411/31250)⟩,
   ⟨areaIndex (1,4,9),true,(45941/62500)⟩, ⟨areaIndex (7,8,9),true,(67603/500000)⟩, ⟨areaIndex (2,8,9),true,(45521/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 40,[583, 6, 7, 574, 533],⟨areaIndex (0,5,9),true,(25853/200000)⟩⟩, .regular ⟨.polynomial 41,[569, 55, 568, 224, 520],⟨areaIndex (1,2,3),true,(109189/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[225, 560, 230, 565, 7],⟨areaIndex (1,3,7),true,(19003/125000)⟩⟩, .regular ⟨.polynomial 43,[566, 17, 12, 561, 8],⟨areaIndex (1,7,9),true,(8503/50000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 549, 227, 560, 35],⟨areaIndex (1,3,9),true,(3613/31250)⟩⟩, .regular ⟨.polynomial 45,[562, 545, 561, 549, 25],⟨areaIndex (3,5,9),true,(27093/250000)⟩⟩,
   .regular ⟨.polynomial 54,[41, 42, 580, 15, 534],⟨areaIndex (1,4,5),true,(138693/1000000)⟩⟩, .regular ⟨.polynomial 58,[526, 38, 575, 552, 230],⟨areaIndex (2,4,9),false,(397083/500000)⟩⟩,
   .regular ⟨.polynomial 7,[591, 45, 582, 573, 528],⟨areaIndex (0,3,5),true,(30267/250000)⟩⟩, .regular ⟨.polynomial 46,[17, 545, 24, 571, 522],⟨areaIndex (0,4,8),true,(70843/500000)⟩⟩,
   .regular ⟨.polynomial 55,[572, 54, 14, 546, 523],⟨areaIndex (4,5,8),true,(62371/500000)⟩⟩, .regular ⟨.polynomial 56,[18, 551, 26, 6, 524],⟨areaIndex (0,3,9),true,(104797/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(104797/1000000)⟩, ⟨areaIndex (4,5,8),true,(62371/500000)⟩, ⟨areaIndex (0,4,8),true,(70843/500000)⟩,
   ⟨areaIndex (0,3,5),true,(30267/250000)⟩, ⟨areaIndex (2,4,9),false,(397083/500000)⟩, ⟨areaIndex (1,4,5),true,(138693/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(27093/250000)⟩, ⟨areaIndex (1,3,9),true,(3613/31250)⟩, ⟨areaIndex (1,7,9),true,(8503/50000)⟩,
   ⟨areaIndex (1,3,7),true,(19003/125000)⟩, ⟨areaIndex (1,2,3),true,(109189/1000000)⟩, ⟨areaIndex (0,5,9),true,(25853/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 48,[235, 581, 557, 29, 7, 58, 531],⟨areaIndex (0,3,7),true,(105759/1000000)⟩⟩, .regular ⟨.polynomial 10,[531, 40, 6, 582, 49, 30, 22],⟨areaIndex (0,5,7),false,(26851/50000)⟩⟩,
   .regular ⟨.polynomial 49,[53, 37, 51, 593, 17, 1, 47],⟨areaIndex (0,4,7),true,(7243/50000)⟩⟩, .regular ⟨.polynomial 59,[534, 48, 560, 49, 10, 18, 238],⟨areaIndex (2,5,9),false,(79363/100000)⟩⟩,
   .regular ⟨.polynomial 15,[529, 533, 552, 581, 25, 560, 578],⟨areaIndex (3,5,9),false,(177419/250000)⟩⟩, .regular ⟨.polynomial 17,[574, 553, 561, 19, 18, 562, 533],⟨areaIndex (2,3,8),true,(136941/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[563, 22, 27, 562, 13, 7, 540],⟨areaIndex (5,8,9),true,(126089/1000000)⟩⟩, .regular ⟨.polynomial 51,[12, 588, 593, 15, 602, 19, 552],⟨areaIndex (5,7,9),true,(103653/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[37, 7, 17],⟨areaIndex (0,1,3),true,(195803/500000)⟩⟩, .regular ⟨.polynomial 60,[38, 590, 17],⟨areaIndex (0,1,9),true,(396883/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[601, 7, 576],⟨areaIndex (0,2,4),true,(16543/50000)⟩⟩, .regular ⟨.polynomial 18,[13, 38, 559],⟨areaIndex (0,4,9),true,(194441/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(194441/500000)⟩, ⟨areaIndex (0,2,4),true,(16543/50000)⟩, ⟨areaIndex (0,1,9),true,(396883/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(195803/500000)⟩, ⟨areaIndex (5,7,9),true,(103653/1000000)⟩, ⟨areaIndex (5,8,9),true,(126089/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(136941/1000000)⟩, ⟨areaIndex (3,5,9),false,(177419/250000)⟩, ⟨areaIndex (2,5,9),false,(79363/100000)⟩,
   ⟨areaIndex (0,4,7),true,(7243/50000)⟩, ⟨areaIndex (0,5,7),false,(26851/50000)⟩, ⟨areaIndex (0,3,7),true,(105759/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 62,[587, 543, 24],⟨areaIndex (1,7,9),false,(480099/1000000)⟩⟩, .regular ⟨.polynomial 62,[588, 544, 21],⟨areaIndex (4,7,9),false,(126249/200000)⟩⟩,
   .regular ⟨.polynomial 20,[586, 22, 6],⟨areaIndex (1,5,9),true,(366713/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 580, 290],⟨areaIndex (2,3,4),true,(332077/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[579, 53, 8],⟨areaIndex (2,5,9),true,(175997/500000)⟩⟩, .regular ⟨.polynomial 23,[292, 573, 18],⟨areaIndex (3,4,5),true,(159939/500000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 566, 11],⟨areaIndex (4,5,9),true,(343831/1000000)⟩⟩, .support 63 ⟨areaIndex (5,7,9), areaIndex (5,7,8), areaIndex (7,8,9), (1023/1000)⟩ [546, 49] ⟨areaIndex (5,7,9),false,(45079/100000)⟩,
   .regular ⟨.polynomial 57,[30],⟨areaIndex (1,2,5),true,(109189/1000000)⟩⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,5),false,(340061/500000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (2,4,5),false,(667923/1000000)⟩⟩, .regular ⟨.polynomial 28,[38],⟨areaIndex (2,3,4),false,(326709/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(326709/500000)⟩, ⟨areaIndex (2,4,5),false,(667923/1000000)⟩, ⟨areaIndex (2,3,5),false,(340061/500000)⟩,
   ⟨areaIndex (1,2,5),true,(109189/1000000)⟩, ⟨areaIndex (5,7,9),false,(45079/100000)⟩, ⟨areaIndex (4,5,9),true,(343831/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(159939/500000)⟩, ⟨areaIndex (2,5,9),true,(175997/500000)⟩, ⟨areaIndex (2,3,4),true,(332077/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(366713/1000000)⟩, ⟨areaIndex (4,7,9),false,(126249/200000)⟩, ⟨areaIndex (1,7,9),false,(480099/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[58, 594, 52, 53, 619, 263],⟨areaIndex (1,5,7),false,(511893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[567, 62, 606, 616, 28, 594, 31],⟨areaIndex (3,5,7),true,(152433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[568, 63, 607, 617, 59, 39, 19],⟨areaIndex (5,7,8),true,(136431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[44, 577, 597, 602, 572, 270],⟨areaIndex (0,4,7),false,(232827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[45, 578, 598, 603, 38, 12, 22],⟨areaIndex (2,3,7),true,(19013/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[46, 579, 599, 604, 561, 288],⟨areaIndex (4,5,7),false,(438247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[561, 42, 38, 605, 625, 616, 41],⟨areaIndex (0,5,7),true,(96771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[562, 579, 57, 605, 576, 574],⟨areaIndex (0,1,8),false,(33273/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[563, 580, 58, 606, 22, 572],⟨areaIndex (0,8,9),false,(236379/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[564, 581, 59, 607, 567, 40],⟨areaIndex (1,3,8),false,(121559/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,5,9, true⟩,[565, 582, 60, 608, 19, 562],⟨areaIndex (5,8,9),false,(400707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[274, 8, 605, 607, 42, 41, 587],⟨areaIndex (3,7,9),true,(3961/40000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(3961/40000)⟩, ⟨areaIndex (5,8,9),false,(400707/1000000)⟩, ⟨areaIndex (1,3,8),false,(121559/250000)⟩,
   ⟨areaIndex (0,8,9),false,(236379/500000)⟩, ⟨areaIndex (0,1,8),false,(33273/50000)⟩, ⟨areaIndex (0,5,7),true,(96771/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(438247/1000000)⟩, ⟨areaIndex (2,3,7),true,(19013/125000)⟩, ⟨areaIndex (0,4,7),false,(232827/500000)⟩,
   ⟨areaIndex (5,7,8),true,(136431/1000000)⟩, ⟨areaIndex (3,5,7),true,(152433/1000000)⟩, ⟨areaIndex (1,5,7),false,(511893/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 10, 599, 7, 633, 27, 631],⟨areaIndex (0,1,7),true,(133831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,8, false⟩,[15, 11, 600, 8, 62, 312, 296],⟨areaIndex (4,7,8),false,(31853/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,8, true⟩,[62, 11, 598, 601, 62],⟨areaIndex (2,7,8),false,(329841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[568, 40, 595, 314, 38, 36, 8],⟨areaIndex (0,7,8),true,(26587/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[569, 41, 596, 315, 40, 28, 51],⟨areaIndex (0,8,9),true,(19289/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[570, 42, 597, 316, 48, 62, 26],⟨areaIndex (1,8,9),true,(51633/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[571, 43, 598, 317, 18, 57],⟨areaIndex (2,4,8),false,(37449/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[572, 44, 599, 318, 21, 20],⟨areaIndex (2,5,8),false,(13981/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[573, 45, 600, 319, 8, 56, 36],⟨areaIndex (7,8,9),true,(135213/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(135213/1000000)⟩, ⟨areaIndex (2,5,8),false,(13981/25000)⟩, ⟨areaIndex (2,4,8),false,(37449/100000)⟩,
   ⟨areaIndex (1,8,9),true,(51633/200000)⟩, ⟨areaIndex (0,8,9),true,(19289/125000)⟩, ⟨areaIndex (0,7,8),true,(26587/250000)⟩,
   ⟨areaIndex (2,7,8),false,(329841/1000000)⟩, ⟨areaIndex (4,7,8),false,(31853/100000)⟩, ⟨areaIndex (0,1,7),true,(133831/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(195803/500000)⟩, ⟨areaIndex (0,1,3),false,(875895772807/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(565213/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(133831/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(33273/50000)⟩, ⟨areaIndex (0,1,9),true,(396883/1000000)⟩, ⟨areaIndex (0,1,9),false,(41352405039/50000000000)⟩,
   ⟨areaIndex (0,2,4),true,(16543/50000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(105759/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(7243/50000)⟩,
   ⟨areaIndex (0,4,7),false,(232827/500000)⟩, ⟨areaIndex (0,4,9),true,(194441/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(96771/1000000)⟩, ⟨areaIndex (0,5,7),false,(26851/50000)⟩, ⟨areaIndex (0,5,9),true,(25853/200000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,7,8),true,(26587/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(19289/125000)⟩, ⟨areaIndex (0,8,9),false,(236379/500000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,5),true,(109189/1000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),false,(58646204793/100000000000)⟩, ⟨areaIndex (1,3,4),true,(351581/500000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,8),true,(184713/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(121559/250000)⟩, ⟨areaIndex (1,3,9),true,(3613/31250)⟩, ⟨areaIndex (1,4,5),true,(138693/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(565213/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),false,(543151/1000000)⟩, ⟨areaIndex (1,4,9),true,(45941/62500)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),false,(511893/1000000)⟩, ⟨areaIndex (1,5,8),true,(32237/100000)⟩,
   ⟨areaIndex (1,5,9),true,(366713/1000000)⟩, ⟨areaIndex (1,5,9),false,(38967846047/40000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,7,9),true,(8503/50000)⟩, ⟨areaIndex (1,7,9),false,(480099/1000000)⟩, ⟨areaIndex (1,8,9),true,(51633/200000)⟩,
   ⟨areaIndex (1,8,9),false,(104461/200000)⟩, ⟨areaIndex (2,3,4),false,(326709/500000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,5),false,(340061/500000)⟩, ⟨areaIndex (2,3,7),true,(19013/125000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(667923/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),false,(37449/100000)⟩, ⟨areaIndex (2,4,9),true,(92021/250000)⟩, ⟨areaIndex (2,4,9),false,(397083/500000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(32237/100000)⟩, ⟨areaIndex (2,5,8),false,(13981/25000)⟩,
   ⟨areaIndex (2,5,9),true,(175997/500000)⟩, ⟨areaIndex (2,5,9),false,(79363/100000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),false,(329841/1000000)⟩, ⟨areaIndex (3,4,5),true,(159939/500000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(152433/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(27093/250000)⟩, ⟨areaIndex (3,5,9),false,(177419/250000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),false,(438247/1000000)⟩, ⟨areaIndex (4,5,8),true,(62371/500000)⟩, ⟨areaIndex (4,5,8),false,(388899/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(343831/1000000)⟩, ⟨areaIndex (4,5,9),false,(375697849863/500000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),false,(31853/100000)⟩, ⟨areaIndex (4,7,9),true,(160603/500000)⟩, ⟨areaIndex (4,7,9),false,(126249/200000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(103653/1000000)⟩, ⟨areaIndex (5,7,9),false,(45079/100000)⟩,
   ⟨areaIndex (5,8,9),true,(126089/1000000)⟩, ⟨areaIndex (5,8,9),false,(400707/1000000)⟩, ⟨areaIndex (7,8,9),true,(135213/1000000)⟩]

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
  have hsub : exported.all (state47.contains) = true := by decide +kernel
  intro e he
  exact hb48 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmpmpStage2
