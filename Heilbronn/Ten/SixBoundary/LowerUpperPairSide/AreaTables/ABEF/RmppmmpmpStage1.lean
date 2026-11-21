module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(417763/500000)), ((21139/200000),(141353/250000)), ((76939/200000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(141353/250000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(187671/250000)), ((119863/1000000),(726701/1000000)), ((76939/200000),(907/1000)), ((508943/1000000),(907/1000)), ((835117/1000000),(1)), ((119863/1000000),(151173/200000))]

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
  [⟨areaIndex (4,5,9),false,(93931828003/125000000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (1,5,9),false,(38967846047/40000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(141353/250000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,9),false,(165421246121/200000000000)⟩,
   ⟨areaIndex (0,1,8),false,(99779292411/125000000000)⟩, ⟨areaIndex (0,1,4),false,(141353/250000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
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
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (93931828003/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (141353/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (165421246121/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (99779292411/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (141353/250000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 7 1 4 5 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 4 0 3 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 4 3 5 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 7 3 4 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 7 4 5 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 3 5 1 4 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 2 4 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 9 2 3 5 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,5,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,8,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,4,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (4,5,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hs,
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
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 41, 25],⟨areaIndex (1,3,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 1,[4, 42, 16],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 27, 25],⟨areaIndex (4,5,8),false,(79607/200000)⟩⟩, .regular ⟨.polynomial 3,[48, 26, 47, 28, 4],⟨areaIndex (1,3,8),true,(176747/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[66, 30, 57, 49, 13],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩, .regular ⟨.polynomial 5,[50, 20, 46, 29, 8],⟨areaIndex (3,4,8),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[67, 32, 59, 50, 10],⟨areaIndex (0,3,5),true,(114309/1000000)⟩⟩, .regular ⟨.polynomial 7,[66, 1, 62, 48, 6],⟨areaIndex (0,4,8),true,(51863/500000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 31, 46, 2, 7],⟨areaIndex (4,5,8),true,(51863/500000)⟩⟩, .regular ⟨.polynomial 9,[4, 57, 27, 69, 49, 61, 11],⟨areaIndex (0,4,7),true,(5173/50000)⟩⟩,
   .regular ⟨.polynomial 10,[65, 50, 29, 72, 64, 51, 16],⟨areaIndex (0,8,9),true,(56087/500000)⟩⟩, .regular ⟨.polynomial 11,[34, 51, 30, 6, 33, 52, 17],⟨areaIndex (5,8,9),true,(112703/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(112703/1000000)⟩, ⟨areaIndex (0,8,9),true,(56087/500000)⟩, ⟨areaIndex (0,4,7),true,(5173/50000)⟩,
   ⟨areaIndex (4,5,8),true,(51863/500000)⟩, ⟨areaIndex (0,4,8),true,(51863/500000)⟩, ⟨areaIndex (0,3,5),true,(114309/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(101183/1000000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (1,3,8),true,(176747/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(79607/200000)⟩, ⟨areaIndex (1,8,9),false,(104461/200000)⟩, ⟨areaIndex (1,3,8),false,(104461/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[38, 49, 35, 54, 6, 51, 9],⟨areaIndex (1,3,7),true,(55279/500000)⟩⟩, .regular ⟨.polynomial 13,[1, 55, 28, 52, 31, 50, 10],⟨areaIndex (1,7,9),true,(113249/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[55, 36, 29, 58, 54, 37, 15],⟨areaIndex (1,8,9),true,(110587/500000)⟩⟩, .regular ⟨.polynomial 15,[47, 37, 30, 51, 46, 38, 16],⟨areaIndex (2,8,9),true,(125473/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 31, 39, 47, 45, 40, 16],⟨areaIndex (2,3,8),true,(120537/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 6, 32],⟨areaIndex (0,4,9),true,(3089/10000)⟩⟩,
   .regular ⟨.polynomial 18,[21, 3, 33],⟨areaIndex (1,4,8),false,(580131/1000000)⟩⟩, .regular ⟨.polynomial 19,[58, 5, 33],⟨areaIndex (1,5,9),true,(299249/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 52, 14],⟨areaIndex (2,3,4),true,(1967/6250)⟩⟩, .regular ⟨.polynomial 21,[53, 5, 36],⟨areaIndex (2,4,9),true,(311473/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 45, 13],⟨areaIndex (3,4,5),true,(297909/1000000)⟩⟩, .regular ⟨.polynomial 23,[17, 44, 40],⟨areaIndex (3,4,7),true,(287183/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(287183/1000000)⟩, ⟨areaIndex (3,4,5),true,(297909/1000000)⟩, ⟨areaIndex (2,4,9),true,(311473/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(1967/6250)⟩, ⟨areaIndex (1,5,9),true,(299249/1000000)⟩, ⟨areaIndex (1,4,8),false,(580131/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(3089/10000)⟩, ⟨areaIndex (2,3,8),true,(120537/1000000)⟩, ⟨areaIndex (2,8,9),true,(125473/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(110587/500000)⟩, ⟨areaIndex (1,7,9),true,(113249/1000000)⟩, ⟨areaIndex (1,3,7),true,(55279/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[15, 39, 12],⟨areaIndex (4,5,9),true,(309429/1000000)⟩⟩, .support 25 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [84, 6] ⟨areaIndex (0,1,4),true,(60391/500000)⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (2,3,5),false,(702091/1000000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (2,4,5),false,(4283/6250)⟩⟩,
   .regular ⟨.polynomial 27,[62],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[41, 66, 78, 89, 86, 75, 13],⟨areaIndex (2,7,9),true,(118453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[41, 16, 78, 90, 85, 26, 49],⟨areaIndex (3,7,8),true,(6401/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[41, 1, 79, 89, 84, 65, 6],⟨areaIndex (4,5,7),true,(146927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[42, 2, 80, 90, 83, 61, 20],⟨areaIndex (5,7,8),true,(24113/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[42, 27, 25, 88, 90, 68, 11],⟨areaIndex (2,8,9),true,(139107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[40, 10, 76, 21, 95, 27, 87],⟨areaIndex (0,5,7),true,(19043/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[41, 29, 76, 31, 96, 28, 88],⟨areaIndex (0,5,8),true,(99647/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(99647/1000000)⟩, ⟨areaIndex (0,5,7),true,(19043/200000)⟩, ⟨areaIndex (2,8,9),true,(139107/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(24113/200000)⟩, ⟨areaIndex (4,5,7),true,(146927/1000000)⟩, ⟨areaIndex (3,7,8),true,(6401/62500)⟩,
   ⟨areaIndex (2,7,9),true,(118453/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(4283/6250)⟩,
   ⟨areaIndex (2,3,5),false,(702091/1000000)⟩, ⟨areaIndex (0,1,4),true,(60391/500000)⟩, ⟨areaIndex (4,5,9),true,(309429/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[17, 53, 73, 78, 76, 21],⟨areaIndex (1,7,9),true,(14671/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[18, 54, 74, 79, 83, 15, 3],⟨areaIndex (2,7,9),true,(67707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,1, true⟩,[41, 53, 23, 79, 51, 49],⟨areaIndex (0,1,8),false,(338187/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[42, 54, 24, 80, 13, 21],⟨areaIndex (0,4,8),true,(108929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,3, true⟩,[43, 55, 25, 81, 46, 83],⟨areaIndex (1,3,8),false,(123323/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[44, 56, 26, 82, 48, 12, 76],⟨areaIndex (2,3,8),false,(232123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,4,5, false⟩,[45, 57, 27, 83, 37, 17],⟨areaIndex (4,5,8),true,(108053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[14, 37, 75, 26, 16, 15],⟨areaIndex (2,5,8),false,(37547/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 11, 71, 74, 107, 105, 103],⟨areaIndex (0,1,7),true,(121793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[46, 2, 68, 39, 101, 35, 10],⟨areaIndex (0,7,8),true,(95049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[47, 3, 69, 40, 100, 28, 96],⟨areaIndex (0,8,9),true,(127379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[48, 4, 70, 41, 92, 91],⟨areaIndex (1,3,8),true,(7303/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(7303/40000)⟩, ⟨areaIndex (0,8,9),true,(127379/1000000)⟩, ⟨areaIndex (0,7,8),true,(95049/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(121793/1000000)⟩, ⟨areaIndex (2,5,8),false,(37547/62500)⟩, ⟨areaIndex (4,5,8),true,(108053/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(232123/500000)⟩, ⟨areaIndex (1,3,8),false,(123323/250000)⟩, ⟨areaIndex (0,4,8),true,(108929/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(338187/500000)⟩, ⟨areaIndex (2,7,9),true,(67707/500000)⟩, ⟨areaIndex (1,7,9),true,(14671/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[49, 5, 71, 42, 53, 52],⟨areaIndex (1,5,8),false,(187747/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[50, 6, 72, 43, 92, 89, 29],⟨areaIndex (1,8,9),true,(224433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[51, 7, 73, 44, 29, 86],⟨areaIndex (2,3,8),true,(6109/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[52, 8, 74, 45, 86, 29, 79],⟨areaIndex (2,8,9),true,(160013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[53, 9, 75, 46, 72, 68, 66],⟨areaIndex (7,8,9),true,(61309/500000)⟩⟩, .regular ⟨.polynomial 28,[90, 22],⟨areaIndex (1,3,4),true,(351133/500000)⟩⟩,
   .regular ⟨.polynomial 29,[91, 1],⟨areaIndex (1,4,9),true,(180617/250000)⟩⟩, .regular ⟨.polynomial 30,[10, 9, 92],⟨areaIndex (0,1,8),true,(154921/500000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 104, 19],⟨areaIndex (0,1,9),true,(361503/1000000)⟩⟩, .regular ⟨.polynomial 32,[115, 105, 19],⟨areaIndex (0,2,9),true,(160707/500000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 11, 73],⟨areaIndex (0,4,9),true,(82327/250000)⟩⟩, .regular ⟨.polynomial 1,[62, 9, 74],⟨areaIndex (1,4,8),false,(72109/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(72109/125000)⟩, ⟨areaIndex (0,4,9),true,(82327/250000)⟩, ⟨areaIndex (0,2,9),true,(160707/500000)⟩,
   ⟨areaIndex (0,1,9),true,(361503/1000000)⟩, ⟨areaIndex (0,1,8),true,(154921/500000)⟩, ⟨areaIndex (1,4,9),true,(180617/250000)⟩,
   ⟨areaIndex (1,3,4),true,(351133/500000)⟩, ⟨areaIndex (7,8,9),true,(61309/500000)⟩, ⟨areaIndex (2,8,9),true,(160013/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(6109/50000)⟩, ⟨areaIndex (1,8,9),true,(224433/1000000)⟩, ⟨areaIndex (1,5,8),false,(187747/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[99, 97, 27],⟨areaIndex (1,5,8),true,(61313/200000)⟩⟩, .regular ⟨.polynomial 35,[10, 93, 55],⟨areaIndex (2,3,4),true,(316363/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[95, 92, 30],⟨areaIndex (2,4,5),true,(332927/1000000)⟩⟩, .regular ⟨.polynomial 37,[95, 11, 78],⟨areaIndex (2,4,9),true,(346013/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[94, 91, 31],⟨areaIndex (2,5,8),true,(61313/200000)⟩⟩, .regular ⟨.polynomial 2,[59, 88, 22],⟨areaIndex (3,4,5),true,(75559/250000)⟩⟩,
   .regular ⟨.polynomial 39,[83, 81, 13],⟨areaIndex (4,7,9),true,(154309/500000)⟩⟩, .regular ⟨.polynomial 40,[128, 8, 10, 120, 80],⟨areaIndex (0,5,9),true,(909/8000)⟩⟩,
   .regular ⟨.polynomial 41,[115, 111, 114, 14, 71],⟨areaIndex (1,2,3),true,(102043/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 106, 21, 111, 9],⟨areaIndex (1,3,7),true,(17831/125000)⟩⟩,
   .regular ⟨.polynomial 43,[112, 20, 15, 107, 10],⟨areaIndex (1,7,9),true,(152653/1000000)⟩⟩, .regular ⟨.polynomial 44,[2, 95, 17, 106, 42],⟨areaIndex (1,3,9),true,(20749/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(20749/200000)⟩, ⟨areaIndex (1,7,9),true,(152653/1000000)⟩, ⟨areaIndex (1,3,7),true,(17831/125000)⟩,
   ⟨areaIndex (1,2,3),true,(102043/1000000)⟩, ⟨areaIndex (0,5,9),true,(909/8000)⟩, ⟨areaIndex (4,7,9),true,(154309/500000)⟩,
   ⟨areaIndex (3,4,5),true,(75559/250000)⟩, ⟨areaIndex (2,5,8),true,(61313/200000)⟩, ⟨areaIndex (2,4,9),true,(346013/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(332927/1000000)⟩, ⟨areaIndex (2,3,4),true,(316363/1000000)⟩, ⟨areaIndex (1,5,8),true,(61313/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 3,[18, 95, 116, 66, 73],⟨areaIndex (1,3,8),true,(183891/1000000)⟩⟩, .regular ⟨.polynomial 45,[109, 92, 108, 96, 31],⟨areaIndex (3,5,9),true,(50979/500000)⟩⟩,
   .regular ⟨.polynomial 4,[48, 8, 127, 20, 83],⟨areaIndex (1,4,5),true,(59973/500000)⟩⟩, .regular ⟨.polynomial 5,[21, 90, 116, 99, 78],⟨areaIndex (3,4,8),true,(102043/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[137, 10, 129, 120, 80],⟨areaIndex (0,3,5),true,(118131/1000000)⟩⟩, .regular ⟨.polynomial 46,[21, 92, 30, 118, 75],⟨areaIndex (0,4,8),true,(123211/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[119, 101, 17, 2, 37],⟨areaIndex (4,5,8),true,(7251/62500)⟩⟩, .regular ⟨.polynomial 47,[25, 44, 13, 34, 4, 135, 84],⟨areaIndex (0,4,7),true,(115971/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[26, 128, 104, 35, 8, 0, 83],⟨areaIndex (0,3,7),true,(24787/250000)⟩⟩, .regular ⟨.polynomial 49,[19, 46, 15, 139, 18, 0, 54],⟨areaIndex (0,4,7),true,(129953/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[123, 8, 97, 126, 27, 105, 83],⟨areaIndex (1,8,9),true,(229987/1000000)⟩⟩, .regular ⟨.polynomial 16,[119, 98, 106, 19, 18, 107, 83],⟨areaIndex (2,3,8),true,(66121/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(66121/500000)⟩, ⟨areaIndex (1,8,9),true,(229987/1000000)⟩, ⟨areaIndex (0,4,7),true,(129953/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(24787/250000)⟩, ⟨areaIndex (0,4,7),true,(115971/1000000)⟩, ⟨areaIndex (4,5,8),true,(7251/62500)⟩,
   ⟨areaIndex (0,4,8),true,(123211/1000000)⟩, ⟨areaIndex (0,3,5),true,(118131/1000000)⟩, ⟨areaIndex (3,4,8),true,(102043/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(59973/500000)⟩, ⟨areaIndex (3,5,9),true,(50979/500000)⟩, ⟨areaIndex (1,3,8),true,(183891/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 50,[108, 23, 29, 107, 12, 5, 90],⟨areaIndex (5,8,9),true,(120469/1000000)⟩⟩, .regular ⟨.polynomial 51,[10, 133, 138, 14, 146, 18, 98],⟨areaIndex (5,7,9),true,(95599/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[41, 5, 16],⟨areaIndex (0,1,3),true,(363589/1000000)⟩⟩, .regular ⟨.polynomial 17,[9, 40, 102],⟨areaIndex (0,4,9),true,(34359/100000)⟩⟩,
   .regular ⟨.polynomial 18,[91, 5, 103],⟨areaIndex (1,4,8),false,(285659/500000)⟩⟩, .regular ⟨.polynomial 19,[128, 18, 3],⟨areaIndex (1,5,9),true,(85313/250000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 122, 14],⟨areaIndex (2,3,4),true,(65457/200000)⟩⟩, .regular ⟨.polynomial 53,[121, 53, 5],⟨areaIndex (2,5,9),true,(324013/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 115, 13],⟨areaIndex (3,4,5),true,(311059/1000000)⟩⟩, .regular ⟨.polynomial 23,[17, 62, 110],⟨areaIndex (3,4,7),true,(297459/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[15, 109, 9],⟨areaIndex (4,5,9),true,(65897/200000)⟩⟩, .support 25 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [39, 6] ⟨areaIndex (0,1,4),true,(136803/1000000)⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(136803/1000000)⟩, ⟨areaIndex (4,5,9),true,(65897/200000)⟩, ⟨areaIndex (3,4,7),true,(297459/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(311059/1000000)⟩, ⟨areaIndex (2,5,9),true,(324013/1000000)⟩, ⟨areaIndex (2,3,4),true,(65457/200000)⟩,
   ⟨areaIndex (1,5,9),true,(85313/250000)⟩, ⟨areaIndex (1,4,8),false,(285659/500000)⟩, ⟨areaIndex (0,4,9),true,(34359/100000)⟩,
   ⟨areaIndex (0,1,3),true,(363589/1000000)⟩, ⟨areaIndex (5,7,9),true,(95599/1000000)⟩, ⟨areaIndex (5,8,9),true,(120469/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[3],⟨areaIndex (2,3,5),false,(688941/1000000)⟩⟩, .regular ⟨.polynomial 27,[34],⟨areaIndex (2,3,4),false,(667073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[59, 135, 52, 53, 40, 144, 46],⟨areaIndex (2,7,9),true,(136473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[110, 28, 147, 54, 154, 26, 118],⟨areaIndex (3,7,8),true,(103219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[110, 1, 148, 158, 23, 136, 26],⟨areaIndex (3,5,7),true,(147217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[111, 2, 149, 159, 154, 38, 6],⟨areaIndex (4,5,7),true,(156841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[112, 3, 150, 160, 66, 37, 17],⟨areaIndex (5,7,8),true,(26033/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[109, 9, 145, 33, 164, 26, 156],⟨areaIndex (0,5,7),true,(95613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[110, 28, 145, 31, 165, 27, 157],⟨areaIndex (0,5,8),true,(2521/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,9, false⟩,[16, 122, 142, 147, 50, 22],⟨areaIndex (1,7,9),true,(77521/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[17, 123, 143, 148, 152, 42, 54],⟨areaIndex (2,7,9),true,(72547/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[110, 122, 24, 148, 114, 9, 142],⟨areaIndex (2,3,8),false,(27597/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(27597/62500)⟩, ⟨areaIndex (2,7,9),true,(72547/500000)⟩, ⟨areaIndex (1,7,9),true,(77521/500000)⟩,
   ⟨areaIndex (0,5,8),true,(2521/25000)⟩, ⟨areaIndex (0,5,7),true,(95613/1000000)⟩, ⟨areaIndex (5,7,8),true,(26033/200000)⟩,
   ⟨areaIndex (4,5,7),true,(156841/1000000)⟩, ⟨areaIndex (3,5,7),true,(147217/1000000)⟩, ⟨areaIndex (3,7,8),true,(103219/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(136473/1000000)⟩, ⟨areaIndex (2,3,4),false,(667073/1000000)⟩, ⟨areaIndex (2,3,5),false,(688941/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[59, 5, 145, 147, 39, 144, 24],⟨areaIndex (2,3,7),true,(144657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[60, 6, 146, 148, 37, 35, 128],⟨areaIndex (3,7,9),true,(95971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 9, 140, 1, 173, 23, 171],⟨areaIndex (0,1,7),true,(64763/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[112, 32, 134, 35, 30, 29, 7],⟨areaIndex (0,7,8),true,(101783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[113, 33, 135, 36, 166, 24, 44],⟨areaIndex (0,8,9),true,(68253/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[114, 34, 136, 37, 59, 157],⟨areaIndex (1,3,8),true,(23063/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[115, 35, 137, 38, 119, 118],⟨areaIndex (1,5,8),false,(74953/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[116, 36, 138, 39, 43, 60, 25],⟨areaIndex (1,8,9),true,(121883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[117, 37, 139, 40, 151, 52, 24],⟨areaIndex (2,8,9),true,(173651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[118, 38, 140, 41, 7, 50, 31],⟨areaIndex (7,8,9),true,(129593/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[155, 18],⟨areaIndex (1,3,4),true,(703069/1000000)⟩⟩, .regular ⟨.polynomial 29,[156, 1],⟨areaIndex (1,4,9),true,(729443/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(729443/1000000)⟩, ⟨areaIndex (1,3,4),true,(703069/1000000)⟩, ⟨areaIndex (7,8,9),true,(129593/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(173651/1000000)⟩, ⟨areaIndex (1,8,9),true,(121883/500000)⟩, ⟨areaIndex (1,5,8),false,(74953/100000)⟩,
   ⟨areaIndex (1,3,8),true,(23063/125000)⟩, ⟨areaIndex (0,8,9),true,(68253/500000)⟩, ⟨areaIndex (0,7,8),true,(101783/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(64763/500000)⟩, ⟨areaIndex (3,7,9),true,(95971/1000000)⟩, ⟨areaIndex (2,3,7),true,(144657/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 30,[9, 8, 157],⟨areaIndex (0,1,8),true,(324309/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 169, 15],⟨areaIndex (0,1,9),true,(11799/31250)⟩⟩,
   .regular ⟨.polynomial 33,[44, 9, 137],⟨areaIndex (0,4,9),true,(352717/1000000)⟩⟩, .regular ⟨.polynomial 1,[126, 7, 138],⟨areaIndex (1,4,8),false,(557539/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[163, 161, 21],⟨areaIndex (1,5,8),true,(63233/200000)⟩⟩, .regular ⟨.polynomial 36,[158, 155, 23],⟨areaIndex (2,4,5),true,(342841/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[158, 9, 141],⟨areaIndex (2,4,9),true,(359651/1000000)⟩⟩, .regular ⟨.polynomial 38,[157, 154, 24],⟨areaIndex (2,5,8),true,(63233/200000)⟩⟩,
   .regular ⟨.polynomial 39,[145, 143, 10],⟨areaIndex (4,7,9),true,(315593/1000000)⟩⟩, .regular ⟨.polynomial 40,[190, 6, 7, 182, 142],⟨areaIndex (0,5,9),true,(60059/500000)⟩⟩,
   .regular ⟨.polynomial 41,[177, 58, 176, 11, 133],⟨areaIndex (1,2,3),true,(52739/500000)⟩⟩, .regular ⟨.polynomial 42,[12, 168, 17, 173, 7],⟨areaIndex (1,3,7),true,(148051/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(148051/1000000)⟩, ⟨areaIndex (1,2,3),true,(52739/500000)⟩, ⟨areaIndex (0,5,9),true,(60059/500000)⟩,
   ⟨areaIndex (4,7,9),true,(315593/1000000)⟩, ⟨areaIndex (2,5,8),true,(63233/200000)⟩, ⟨areaIndex (2,4,9),true,(359651/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(342841/1000000)⟩, ⟨areaIndex (1,5,8),true,(63233/200000)⟩, ⟨areaIndex (1,4,8),false,(557539/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(352717/1000000)⟩, ⟨areaIndex (0,1,9),true,(11799/31250)⟩, ⟨areaIndex (0,1,8),true,(324309/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 43,[174, 16, 12, 169, 8],⟨areaIndex (1,7,9),true,(32467/200000)⟩⟩, .regular ⟨.polynomial 44,[2, 157, 14, 168, 35],⟨areaIndex (1,3,9),true,(112723/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[15, 157, 178, 58, 135],⟨areaIndex (1,3,8),true,(23079/125000)⟩⟩, .regular ⟨.polynomial 45,[171, 154, 170, 158, 27],⟨areaIndex (3,5,9),true,(53599/500000)⟩⟩,
   .regular ⟨.polynomial 54,[40, 41, 189, 16, 144],⟨areaIndex (1,4,5),true,(128289/1000000)⟩⟩, .regular ⟨.polynomial 5,[18, 152, 178, 161, 140],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 6,[199, 45, 191, 182, 142],⟨areaIndex (0,3,5),true,(59791/500000)⟩⟩, .regular ⟨.polynomial 46,[18, 154, 26, 180, 137],⟨areaIndex (0,4,8),true,(65331/500000)⟩⟩,
   .regular ⟨.polynomial 55,[181, 55, 15, 155, 138],⟨areaIndex (4,5,8),true,(60323/500000)⟩⟩, .regular ⟨.polynomial 56,[19, 160, 28, 7, 139],⟨areaIndex (0,3,9),true,(96689/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 190, 166, 31, 8, 60, 145],⟨areaIndex (0,3,7),true,(51481/500000)⟩⟩, .regular ⟨.polynomial 49,[52, 39, 50, 201, 17, 0, 46],⟨areaIndex (0,4,7),true,(17331/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(17331/125000)⟩, ⟨areaIndex (0,3,7),true,(51481/500000)⟩, ⟨areaIndex (0,3,9),true,(96689/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(60323/500000)⟩, ⟨areaIndex (0,4,8),true,(65331/500000)⟩, ⟨areaIndex (0,3,5),true,(59791/500000)⟩,
   ⟨areaIndex (3,4,8),true,(51063/500000)⟩, ⟨areaIndex (1,4,5),true,(128289/1000000)⟩, ⟨areaIndex (3,5,9),true,(53599/500000)⟩,
   ⟨areaIndex (1,3,8),true,(23079/125000)⟩, ⟨areaIndex (1,3,9),true,(112723/1000000)⟩, ⟨areaIndex (1,7,9),true,(32467/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 16,[180, 159, 167, 17, 16, 168, 144],⟨areaIndex (2,3,8),true,(67559/500000)⟩⟩, .regular ⟨.polynomial 50,[169, 20, 25, 168, 11, 4, 151],⟨areaIndex (5,8,9),true,(123941/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 194, 199, 13, 207, 17, 159],⟨areaIndex (5,7,9),true,(99711/1000000)⟩⟩, .regular ⟨.polynomial 52,[36, 4, 15],⟨areaIndex (0,1,3),true,(380539/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 35, 163],⟨areaIndex (0,4,9),true,(45021/125000)⟩⟩, .regular ⟨.polynomial 19,[188, 16, 2],⟨areaIndex (1,5,9),true,(177523/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 182, 12],⟨areaIndex (2,3,4),true,(82561/250000)⟩⟩, .regular ⟨.polynomial 53,[181, 44, 4],⟨areaIndex (2,5,9),true,(67561/200000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 175, 11],⟨areaIndex (3,4,5),true,(78943/250000)⟩⟩, .regular ⟨.polynomial 24,[12, 168, 7],⟨areaIndex (4,5,9),true,(337587/1000000)⟩⟩,
   .support 25 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [33, 30] ⟨areaIndex (0,1,4),true,(147559/1000000)⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (2,3,5),false,(171057/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(171057/250000)⟩, ⟨areaIndex (0,1,4),true,(147559/1000000)⟩, ⟨areaIndex (4,5,9),true,(337587/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(78943/250000)⟩, ⟨areaIndex (2,5,9),true,(67561/200000)⟩, ⟨areaIndex (2,3,4),true,(82561/250000)⟩,
   ⟨areaIndex (1,5,9),true,(177523/500000)⟩, ⟨areaIndex (0,4,9),true,(45021/125000)⟩, ⟨areaIndex (0,1,3),true,(380539/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(99711/1000000)⟩, ⟨areaIndex (5,8,9),true,(123941/1000000)⟩, ⟨areaIndex (2,3,8),true,(67559/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[30],⟨areaIndex (2,3,4),false,(657159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[168, 24, 205, 46, 212, 22, 176],⟨areaIndex (3,7,8),true,(103303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[168, 51, 206, 216, 19, 194, 22],⟨areaIndex (3,5,7),true,(151163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[169, 52, 207, 217, 212, 33, 5],⟨areaIndex (4,5,7),true,(19907/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[170, 53, 208, 218, 55, 32, 14],⟨areaIndex (5,7,8),true,(13279/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[37, 178, 198, 203, 30, 10, 16],⟨areaIndex (2,3,7),true,(73957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[38, 179, 199, 204, 208, 35, 45],⟨areaIndex (2,7,9),true,(150931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[166, 34, 30, 205, 224, 216, 33],⟨areaIndex (0,5,7),true,(4791/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[167, 179, 48, 205, 225, 217, 34],⟨areaIndex (0,5,8),true,(5073/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[168, 180, 49, 206, 172, 8, 200],⟨areaIndex (2,3,8),false,(87687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[51, 5, 203, 205, 32, 30, 185],⟨areaIndex (3,7,9),true,(19651/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 8, 197, 5, 230, 19, 228],⟨areaIndex (0,1,7),true,(66041/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(66041/500000)⟩, ⟨areaIndex (3,7,9),true,(19651/200000)⟩, ⟨areaIndex (2,3,8),false,(87687/200000)⟩,
   ⟨areaIndex (0,5,8),true,(5073/50000)⟩, ⟨areaIndex (0,5,7),true,(4791/50000)⟩, ⟨areaIndex (2,7,9),true,(150931/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(73957/500000)⟩, ⟨areaIndex (5,7,8),true,(13279/100000)⟩, ⟨areaIndex (4,5,7),true,(19907/125000)⟩,
   ⟨areaIndex (3,5,7),true,(151163/1000000)⟩, ⟨areaIndex (3,7,8),true,(103303/1000000)⟩, ⟨areaIndex (2,3,4),false,(657159/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[169, 27, 191, 30, 25, 24, 4],⟨areaIndex (0,7,8),true,(20823/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[170, 28, 192, 31, 27, 20, 39],⟨areaIndex (0,8,9),true,(142741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[171, 29, 193, 32, 51, 214],⟨areaIndex (1,3,8),true,(184691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[172, 30, 194, 33, 176, 175],⟨areaIndex (1,5,8),false,(74939/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[173, 31, 195, 34, 38, 52, 22],⟨areaIndex (1,8,9),true,(2533/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[174, 32, 196, 35, 208, 46, 21],⟨areaIndex (2,8,9),true,(44567/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[175, 33, 197, 36, 7, 45, 27],⟨areaIndex (7,8,9),true,(133117/1000000)⟩⟩, .regular ⟨.polynomial 28,[212, 17],⟨areaIndex (1,3,4),true,(703153/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[213, 1],⟨areaIndex (1,4,9),true,(732967/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 8, 214],⟨areaIndex (0,1,8),true,(329197/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 226, 45],⟨areaIndex (0,1,9),true,(387417/1000000)⟩⟩, .regular ⟨.polynomial 33,[39, 9, 194],⟨areaIndex (0,4,9),true,(366403/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(366403/1000000)⟩, ⟨areaIndex (0,1,9),true,(387417/1000000)⟩, ⟨areaIndex (0,1,8),true,(329197/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(732967/1000000)⟩, ⟨areaIndex (1,3,4),true,(703153/1000000)⟩, ⟨areaIndex (7,8,9),true,(133117/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(44567/250000)⟩, ⟨areaIndex (1,8,9),true,(2533/10000)⟩, ⟨areaIndex (1,5,8),false,(74939/100000)⟩,
   ⟨areaIndex (1,3,8),true,(184691/1000000)⟩, ⟨areaIndex (0,8,9),true,(142741/1000000)⟩, ⟨areaIndex (0,7,8),true,(20823/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 1,[183, 7, 195],⟨areaIndex (1,4,8),false,(109601/200000)⟩⟩, .regular ⟨.polynomial 34,[220, 218, 20],⟨areaIndex (1,5,8),true,(31879/100000)⟩⟩,
   .regular ⟨.polynomial 36,[215, 212, 22],⟨areaIndex (2,4,5),true,(43157/125000)⟩⟩, .regular ⟨.polynomial 37,[215, 9, 198],⟨areaIndex (2,4,9),true,(91067/250000)⟩⟩,
   .regular ⟨.polynomial 38,[214, 211, 23],⟨areaIndex (2,5,8),true,(31879/100000)⟩⟩, .regular ⟨.polynomial 39,[202, 200, 10],⟨areaIndex (4,7,9),true,(319117/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[247, 6, 7, 239, 199],⟨areaIndex (0,5,9),true,(123989/1000000)⟩⟩, .regular ⟨.polynomial 41,[234, 53, 233, 11, 190],⟨areaIndex (1,2,3),true,(1692/15625)⟩⟩,
   .regular ⟨.polynomial 42,[12, 225, 17, 230, 7],⟨areaIndex (1,3,7),true,(9417/62500)⟩⟩, .regular ⟨.polynomial 43,[231, 16, 12, 226, 8],⟨areaIndex (1,7,9),true,(1339/8000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 214, 14, 225, 33],⟨areaIndex (1,3,9),true,(114833/1000000)⟩⟩, .regular ⟨.polynomial 3,[15, 214, 235, 53, 192],⟨areaIndex (1,3,8),true,(2886/15625)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(2886/15625)⟩, ⟨areaIndex (1,3,9),true,(114833/1000000)⟩, ⟨areaIndex (1,7,9),true,(1339/8000)⟩,
   ⟨areaIndex (1,3,7),true,(9417/62500)⟩, ⟨areaIndex (1,2,3),true,(1692/15625)⟩, ⟨areaIndex (0,5,9),true,(123989/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(319117/1000000)⟩, ⟨areaIndex (2,5,8),true,(31879/100000)⟩, ⟨areaIndex (2,4,9),true,(91067/250000)⟩,
   ⟨areaIndex (2,4,5),true,(43157/125000)⟩, ⟨areaIndex (1,5,8),true,(31879/100000)⟩, ⟨areaIndex (1,4,8),false,(109601/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 45,[228, 211, 227, 215, 26],⟨areaIndex (3,5,9),true,(2699/25000)⟩⟩, .regular ⟨.polynomial 54,[38, 39, 246, 16, 201],⟨areaIndex (1,4,5),true,(134047/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[18, 209, 235, 218, 197],⟨areaIndex (3,4,8),true,(20427/200000)⟩⟩, .regular ⟨.polynomial 6,[256, 42, 248, 239, 199],⟨areaIndex (0,3,5),true,(120357/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[18, 211, 26, 237, 194],⟨areaIndex (0,4,8),true,(134863/1000000)⟩⟩, .regular ⟨.polynomial 55,[238, 51, 15, 212, 195],⟨areaIndex (4,5,8),true,(15371/125000)⟩⟩,
   .regular ⟨.polynomial 56,[19, 217, 28, 7, 196],⟨areaIndex (0,3,9),true,(20073/200000)⟩⟩, .regular ⟨.polynomial 48,[23, 247, 223, 31, 8, 55, 202],⟨areaIndex (0,3,7),true,(5233/50000)⟩⟩,
   .regular ⟨.polynomial 49,[49, 36, 47, 258, 17, 0, 44],⟨areaIndex (0,4,7),true,(141977/1000000)⟩⟩, .regular ⟨.polynomial 16,[237, 216, 224, 17, 16, 225, 201],⟨areaIndex (2,3,8),true,(27203/200000)⟩⟩,
   .regular ⟨.polynomial 50,[226, 20, 25, 225, 11, 4, 208],⟨areaIndex (5,8,9),true,(125163/1000000)⟩⟩, .regular ⟨.polynomial 51,[9, 251, 256, 13, 264, 17, 216],⟨areaIndex (5,7,9),true,(102067/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(102067/1000000)⟩, ⟨areaIndex (5,8,9),true,(125163/1000000)⟩, ⟨areaIndex (2,3,8),true,(27203/200000)⟩,
   ⟨areaIndex (0,4,7),true,(141977/1000000)⟩, ⟨areaIndex (0,3,7),true,(5233/50000)⟩, ⟨areaIndex (0,3,9),true,(20073/200000)⟩,
   ⟨areaIndex (4,5,8),true,(15371/125000)⟩, ⟨areaIndex (0,4,8),true,(134863/1000000)⟩, ⟨areaIndex (0,3,5),true,(120357/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(20427/200000)⟩, ⟨areaIndex (1,4,5),true,(134047/1000000)⟩, ⟨areaIndex (3,5,9),true,(2699/25000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 52,[36, 4, 15],⟨areaIndex (0,1,3),true,(193707/500000)⟩⟩, .regular ⟨.polynomial 17,[8, 35, 220],⟨areaIndex (0,4,9),true,(92651/250000)⟩⟩,
   .regular ⟨.polynomial 19,[245, 16, 2],⟨areaIndex (1,5,9),true,(181221/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 239, 12],⟨areaIndex (2,3,4),true,(6623/20000)⟩⟩,
   .regular ⟨.polynomial 53,[238, 45, 4],⟨areaIndex (2,5,9),true,(172999/500000)⟩⟩, .regular ⟨.polynomial 22,[14, 232, 11],⟨areaIndex (3,4,5),true,(318103/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 225, 7],⟨areaIndex (4,5,9),true,(341131/1000000)⟩⟩, .support 25 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [33, 30] ⟨areaIndex (0,1,4),true,(152851/1000000)⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (2,3,5),false,(681897/1000000)⟩⟩, .regular ⟨.polynomial 27,[30],⟨areaIndex (2,3,4),false,(81843/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[225, 24, 262, 46, 269, 22, 233],⟨areaIndex (3,7,8),true,(103311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[225, 52, 263, 273, 19, 251, 22],⟨areaIndex (3,5,7),true,(15193/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(15193/100000)⟩, ⟨areaIndex (3,7,8),true,(103311/1000000)⟩, ⟨areaIndex (2,3,4),false,(81843/125000)⟩,
   ⟨areaIndex (2,3,5),false,(681897/1000000)⟩, ⟨areaIndex (0,1,4),true,(152851/1000000)⟩, ⟨areaIndex (4,5,9),true,(341131/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(318103/1000000)⟩, ⟨areaIndex (2,5,9),true,(172999/500000)⟩, ⟨areaIndex (2,3,4),true,(6623/20000)⟩,
   ⟨areaIndex (1,5,9),true,(181221/500000)⟩, ⟨areaIndex (0,4,9),true,(92651/250000)⟩, ⟨areaIndex (0,1,3),true,(193707/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[226, 53, 264, 274, 269, 33, 5],⟨areaIndex (4,5,7),true,(80027/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[227, 54, 265, 275, 52, 32, 14],⟨areaIndex (5,7,8),true,(133759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[37, 235, 255, 260, 30, 10, 16],⟨areaIndex (2,3,7),true,(75407/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[38, 236, 256, 261, 265, 35, 45],⟨areaIndex (2,7,9),true,(76753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[223, 34, 30, 262, 281, 273, 33],⟨areaIndex (0,5,7),true,(48111/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[224, 236, 48, 262, 282, 274, 34],⟨areaIndex (0,5,8),true,(102667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[225, 237, 49, 263, 229, 8, 257],⟨areaIndex (2,3,8),false,(218679/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[51, 5, 260, 262, 32, 30, 242],⟨areaIndex (3,7,9),true,(98753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 8, 254, 5, 287, 19, 285],⟨areaIndex (0,1,7),true,(133153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[226, 27, 248, 30, 25, 24, 4],⟨areaIndex (0,7,8),true,(26321/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[227, 28, 249, 31, 27, 20, 39],⟨areaIndex (0,8,9),true,(18441/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[228, 29, 250, 32, 51, 271],⟨areaIndex (1,3,8),true,(184711/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(184711/1000000)⟩, ⟨areaIndex (0,8,9),true,(18441/125000)⟩, ⟨areaIndex (0,7,8),true,(26321/250000)⟩,
   ⟨areaIndex (0,1,7),true,(133153/1000000)⟩, ⟨areaIndex (3,7,9),true,(98753/1000000)⟩, ⟨areaIndex (2,3,8),false,(218679/500000)⟩,
   ⟨areaIndex (0,5,8),true,(102667/1000000)⟩, ⟨areaIndex (0,5,7),true,(48111/500000)⟩, ⟨areaIndex (2,7,9),true,(76753/500000)⟩,
   ⟨areaIndex (2,3,7),true,(75407/500000)⟩, ⟨areaIndex (5,7,8),true,(133759/1000000)⟩, ⟨areaIndex (4,5,7),true,(80027/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[229, 30, 251, 33, 233, 232],⟨areaIndex (1,5,8),false,(374687/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[230, 31, 252, 34, 38, 52, 22],⟨areaIndex (1,8,9),true,(64141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[231, 32, 253, 35, 265, 46, 21],⟨areaIndex (2,8,9),true,(180439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[232, 33, 254, 36, 7, 45, 27],⟨areaIndex (7,8,9),true,(67211/500000)⟩⟩,
   .regular ⟨.polynomial 28,[269, 17],⟨areaIndex (1,3,4),true,(703161/1000000)⟩⟩, .regular ⟨.polynomial 29,[270, 1],⟨areaIndex (1,4,9),true,(11473/15625)⟩⟩,
   .regular ⟨.polynomial 30,[9, 8, 271],⟨areaIndex (0,1,8),true,(331437/1000000)⟩⟩, .regular ⟨.polynomial 31,[10, 283, 45],⟨areaIndex (0,1,9),true,(49191/125000)⟩⟩,
   .regular ⟨.polynomial 33,[39, 9, 251],⟨areaIndex (0,4,9),true,(375391/1000000)⟩⟩, .regular ⟨.polynomial 1,[240, 7, 252],⟨areaIndex (1,4,8),false,(544741/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[277, 275, 20],⟨areaIndex (1,5,8),true,(319759/1000000)⟩⟩, .regular ⟨.polynomial 36,[272, 269, 22],⟨areaIndex (2,4,5),true,(173027/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(173027/500000)⟩, ⟨areaIndex (1,5,8),true,(319759/1000000)⟩, ⟨areaIndex (1,4,8),false,(544741/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(375391/1000000)⟩, ⟨areaIndex (0,1,9),true,(49191/125000)⟩, ⟨areaIndex (0,1,8),true,(331437/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(11473/15625)⟩, ⟨areaIndex (1,3,4),true,(703161/1000000)⟩, ⟨areaIndex (7,8,9),true,(67211/500000)⟩,
   ⟨areaIndex (2,8,9),true,(180439/1000000)⟩, ⟨areaIndex (1,8,9),true,(64141/250000)⟩, ⟨areaIndex (1,5,8),false,(374687/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 37,[272, 9, 255],⟨areaIndex (2,4,9),true,(366439/1000000)⟩⟩, .regular ⟨.polynomial 38,[271, 268, 23],⟨areaIndex (2,5,8),true,(319759/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[259, 257, 10],⟨areaIndex (4,7,9),true,(160211/500000)⟩⟩, .regular ⟨.polynomial 40,[304, 6, 7, 296, 256],⟨areaIndex (0,5,9),true,(126473/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[291, 53, 290, 11, 247],⟨areaIndex (1,2,3),true,(108947/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 282, 17, 287, 7],⟨areaIndex (1,3,7),true,(7579/50000)⟩⟩,
   .regular ⟨.polynomial 43,[288, 16, 12, 283, 8],⟨areaIndex (1,7,9),true,(84579/500000)⟩⟩, .regular ⟨.polynomial 44,[2, 271, 14, 282, 33],⟨areaIndex (1,3,9),true,(14419/125000)⟩⟩,
   .regular ⟨.polynomial 3,[15, 271, 292, 53, 249],⟨areaIndex (1,3,8),true,(23089/125000)⟩⟩, .regular ⟨.polynomial 45,[285, 268, 284, 272, 26],⟨areaIndex (3,5,9),true,(54113/500000)⟩⟩,
   .regular ⟨.polynomial 54,[38, 39, 303, 16, 258],⟨areaIndex (1,4,5),true,(13683/100000)⟩⟩, .regular ⟨.polynomial 5,[18, 266, 292, 275, 254],⟨areaIndex (3,4,8),true,(12767/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(12767/125000)⟩, ⟨areaIndex (1,4,5),true,(13683/100000)⟩, ⟨areaIndex (3,5,9),true,(54113/500000)⟩,
   ⟨areaIndex (1,3,8),true,(23089/125000)⟩, ⟨areaIndex (1,3,9),true,(14419/125000)⟩, ⟨areaIndex (1,7,9),true,(84579/500000)⟩,
   ⟨areaIndex (1,3,7),true,(7579/50000)⟩, ⟨areaIndex (1,2,3),true,(108947/1000000)⟩, ⟨areaIndex (0,5,9),true,(126473/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(160211/500000)⟩, ⟨areaIndex (2,5,8),true,(319759/1000000)⟩, ⟨areaIndex (2,4,9),true,(366439/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 6,[313, 42, 305, 296, 256],⟨areaIndex (0,3,5),true,(6037/50000)⟩⟩, .regular ⟨.polynomial 46,[18, 268, 26, 294, 251],⟨areaIndex (0,4,8),true,(137819/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[295, 51, 15, 269, 252],⟨areaIndex (4,5,8),true,(123793/1000000)⟩⟩, .regular ⟨.polynomial 56,[19, 274, 28, 7, 253],⟨areaIndex (0,3,9),true,(25663/250000)⟩⟩,
   .regular ⟨.polynomial 48,[23, 304, 280, 31, 8, 55, 259],⟨areaIndex (0,3,7),true,(52641/500000)⟩⟩, .regular ⟨.polynomial 49,[49, 36, 47, 315, 17, 0, 44],⟨areaIndex (0,4,7),true,(143541/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[294, 273, 281, 17, 16, 282, 258],⟨areaIndex (2,3,8),true,(136403/1000000)⟩⟩, .regular ⟨.polynomial 50,[283, 20, 25, 282, 11, 4, 265],⟨areaIndex (5,8,9),true,(125577/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 308, 313, 13, 321, 17, 273],⟨areaIndex (5,7,9),true,(103033/1000000)⟩⟩, .regular ⟨.polynomial 52,[36, 4, 15],⟨areaIndex (0,1,3),true,(78003/200000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 35, 277],⟨areaIndex (0,4,9),true,(378347/1000000)⟩⟩, .regular ⟨.polynomial 19,[302, 16, 2],⟨areaIndex (1,5,9),true,(365191/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(365191/1000000)⟩, ⟨areaIndex (0,4,9),true,(378347/1000000)⟩, ⟨areaIndex (0,1,3),true,(78003/200000)⟩,
   ⟨areaIndex (5,7,9),true,(103033/1000000)⟩, ⟨areaIndex (5,8,9),true,(125577/1000000)⟩, ⟨areaIndex (2,3,8),true,(136403/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(143541/1000000)⟩, ⟨areaIndex (0,3,7),true,(52641/500000)⟩, ⟨areaIndex (0,3,9),true,(25663/250000)⟩,
   ⟨areaIndex (4,5,8),true,(123793/1000000)⟩, ⟨areaIndex (0,4,8),true,(137819/1000000)⟩, ⟨areaIndex (0,3,5),true,(6037/50000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 20,[5, 296, 12],⟨areaIndex (2,3,4),true,(331539/1000000)⟩⟩, .regular ⟨.polynomial 53,[295, 45, 4],⟨areaIndex (2,5,9),true,(349539/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 289, 11],⟨areaIndex (3,4,5),true,(318929/1000000)⟩⟩, .regular ⟨.polynomial 24,[12, 282, 7],⟨areaIndex (4,5,9),true,(34237/100000)⟩⟩,
   .support 25 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [33, 30] ⟨areaIndex (0,1,4),true,(38737/250000)⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (2,3,5),false,(681071/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[30],⟨areaIndex (2,3,4),false,(326973/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[282, 24, 319, 46, 326, 22, 290],⟨areaIndex (3,7,8),true,(6457/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[282, 52, 320, 330, 19, 308, 22],⟨areaIndex (3,5,7),true,(19029/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[283, 53, 321, 331, 326, 33, 5],⟨areaIndex (4,5,7),true,(160327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[284, 54, 322, 332, 52, 32, 14],⟨areaIndex (5,7,8),true,(33707/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[37, 292, 312, 317, 30, 10, 16],⟨areaIndex (2,3,7),true,(37909/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(37909/250000)⟩, ⟨areaIndex (5,7,8),true,(33707/250000)⟩, ⟨areaIndex (4,5,7),true,(160327/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(19029/125000)⟩, ⟨areaIndex (3,7,8),true,(6457/62500)⟩, ⟨areaIndex (2,3,4),false,(326973/500000)⟩,
   ⟨areaIndex (2,3,5),false,(681071/1000000)⟩, ⟨areaIndex (0,1,4),true,(38737/250000)⟩, ⟨areaIndex (4,5,9),true,(34237/100000)⟩,
   ⟨areaIndex (3,4,5),true,(318929/1000000)⟩, ⟨areaIndex (2,5,9),true,(349539/1000000)⟩, ⟨areaIndex (2,3,4),true,(331539/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[38, 293, 313, 318, 322, 35, 45],⟨areaIndex (2,7,9),true,(15461/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[280, 34, 30, 319, 338, 330, 33],⟨areaIndex (0,5,7),true,(603/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[281, 293, 48, 319, 339, 331, 34],⟨areaIndex (0,5,8),true,(51721/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[282, 294, 49, 320, 286, 8, 314],⟨areaIndex (2,3,8),false,(218493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[51, 5, 317, 319, 32, 30, 299],⟨areaIndex (3,7,9),true,(98911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 8, 311, 5, 344, 19, 342],⟨areaIndex (0,1,7),true,(133557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[283, 27, 305, 30, 25, 24, 4],⟨areaIndex (0,7,8),true,(105839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[284, 28, 306, 31, 27, 20, 39],⟨areaIndex (0,8,9),true,(75359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,3, false⟩,[285, 29, 307, 32, 51, 328],⟨areaIndex (1,3,8),true,(184713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[286, 30, 308, 33, 290, 289],⟨areaIndex (1,5,8),false,(749373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[287, 31, 309, 34, 38, 52, 22],⟨areaIndex (1,8,9),true,(128799/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[288, 32, 310, 35, 322, 46, 21],⟨areaIndex (2,8,9),true,(36281/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(36281/200000)⟩, ⟨areaIndex (1,8,9),true,(128799/500000)⟩, ⟨areaIndex (1,5,8),false,(749373/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(184713/1000000)⟩, ⟨areaIndex (0,8,9),true,(75359/500000)⟩, ⟨areaIndex (0,7,8),true,(105839/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(133557/1000000)⟩, ⟨areaIndex (3,7,9),true,(98911/1000000)⟩, ⟨areaIndex (2,3,8),false,(218493/500000)⟩,
   ⟨areaIndex (0,5,8),true,(51721/500000)⟩, ⟨areaIndex (0,5,7),true,(603/6250)⟩, ⟨areaIndex (2,7,9),true,(15461/100000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[289, 33, 311, 36, 7, 45, 27],⟨areaIndex (7,8,9),true,(16863/125000)⟩⟩, .regular ⟨.polynomial 28,[326, 17],⟨areaIndex (1,3,4),true,(351581/500000)⟩⟩,
   .regular ⟨.polynomial 29,[327, 1],⟨areaIndex (1,4,9),true,(367377/500000)⟩⟩, .regular ⟨.polynomial 30,[9, 8, 328],⟨areaIndex (0,1,8),true,(83099/250000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 340, 45],⟨areaIndex (0,1,9),true,(79143/200000)⟩⟩, .regular ⟨.polynomial 33,[39, 9, 308],⟨areaIndex (0,4,9),true,(381537/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[297, 7, 309],⟨areaIndex (1,4,8),false,(543707/1000000)⟩⟩, .regular ⟨.polynomial 34,[334, 332, 20],⟨areaIndex (1,5,8),true,(80207/250000)⟩⟩,
   .regular ⟨.polynomial 36,[329, 326, 22],⟨areaIndex (2,4,5),true,(346327/1000000)⟩⟩, .regular ⟨.polynomial 37,[329, 9, 312],⟨areaIndex (2,4,9),true,(73481/200000)⟩⟩,
   .regular ⟨.polynomial 38,[328, 325, 23],⟨areaIndex (2,5,8),true,(80207/250000)⟩⟩, .regular ⟨.polynomial 39,[316, 314, 10],⟨areaIndex (4,7,9),true,(40113/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(40113/125000)⟩, ⟨areaIndex (2,5,8),true,(80207/250000)⟩, ⟨areaIndex (2,4,9),true,(73481/200000)⟩,
   ⟨areaIndex (2,4,5),true,(346327/1000000)⟩, ⟨areaIndex (1,5,8),true,(80207/250000)⟩, ⟨areaIndex (1,4,8),false,(543707/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(381537/1000000)⟩, ⟨areaIndex (0,1,9),true,(79143/200000)⟩, ⟨areaIndex (0,1,8),true,(83099/250000)⟩,
   ⟨areaIndex (1,4,9),true,(367377/500000)⟩, ⟨areaIndex (1,3,4),true,(351581/500000)⟩, ⟨areaIndex (7,8,9),true,(16863/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 40,[361, 6, 7, 353, 313],⟨areaIndex (0,5,9),true,(127843/1000000)⟩⟩, .regular ⟨.polynomial 41,[348, 53, 347, 11, 304],⟨areaIndex (1,2,3),true,(109109/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 339, 17, 344, 7],⟨areaIndex (1,3,7),true,(151869/1000000)⟩⟩, .regular ⟨.polynomial 43,[345, 16, 12, 340, 8],⟨areaIndex (1,7,9),true,(169739/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 328, 14, 339, 33],⟨areaIndex (1,3,9),true,(23103/200000)⟩⟩, .regular ⟨.polynomial 45,[341, 324, 340, 328, 25],⟨areaIndex (3,5,9),true,(54159/500000)⟩⟩,
   .regular ⟨.polynomial 54,[37, 38, 359, 15, 314],⟨areaIndex (1,4,5),true,(17239/125000)⟩⟩, .regular ⟨.polynomial 6,[368, 40, 360, 351, 311],⟨areaIndex (0,3,5),true,(30219/250000)⟩⟩,
   .regular ⟨.polynomial 46,[16, 323, 24, 349, 306],⟨areaIndex (0,4,8),true,(69847/500000)⟩⟩, .regular ⟨.polynomial 55,[350, 49, 13, 324, 307],⟨areaIndex (4,5,8),true,(24841/200000)⟩⟩,
   .regular ⟨.polynomial 56,[17, 329, 26, 5, 308],⟨areaIndex (0,3,9),true,(103793/1000000)⟩⟩, .regular ⟨.polynomial 48,[21, 359, 335, 29, 6, 53, 314],⟨areaIndex (0,3,7),true,(6597/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(6597/62500)⟩, ⟨areaIndex (0,3,9),true,(103793/1000000)⟩, ⟨areaIndex (4,5,8),true,(24841/200000)⟩,
   ⟨areaIndex (0,4,8),true,(69847/500000)⟩, ⟨areaIndex (0,3,5),true,(30219/250000)⟩, ⟨areaIndex (1,4,5),true,(17239/125000)⟩,
   ⟨areaIndex (3,5,9),true,(54159/500000)⟩, ⟨areaIndex (1,3,9),true,(23103/200000)⟩, ⟨areaIndex (1,7,9),true,(169739/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(151869/1000000)⟩, ⟨areaIndex (1,2,3),true,(109109/1000000)⟩, ⟨areaIndex (0,5,9),true,(127843/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 49,[47, 34, 45, 370, 15, 0, 42],⟨areaIndex (0,4,7),true,(36047/250000)⟩⟩, .regular ⟨.polynomial 16,[349, 328, 336, 15, 14, 337, 313],⟨areaIndex (2,3,8),true,(27331/200000)⟩⟩,
   .regular ⟨.polynomial 50,[338, 18, 23, 337, 9, 4, 320],⟨areaIndex (5,8,9),true,(62907/500000)⟩⟩, .regular ⟨.polynomial 51,[8, 363, 368, 11, 376, 15, 328],⟨areaIndex (5,7,9),true,(20677/200000)⟩⟩,
   .regular ⟨.polynomial 52,[34, 4, 13],⟨areaIndex (0,1,3),true,(195489/500000)⟩⟩, .regular ⟨.polynomial 17,[8, 33, 332],⟨areaIndex (0,4,9),true,(95853/250000)⟩⟩,
   .regular ⟨.polynomial 19,[357, 14, 2],⟨areaIndex (1,5,9),true,(91531/250000)⟩⟩, .regular ⟨.polynomial 20,[5, 351, 67],⟨areaIndex (2,3,4),true,(331791/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[350, 43, 4],⟨areaIndex (2,5,9),true,(70199/200000)⟩⟩, .regular ⟨.polynomial 22,[69, 344, 11],⟨areaIndex (3,4,5),true,(319341/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[12, 337, 7],⟨areaIndex (4,5,9),true,(343019/1000000)⟩⟩, .support 25 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [31, 28] ⟨areaIndex (0,1,4),true,(155733/1000000)⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(155733/1000000)⟩, ⟨areaIndex (4,5,9),true,(343019/1000000)⟩, ⟨areaIndex (3,4,5),true,(319341/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(70199/200000)⟩, ⟨areaIndex (2,3,4),true,(331791/1000000)⟩, ⟨areaIndex (1,5,9),true,(91531/250000)⟩,
   ⟨areaIndex (0,4,9),true,(95853/250000)⟩, ⟨areaIndex (0,1,3),true,(195489/500000)⟩, ⟨areaIndex (5,7,9),true,(20677/200000)⟩,
   ⟨areaIndex (5,8,9),true,(62907/500000)⟩, ⟨areaIndex (2,3,8),true,(27331/200000)⟩, ⟨areaIndex (0,4,7),true,(36047/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 26,[2],⟨areaIndex (2,3,5),false,(680659/1000000)⟩⟩, .regular ⟨.polynomial 27,[28],⟨areaIndex (2,3,4),false,(653673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[336, 49, 374, 384, 18, 362, 20],⟨areaIndex (3,5,7),true,(76171/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[337, 50, 375, 385, 380, 30, 4],⟨areaIndex (4,5,7),true,(160451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[338, 51, 376, 386, 49, 29, 13],⟨areaIndex (5,7,8),true,(13557/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[34, 346, 366, 371, 27, 9, 15],⟨areaIndex (2,3,7),true,(15191/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[35, 347, 367, 372, 376, 32, 42],⟨areaIndex (2,7,9),true,(155057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[334, 31, 27, 373, 392, 384, 30],⟨areaIndex (0,5,7),true,(96623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[335, 347, 45, 373, 393, 385, 31],⟨areaIndex (0,5,8),true,(10387/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[336, 348, 46, 374, 340, 7, 368],⟨areaIndex (2,3,8),false,(436861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[48, 5, 371, 373, 29, 28, 353],⟨areaIndex (3,7,9),true,(49487/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 8, 365, 5, 398, 18, 396],⟨areaIndex (0,1,7),true,(133713/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(133713/1000000)⟩, ⟨areaIndex (3,7,9),true,(49487/500000)⟩, ⟨areaIndex (2,3,8),false,(436861/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(10387/100000)⟩, ⟨areaIndex (0,5,7),true,(96623/1000000)⟩, ⟨areaIndex (2,7,9),true,(155057/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(15191/100000)⟩, ⟨areaIndex (5,7,8),true,(13557/100000)⟩, ⟨areaIndex (4,5,7),true,(160451/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(76171/500000)⟩, ⟨areaIndex (2,3,4),false,(653673/1000000)⟩, ⟨areaIndex (2,3,5),false,(680659/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[337, 26, 359, 84, 24, 23, 4],⟨areaIndex (0,7,8),true,(6631/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[338, 27, 360, 85, 26, 19, 36],⟨areaIndex (0,8,9),true,(38131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[339, 28, 361, 86, 33, 47, 19],⟨areaIndex (1,8,9),true,(257947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[340, 29, 362, 87, 374, 41, 18],⟨areaIndex (2,8,9),true,(181813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[341, 30, 363, 88, 5, 40, 24],⟨areaIndex (7,8,9),true,(33771/250000)⟩⟩, .regular ⟨.polynomial 29,[378, 0],⟨areaIndex (1,4,9),true,(367467/500000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 5, 379],⟨areaIndex (0,1,8),true,(332809/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 391, 39],⟨areaIndex (0,1,9),true,(99113/250000)⟩⟩,
   .regular ⟨.polynomial 33,[35, 6, 359],⟨areaIndex (0,4,9),true,(192609/500000)⟩⟩, .regular ⟨.polynomial 1,[348, 6, 360],⟨areaIndex (1,4,8),false,(271679/500000)⟩⟩,
   .regular ⟨.polynomial 34,[385, 383, 17],⟨areaIndex (1,5,8),true,(32157/100000)⟩⟩, .regular ⟨.polynomial 36,[380, 377, 19],⟨areaIndex (2,4,5),true,(346451/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(346451/1000000)⟩, ⟨areaIndex (1,5,8),true,(32157/100000)⟩, ⟨areaIndex (1,4,8),false,(271679/500000)⟩,
   ⟨areaIndex (0,4,9),true,(192609/500000)⟩, ⟨areaIndex (0,1,9),true,(99113/250000)⟩, ⟨areaIndex (0,1,8),true,(332809/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(367467/500000)⟩, ⟨areaIndex (7,8,9),true,(33771/250000)⟩, ⟨areaIndex (2,8,9),true,(181813/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(257947/1000000)⟩, ⟨areaIndex (0,8,9),true,(38131/250000)⟩, ⟨areaIndex (0,7,8),true,(6631/62500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 37,[380, 8, 363],⟨areaIndex (2,4,9),true,(367813/1000000)⟩⟩, .regular ⟨.polynomial 38,[379, 376, 20],⟨areaIndex (2,5,8),true,(32157/100000)⟩⟩,
   .regular ⟨.polynomial 39,[367, 365, 9],⟨areaIndex (4,7,9),true,(80271/250000)⟩⟩, .regular ⟨.polynomial 40,[412, 6, 7, 404, 364],⟨areaIndex (0,5,9),true,(12857/100000)⟩⟩,
   .regular ⟨.polynomial 41,[399, 47, 398, 62, 355],⟨areaIndex (1,2,3),true,(2729/25000)⟩⟩, .regular ⟨.polynomial 42,[63, 390, 68, 395, 7],⟨areaIndex (1,3,7),true,(75983/500000)⟩⟩,
   .regular ⟨.polynomial 43,[396, 15, 12, 391, 8],⟨areaIndex (1,7,9),true,(169939/1000000)⟩⟩, .regular ⟨.polynomial 44,[2, 379, 65, 390, 29],⟨areaIndex (1,3,9),true,(115571/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[392, 375, 391, 379, 22],⟨areaIndex (3,5,9),true,(108349/1000000)⟩⟩, .regular ⟨.polynomial 54,[33, 34, 410, 15, 365],⟨areaIndex (1,4,5),true,(138351/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[419, 36, 411, 402, 362],⟨areaIndex (0,3,5),true,(7559/62500)⟩⟩, .regular ⟨.polynomial 46,[16, 374, 21, 400, 357],⟨areaIndex (0,4,8),true,(35183/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(35183/250000)⟩, ⟨areaIndex (0,3,5),true,(7559/62500)⟩, ⟨areaIndex (1,4,5),true,(138351/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(108349/1000000)⟩, ⟨areaIndex (1,3,9),true,(115571/1000000)⟩, ⟨areaIndex (1,7,9),true,(169939/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(75983/500000)⟩, ⟨areaIndex (1,2,3),true,(2729/25000)⟩, ⟨areaIndex (0,5,9),true,(12857/100000)⟩,
   ⟨areaIndex (4,7,9),true,(80271/250000)⟩, ⟨areaIndex (2,5,8),true,(32157/100000)⟩, ⟨areaIndex (2,4,9),true,(367813/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 55,[401, 45, 13, 375, 358],⟨areaIndex (4,5,8),true,(124463/1000000)⟩⟩, .regular ⟨.polynomial 56,[17, 380, 23, 5, 359],⟨areaIndex (0,3,9),true,(5217/50000)⟩⟩,
   .regular ⟨.polynomial 48,[72, 410, 386, 26, 6, 49, 365],⟨areaIndex (0,3,7),true,(105661/1000000)⟩⟩, .regular ⟨.polynomial 49,[43, 31, 41, 421, 15, 0, 38],⟨areaIndex (0,4,7),true,(2258/15625)⟩⟩,
   .regular ⟨.polynomial 16,[400, 379, 387, 15, 14, 388, 364],⟨areaIndex (2,3,8),true,(136797/1000000)⟩⟩, .regular ⟨.polynomial 50,[389, 18, 23, 388, 9, 4, 371],⟨areaIndex (5,8,9),true,(125951/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[8, 414, 419, 11, 427, 15, 379],⟨areaIndex (5,7,9),true,(647/6250)⟩⟩, .regular ⟨.polynomial 52,[31, 4, 13],⟨areaIndex (0,1,3),true,(19567/50000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 30, 383],⟨areaIndex (0,4,9),true,(24141/62500)⟩⟩, .regular ⟨.polynomial 19,[408, 14, 2],⟨areaIndex (1,5,9),true,(366459/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 402, 118],⟨areaIndex (2,3,4),true,(331933/1000000)⟩⟩, .regular ⟨.polynomial 53,[401, 40, 4],⟨areaIndex (2,5,9),true,(351577/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(351577/1000000)⟩, ⟨areaIndex (2,3,4),true,(331933/1000000)⟩, ⟨areaIndex (1,5,9),true,(366459/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(24141/62500)⟩, ⟨areaIndex (0,1,3),true,(19567/50000)⟩, ⟨areaIndex (5,7,9),true,(647/6250)⟩,
   ⟨areaIndex (5,8,9),true,(125951/1000000)⟩, ⟨areaIndex (2,3,8),true,(136797/1000000)⟩, ⟨areaIndex (0,4,7),true,(2258/15625)⟩,
   ⟨areaIndex (0,3,7),true,(105661/1000000)⟩, ⟨areaIndex (0,3,9),true,(5217/50000)⟩, ⟨areaIndex (4,5,8),true,(124463/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 22,[120, 395, 11],⟨areaIndex (3,4,5),true,(319599/1000000)⟩⟩, .regular ⟨.polynomial 24,[12, 388, 7],⟨areaIndex (4,5,9),true,(171707/500000)⟩⟩,
   .support 25 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [31, 28] ⟨areaIndex (0,1,4),true,(3901/25000)⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (2,3,5),false,(680401/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[28],⟨areaIndex (2,3,4),false,(653549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[387, 46, 425, 435, 18, 413, 20],⟨areaIndex (3,5,7),true,(30477/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[388, 47, 426, 436, 431, 30, 4],⟨areaIndex (4,5,7),true,(4013/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[389, 48, 427, 437, 46, 29, 13],⟨areaIndex (5,7,8),true,(68001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[34, 397, 417, 422, 27, 9, 15],⟨areaIndex (2,3,7),true,(152019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[35, 398, 418, 423, 427, 32, 41],⟨areaIndex (2,7,9),true,(155237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[385, 31, 27, 424, 443, 435, 30],⟨areaIndex (0,5,7),true,(48349/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[386, 398, 44, 424, 444, 436, 31],⟨areaIndex (0,5,8),true,(3253/31250)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(3253/31250)⟩, ⟨areaIndex (0,5,7),true,(48349/500000)⟩, ⟨areaIndex (2,7,9),true,(155237/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(152019/1000000)⟩, ⟨areaIndex (5,7,8),true,(68001/500000)⟩, ⟨areaIndex (4,5,7),true,(4013/25000)⟩,
   ⟨areaIndex (3,5,7),true,(30477/200000)⟩, ⟨areaIndex (2,3,4),false,(653549/1000000)⟩, ⟨areaIndex (2,3,5),false,(680401/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(3901/25000)⟩, ⟨areaIndex (4,5,9),true,(171707/500000)⟩, ⟨areaIndex (3,4,5),true,(319599/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[387, 399, 45, 425, 391, 7, 419],⟨areaIndex (2,3,8),false,(436809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[99, 5, 422, 424, 29, 28, 404],⟨areaIndex (3,7,9),true,(99001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[10, 8, 416, 5, 449, 18, 447],⟨areaIndex (0,1,7),true,(66889/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[388, 26, 410, 135, 24, 23, 4],⟨areaIndex (0,7,8),true,(106221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[389, 27, 411, 136, 26, 19, 36],⟨areaIndex (0,8,9),true,(38367/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[390, 28, 412, 137, 33, 47, 19],⟨areaIndex (1,8,9),true,(258071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[391, 29, 413, 138, 425, 41, 18],⟨areaIndex (2,8,9),true,(9099/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[392, 30, 414, 139, 5, 40, 24],⟨areaIndex (7,8,9),true,(27031/200000)⟩⟩,
   .regular ⟨.polynomial 29,[429, 0],⟨areaIndex (1,4,9),true,(147001/200000)⟩⟩, .regular ⟨.polynomial 30,[6, 5, 430],⟨areaIndex (0,1,8),true,(332999/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 442, 39],⟨areaIndex (0,1,9),true,(396717/1000000)⟩⟩, .regular ⟨.polynomial 33,[35, 6, 410],⟨areaIndex (0,4,9),true,(242/625)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(242/625)⟩, ⟨areaIndex (0,1,9),true,(396717/1000000)⟩, ⟨areaIndex (0,1,8),true,(332999/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(147001/200000)⟩, ⟨areaIndex (7,8,9),true,(27031/200000)⟩, ⟨areaIndex (2,8,9),true,(9099/50000)⟩,
   ⟨areaIndex (1,8,9),true,(258071/1000000)⟩, ⟨areaIndex (0,8,9),true,(38367/250000)⟩, ⟨areaIndex (0,7,8),true,(106221/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(66889/500000)⟩, ⟨areaIndex (3,7,9),true,(99001/1000000)⟩, ⟨areaIndex (2,3,8),false,(436809/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 1,[399, 6, 411],⟨areaIndex (1,4,8),false,(271617/500000)⟩⟩, .regular ⟨.polynomial 34,[436, 434, 17],⟨areaIndex (1,5,8),true,(161001/500000)⟩⟩,
   .regular ⟨.polynomial 36,[431, 428, 19],⟨areaIndex (2,4,5),true,(8663/25000)⟩⟩, .regular ⟨.polynomial 37,[431, 8, 414],⟨areaIndex (2,4,9),true,(18399/50000)⟩⟩,
   .regular ⟨.polynomial 38,[430, 427, 20],⟨areaIndex (2,5,8),true,(161001/500000)⟩⟩, .regular ⟨.polynomial 39,[418, 416, 9],⟨areaIndex (4,7,9),true,(64231/200000)⟩⟩,
   .regular ⟨.polynomial 40,[463, 6, 7, 455, 415],⟨areaIndex (0,5,9),true,(6447/50000)⟩⟩, .regular ⟨.polynomial 41,[450, 47, 449, 113, 406],⟨areaIndex (1,2,3),true,(109177/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[446, 14, 11, 441, 7],⟨areaIndex (1,7,9),true,(170011/1000000)⟩⟩, .regular ⟨.polynomial 44,[1, 429, 115, 440, 28],⟨areaIndex (1,3,9),true,(23119/200000)⟩⟩,
   .regular ⟨.polynomial 45,[442, 425, 441, 429, 21],⟨areaIndex (3,5,9),true,(54181/500000)⟩⟩, .regular ⟨.polynomial 54,[32, 33, 460, 14, 415],⟨areaIndex (1,4,5),true,(34637/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(34637/250000)⟩, ⟨areaIndex (3,5,9),true,(54181/500000)⟩, ⟨areaIndex (1,3,9),true,(23119/200000)⟩,
   ⟨areaIndex (1,7,9),true,(170011/1000000)⟩, ⟨areaIndex (1,2,3),true,(109177/1000000)⟩, ⟨areaIndex (0,5,9),true,(6447/50000)⟩,
   ⟨areaIndex (4,7,9),true,(64231/200000)⟩, ⟨areaIndex (2,5,8),true,(161001/500000)⟩, ⟨areaIndex (2,4,9),true,(18399/50000)⟩,
   ⟨areaIndex (2,4,5),true,(8663/25000)⟩, ⟨areaIndex (1,5,8),true,(161001/500000)⟩, ⟨areaIndex (1,4,8),false,(271617/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 55,[449, 42, 10, 423, 406],⟨areaIndex (4,5,8),true,(124613/1000000)⟩⟩, .regular ⟨.polynomial 50,[433, 11, 16, 432, 3, 0, 415],⟨areaIndex (5,8,9),true,(63013/500000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 458, 463, 5, 471, 8, 423],⟨areaIndex (5,7,9),true,(12947/125000)⟩⟩, .regular ⟨.polynomial 19,[450, 6, 0],⟨areaIndex (1,5,9),true,(366587/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 427, 2],⟨areaIndex (4,5,9),true,(343639/1000000)⟩⟩, .support 25 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [19, 16] ⟨areaIndex (0,1,4),true,(156169/1000000)⟩,
   .regular ⟨.polynomial 27,[15],⟨areaIndex (2,3,4),false,(16337/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[425, 33, 463, 473, 31, 14, 5],⟨areaIndex (5,7,8),true,(27247/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[19, 433, 453, 458, 462, 16, 25],⟨areaIndex (2,7,9),true,(38827/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[420, 432, 27, 458, 478, 470, 14],⟨areaIndex (0,5,8),true,(26053/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,3, true⟩,[421, 433, 28, 459, 425, 3, 453],⟨areaIndex (2,3,8),false,(27299/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[133, 3, 456, 458, 13, 12, 438],⟨areaIndex (3,7,9),true,(49507/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(49507/500000)⟩, ⟨areaIndex (2,3,8),false,(27299/62500)⟩, ⟨areaIndex (0,5,8),true,(26053/250000)⟩,
   ⟨areaIndex (2,7,9),true,(38827/250000)⟩, ⟨areaIndex (5,7,8),true,(27247/200000)⟩, ⟨areaIndex (2,3,4),false,(16337/25000)⟩,
   ⟨areaIndex (0,1,4),true,(156169/1000000)⟩, ⟨areaIndex (4,5,9),true,(343639/1000000)⟩, ⟨areaIndex (1,5,9),true,(366587/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(12947/125000)⟩, ⟨areaIndex (5,8,9),true,(63013/500000)⟩, ⟨areaIndex (4,5,8),true,(124613/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[421, 11, 443, 168, 14, 27, 8],⟨areaIndex (1,8,9),true,(258121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[422, 12, 444, 169, 1, 19, 10],⟨areaIndex (7,8,9),true,(8449/62500)⟩⟩,
   .regular ⟨.polynomial 29,[459, 0],⟨areaIndex (1,4,9),true,(367517/500000)⟩⟩, .regular ⟨.polynomial 1,[426, 2, 438],⟨areaIndex (1,4,8),false,(33949/62500)⟩⟩,
   .regular ⟨.polynomial 34,[463, 461, 8],⟨areaIndex (1,5,8),true,(64447/200000)⟩⟩, .regular ⟨.polynomial 38,[455, 452, 9],⟨areaIndex (2,5,8),true,(64447/200000)⟩⟩,
   .regular ⟨.polynomial 39,[443, 441, 4],⟨areaIndex (4,7,9),true,(10037/31250)⟩⟩, .regular ⟨.polynomial 41,[474, 21, 473, 137, 430],⟨areaIndex (1,2,3),true,(21837/200000)⟩⟩,
   .regular ⟨.polynomial 43,[470, 7, 5, 465, 4],⟨areaIndex (1,7,9),true,(4251/25000)⟩⟩, .regular ⟨.polynomial 44,[1, 453, 139, 464, 14],⟨areaIndex (1,3,9),true,(115609/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[466, 449, 465, 453, 11],⟨areaIndex (3,5,9),true,(6773/62500)⟩⟩, .regular ⟨.polynomial 54,[17, 18, 484, 8, 439],⟨areaIndex (1,4,5),true,(138641/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(138641/1000000)⟩, ⟨areaIndex (3,5,9),true,(6773/62500)⟩, ⟨areaIndex (1,3,9),true,(115609/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(4251/25000)⟩, ⟨areaIndex (1,2,3),true,(21837/200000)⟩, ⟨areaIndex (4,7,9),true,(10037/31250)⟩,
   ⟨areaIndex (2,5,8),true,(64447/200000)⟩, ⟨areaIndex (1,5,8),true,(64447/200000)⟩, ⟨areaIndex (1,4,8),false,(33949/62500)⟩,
   ⟨areaIndex (1,4,9),true,(367517/500000)⟩, ⟨areaIndex (7,8,9),true,(8449/62500)⟩, ⟨areaIndex (1,8,9),true,(258121/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 55,[473, 22, 7, 447, 430],⟨areaIndex (4,5,8),true,(24939/200000)⟩⟩, .regular ⟨.polynomial 50,[457, 8, 10, 456, 3, 0, 439],⟨areaIndex (5,8,9),true,(63033/500000)⟩⟩,
   .regular ⟨.polynomial 51,[2, 482, 487, 5, 495, 7, 447],⟨areaIndex (5,7,9),true,(103601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[445, 18, 483, 493, 17, 9, 1],⟨areaIndex (5,7,8),true,(34089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,9, true⟩,[150, 0, 473, 475, 6, 5, 455],⟨areaIndex (3,7,9),true,(99021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[438, 4, 460, 185, 0, 10, 2],⟨areaIndex (7,8,9),true,(67599/500000)⟩⟩,
   .regular ⟨.polynomial 29,[475, 0],⟨areaIndex (1,4,9),true,(91881/125000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(91881/125000)⟩, ⟨areaIndex (7,8,9),true,(67599/500000)⟩, ⟨areaIndex (3,7,9),true,(99021/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(34089/250000)⟩, ⟨areaIndex (5,7,9),true,(103601/1000000)⟩, ⟨areaIndex (5,8,9),true,(63033/500000)⟩,
   ⟨areaIndex (4,5,8),true,(24939/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(351581/500000)⟩,
   ⟨areaIndex (1,4,9),true,(91881/125000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmpmpStage1
