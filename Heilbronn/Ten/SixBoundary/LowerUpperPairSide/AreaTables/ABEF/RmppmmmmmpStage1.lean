module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(699413/1000000)), ((21139/200000),(11403/20000)), ((406669/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(11403/20000)), ((8409/20000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(361143/500000)), ((212863/1000000),(377177/500000)), ((25467/62500),(907/1000)), ((254691/500000),(907/1000)), ((71/100),(1)), ((119863/1000000),(291037/500000))]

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
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(15018593561/20000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,5),false,(2328428491/4000000000)⟩, ⟨areaIndex (2,3,5),false,(962179783/1000000000)⟩, ⟨areaIndex (2,3,4),false,(433157209/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(95582731143/100000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(11403/20000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,4),false,(844248425499/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(882416924699/1000000000000)⟩, ⟨areaIndex (0,1,8),false,(15054466381/20000000000)⟩, ⟨areaIndex (0,1,4),false,(11403/20000)⟩,
   ⟨areaIndex (0,1,3),false,(16355374561/20000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83299225431/200000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(1671571509/4000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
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
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (15018593561/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (2328428491/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (962179783/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (433157209/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95582731143/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (11403/20000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (844248425499/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (882416924699/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (15054466381/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (11403/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (16355374561/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83299225431/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (1671571509/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (3,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 7 1 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 7 3 4 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 7 1 3 4 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 7 2 3 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,4,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[(0,5,9),(0,3,9)]), ((1156/625),[(0,5,9)]), ((1156/625),[(0,3,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 5) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((1156/625),[(2,5,9)]), ((-1156/625),[(2,4,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,1,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (0,5,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,2,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,4,8) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,5,8) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (2,3,4) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,4,5) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,5,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨4,1,3,5,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 0 7 2 3 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 7 2 3 5 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 3 7 0 4 5 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 4 8 2 3 5 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,1,3,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,4,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .six 2 5 1 3 4 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,5,7,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 5 1 7 8 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 42, 25],⟨areaIndex (1,3,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 1,[4, 26, 24],⟨areaIndex (4,5,8),false,(99027/250000)⟩⟩,
   .regular ⟨.polynomial 2,[51, 46, 49, 48, 9],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 27, 49, 38, 8],⟨areaIndex (1,3,9),true,(6693/62500)⟩⟩,
   .regular ⟨.polynomial 4,[50, 27, 49, 29, 7],⟨areaIndex (1,3,8),true,(4441/25000)⟩⟩, .regular ⟨.polynomial 5,[42, 28, 41, 30, 8],⟨areaIndex (2,3,8),true,(22223/200000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 30, 41, 33, 11],⟨areaIndex (3,5,9),true,(32817/200000)⟩⟩, .regular ⟨.polynomial 7,[69, 34, 62, 53, 20],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 1, 60, 35, 8],⟨areaIndex (0,3,5),true,(6199/50000)⟩⟩, .regular ⟨.polynomial 9,[43, 2, 39, 36, 13],⟨areaIndex (4,5,9),true,(128479/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 33, 50, 35, 9],⟨areaIndex (4,5,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 11,[46, 1, 41, 35, 12],⟨areaIndex (2,4,9),true,(27573/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(27573/250000)⟩, ⟨areaIndex (4,5,8),true,(19871/200000)⟩, ⟨areaIndex (4,5,9),true,(128479/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(6199/50000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (3,5,9),true,(32817/200000)⟩,
   ⟨areaIndex (2,3,8),true,(22223/200000)⟩, ⟨areaIndex (1,3,8),true,(4441/25000)⟩, ⟨areaIndex (1,3,9),true,(6693/62500)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (4,5,8),false,(99027/250000)⟩, ⟨areaIndex (1,3,8),false,(104461/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[58, 66, 39, 72, 4, 69, 21],⟨areaIndex (0,4,7),true,(101791/1000000)⟩⟩, .regular ⟨.polynomial 13,[40, 52, 36, 56, 38, 54, 11],⟨areaIndex (1,3,7),true,(54587/500000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 42, 38, 62, 10, 47, 21],⟨areaIndex (2,3,7),true,(112319/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 48, 45, 41, 50, 36, 19],⟨areaIndex (4,7,9),true,(105749/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[74, 73, 1],⟨areaIndex (0,2,3),true,(298319/1000000)⟩⟩, .regular ⟨.polynomial 17,[27, 12, 42],⟨areaIndex (1,4,8),false,(124733/200000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 50, 43],⟨areaIndex (2,3,4),true,(59423/200000)⟩⟩, .regular ⟨.polynomial 19,[44, 42, 8],⟨areaIndex (3,4,5),true,(57071/200000)⟩⟩,
   .support 20 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [79, 2] ⟨areaIndex (0,1,4),true,(108909/1000000)⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,5),false,(142929/200000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,5),false,(140577/200000)⟩⟩, .regular ⟨.polynomial 22,[57],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(140577/200000)⟩, ⟨areaIndex (2,3,5),false,(142929/200000)⟩,
   ⟨areaIndex (0,1,4),true,(108909/1000000)⟩, ⟨areaIndex (3,4,5),true,(57071/200000)⟩, ⟨areaIndex (2,3,4),true,(59423/200000)⟩,
   ⟨areaIndex (1,4,8),false,(124733/200000)⟩, ⟨areaIndex (0,2,3),true,(298319/1000000)⟩, ⟨areaIndex (4,7,9),true,(105749/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(112319/1000000)⟩, ⟨areaIndex (1,3,7),true,(54587/500000)⟩, ⟨areaIndex (0,4,7),true,(101791/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[42, 10, 81, 84, 77, 64, 47],⟨areaIndex (5,7,8),true,(14269/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[41, 64, 76, 85, 8, 22, 19],⟨areaIndex (2,3,7),true,(63383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[41, 0, 83, 84, 81, 60, 6],⟨areaIndex (4,5,7),true,(1063/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[41, 60, 14, 85, 83, 62, 51],⟨areaIndex (3,7,9),true,(66989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[39, 12, 78, 15, 91, 77, 75],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[39, 54, 71, 24, 47, 46],⟨areaIndex (0,1,8),false,(683543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, false⟩,[40, 55, 72, 25, 39, 38],⟨areaIndex (1,5,8),false,(803771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[41, 56, 73, 26, 78, 66, 19],⟨areaIndex (2,8,9),true,(48217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[42, 57, 74, 27, 24, 12],⟨areaIndex (4,5,8),true,(100543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[40, 17, 71, 76, 94, 88, 85],⟨areaIndex (0,5,7),true,(56171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[3, 9, 73, 75, 81, 64, 2],⟨areaIndex (2,7,9),true,(57459/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[41, 54, 73, 76, 81, 15, 59],⟨areaIndex (3,4,7),true,(79999/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(79999/250000)⟩, ⟨areaIndex (2,7,9),true,(57459/500000)⟩, ⟨areaIndex (0,5,7),true,(56171/500000)⟩,
   ⟨areaIndex (4,5,8),true,(100543/1000000)⟩, ⟨areaIndex (2,8,9),true,(48217/500000)⟩, ⟨areaIndex (1,5,8),false,(803771/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(683543/1000000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (3,7,9),true,(66989/500000)⟩,
   ⟨areaIndex (4,5,7),true,(1063/8000)⟩, ⟨areaIndex (2,3,7),true,(63383/500000)⟩, ⟨areaIndex (5,7,8),true,(14269/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[42, 55, 74, 77, 31, 59, 58],⟨areaIndex (3,7,8),true,(20247/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[43, 56, 75, 78, 79, 4, 57],⟨areaIndex (4,7,8),true,(111831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[14, 63, 70, 32, 16, 15],⟨areaIndex (2,5,8),false,(620653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 14, 68, 70, 102, 100, 98],⟨areaIndex (0,1,7),true,(12087/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[43, 7, 63, 65, 97, 27, 6],⟨areaIndex (0,7,8),true,(48747/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[44, 8, 64, 66, 51, 33],⟨areaIndex (1,4,8),false,(590851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[45, 9, 65, 67, 51, 50],⟨areaIndex (1,5,8),false,(764873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[46, 10, 66, 68, 24, 79],⟨areaIndex (2,3,8),true,(114009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[47, 11, 67, 69, 79, 32, 74],⟨areaIndex (2,8,9),true,(62739/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[47, 65, 67, 70, 36, 100, 97],⟨areaIndex (0,5,8),true,(30519/250000)⟩⟩,
   .support 23 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [98, 58] ⟨areaIndex (0,3,5),true,(32053/200000)⟩, .support 24 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [77, 24] ⟨areaIndex (2,4,9),true,(86487/500000)⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(86487/500000)⟩, ⟨areaIndex (0,3,5),true,(32053/200000)⟩, ⟨areaIndex (0,5,8),true,(30519/250000)⟩,
   ⟨areaIndex (2,8,9),true,(62739/500000)⟩, ⟨areaIndex (2,3,8),true,(114009/1000000)⟩, ⟨areaIndex (1,5,8),false,(764873/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(590851/1000000)⟩, ⟨areaIndex (0,7,8),true,(48747/500000)⟩, ⟨areaIndex (0,1,7),true,(12087/100000)⟩,
   ⟨areaIndex (2,5,8),false,(620653/1000000)⟩, ⟨areaIndex (4,7,8),true,(111831/1000000)⟩, ⟨areaIndex (3,7,8),true,(20247/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[87, 11],⟨areaIndex (1,3,4),true,(140217/200000)⟩⟩, .regular ⟨.polynomial 26,[9, 8, 88],⟨areaIndex (0,1,8),true,(77841/250000)⟩⟩,
   .regular ⟨.polynomial 27,[107, 100, 22],⟨areaIndex (0,3,9),true,(159989/500000)⟩⟩, .regular ⟨.polynomial 28,[17, 101, 70],⟨areaIndex (0,5,9),true,(149171/500000)⟩⟩,
   .regular ⟨.polynomial 29,[23, 95, 85],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 30,[96, 92, 15],⟨areaIndex (1,4,8),true,(297831/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[95, 93, 29],⟨areaIndex (1,5,8),true,(37519/125000)⟩⟩, .regular ⟨.polynomial 32,[11, 87, 80],⟨areaIndex (2,3,4),true,(300009/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[89, 87, 29],⟨areaIndex (2,4,5),true,(2551/8000)⟩⟩, .regular ⟨.polynomial 34,[88, 22, 76],⟨areaIndex (2,5,9),true,(150459/500000)⟩⟩,
   .regular ⟨.polynomial 1,[83, 81, 25],⟨areaIndex (3,4,5),true,(286543/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 55, 106, 10, 66],⟨areaIndex (1,2,3),true,(27167/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(27167/250000)⟩, ⟨areaIndex (3,4,5),true,(286543/1000000)⟩, ⟨areaIndex (2,5,9),true,(150459/500000)⟩,
   ⟨areaIndex (2,4,5),true,(2551/8000)⟩, ⟨areaIndex (2,3,4),true,(300009/1000000)⟩, ⟨areaIndex (1,5,8),true,(37519/125000)⟩,
   ⟨areaIndex (1,4,8),true,(297831/1000000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,5,9),true,(149171/500000)⟩,
   ⟨areaIndex (0,3,9),true,(159989/500000)⟩, ⟨areaIndex (0,1,8),true,(77841/250000)⟩, ⟨areaIndex (1,3,4),true,(140217/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[11, 99, 55, 103, 18],⟨areaIndex (1,3,7),true,(138311/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 85, 12, 96, 37],⟨areaIndex (1,3,9),true,(132481/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 85, 107, 87, 65],⟨areaIndex (1,3,8),true,(44693/250000)⟩⟩, .regular ⟨.polynomial 5,[7, 86, 99, 88, 66],⟨areaIndex (2,3,8),true,(14309/125000)⟩⟩,
   .regular ⟨.polynomial 6,[100, 88, 99, 5, 40],⟨areaIndex (3,5,9),true,(12383/62500)⟩⟩, .regular ⟨.polynomial 7,[44, 6, 120, 16, 78],⟨areaIndex (1,4,5),true,(14197/125000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 91, 12, 7, 76],⟨areaIndex (4,5,8),true,(53619/500000)⟩⟩, .regular ⟨.polynomial 9,[10, 2, 9, 8, 45],⟨areaIndex (4,5,9),true,(10453/50000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 34, 9, 126, 11, 125, 46],⟨areaIndex (0,4,7),true,(125947/1000000)⟩⟩, .regular ⟨.polynomial 38,[4, 40, 11, 8, 104, 110, 47],⟨areaIndex (1,7,9),true,(101573/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 35, 94, 41, 8, 103, 77],⟨areaIndex (2,3,7),true,(13901/100000)⟩⟩, .regular ⟨.polynomial 39,[126, 43, 3, 128, 19, 35, 82],⟨areaIndex (3,5,7),true,(36179/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(36179/250000)⟩, ⟨areaIndex (2,3,7),true,(13901/100000)⟩, ⟨areaIndex (1,7,9),true,(101573/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(125947/1000000)⟩, ⟨areaIndex (4,5,9),true,(10453/50000)⟩, ⟨areaIndex (4,5,8),true,(53619/500000)⟩,
   ⟨areaIndex (1,4,5),true,(14197/125000)⟩, ⟨areaIndex (3,5,9),true,(12383/62500)⟩, ⟨areaIndex (2,3,8),true,(14309/125000)⟩,
   ⟨areaIndex (1,3,8),true,(44693/250000)⟩, ⟨areaIndex (1,3,9),true,(132481/1000000)⟩, ⟨areaIndex (1,3,7),true,(138311/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[7, 105, 14, 36, 107, 45, 50],⟨areaIndex (4,7,9),true,(22227/125000)⟩⟩, .regular ⟨.polynomial 40,[109, 93, 15, 98, 108, 6, 74],⟨areaIndex (2,4,8),true,(23551/250000)⟩⟩,
   .regular ⟨.polynomial 41,[34, 131, 13],⟨areaIndex (0,1,3),true,(352181/1000000)⟩⟩, .regular ⟨.polynomial 16,[133, 132, 4],⟨areaIndex (0,2,3),true,(32501/100000)⟩⟩,
   .regular ⟨.polynomial 17,[86, 22, 101],⟨areaIndex (1,3,8),false,(251737/500000)⟩⟩, .regular ⟨.polynomial 18,[13, 3, 102],⟨areaIndex (2,3,4),true,(75419/250000)⟩⟩,
   .regular ⟨.polynomial 19,[103, 101, 11],⟨areaIndex (3,4,5),true,(146619/500000)⟩⟩, .support 20 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [29, 37] ⟨areaIndex (0,1,4),true,(13153/100000)⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,5),false,(353381/500000)⟩⟩, .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,5),false,(174581/250000)⟩⟩,
   .regular ⟨.polynomial 22,[25],⟨areaIndex (2,3,4),false,(5449/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[101, 22, 140, 43, 37, 28, 106],⟨areaIndex (5,7,8),true,(4859/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(4859/40000)⟩, ⟨areaIndex (2,3,4),false,(5449/8000)⟩, ⟨areaIndex (2,4,5),false,(174581/250000)⟩,
   ⟨areaIndex (2,3,5),false,(353381/500000)⟩, ⟨areaIndex (0,1,4),true,(13153/100000)⟩, ⟨areaIndex (3,4,5),true,(146619/500000)⟩,
   ⟨areaIndex (2,3,4),true,(75419/250000)⟩, ⟨areaIndex (1,3,8),false,(251737/500000)⟩, ⟨areaIndex (0,2,3),true,(32501/100000)⟩,
   ⟨areaIndex (0,1,3),true,(352181/1000000)⟩, ⟨areaIndex (2,4,8),true,(23551/250000)⟩, ⟨areaIndex (4,7,9),true,(22227/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[54, 123, 43, 44, 8, 24, 20],⟨areaIndex (2,3,7),true,(17391/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[100, 0, 142, 143, 140, 28, 6],⟨areaIndex (4,5,7),true,(137909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[100, 119, 17, 144, 35, 121, 110],⟨areaIndex (3,7,9),true,(34623/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[98, 14, 137, 18, 150, 34, 134],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[98, 113, 34, 25, 22, 9],⟨areaIndex (4,5,8),true,(27367/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[96, 16, 19, 132, 150, 144, 37],⟨areaIndex (0,5,7),true,(114353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[47, 6, 129, 131, 30, 126, 26],⟨areaIndex (2,3,7),true,(73401/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[48, 7, 130, 132, 138, 33, 46],⟨areaIndex (2,7,9),true,(122229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[98, 111, 22, 133, 43, 13, 116],⟨areaIndex (3,4,7),true,(321581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[99, 112, 23, 134, 30, 116, 115],⟨areaIndex (3,7,8),true,(20269/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[100, 113, 24, 135, 40, 5, 114],⟨areaIndex (4,7,8),true,(114679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[14, 23, 126, 4, 158, 20, 156],⟨areaIndex (0,1,7),true,(1986/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(1986/15625)⟩, ⟨areaIndex (4,7,8),true,(114679/1000000)⟩, ⟨areaIndex (3,7,8),true,(20269/200000)⟩,
   ⟨areaIndex (3,4,7),true,(321581/1000000)⟩, ⟨areaIndex (2,7,9),true,(122229/1000000)⟩, ⟨areaIndex (2,3,7),true,(73401/500000)⟩,
   ⟨areaIndex (0,5,7),true,(114353/1000000)⟩, ⟨areaIndex (4,5,8),true,(27367/250000)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩,
   ⟨areaIndex (3,7,9),true,(34623/250000)⟩, ⟨areaIndex (4,5,7),true,(137909/1000000)⟩, ⟨areaIndex (2,3,7),true,(17391/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[99, 7, 119, 121, 153, 27, 6],⟨areaIndex (0,7,8),true,(4067/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[100, 8, 120, 122, 107, 31],⟨areaIndex (1,4,8),false,(147601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[101, 9, 121, 123, 20, 134],⟨areaIndex (2,3,8),true,(57369/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[102, 10, 122, 124, 18, 17],⟨areaIndex (2,5,8),false,(592499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[103, 11, 123, 125, 135, 52, 42],⟨areaIndex (2,8,9),true,(69497/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[103, 121, 123, 126, 54, 156, 49],⟨areaIndex (0,5,8),true,(12953/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[104, 122, 124, 127, 11, 135, 10],⟨areaIndex (2,7,8),true,(52063/500000)⟩⟩, .support 23 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [51, 115] ⟨areaIndex (0,3,5),true,(10711/62500)⟩,
   .support 24 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [46, 22] ⟨areaIndex (2,4,9),true,(37461/200000)⟩, .regular ⟨.polynomial 25,[144, 11],⟨areaIndex (1,3,4),true,(140239/200000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 9, 145],⟨areaIndex (0,1,8),true,(321779/1000000)⟩⟩, .regular ⟨.polynomial 27,[164, 157, 20],⟨areaIndex (0,3,9),true,(81123/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(81123/250000)⟩, ⟨areaIndex (0,1,8),true,(321779/1000000)⟩, ⟨areaIndex (1,3,4),true,(140239/200000)⟩,
   ⟨areaIndex (2,4,9),true,(37461/200000)⟩, ⟨areaIndex (0,3,5),true,(10711/62500)⟩, ⟨areaIndex (2,7,8),true,(52063/500000)⟩,
   ⟨areaIndex (0,5,8),true,(12953/100000)⟩, ⟨areaIndex (2,8,9),true,(69497/500000)⟩, ⟨areaIndex (2,5,8),false,(592499/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(57369/500000)⟩, ⟨areaIndex (1,4,8),false,(147601/250000)⟩, ⟨areaIndex (0,7,8),true,(4067/40000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 28,[18, 158, 127],⟨areaIndex (0,5,9),true,(300353/1000000)⟩⟩, .regular ⟨.polynomial 29,[21, 152, 142],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩,
   .regular ⟨.polynomial 30,[153, 149, 15],⟨areaIndex (1,4,8),true,(300679/1000000)⟩⟩, .regular ⟨.polynomial 31,[152, 150, 27],⟨areaIndex (1,5,8),true,(12299/40000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 38, 137],⟨areaIndex (2,3,4),true,(150971/500000)⟩⟩, .regular ⟨.polynomial 33,[146, 144, 27],⟨areaIndex (2,4,5),true,(323909/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[145, 22, 133],⟨areaIndex (2,5,9),true,(308229/1000000)⟩⟩, .regular ⟨.polynomial 1,[140, 138, 26],⟨areaIndex (3,4,5),true,(73867/250000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 54, 163, 10, 123],⟨areaIndex (1,2,3),true,(117467/1000000)⟩⟩, .regular ⟨.polynomial 35,[11, 156, 54, 160, 19],⟨areaIndex (1,3,7),true,(138611/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 142, 12, 153, 35],⟨areaIndex (1,3,9),true,(8991/62500)⟩⟩, .regular ⟨.polynomial 4,[13, 142, 164, 144, 122],⟨areaIndex (1,3,8),true,(17879/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(17879/100000)⟩, ⟨areaIndex (1,3,9),true,(8991/62500)⟩, ⟨areaIndex (1,3,7),true,(138611/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(117467/1000000)⟩, ⟨areaIndex (3,4,5),true,(73867/250000)⟩, ⟨areaIndex (2,5,9),true,(308229/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(323909/1000000)⟩, ⟨areaIndex (2,3,4),true,(150971/500000)⟩, ⟨areaIndex (1,5,8),true,(12299/40000)⟩,
   ⟨areaIndex (1,4,8),true,(300679/1000000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩, ⟨areaIndex (0,5,9),true,(300353/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 5,[7, 143, 156, 145, 123],⟨areaIndex (2,3,8),true,(5739/50000)⟩⟩, .regular ⟨.polynomial 6,[157, 145, 156, 5, 38],⟨areaIndex (3,5,9),true,(105473/500000)⟩⟩,
   .regular ⟨.polynomial 7,[42, 6, 177, 16, 135],⟨areaIndex (1,4,5),true,(122607/1000000)⟩⟩, .regular ⟨.polynomial 10,[12, 146, 11, 148, 46],⟨areaIndex (4,5,8),true,(7021/62500)⟩⟩,
   .regular ⟨.polynomial 12,[18, 34, 8, 28, 1, 181, 133],⟨areaIndex (0,4,7),true,(130423/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 37, 10, 7, 160, 166, 44],⟨areaIndex (1,7,9),true,(10693/100000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 159, 11, 33, 161, 40, 45],⟨areaIndex (4,7,9),true,(3723/20000)⟩⟩, .regular ⟨.polynomial 40,[163, 147, 12, 152, 162, 3, 128],⟨areaIndex (2,4,8),true,(47811/500000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 178, 1],⟨areaIndex (0,4,9),true,(409573/1000000)⟩⟩, .regular ⟨.polynomial 18,[8, 1, 154],⟨areaIndex (2,3,4),true,(151701/500000)⟩⟩,
   .regular ⟨.polynomial 19,[155, 153, 6],⟨areaIndex (3,4,5),true,(9323/31250)⟩⟩, .support 20 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [24, 33] ⟨areaIndex (0,1,4),true,(13607/100000)⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(13607/100000)⟩, ⟨areaIndex (3,4,5),true,(9323/31250)⟩, ⟨areaIndex (2,3,4),true,(151701/500000)⟩,
   ⟨areaIndex (0,4,9),true,(409573/1000000)⟩, ⟨areaIndex (2,4,8),true,(47811/500000)⟩, ⟨areaIndex (4,7,9),true,(3723/20000)⟩,
   ⟨areaIndex (1,7,9),true,(10693/100000)⟩, ⟨areaIndex (0,4,7),true,(130423/1000000)⟩, ⟨areaIndex (4,5,8),true,(7021/62500)⟩,
   ⟨areaIndex (1,4,5),true,(122607/1000000)⟩, ⟨areaIndex (3,5,9),true,(105473/500000)⟩, ⟨areaIndex (2,3,8),true,(5739/50000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 43,[15],⟨areaIndex (1,2,5),true,(117467/1000000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(21927/31250)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(348299/500000)⟩⟩, .regular ⟨.polynomial 22,[21],⟨areaIndex (2,3,4),false,(676091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[154, 18, 193, 40, 34, 24, 159],⟨areaIndex (5,7,8),true,(61791/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[152, 46, 194, 195, 192, 23, 6],⟨areaIndex (4,5,7),true,(4343/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[152, 171, 13, 196, 30, 173, 162],⟨areaIndex (3,7,9),true,(138989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[150, 12, 189, 14, 202, 29, 186],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[150, 165, 29, 20, 17, 9],⟨areaIndex (4,5,8),true,(22611/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[148, 14, 15, 184, 202, 196, 32],⟨areaIndex (0,5,7),true,(57281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[99, 5, 181, 183, 25, 178, 21],⟨areaIndex (2,3,7),true,(151899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[100, 6, 182, 184, 190, 28, 42],⟨areaIndex (2,7,9),true,(124761/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(124761/1000000)⟩, ⟨areaIndex (2,3,7),true,(151899/1000000)⟩, ⟨areaIndex (0,5,7),true,(57281/500000)⟩,
   ⟨areaIndex (4,5,8),true,(22611/200000)⟩, ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (3,7,9),true,(138989/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(4343/31250)⟩, ⟨areaIndex (5,7,8),true,(61791/500000)⟩, ⟨areaIndex (2,3,4),false,(676091/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(348299/500000)⟩, ⟨areaIndex (2,3,5),false,(21927/31250)⟩, ⟨areaIndex (1,2,5),true,(117467/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[150, 163, 18, 185, 38, 13, 168],⟨areaIndex (3,4,7),true,(322241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[151, 164, 19, 186, 25, 168, 167],⟨areaIndex (3,7,8),true,(101347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[152, 165, 20, 187, 35, 5, 166],⟨areaIndex (4,7,8),true,(2309/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[47, 10, 44, 178, 210, 208, 40],⟨areaIndex (0,1,7),true,(128909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[151, 7, 171, 173, 205, 23, 6],⟨areaIndex (0,7,8),true,(102423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[152, 8, 172, 174, 41, 20, 40],⟨areaIndex (0,8,9),true,(32249/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[153, 9, 173, 175, 160, 27],⟨areaIndex (1,4,8),false,(588961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[154, 10, 174, 176, 21, 187],⟨areaIndex (2,3,8),true,(57507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[155, 11, 175, 177, 18, 17],⟨areaIndex (2,5,8),false,(294377/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[156, 12, 176, 178, 188, 48, 38],⟨areaIndex (2,8,9),true,(35613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[156, 174, 176, 179, 50, 209, 45],⟨areaIndex (0,5,8),true,(131289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[157, 175, 177, 180, 12, 188, 11],⟨areaIndex (2,7,8),true,(26287/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(26287/250000)⟩, ⟨areaIndex (0,5,8),true,(131289/1000000)⟩, ⟨areaIndex (2,8,9),true,(35613/250000)⟩,
   ⟨areaIndex (2,5,8),false,(294377/500000)⟩, ⟨areaIndex (2,3,8),true,(57507/500000)⟩, ⟨areaIndex (1,4,8),false,(588961/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(32249/100000)⟩, ⟨areaIndex (0,7,8),true,(102423/1000000)⟩, ⟨areaIndex (0,1,7),true,(128909/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(2309/20000)⟩, ⟨areaIndex (3,7,8),true,(101347/1000000)⟩, ⟨areaIndex (3,4,7),true,(322241/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.support 23 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [47, 168] ⟨areaIndex (0,3,5),true,(172531/1000000)⟩, .support 24 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [42, 22] ⟨areaIndex (2,4,9),true,(192143/1000000)⟩,
   .regular ⟨.polynomial 25,[197, 12],⟨areaIndex (1,3,4),true,(701197/1000000)⟩⟩, .regular ⟨.polynomial 26,[11, 10, 198],⟨areaIndex (0,1,8),true,(81083/250000)⟩⟩,
   .regular ⟨.polynomial 27,[217, 210, 21],⟨areaIndex (0,3,9),true,(324989/1000000)⟩⟩, .regular ⟨.polynomial 28,[19, 211, 180],⟨areaIndex (0,5,9),true,(150281/500000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 205, 195],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩, .regular ⟨.polynomial 30,[206, 202, 16],⟨areaIndex (1,4,8),true,(6029/20000)⟩⟩,
   .regular ⟨.polynomial 31,[205, 203, 27],⟨areaIndex (1,5,8),true,(154791/500000)⟩⟩, .regular ⟨.polynomial 32,[13, 37, 190],⟨areaIndex (2,3,4),true,(75909/250000)⟩⟩,
   .regular ⟨.polynomial 33,[199, 197, 28],⟨areaIndex (2,4,5),true,(20311/62500)⟩⟩, .regular ⟨.polynomial 34,[198, 23, 186],⟨areaIndex (2,5,9),true,(310761/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(310761/1000000)⟩, ⟨areaIndex (2,4,5),true,(20311/62500)⟩, ⟨areaIndex (2,3,4),true,(75909/250000)⟩,
   ⟨areaIndex (1,5,8),true,(154791/500000)⟩, ⟨areaIndex (1,4,8),true,(6029/20000)⟩, ⟨areaIndex (1,2,4),true,(300949/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(150281/500000)⟩, ⟨areaIndex (0,3,9),true,(324989/1000000)⟩, ⟨areaIndex (0,1,8),true,(81083/250000)⟩,
   ⟨areaIndex (1,3,4),true,(701197/1000000)⟩, ⟨areaIndex (2,4,9),true,(192143/1000000)⟩, ⟨areaIndex (0,3,5),true,(172531/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 1,[193, 191, 27],⟨areaIndex (3,4,5),true,(59811/200000)⟩⟩, .regular ⟨.polynomial 2,[6, 50, 216, 10, 176],⟨areaIndex (1,2,3),true,(7583/62500)⟩⟩,
   .regular ⟨.polynomial 35,[11, 209, 50, 213, 19],⟨areaIndex (1,3,7),true,(69477/500000)⟩⟩, .regular ⟨.polynomial 3,[1, 195, 12, 206, 35],⟨areaIndex (1,3,9),true,(146521/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 195, 208, 197, 175],⟨areaIndex (2,3,8),true,(115051/1000000)⟩⟩, .regular ⟨.polynomial 6,[209, 197, 208, 4, 37],⟨areaIndex (3,5,9),true,(21301/100000)⟩⟩,
   .regular ⟨.polynomial 7,[42, 5, 229, 15, 187],⟨areaIndex (1,4,5),true,(62381/500000)⟩⟩, .regular ⟨.polynomial 36,[0, 200, 11, 6, 185],⟨areaIndex (4,5,8),true,(56889/500000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 34, 7, 234, 9, 233, 42],⟨areaIndex (0,4,7),true,(26457/200000)⟩⟩, .regular ⟨.polynomial 38,[3, 37, 9, 6, 212, 218, 43],⟨areaIndex (1,7,9),true,(108763/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 10, 202, 45, 6, 11, 44],⟨areaIndex (1,4,9),true,(425123/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 212, 11, 34, 214, 41, 45],⟨areaIndex (4,7,9),true,(18937/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(18937/100000)⟩, ⟨areaIndex (1,4,9),true,(425123/1000000)⟩, ⟨areaIndex (1,7,9),true,(108763/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(26457/200000)⟩, ⟨areaIndex (4,5,8),true,(56889/500000)⟩, ⟨areaIndex (1,4,5),true,(62381/500000)⟩,
   ⟨areaIndex (3,5,9),true,(21301/100000)⟩, ⟨areaIndex (2,3,8),true,(115051/1000000)⟩, ⟨areaIndex (1,3,9),true,(146521/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(69477/500000)⟩, ⟨areaIndex (1,2,3),true,(7583/62500)⟩, ⟨areaIndex (3,4,5),true,(59811/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 40,[216, 200, 12, 205, 215, 4, 181],⟨areaIndex (2,4,8),true,(24019/250000)⟩⟩, .regular ⟨.polynomial 42,[4, 231, 1],⟨areaIndex (0,4,9),true,(82931/200000)⟩⟩,
   .regular ⟨.polynomial 45,[223, 4, 201],⟨areaIndex (1,5,9),true,(294763/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 2, 208],⟨areaIndex (2,3,4),true,(304127/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[209, 207, 8],⟨areaIndex (3,4,5),true,(149889/500000)⟩⟩, .support 20 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [25, 34] ⟨areaIndex (0,1,4),true,(137607/1000000)⟩,
   .regular ⟨.polynomial 43,[16],⟨areaIndex (1,2,5),true,(7583/62500)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(350111/500000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(695873/1000000)⟩⟩, .regular ⟨.polynomial 22,[22],⟨areaIndex (2,3,4),false,(42189/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[208, 19, 247, 42, 35, 25, 213],⟨areaIndex (5,7,8),true,(15517/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[206, 48, 248, 249, 246, 24, 6],⟨areaIndex (4,5,7),true,(139241/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(139241/1000000)⟩, ⟨areaIndex (5,7,8),true,(15517/125000)⟩, ⟨areaIndex (2,3,4),false,(42189/62500)⟩,
   ⟨areaIndex (2,4,5),false,(695873/1000000)⟩, ⟨areaIndex (2,3,5),false,(350111/500000)⟩, ⟨areaIndex (1,2,5),true,(7583/62500)⟩,
   ⟨areaIndex (0,1,4),true,(137607/1000000)⟩, ⟨areaIndex (3,4,5),true,(149889/500000)⟩, ⟨areaIndex (2,3,4),true,(304127/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(294763/1000000)⟩, ⟨areaIndex (0,4,9),true,(82931/200000)⟩, ⟨areaIndex (2,4,8),true,(24019/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[206, 225, 15, 250, 31, 227, 216],⟨areaIndex (3,7,9),true,(34761/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[207, 226, 16, 251, 43, 39, 213],⟨areaIndex (7,8,9),true,(31507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[205, 14, 244, 17, 257, 31, 241],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[205, 220, 31, 75, 20, 10],⟨areaIndex (4,5,8),true,(57011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[203, 16, 18, 239, 257, 251, 34],⟨areaIndex (0,5,7),true,(14323/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[154, 6, 236, 238, 27, 233, 24],⟨areaIndex (2,3,7),true,(76361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[155, 7, 237, 239, 245, 30, 44],⟨areaIndex (2,7,9),true,(12549/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[205, 218, 21, 240, 40, 14, 223],⟨areaIndex (3,4,7),true,(322443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[206, 219, 22, 241, 36, 4, 220],⟨areaIndex (4,7,8),true,(115673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[48, 10, 45, 232, 264, 262, 41],⟨areaIndex (0,1,7),true,(129541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[205, 6, 225, 227, 259, 25, 5],⟨areaIndex (0,7,8),true,(25681/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[206, 7, 226, 228, 42, 21, 41],⟨areaIndex (0,8,9),true,(161787/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(161787/500000)⟩, ⟨areaIndex (0,7,8),true,(25681/250000)⟩, ⟨areaIndex (0,1,7),true,(129541/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(115673/1000000)⟩, ⟨areaIndex (3,4,7),true,(322443/1000000)⟩, ⟨areaIndex (2,7,9),true,(12549/100000)⟩,
   ⟨areaIndex (2,3,7),true,(76361/500000)⟩, ⟨areaIndex (0,5,7),true,(14323/125000)⟩, ⟨areaIndex (4,5,8),true,(57011/500000)⟩,
   ⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (7,8,9),true,(31507/250000)⟩, ⟨areaIndex (3,7,9),true,(34761/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[207, 8, 227, 229, 214, 29],⟨areaIndex (1,4,8),false,(588617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[208, 9, 228, 230, 33, 26, 22],⟨areaIndex (1,8,9),true,(42943/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[209, 10, 229, 231, 22, 242],⟨areaIndex (2,3,8),true,(115129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[210, 11, 230, 232, 19, 18],⟨areaIndex (2,5,8),false,(587657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[211, 12, 231, 233, 243, 50, 40],⟨areaIndex (2,8,9),true,(143629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[211, 229, 231, 234, 52, 264, 47],⟨areaIndex (0,5,8),true,(8217/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[212, 230, 232, 235, 246, 43, 42],⟨areaIndex (2,5,8),true,(65367/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[213, 231, 233, 236, 13, 244, 12],⟨areaIndex (2,7,8),true,(26339/250000)⟩⟩,
   .support 23 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [50, 224] ⟨areaIndex (0,3,5),true,(172651/1000000)⟩, .support 24 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [45, 24] ⟨areaIndex (2,4,9),true,(193843/1000000)⟩,
   .regular ⟨.polynomial 26,[12, 11, 253],⟨areaIndex (0,1,8),true,(65053/200000)⟩⟩, .regular ⟨.polynomial 27,[272, 265, 22],⟨areaIndex (0,3,9),true,(81261/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(81261/250000)⟩, ⟨areaIndex (0,1,8),true,(65053/200000)⟩, ⟨areaIndex (2,4,9),true,(193843/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(172651/1000000)⟩, ⟨areaIndex (2,7,8),true,(26339/250000)⟩, ⟨areaIndex (2,5,8),true,(65367/200000)⟩,
   ⟨areaIndex (0,5,8),true,(8217/62500)⟩, ⟨areaIndex (2,8,9),true,(143629/1000000)⟩, ⟨areaIndex (2,5,8),false,(587657/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(115129/1000000)⟩, ⟨areaIndex (1,8,9),true,(42943/200000)⟩, ⟨areaIndex (1,4,8),false,(588617/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 28,[19, 266, 235],⟨areaIndex (0,5,9),true,(37573/125000)⟩⟩, .regular ⟨.polynomial 29,[22, 260, 250],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[261, 257, 17],⟨areaIndex (1,4,8),true,(301673/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 38, 244],⟨areaIndex (2,3,4),true,(60841/200000)⟩⟩,
   .regular ⟨.polynomial 33,[253, 251, 28],⟨areaIndex (2,4,5),true,(325241/1000000)⟩⟩, .regular ⟨.polynomial 34,[252, 22, 240],⟨areaIndex (2,5,9),true,(31149/100000)⟩⟩,
   .regular ⟨.polynomial 1,[247, 245, 26],⟨areaIndex (3,4,5),true,(150011/500000)⟩⟩, .regular ⟨.polynomial 2,[5, 51, 270, 64, 230],⟨areaIndex (1,2,3),true,(122229/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 248, 65, 259, 34],⟨areaIndex (1,3,9),true,(1177/8000)⟩⟩, .regular ⟨.polynomial 5,[5, 248, 261, 250, 228],⟨areaIndex (2,3,8),true,(57571/500000)⟩⟩,
   .regular ⟨.polynomial 6,[262, 250, 261, 3, 36],⟨areaIndex (3,5,9),true,(5337/25000)⟩⟩, .regular ⟨.polynomial 7,[41, 4, 282, 68, 240],⟨areaIndex (1,4,5),true,(125461/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(125461/1000000)⟩, ⟨areaIndex (3,5,9),true,(5337/25000)⟩, ⟨areaIndex (2,3,8),true,(57571/500000)⟩,
   ⟨areaIndex (1,3,9),true,(1177/8000)⟩, ⟨areaIndex (1,2,3),true,(122229/1000000)⟩, ⟨areaIndex (3,4,5),true,(150011/500000)⟩,
   ⟨areaIndex (2,5,9),true,(31149/100000)⟩, ⟨areaIndex (2,4,5),true,(325241/1000000)⟩, ⟨areaIndex (2,3,4),true,(60841/200000)⟩,
   ⟨areaIndex (1,4,8),true,(301673/1000000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (0,5,9),true,(37573/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 46,[10, 248, 9, 14, 235],⟨areaIndex (2,4,8),true,(96687/1000000)⟩⟩, .regular ⟨.polynomial 36,[1, 254, 10, 6, 239],⟨areaIndex (4,5,8),true,(28563/250000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 33, 7, 288, 9, 287, 42],⟨areaIndex (0,4,7),true,(16603/125000)⟩⟩, .regular ⟨.polynomial 44,[72, 9, 255, 44, 6, 10, 43],⟨areaIndex (1,4,9),true,(428603/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[271, 10, 38, 45, 26, 263, 24],⟨areaIndex (1,7,9),true,(54647/500000)⟩⟩, .regular ⟨.polynomial 15,[6, 266, 11, 33, 268, 41, 45],⟨areaIndex (4,7,9),true,(190283/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 284, 0],⟨areaIndex (0,4,9),true,(416107/1000000)⟩⟩, .regular ⟨.polynomial 45,[276, 2, 254],⟨areaIndex (1,5,9),true,(147647/500000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 7, 261],⟨areaIndex (2,3,4),true,(304829/1000000)⟩⟩, .regular ⟨.polynomial 19,[262, 260, 7],⟨areaIndex (3,4,5),true,(75063/250000)⟩⟩,
   .support 20 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [23, 33] ⟨areaIndex (0,1,4),true,(2158/15625)⟩, .regular ⟨.polynomial 43,[15],⟨areaIndex (1,2,5),true,(122229/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(122229/1000000)⟩, ⟨areaIndex (0,1,4),true,(2158/15625)⟩, ⟨areaIndex (3,4,5),true,(75063/250000)⟩,
   ⟨areaIndex (2,3,4),true,(304829/1000000)⟩, ⟨areaIndex (1,5,9),true,(147647/500000)⟩, ⟨areaIndex (0,4,9),true,(416107/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(190283/1000000)⟩, ⟨areaIndex (1,7,9),true,(54647/500000)⟩, ⟨areaIndex (1,4,9),true,(428603/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(16603/125000)⟩, ⟨areaIndex (4,5,8),true,(28563/250000)⟩, ⟨areaIndex (2,4,8),true,(96687/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(174937/250000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(695171/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[21],⟨areaIndex (2,3,4),false,(674759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[258, 45, 300, 301, 298, 22, 5],⟨areaIndex (4,5,7),true,(139319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[259, 46, 301, 302, 34, 33, 267],⟨areaIndex (5,7,8),true,(62151/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[259, 278, 14, 303, 29, 280, 269],⟨areaIndex (3,7,9),true,(2781/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[260, 279, 15, 304, 42, 37, 266],⟨areaIndex (7,8,9),true,(31591/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[258, 13, 297, 16, 310, 29, 294],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[258, 273, 29, 128, 20, 10],⟨areaIndex (4,5,8),true,(114329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[256, 15, 16, 292, 310, 304, 32],⟨areaIndex (0,5,7),true,(57293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[207, 5, 289, 291, 26, 286, 24],⟨areaIndex (2,3,7),true,(30587/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[208, 6, 290, 292, 298, 29, 42],⟨areaIndex (2,7,9),true,(125721/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(125721/1000000)⟩, ⟨areaIndex (2,3,7),true,(30587/200000)⟩, ⟨areaIndex (0,5,7),true,(57293/500000)⟩,
   ⟨areaIndex (4,5,8),true,(114329/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (7,8,9),true,(31591/250000)⟩,
   ⟨areaIndex (3,7,9),true,(2781/20000)⟩, ⟨areaIndex (5,7,8),true,(62151/500000)⟩, ⟨areaIndex (4,5,7),true,(139319/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(674759/1000000)⟩, ⟨areaIndex (2,4,5),false,(695171/1000000)⟩, ⟨areaIndex (2,3,5),false,(174937/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[258, 271, 19, 293, 93, 14, 276],⟨areaIndex (3,4,7),true,(80627/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[259, 272, 20, 294, 34, 4, 273],⟨areaIndex (4,7,8),true,(57871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[46, 9, 42, 285, 317, 315, 39],⟨areaIndex (0,1,7),true,(129757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[258, 6, 278, 280, 312, 24, 5],⟨areaIndex (0,7,8),true,(102811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[259, 7, 279, 281, 40, 21, 39],⟨areaIndex (0,8,9),true,(80961/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[260, 8, 280, 282, 267, 29],⟨areaIndex (1,4,8),false,(117701/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[261, 9, 281, 283, 33, 26, 22],⟨areaIndex (1,8,9),true,(215767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[262, 10, 282, 284, 22, 295],⟨areaIndex (2,3,8),true,(57621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[263, 11, 283, 285, 19, 18],⟨areaIndex (2,5,8),false,(293611/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[264, 12, 284, 286, 296, 47, 39],⟨areaIndex (2,8,9),true,(72009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[264, 282, 284, 287, 49, 317, 45],⟨areaIndex (0,5,8),true,(131491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[265, 283, 285, 288, 299, 42, 41],⟨areaIndex (2,5,8),true,(81851/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(81851/250000)⟩, ⟨areaIndex (0,5,8),true,(131491/1000000)⟩, ⟨areaIndex (2,8,9),true,(72009/500000)⟩,
   ⟨areaIndex (2,5,8),false,(293611/500000)⟩, ⟨areaIndex (2,3,8),true,(57621/500000)⟩, ⟨areaIndex (1,8,9),true,(215767/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(117701/200000)⟩, ⟨areaIndex (0,8,9),true,(80961/250000)⟩, ⟨areaIndex (0,7,8),true,(102811/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(129757/1000000)⟩, ⟨areaIndex (4,7,8),true,(57871/500000)⟩, ⟨areaIndex (3,4,7),true,(80627/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[266, 284, 286, 289, 13, 297, 12],⟨areaIndex (2,7,8),true,(13177/125000)⟩⟩, .support 23 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [48, 277] ⟨areaIndex (0,3,5),true,(21583/125000)⟩,
   .support 24 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [44, 24] ⟨areaIndex (2,4,9),true,(12151/62500)⟩, .regular ⟨.polynomial 26,[12, 11, 306],⟨areaIndex (0,1,8),true,(5087/15625)⟩⟩,
   .regular ⟨.polynomial 27,[325, 318, 22],⟨areaIndex (0,3,9),true,(6501/20000)⟩⟩, .regular ⟨.polynomial 28,[19, 319, 288],⟨areaIndex (0,5,9),true,(150293/500000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 313, 303],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 30,[314, 310, 17],⟨areaIndex (1,4,8),true,(150871/500000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 43, 297],⟨areaIndex (2,3,4),true,(304929/1000000)⟩⟩, .regular ⟨.polynomial 33,[306, 304, 29],⟨areaIndex (2,4,5),true,(325319/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[305, 22, 293],⟨areaIndex (2,5,9),true,(311721/1000000)⟩⟩, .regular ⟨.polynomial 1,[300, 298, 26],⟨areaIndex (3,4,5),true,(300329/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(300329/1000000)⟩, ⟨areaIndex (2,5,9),true,(311721/1000000)⟩, ⟨areaIndex (2,4,5),true,(325319/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(304929/1000000)⟩, ⟨areaIndex (1,4,8),true,(150871/500000)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩,
   ⟨areaIndex (0,5,9),true,(150293/500000)⟩, ⟨areaIndex (0,3,9),true,(6501/20000)⟩, ⟨areaIndex (0,1,8),true,(5087/15625)⟩,
   ⟨areaIndex (2,4,9),true,(12151/62500)⟩, ⟨areaIndex (0,3,5),true,(21583/125000)⟩, ⟨areaIndex (2,7,8),true,(13177/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 2,[5, 51, 323, 117, 283],⟨areaIndex (1,2,3),true,(1913/15625)⟩⟩, .regular ⟨.polynomial 3,[0, 301, 118, 312, 34],⟨areaIndex (1,3,9),true,(147267/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 301, 314, 303, 281],⟨areaIndex (2,3,8),true,(57629/500000)⟩⟩, .regular ⟨.polynomial 6,[315, 303, 314, 3, 36],⟨areaIndex (3,5,9),true,(106803/500000)⟩⟩,
   .regular ⟨.polynomial 7,[41, 4, 335, 121, 293],⟨areaIndex (1,4,5),true,(125689/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 301, 9, 14, 288],⟨areaIndex (2,4,8),true,(19379/200000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 307, 10, 6, 292],⟨areaIndex (4,5,8),true,(57201/500000)⟩⟩, .regular ⟨.polynomial 37,[10, 33, 7, 341, 9, 340, 42],⟨areaIndex (0,4,7),true,(33271/250000)⟩⟩,
   .regular ⟨.polynomial 44,[125, 9, 308, 44, 6, 10, 43],⟨areaIndex (1,4,9),true,(214783/500000)⟩⟩, .regular ⟨.polynomial 47,[324, 10, 38, 45, 26, 316, 24],⟨areaIndex (1,7,9),true,(54921/500000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 319, 11, 33, 321, 42, 45],⟨areaIndex (4,7,9),true,(7623/40000)⟩⟩, .regular ⟨.polynomial 42,[3, 337, 0],⟨areaIndex (0,4,9),true,(416659/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(416659/1000000)⟩, ⟨areaIndex (4,7,9),true,(7623/40000)⟩, ⟨areaIndex (1,7,9),true,(54921/500000)⟩,
   ⟨areaIndex (1,4,9),true,(214783/500000)⟩, ⟨areaIndex (0,4,7),true,(33271/250000)⟩, ⟨areaIndex (4,5,8),true,(57201/500000)⟩,
   ⟨areaIndex (2,4,8),true,(19379/200000)⟩, ⟨areaIndex (1,4,5),true,(125689/1000000)⟩, ⟨areaIndex (3,5,9),true,(106803/500000)⟩,
   ⟨areaIndex (2,3,8),true,(57629/500000)⟩, ⟨areaIndex (1,3,9),true,(147267/1000000)⟩, ⟨areaIndex (1,2,3),true,(1913/15625)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 45,[329, 2, 307],⟨areaIndex (1,5,9),true,(147921/500000)⟩⟩, .regular ⟨.polynomial 18,[10, 7, 314],⟨areaIndex (2,3,4),true,(305153/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[315, 313, 7],⟨areaIndex (3,4,5),true,(150201/500000)⟩⟩, .support 20 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [23, 33] ⟨areaIndex (0,1,4),true,(138277/1000000)⟩,
   .regular ⟨.polynomial 43,[15],⟨areaIndex (1,2,5),true,(1913/15625)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(349799/500000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(694847/1000000)⟩⟩, .regular ⟨.polynomial 22,[21],⟨areaIndex (2,3,4),false,(674681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[311, 45, 353, 354, 351, 22, 5],⟨areaIndex (4,5,7),true,(139343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[312, 46, 354, 355, 34, 33, 320],⟨areaIndex (5,7,8),true,(199/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[312, 331, 14, 356, 29, 333, 322],⟨areaIndex (3,7,9),true,(139051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[313, 332, 15, 357, 42, 37, 319],⟨areaIndex (7,8,9),true,(126471/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(126471/1000000)⟩, ⟨areaIndex (3,7,9),true,(139051/1000000)⟩, ⟨areaIndex (5,7,8),true,(199/1600)⟩,
   ⟨areaIndex (4,5,7),true,(139343/1000000)⟩, ⟨areaIndex (2,3,4),false,(674681/1000000)⟩, ⟨areaIndex (2,4,5),false,(694847/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(349799/500000)⟩, ⟨areaIndex (1,2,5),true,(1913/15625)⟩, ⟨areaIndex (0,1,4),true,(138277/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(150201/500000)⟩, ⟨areaIndex (2,3,4),true,(305153/1000000)⟩, ⟨areaIndex (1,5,9),true,(147921/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[310, 325, 28, 180, 19, 9],⟨areaIndex (4,5,8),true,(114427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[308, 14, 15, 344, 362, 356, 31],⟨areaIndex (0,5,7),true,(114587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[259, 4, 341, 343, 25, 338, 23],⟨areaIndex (2,3,7),true,(153051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[260, 5, 342, 344, 350, 28, 41],⟨areaIndex (2,7,9),true,(125797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[310, 323, 18, 345, 145, 13, 328],⟨areaIndex (3,4,7),true,(161269/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[311, 324, 19, 346, 33, 4, 325],⟨areaIndex (4,7,8),true,(28943/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[45, 8, 41, 337, 369, 367, 38],⟨areaIndex (0,1,7),true,(16229/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[310, 6, 330, 332, 364, 23, 5],⟨areaIndex (0,7,8),true,(25713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[311, 7, 331, 333, 39, 20, 38],⟨areaIndex (0,8,9),true,(323939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[312, 8, 332, 334, 319, 28],⟨areaIndex (1,4,8),false,(588469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[313, 9, 333, 335, 32, 25, 21],⟨areaIndex (1,8,9),true,(43221/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[314, 10, 334, 336, 21, 347],⟨areaIndex (2,3,8),true,(115293/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(115293/1000000)⟩, ⟨areaIndex (1,8,9),true,(43221/200000)⟩, ⟨areaIndex (1,4,8),false,(588469/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(323939/1000000)⟩, ⟨areaIndex (0,7,8),true,(25713/250000)⟩, ⟨areaIndex (0,1,7),true,(16229/125000)⟩,
   ⟨areaIndex (4,7,8),true,(28943/250000)⟩, ⟨areaIndex (3,4,7),true,(161269/500000)⟩, ⟨areaIndex (2,7,9),true,(125797/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(153051/1000000)⟩, ⟨areaIndex (0,5,7),true,(114587/1000000)⟩, ⟨areaIndex (4,5,8),true,(114427/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[315, 11, 335, 337, 18, 17],⟨areaIndex (2,5,8),false,(587069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[316, 12, 336, 338, 348, 46, 38],⟨areaIndex (2,8,9),true,(72073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[316, 334, 336, 339, 48, 369, 44],⟨areaIndex (0,5,8),true,(131493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[317, 335, 337, 340, 351, 41, 40],⟨areaIndex (2,5,8),true,(327583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[318, 336, 338, 341, 13, 349, 12],⟨areaIndex (2,7,8),true,(52721/500000)⟩⟩, .support 24 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [42, 22] ⟨areaIndex (2,4,9),true,(38923/200000)⟩,
   .regular ⟨.polynomial 26,[11, 10, 357],⟨areaIndex (0,1,8),true,(81421/250000)⟩⟩, .regular ⟨.polynomial 27,[376, 369, 20],⟨areaIndex (0,3,9),true,(325051/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 370, 339],⟨areaIndex (0,5,9),true,(300587/1000000)⟩⟩, .regular ⟨.polynomial 30,[364, 360, 15],⟨areaIndex (1,4,8),true,(75443/250000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 40, 347],⟨areaIndex (2,3,4),true,(76297/250000)⟩⟩, .regular ⟨.polynomial 33,[356, 354, 26],⟨areaIndex (2,4,5),true,(325343/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(325343/1000000)⟩, ⟨areaIndex (2,3,4),true,(76297/250000)⟩, ⟨areaIndex (1,4,8),true,(75443/250000)⟩,
   ⟨areaIndex (0,5,9),true,(300587/1000000)⟩, ⟨areaIndex (0,3,9),true,(325051/1000000)⟩, ⟨areaIndex (0,1,8),true,(81421/250000)⟩,
   ⟨areaIndex (2,4,9),true,(38923/200000)⟩, ⟨areaIndex (2,7,8),true,(52721/500000)⟩, ⟨areaIndex (2,5,8),true,(327583/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(131493/1000000)⟩, ⟨areaIndex (2,8,9),true,(72073/500000)⟩, ⟨areaIndex (2,5,8),false,(587069/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 34,[355, 20, 343],⟨areaIndex (2,5,9),true,(311797/1000000)⟩⟩, .regular ⟨.polynomial 1,[350, 348, 24],⟨areaIndex (3,4,5),true,(300427/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 48, 373, 167, 333],⟨areaIndex (1,2,3),true,(1531/12500)⟩⟩, .regular ⟨.polynomial 3,[0, 351, 168, 362, 31],⟨areaIndex (1,3,9),true,(18413/125000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 351, 364, 353, 331],⟨areaIndex (2,3,8),true,(115299/1000000)⟩⟩, .regular ⟨.polynomial 6,[365, 353, 364, 3, 33],⟨areaIndex (3,5,9),true,(53411/250000)⟩⟩,
   .regular ⟨.polynomial 7,[38, 4, 385, 171, 343],⟨areaIndex (1,4,5),true,(125763/1000000)⟩⟩, .regular ⟨.polynomial 46,[60, 351, 9, 13, 338],⟨areaIndex (2,4,8),true,(96969/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 357, 10, 6, 342],⟨areaIndex (4,5,8),true,(114453/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 31, 7, 391, 9, 390, 39],⟨areaIndex (0,4,7),true,(33293/250000)⟩⟩,
   .regular ⟨.polynomial 44,[175, 9, 358, 41, 6, 10, 40],⟨areaIndex (1,4,9),true,(214919/500000)⟩⟩, .regular ⟨.polynomial 47,[374, 10, 35, 42, 24, 366, 22],⟨areaIndex (1,7,9),true,(55001/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(55001/500000)⟩, ⟨areaIndex (1,4,9),true,(214919/500000)⟩, ⟨areaIndex (0,4,7),true,(33293/250000)⟩,
   ⟨areaIndex (4,5,8),true,(114453/1000000)⟩, ⟨areaIndex (2,4,8),true,(96969/1000000)⟩, ⟨areaIndex (1,4,5),true,(125763/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(53411/250000)⟩, ⟨areaIndex (2,3,8),true,(115299/1000000)⟩, ⟨areaIndex (1,3,9),true,(18413/125000)⟩,
   ⟨areaIndex (1,2,3),true,(1531/12500)⟩, ⟨areaIndex (3,4,5),true,(300427/1000000)⟩, ⟨areaIndex (2,5,9),true,(311797/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 15,[6, 369, 11, 31, 371, 39, 42],⟨areaIndex (4,7,9),true,(11917/62500)⟩⟩, .regular ⟨.polynomial 42,[3, 387, 0],⟨areaIndex (0,4,9),true,(104211/250000)⟩⟩,
   .regular ⟨.polynomial 45,[379, 2, 357],⟨areaIndex (1,5,9),true,(148001/500000)⟩⟩, .regular ⟨.polynomial 18,[10, 7, 364],⟨areaIndex (2,3,4),true,(76317/250000)⟩⟩,
   .regular ⟨.polynomial 19,[365, 363, 7],⟨areaIndex (3,4,5),true,(300453/1000000)⟩⟩, .support 20 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [22, 31] ⟨areaIndex (0,1,4),true,(69169/500000)⟩,
   .regular ⟨.polynomial 43,[15],⟨areaIndex (1,2,5),true,(1531/12500)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(699547/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(173683/250000)⟩⟩, .regular ⟨.polynomial 22,[21],⟨areaIndex (2,3,4),false,(674657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[361, 43, 403, 404, 401, 22, 5],⟨areaIndex (4,5,7),true,(139351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[362, 44, 404, 405, 32, 31, 370],⟨areaIndex (5,7,8),true,(124399/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(124399/1000000)⟩, ⟨areaIndex (4,5,7),true,(139351/1000000)⟩, ⟨areaIndex (2,3,4),false,(674657/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(173683/250000)⟩, ⟨areaIndex (2,3,5),false,(699547/1000000)⟩, ⟨areaIndex (1,2,5),true,(1531/12500)⟩,
   ⟨areaIndex (0,1,4),true,(69169/500000)⟩, ⟨areaIndex (3,4,5),true,(300453/1000000)⟩, ⟨areaIndex (2,3,4),true,(76317/250000)⟩,
   ⟨areaIndex (1,5,9),true,(148001/500000)⟩, ⟨areaIndex (0,4,9),true,(104211/250000)⟩, ⟨areaIndex (4,7,9),true,(11917/62500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[362, 381, 14, 406, 39, 34, 368],⟨areaIndex (7,8,9),true,(126507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[359, 374, 27, 229, 18, 8],⟨areaIndex (4,5,8),true,(57231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[307, 2, 389, 391, 23, 386, 21],⟨areaIndex (2,3,7),true,(153089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[308, 3, 390, 392, 398, 26, 37],⟨areaIndex (2,7,9),true,(62911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[358, 371, 16, 393, 30, 2, 372],⟨areaIndex (4,7,8),true,(115783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[40, 5, 36, 384, 416, 414, 34],⟨areaIndex (0,1,7),true,(6493/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[357, 4, 377, 379, 411, 20, 52],⟨areaIndex (0,7,8),true,(51433/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[358, 5, 378, 380, 35, 17, 34],⟨areaIndex (0,8,9),true,(323971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[359, 6, 379, 381, 366, 25],⟨areaIndex (1,4,8),false,(588457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[360, 7, 380, 382, 29, 22, 18],⟨areaIndex (1,8,9),true,(216199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[361, 8, 381, 383, 18, 394],⟨areaIndex (2,3,8),true,(7207/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[362, 9, 382, 384, 15, 14],⟨areaIndex (2,5,8),false,(73377/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(73377/125000)⟩, ⟨areaIndex (2,3,8),true,(7207/62500)⟩, ⟨areaIndex (1,8,9),true,(216199/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(588457/1000000)⟩, ⟨areaIndex (0,8,9),true,(323971/1000000)⟩, ⟨areaIndex (0,7,8),true,(51433/500000)⟩,
   ⟨areaIndex (0,1,7),true,(6493/50000)⟩, ⟨areaIndex (4,7,8),true,(115783/1000000)⟩, ⟨areaIndex (2,7,9),true,(62911/500000)⟩,
   ⟨areaIndex (2,3,7),true,(153089/1000000)⟩, ⟨areaIndex (4,5,8),true,(57231/500000)⟩, ⟨areaIndex (7,8,9),true,(126507/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[363, 10, 383, 385, 395, 42, 35],⟨areaIndex (2,8,9),true,(14419/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[363, 381, 383, 386, 397, 37, 36],⟨areaIndex (2,5,8),true,(163821/500000)⟩⟩,
   .support 24 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [37, 17] ⟨areaIndex (2,4,9),true,(97341/500000)⟩, .regular ⟨.polynomial 26,[9, 8, 402],⟨areaIndex (0,1,8),true,(162863/500000)⟩⟩,
   .regular ⟨.polynomial 30,[407, 403, 11],⟨areaIndex (1,4,8),true,(301783/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 33, 390],⟨areaIndex (2,3,4),true,(305281/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[399, 397, 19],⟨areaIndex (2,4,5),true,(325351/1000000)⟩⟩, .regular ⟨.polynomial 34,[398, 15, 386],⟨areaIndex (2,5,9),true,(155911/500000)⟩⟩,
   .regular ⟨.polynomial 1,[393, 391, 18],⟨areaIndex (3,4,5),true,(150231/500000)⟩⟩, .regular ⟨.polynomial 2,[98, 41, 416, 210, 376],⟨areaIndex (1,2,3),true,(122493/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 394, 211, 405, 24],⟨areaIndex (1,3,9),true,(73657/500000)⟩⟩, .regular ⟨.polynomial 5,[5, 394, 407, 396, 374],⟨areaIndex (2,3,8),true,(57657/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(57657/500000)⟩, ⟨areaIndex (1,3,9),true,(73657/500000)⟩, ⟨areaIndex (1,2,3),true,(122493/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(150231/500000)⟩, ⟨areaIndex (2,5,9),true,(155911/500000)⟩, ⟨areaIndex (2,4,5),true,(325351/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(305281/1000000)⟩, ⟨areaIndex (1,4,8),true,(301783/1000000)⟩, ⟨areaIndex (0,1,8),true,(162863/500000)⟩,
   ⟨areaIndex (2,4,9),true,(97341/500000)⟩, ⟨areaIndex (2,5,8),true,(163821/500000)⟩, ⟨areaIndex (2,8,9),true,(14419/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 7,[30, 3, 427, 213, 385],⟨areaIndex (1,4,5),true,(125791/1000000)⟩⟩, .regular ⟨.polynomial 46,[102, 393, 8, 10, 380],⟨areaIndex (2,4,8),true,(48497/500000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 399, 9, 5, 384],⟨areaIndex (4,5,8),true,(14309/125000)⟩⟩, .regular ⟨.polynomial 37,[9, 73, 6, 433, 8, 432, 31],⟨areaIndex (0,4,7),true,(133203/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[217, 8, 400, 33, 5, 9, 32],⟨areaIndex (1,4,9),true,(2687/6250)⟩⟩, .regular ⟨.polynomial 47,[416, 9, 28, 34, 19, 408, 17],⟨areaIndex (1,7,9),true,(110049/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[419, 0, 397],⟨areaIndex (1,5,9),true,(296049/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 5, 404],⟨areaIndex (2,3,4),true,(76327/250000)⟩⟩,
   .regular ⟨.polynomial 19,[405, 403, 5],⟨areaIndex (3,4,5),true,(37559/125000)⟩⟩, .support 20 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [17, 24] ⟨areaIndex (0,1,4),true,(138359/1000000)⟩,
   .regular ⟨.polynomial 43,[12],⟨areaIndex (1,2,5),true,(122493/1000000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(87441/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(87441/125000)⟩, ⟨areaIndex (1,2,5),true,(122493/1000000)⟩, ⟨areaIndex (0,1,4),true,(138359/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(37559/125000)⟩, ⟨areaIndex (2,3,4),true,(76327/250000)⟩, ⟨areaIndex (1,5,9),true,(296049/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(110049/1000000)⟩, ⟨areaIndex (1,4,9),true,(2687/6250)⟩, ⟨areaIndex (0,4,7),true,(133203/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(14309/125000)⟩, ⟨areaIndex (2,4,8),true,(48497/500000)⟩, ⟨areaIndex (1,4,5),true,(125791/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(173673/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[400, 34, 442, 443, 70, 23, 408],⟨areaIndex (5,7,8),true,(124407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[400, 419, 10, 444, 30, 25, 406],⟨areaIndex (7,8,9),true,(126519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[397, 412, 22, 267, 14, 6],⟨areaIndex (4,5,8),true,(4579/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[345, 2, 427, 429, 435, 20, 27],⟨areaIndex (2,7,9),true,(12583/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[395, 408, 11, 430, 24, 1, 409],⟨areaIndex (4,7,8),true,(57893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[393, 2, 413, 415, 19, 13, 11],⟨areaIndex (1,8,9),true,(108113/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[394, 3, 414, 416, 7, 6],⟨areaIndex (2,5,8),false,(146749/250000)⟩⟩,
   .regular ⟨.polynomial 30,[435, 431, 2],⟨areaIndex (1,4,8),true,(150893/500000)⟩⟩, .regular ⟨.polynomial 34,[424, 4, 412],⟨areaIndex (2,5,9),true,(31183/100000)⟩⟩,
   .regular ⟨.polynomial 1,[419, 417, 6],⟨areaIndex (3,4,5),true,(12019/40000)⟩⟩, .regular ⟨.polynomial 7,[13, 0, 450, 236, 408],⟨areaIndex (1,4,5),true,(629/5000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(629/5000)⟩, ⟨areaIndex (3,4,5),true,(12019/40000)⟩, ⟨areaIndex (2,5,9),true,(31183/100000)⟩,
   ⟨areaIndex (1,4,8),true,(150893/500000)⟩, ⟨areaIndex (2,5,8),false,(146749/250000)⟩, ⟨areaIndex (1,8,9),true,(108113/500000)⟩,
   ⟨areaIndex (4,7,8),true,(57893/500000)⟩, ⟨areaIndex (2,7,9),true,(12583/100000)⟩, ⟨areaIndex (4,5,8),true,(4579/40000)⟩,
   ⟨areaIndex (7,8,9),true,(126519/1000000)⟩, ⟨areaIndex (5,7,8),true,(124407/1000000)⟩, ⟨areaIndex (2,4,5),false,(173673/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 36,[0, 421, 3, 1, 406],⟨areaIndex (4,5,8),true,(57239/500000)⟩⟩, .regular ⟨.polynomial 47,[436, 3, 10, 14, 6, 428, 5],⟨areaIndex (1,7,9),true,(110063/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[423, 421, 1],⟨areaIndex (3,4,5),true,(150239/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[409, 424, 6, 279, 3, 0],⟨areaIndex (4,5,8),true,(114479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[406, 419, 2, 441, 241, 1, 424],⟨areaIndex (3,4,7),true,(40319/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[407, 420, 3, 442, 8, 1, 421],⟨areaIndex (4,7,8),true,(115787/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[445, 441, 0],⟨areaIndex (1,4,8),true,(301787/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(301787/1000000)⟩, ⟨areaIndex (4,7,8),true,(115787/1000000)⟩, ⟨areaIndex (3,4,7),true,(40319/125000)⟩,
   ⟨areaIndex (4,5,8),true,(114479/1000000)⟩, ⟨areaIndex (3,4,5),true,(150239/500000)⟩, ⟨areaIndex (1,7,9),true,(110063/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(57239/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(325051/1000000)⟩, ⟨areaIndex (1,3,4),true,(701197/1000000)⟩, ⟨areaIndex (1,4,8),true,(301787/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(40319/125000)⟩]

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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmmmpStage1
