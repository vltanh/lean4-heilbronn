module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(419911/500000)), ((21139/200000),(580603/1000000)), ((406669/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(181481/250000)), ((212863/1000000),(795589/1000000)), ((76939/200000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(291037/500000))]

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
  [⟨areaIndex (4,5,9),false,(189479336569/250000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,3,5),false,(962179783/1000000000)⟩, ⟨areaIndex (2,3,4),false,(433157209/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(95582731143/100000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(293619/500000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(449522289853/500000000000)⟩, ⟨areaIndex (0,1,8),false,(400361151167/500000000000)⟩, ⟨areaIndex (0,1,3),false,(439412874167/500000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (189479336569/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (293619/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (846296644443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (449522289853/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (400361151167/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (439412874167/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation31 : Relation := .fan (2,3,4) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,5) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,5,8) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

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

def relation44 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 5 1 3 4 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,5,7,9)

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
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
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
  [.regular ⟨.polynomial 0,[10, 41, 24],⟨areaIndex (1,3,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 1,[4, 25, 23],⟨areaIndex (4,5,8),false,(79607/200000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 45, 48, 47, 9],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 26, 48, 37, 8],⟨areaIndex (1,3,9),true,(6693/62500)⟩⟩,
   .regular ⟨.polynomial 4,[49, 26, 48, 28, 7],⟨areaIndex (1,3,8),true,(176747/1000000)⟩⟩, .regular ⟨.polynomial 5,[41, 27, 40, 29, 8],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 29, 40, 32, 11],⟨areaIndex (3,5,9),true,(81957/500000)⟩⟩, .regular ⟨.polynomial 7,[68, 33, 61, 52, 20],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 1, 59, 34, 8],⟨areaIndex (0,3,5),true,(1919/15625)⟩⟩, .regular ⟨.polynomial 9,[42, 2, 38, 35, 13],⟨areaIndex (4,5,9),true,(12843/100000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 32, 49, 34, 9],⟨areaIndex (4,5,8),true,(19871/200000)⟩⟩, .regular ⟨.polynomial 11,[45, 1, 40, 34, 12],⟨areaIndex (2,4,9),true,(55143/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(55143/500000)⟩, ⟨areaIndex (4,5,8),true,(19871/200000)⟩, ⟨areaIndex (4,5,9),true,(12843/100000)⟩,
   ⟨areaIndex (0,3,5),true,(1919/15625)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (3,5,9),true,(81957/500000)⟩,
   ⟨areaIndex (2,3,8),true,(13833/125000)⟩, ⟨areaIndex (1,3,8),true,(176747/1000000)⟩, ⟨areaIndex (1,3,9),true,(6693/62500)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (4,5,8),false,(79607/200000)⟩, ⟨areaIndex (1,3,8),false,(104461/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[57, 65, 38, 71, 4, 68, 21],⟨areaIndex (0,4,7),true,(101791/1000000)⟩⟩, .regular ⟨.polynomial 13,[39, 51, 35, 55, 37, 53, 11],⟨areaIndex (1,3,7),true,(54323/500000)⟩⟩,
   .regular ⟨.polynomial 14,[59, 41, 37, 61, 10, 46, 21],⟨areaIndex (2,3,7),true,(112319/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 47, 44, 40, 49, 35, 19],⟨areaIndex (4,7,9),true,(26433/250000)⟩⟩,
   .regular ⟨.polynomial 16,[73, 72, 1],⟨areaIndex (0,2,3),true,(298319/1000000)⟩⟩, .regular ⟨.polynomial 17,[27, 12, 41],⟨areaIndex (1,4,8),false,(312279/500000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 49, 42],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 19,[43, 41, 8],⟨areaIndex (3,4,5),true,(57071/200000)⟩⟩,
   .support 20 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [78, 2] ⟨areaIndex (0,1,4),true,(54333/500000)⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,5),false,(142929/200000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩, .regular ⟨.polynomial 22,[56],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(142929/200000)⟩,
   ⟨areaIndex (0,1,4),true,(54333/500000)⟩, ⟨areaIndex (3,4,5),true,(57071/200000)⟩, ⟨areaIndex (2,3,4),true,(37083/125000)⟩,
   ⟨areaIndex (1,4,8),false,(312279/500000)⟩, ⟨areaIndex (0,2,3),true,(298319/1000000)⟩, ⟨areaIndex (4,7,9),true,(26433/250000)⟩,
   ⟨areaIndex (2,3,7),true,(112319/1000000)⟩, ⟨areaIndex (1,3,7),true,(54323/500000)⟩, ⟨areaIndex (0,4,7),true,(101791/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,5,8, true⟩,[41, 10, 80, 83, 76, 63, 46],⟨areaIndex (5,7,8),true,(112683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[41, 63, 75, 84, 8, 22, 19],⟨areaIndex (2,3,7),true,(6259/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[41, 0, 82, 83, 80, 59, 6],⟨areaIndex (4,5,7),true,(66069/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[41, 59, 14, 84, 82, 61, 50],⟨areaIndex (3,7,9),true,(133879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[39, 12, 77, 15, 90, 76, 74],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, false⟩,[39, 53, 70, 24, 38, 37],⟨areaIndex (1,5,8),false,(50473/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[40, 54, 71, 25, 76, 64, 18],⟨areaIndex (2,8,9),true,(3013/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[41, 55, 72, 26, 23, 11],⟨areaIndex (4,5,8),true,(100543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[39, 16, 69, 74, 92, 86, 83],⟨areaIndex (0,5,7),true,(56171/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[3, 8, 71, 73, 30, 68, 27],⟨areaIndex (2,3,7),true,(5541/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[4, 9, 72, 74, 80, 63, 3],⟨areaIndex (2,7,9),true,(114813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[41, 53, 72, 75, 80, 15, 58],⟨areaIndex (3,4,7),true,(79999/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(79999/250000)⟩, ⟨areaIndex (2,7,9),true,(114813/1000000)⟩, ⟨areaIndex (2,3,7),true,(5541/40000)⟩,
   ⟨areaIndex (0,5,7),true,(56171/500000)⟩, ⟨areaIndex (4,5,8),true,(100543/1000000)⟩, ⟨areaIndex (2,8,9),true,(3013/31250)⟩,
   ⟨areaIndex (1,5,8),false,(50473/62500)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (3,7,9),true,(133879/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(66069/500000)⟩, ⟨areaIndex (2,3,7),true,(6259/50000)⟩, ⟨areaIndex (5,7,8),true,(112683/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[42, 54, 73, 76, 31, 58, 57],⟨areaIndex (3,7,8),true,(25287/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[43, 55, 74, 77, 78, 5, 56],⟨areaIndex (4,7,8),true,(111831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[14, 62, 69, 32, 16, 15],⟨areaIndex (2,5,8),false,(620729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[0, 14, 67, 69, 101, 99, 97],⟨areaIndex (0,1,7),true,(120867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[43, 8, 62, 64, 96, 27, 7],⟨areaIndex (0,7,8),true,(97479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[44, 9, 63, 65, 51, 33],⟨areaIndex (1,4,8),false,(591853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[45, 10, 64, 66, 51, 50],⟨areaIndex (1,5,8),false,(768337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[46, 11, 65, 67, 24, 78],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[47, 12, 66, 68, 78, 32, 73],⟨areaIndex (2,8,9),true,(12537/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[47, 64, 66, 69, 36, 99, 96],⟨areaIndex (0,5,8),true,(381/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[48, 65, 67, 70, 12, 78, 11],⟨areaIndex (2,7,8),true,(102023/1000000)⟩⟩, .support 23 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [98, 59] ⟨areaIndex (0,3,5),true,(32053/200000)⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(32053/200000)⟩, ⟨areaIndex (2,7,8),true,(102023/1000000)⟩, ⟨areaIndex (0,5,8),true,(381/3125)⟩,
   ⟨areaIndex (2,8,9),true,(12537/100000)⟩, ⟨areaIndex (2,3,8),true,(28369/250000)⟩, ⟨areaIndex (1,5,8),false,(768337/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(591853/1000000)⟩, ⟨areaIndex (0,7,8),true,(97479/1000000)⟩, ⟨areaIndex (0,1,7),true,(120867/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(620729/1000000)⟩, ⟨areaIndex (4,7,8),true,(111831/1000000)⟩, ⟨areaIndex (3,7,8),true,(25287/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 24 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [77, 25] ⟨areaIndex (2,4,9),true,(86453/500000)⟩, .regular ⟨.polynomial 25,[87, 12],⟨areaIndex (1,3,4),true,(350499/500000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 9, 88],⟨areaIndex (0,1,8),true,(155673/500000)⟩⟩, .regular ⟨.polynomial 27,[107, 100, 23],⟨areaIndex (0,3,9),true,(319879/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 101, 70],⟨areaIndex (0,5,9),true,(149171/500000)⟩⟩, .regular ⟨.polynomial 29,[24, 95, 85],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[96, 92, 16],⟨areaIndex (1,4,8),true,(297831/1000000)⟩⟩, .regular ⟨.polynomial 31,[11, 86, 79],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩,
   .regular ⟨.polynomial 32,[88, 86, 29],⟨areaIndex (2,4,5),true,(159069/500000)⟩⟩, .regular ⟨.polynomial 33,[87, 10, 32],⟨areaIndex (2,5,8),true,(153853/500000)⟩⟩,
   .regular ⟨.polynomial 34,[88, 23, 76],⟨areaIndex (2,5,9),true,(300813/1000000)⟩⟩, .regular ⟨.polynomial 1,[83, 81, 27],⟨areaIndex (3,4,5),true,(286543/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(286543/1000000)⟩, ⟨areaIndex (2,5,9),true,(300813/1000000)⟩, ⟨areaIndex (2,5,8),true,(153853/500000)⟩,
   ⟨areaIndex (2,4,5),true,(159069/500000)⟩, ⟨areaIndex (2,3,4),true,(74869/250000)⟩, ⟨areaIndex (1,4,8),true,(297831/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,5,9),true,(149171/500000)⟩, ⟨areaIndex (0,3,9),true,(319879/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(155673/500000)⟩, ⟨areaIndex (1,3,4),true,(350499/500000)⟩, ⟨areaIndex (2,4,9),true,(86453/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[6, 56, 106, 10, 67],⟨areaIndex (1,2,3),true,(108659/1000000)⟩⟩, .regular ⟨.polynomial 35,[11, 99, 56, 103, 19],⟨areaIndex (1,3,7),true,(137923/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 85, 12, 96, 38],⟨areaIndex (1,3,9),true,(66233/500000)⟩⟩, .regular ⟨.polynomial 4,[13, 85, 107, 87, 66],⟨areaIndex (1,3,8),true,(177861/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 86, 99, 88, 67],⟨areaIndex (2,3,8),true,(28481/250000)⟩⟩, .regular ⟨.polynomial 6,[100, 88, 99, 5, 41],⟨areaIndex (3,5,9),true,(197923/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[45, 6, 120, 16, 79],⟨areaIndex (1,4,5),true,(28371/250000)⟩⟩, .regular ⟨.polynomial 36,[0, 91, 12, 7, 77],⟨areaIndex (4,5,8),true,(26807/250000)⟩⟩,
   .regular ⟨.polynomial 9,[11, 2, 9, 8, 46],⟨areaIndex (4,5,9),true,(104361/500000)⟩⟩, .regular ⟨.polynomial 37,[13, 36, 9, 126, 12, 125, 47],⟨areaIndex (0,4,7),true,(125767/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 41, 11, 8, 104, 110, 48],⟨areaIndex (1,7,9),true,(101357/1000000)⟩⟩, .regular ⟨.polynomial 14,[21, 36, 94, 42, 8, 103, 78],⟨areaIndex (2,3,7),true,(27783/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(27783/200000)⟩, ⟨areaIndex (1,7,9),true,(101357/1000000)⟩, ⟨areaIndex (0,4,7),true,(125767/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(104361/500000)⟩, ⟨areaIndex (4,5,8),true,(26807/250000)⟩, ⟨areaIndex (1,4,5),true,(28371/250000)⟩,
   ⟨areaIndex (3,5,9),true,(197923/1000000)⟩, ⟨areaIndex (2,3,8),true,(28481/250000)⟩, ⟨areaIndex (1,3,8),true,(177861/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(66233/500000)⟩, ⟨areaIndex (1,3,7),true,(137923/1000000)⟩, ⟨areaIndex (1,2,3),true,(108659/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 39,[126, 44, 3, 128, 19, 36, 83],⟨areaIndex (3,5,7),true,(14467/100000)⟩⟩, .regular ⟨.polynomial 15,[7, 105, 14, 37, 107, 46, 51],⟨areaIndex (4,7,9),true,(177647/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[109, 93, 15, 98, 108, 6, 75],⟨areaIndex (2,4,8),true,(9413/100000)⟩⟩, .regular ⟨.polynomial 41,[35, 131, 13],⟨areaIndex (0,1,3),true,(35179/100000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 1, 100],⟨areaIndex (2,3,4),true,(150527/500000)⟩⟩, .regular ⟨.polynomial 19,[101, 99, 9],⟨areaIndex (3,4,5),true,(73307/250000)⟩⟩,
   .support 20 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [27, 36] ⟨areaIndex (0,1,4),true,(131217/1000000)⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,5),false,(176693/250000)⟩⟩,
   .regular ⟨.polynomial 22,[3],⟨areaIndex (2,4,5),false,(349473/500000)⟩⟩, .regular ⟨.polynomial 22,[24],⟨areaIndex (2,3,4),false,(340931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[97, 10, 138, 139, 136, 25, 4],⟨areaIndex (4,5,7),true,(137001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[98, 11, 139, 140, 37, 25, 105],⟨areaIndex (5,7,8),true,(59839/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(59839/500000)⟩, ⟨areaIndex (4,5,7),true,(137001/1000000)⟩, ⟨areaIndex (2,3,4),false,(340931/500000)⟩,
   ⟨areaIndex (2,4,5),false,(349473/500000)⟩, ⟨areaIndex (2,3,5),false,(176693/250000)⟩, ⟨areaIndex (0,1,4),true,(131217/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(73307/250000)⟩, ⟨areaIndex (2,3,4),true,(150527/500000)⟩, ⟨areaIndex (0,1,3),true,(35179/100000)⟩,
   ⟨areaIndex (2,4,8),true,(9413/100000)⟩, ⟨areaIndex (4,7,9),true,(177647/1000000)⟩, ⟨areaIndex (3,5,7),true,(14467/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[98, 116, 14, 141, 32, 118, 107],⟨areaIndex (3,7,9),true,(138371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[96, 11, 134, 15, 147, 31, 131],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[96, 110, 31, 22, 19, 8],⟨areaIndex (4,5,8),true,(21891/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[94, 13, 16, 129, 147, 141, 34],⟨areaIndex (0,5,7),true,(114353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[45, 4, 126, 128, 27, 123, 23],⟨areaIndex (2,3,7),true,(36623/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[46, 5, 127, 129, 135, 30, 44],⟨areaIndex (2,7,9),true,(122071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[96, 108, 19, 130, 40, 12, 113],⟨areaIndex (3,4,7),true,(10049/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[97, 109, 20, 131, 27, 113, 112],⟨areaIndex (3,7,8),true,(12657/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[98, 110, 21, 132, 37, 5, 111],⟨areaIndex (4,7,8),true,(57337/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[13, 20, 123, 4, 155, 17, 153],⟨areaIndex (0,1,7),true,(31763/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[97, 7, 116, 118, 150, 24, 6],⟨areaIndex (0,7,8),true,(101617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[98, 8, 117, 119, 105, 28],⟨areaIndex (1,4,8),false,(295711/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(295711/500000)⟩, ⟨areaIndex (0,7,8),true,(101617/1000000)⟩, ⟨areaIndex (0,1,7),true,(31763/250000)⟩,
   ⟨areaIndex (4,7,8),true,(57337/500000)⟩, ⟨areaIndex (3,7,8),true,(12657/125000)⟩, ⟨areaIndex (3,4,7),true,(10049/31250)⟩,
   ⟨areaIndex (2,7,9),true,(122071/1000000)⟩, ⟨areaIndex (2,3,7),true,(36623/250000)⟩, ⟨areaIndex (0,5,7),true,(114353/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(21891/200000)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (3,7,9),true,(138371/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[99, 9, 118, 120, 19, 131],⟨areaIndex (2,3,8),true,(4567/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[100, 10, 119, 121, 17, 16],⟨areaIndex (2,5,8),false,(296491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[101, 11, 120, 122, 132, 49, 39],⟨areaIndex (2,8,9),true,(27763/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[101, 118, 120, 123, 51, 153, 46],⟨areaIndex (0,5,8),true,(12953/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[102, 119, 121, 124, 135, 43, 41],⟨areaIndex (2,5,8),true,(63713/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[103, 120, 122, 125, 12, 133, 11],⟨areaIndex (2,7,8),true,(104063/1000000)⟩⟩,
   .support 23 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [49, 114] ⟨areaIndex (0,3,5),true,(10711/62500)⟩, .support 24 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [44, 22] ⟨areaIndex (2,4,9),true,(93569/500000)⟩,
   .regular ⟨.polynomial 25,[142, 12],⟨areaIndex (1,3,4),true,(350553/500000)⟩⟩, .regular ⟨.polynomial 26,[11, 10, 143],⟨areaIndex (0,1,8),true,(321669/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[162, 155, 21],⟨areaIndex (0,3,9),true,(324371/1000000)⟩⟩, .regular ⟨.polynomial 28,[19, 156, 125],⟨areaIndex (0,5,9),true,(300353/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(300353/1000000)⟩, ⟨areaIndex (0,3,9),true,(324371/1000000)⟩, ⟨areaIndex (0,1,8),true,(321669/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(350553/500000)⟩, ⟨areaIndex (2,4,9),true,(93569/500000)⟩, ⟨areaIndex (0,3,5),true,(10711/62500)⟩,
   ⟨areaIndex (2,7,8),true,(104063/1000000)⟩, ⟨areaIndex (2,5,8),true,(63713/200000)⟩, ⟨areaIndex (0,5,8),true,(12953/100000)⟩,
   ⟨areaIndex (2,8,9),true,(27763/200000)⟩, ⟨areaIndex (2,5,8),false,(296491/500000)⟩, ⟨areaIndex (2,3,8),true,(4567/40000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 29,[22, 150, 140],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 30,[151, 147, 16],⟨areaIndex (1,4,8),true,(150337/500000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 35, 134],⟨areaIndex (2,3,4),true,(60261/200000)⟩⟩, .regular ⟨.polynomial 32,[143, 141, 28],⟨areaIndex (2,4,5),true,(323001/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[142, 22, 130],⟨areaIndex (2,5,9),true,(308071/1000000)⟩⟩, .regular ⟨.polynomial 1,[137, 135, 26],⟨areaIndex (3,4,5),true,(59091/200000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 51, 160, 9, 121],⟨areaIndex (1,2,3),true,(117453/1000000)⟩⟩, .regular ⟨.polynomial 35,[10, 153, 51, 157, 19],⟨areaIndex (1,3,7),true,(27643/200000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 139, 11, 150, 34],⟨areaIndex (1,3,9),true,(143683/1000000)⟩⟩, .regular ⟨.polynomial 4,[12, 139, 161, 141, 120],⟨areaIndex (1,3,8),true,(177879/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 140, 153, 142, 121],⟨areaIndex (2,3,8),true,(22843/200000)⟩⟩, .regular ⟨.polynomial 6,[154, 142, 153, 5, 37],⟨areaIndex (3,5,9),true,(210499/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(210499/1000000)⟩, ⟨areaIndex (2,3,8),true,(22843/200000)⟩, ⟨areaIndex (1,3,8),true,(177879/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(143683/1000000)⟩, ⟨areaIndex (1,3,7),true,(27643/200000)⟩, ⟨areaIndex (1,2,3),true,(117453/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(59091/200000)⟩, ⟨areaIndex (2,5,9),true,(308071/1000000)⟩, ⟨areaIndex (2,4,5),true,(323001/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(60261/200000)⟩, ⟨areaIndex (1,4,8),true,(150337/500000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 7,[41, 6, 174, 15, 133],⟨areaIndex (1,4,5),true,(61243/500000)⟩⟩, .regular ⟨.polynomial 36,[0, 145, 11, 7, 131],⟨areaIndex (4,5,8),true,(14009/125000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 34, 8, 28, 1, 178, 131],⟨areaIndex (0,4,7),true,(8149/62500)⟩⟩, .regular ⟨.polynomial 38,[3, 37, 10, 7, 157, 163, 43],⟨areaIndex (1,7,9),true,(106653/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 156, 11, 33, 158, 41, 44],⟨areaIndex (4,7,9),true,(46473/250000)⟩⟩, .regular ⟨.polynomial 40,[160, 144, 12, 149, 159, 3, 126],⟨areaIndex (2,4,8),true,(95513/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 175, 1],⟨areaIndex (0,4,9),true,(102319/250000)⟩⟩, .regular ⟨.polynomial 18,[8, 1, 151],⟨areaIndex (2,3,4),true,(37841/125000)⟩⟩,
   .regular ⟨.polynomial 19,[152, 150, 6],⟨areaIndex (3,4,5),true,(37259/125000)⟩⟩, .support 20 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [23, 33] ⟨areaIndex (0,1,4),true,(16963/125000)⟩,
   .regular ⟨.polynomial 43,[15],⟨areaIndex (1,2,5),true,(117453/1000000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(87741/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(87741/125000)⟩, ⟨areaIndex (1,2,5),true,(117453/1000000)⟩, ⟨areaIndex (0,1,4),true,(16963/125000)⟩,
   ⟨areaIndex (3,4,5),true,(37259/125000)⟩, ⟨areaIndex (2,3,4),true,(37841/125000)⟩, ⟨areaIndex (0,4,9),true,(102319/250000)⟩,
   ⟨areaIndex (2,4,8),true,(95513/1000000)⟩, ⟨areaIndex (4,7,9),true,(46473/250000)⟩, ⟨areaIndex (1,7,9),true,(106653/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(8149/62500)⟩, ⟨areaIndex (4,5,8),true,(14009/125000)⟩, ⟨areaIndex (1,4,5),true,(61243/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(87159/125000)⟩⟩, .regular ⟨.polynomial 22,[21],⟨areaIndex (2,3,4),false,(676999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[149, 45, 190, 191, 188, 22, 5],⟨areaIndex (4,5,7),true,(27601/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[150, 46, 191, 192, 35, 34, 157],⟨areaIndex (5,7,8),true,(24457/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[150, 168, 13, 193, 29, 170, 159],⟨areaIndex (3,7,9),true,(27773/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[148, 12, 186, 14, 199, 28, 183],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[148, 162, 28, 20, 17, 9],⟨areaIndex (4,5,8),true,(14119/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[146, 14, 15, 181, 199, 193, 31],⟨areaIndex (0,5,7),true,(57281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[97, 4, 178, 180, 25, 175, 21],⟨areaIndex (2,3,7),true,(75627/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[98, 5, 179, 181, 187, 28, 42],⟨areaIndex (2,7,9),true,(124577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[148, 160, 18, 182, 37, 13, 165],⟨areaIndex (3,4,7),true,(161099/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[149, 161, 19, 183, 25, 165, 164],⟨areaIndex (3,7,8),true,(50629/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(50629/500000)⟩, ⟨areaIndex (3,4,7),true,(161099/500000)⟩, ⟨areaIndex (2,7,9),true,(124577/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(75627/500000)⟩, ⟨areaIndex (0,5,7),true,(57281/500000)⟩, ⟨areaIndex (4,5,8),true,(14119/125000)⟩,
   ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (3,7,9),true,(27773/200000)⟩, ⟨areaIndex (5,7,8),true,(24457/200000)⟩,
   ⟨areaIndex (4,5,7),true,(27601/200000)⟩, ⟨areaIndex (2,3,4),false,(676999/1000000)⟩, ⟨areaIndex (2,4,5),false,(87159/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[150, 162, 20, 184, 34, 5, 163],⟨areaIndex (4,7,8),true,(14429/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[47, 9, 43, 175, 207, 205, 39],⟨areaIndex (0,1,7),true,(128863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[149, 7, 168, 170, 202, 23, 6],⟨areaIndex (0,7,8),true,(51193/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[150, 8, 169, 171, 40, 20, 39],⟨areaIndex (0,8,9),true,(161171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[151, 9, 170, 172, 158, 27],⟨areaIndex (1,4,8),false,(147497/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[152, 10, 171, 173, 21, 184],⟨areaIndex (2,3,8),true,(57221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[153, 11, 172, 174, 18, 17],⟨areaIndex (2,5,8),false,(294707/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[154, 12, 173, 175, 185, 47, 38],⟨areaIndex (2,8,9),true,(142237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[154, 171, 173, 176, 49, 206, 44],⟨areaIndex (0,5,8),true,(131289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[155, 172, 174, 177, 188, 41, 40],⟨areaIndex (2,5,8),true,(32453/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[156, 173, 175, 178, 13, 186, 12],⟨areaIndex (2,7,8),true,(105037/1000000)⟩⟩, .support 23 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [47, 167] ⟨areaIndex (0,3,5),true,(172531/1000000)⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(172531/1000000)⟩, ⟨areaIndex (2,7,8),true,(105037/1000000)⟩, ⟨areaIndex (2,5,8),true,(32453/100000)⟩,
   ⟨areaIndex (0,5,8),true,(131289/1000000)⟩, ⟨areaIndex (2,8,9),true,(142237/1000000)⟩, ⟨areaIndex (2,5,8),false,(294707/500000)⟩,
   ⟨areaIndex (2,3,8),true,(57221/500000)⟩, ⟨areaIndex (1,4,8),false,(147497/250000)⟩, ⟨areaIndex (0,8,9),true,(161171/500000)⟩,
   ⟨areaIndex (0,7,8),true,(51193/500000)⟩, ⟨areaIndex (0,1,7),true,(128863/1000000)⟩, ⟨areaIndex (4,7,8),true,(14429/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.support 24 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [43, 23] ⟨areaIndex (2,4,9),true,(47983/250000)⟩, .regular ⟨.polynomial 25,[195, 13],⟨areaIndex (1,3,4),true,(175277/250000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 11, 196],⟨areaIndex (0,1,8),true,(324249/1000000)⟩⟩, .regular ⟨.polynomial 27,[215, 208, 22],⟨areaIndex (0,3,9),true,(64973/200000)⟩⟩,
   .regular ⟨.polynomial 28,[20, 209, 178],⟨areaIndex (0,5,9),true,(150281/500000)⟩⟩, .regular ⟨.polynomial 29,[23, 203, 193],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[204, 200, 17],⟨areaIndex (1,4,8),true,(37679/125000)⟩⟩, .regular ⟨.polynomial 31,[13, 37, 187],⟨areaIndex (2,3,4),true,(60591/200000)⟩⟩,
   .regular ⟨.polynomial 32,[196, 194, 29],⟨areaIndex (2,4,5),true,(64801/200000)⟩⟩, .regular ⟨.polynomial 34,[195, 23, 183],⟨areaIndex (2,5,9),true,(310577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[190, 188, 27],⟨areaIndex (3,4,5),true,(37369/125000)⟩⟩, .regular ⟨.polynomial 2,[5, 50, 213, 9, 174],⟨areaIndex (1,2,3),true,(6063/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(6063/50000)⟩, ⟨areaIndex (3,4,5),true,(37369/125000)⟩, ⟨areaIndex (2,5,9),true,(310577/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(64801/200000)⟩, ⟨areaIndex (2,3,4),true,(60591/200000)⟩, ⟨areaIndex (1,4,8),true,(37679/125000)⟩,
   ⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,5,9),true,(150281/500000)⟩, ⟨areaIndex (0,3,9),true,(64973/200000)⟩,
   ⟨areaIndex (0,1,8),true,(324249/1000000)⟩, ⟨areaIndex (1,3,4),true,(175277/250000)⟩, ⟨areaIndex (2,4,9),true,(47983/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 35,[10, 206, 50, 210, 19],⟨areaIndex (1,3,7),true,(27711/200000)⟩⟩, .regular ⟨.polynomial 3,[1, 192, 11, 203, 35],⟨areaIndex (1,3,9),true,(36571/250000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 192, 205, 194, 173],⟨areaIndex (2,3,8),true,(57239/500000)⟩⟩, .regular ⟨.polynomial 6,[206, 194, 205, 4, 37],⟨areaIndex (3,5,9),true,(212491/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[42, 5, 226, 14, 185],⟨areaIndex (1,4,5),true,(124607/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 192, 10, 16, 180],⟨areaIndex (2,4,8),true,(23997/250000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 198, 11, 7, 184],⟨areaIndex (4,5,8),true,(113721/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 35, 8, 232, 10, 231, 43],⟨areaIndex (0,4,7),true,(65991/500000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 38, 10, 7, 210, 216, 44],⟨areaIndex (1,7,9),true,(4337/40000)⟩⟩, .regular ⟨.polynomial 45,[19, 11, 200, 46, 7, 12, 45],⟨areaIndex (1,4,9),true,(212211/500000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 210, 12, 35, 212, 43, 46],⟨areaIndex (4,7,9),true,(94499/500000)⟩⟩, .regular ⟨.polynomial 42,[3, 228, 0],⟨areaIndex (0,4,9),true,(20699/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(20699/50000)⟩, ⟨areaIndex (4,7,9),true,(94499/500000)⟩, ⟨areaIndex (1,4,9),true,(212211/500000)⟩,
   ⟨areaIndex (1,7,9),true,(4337/40000)⟩, ⟨areaIndex (0,4,7),true,(65991/500000)⟩, ⟨areaIndex (4,5,8),true,(113721/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(23997/250000)⟩, ⟨areaIndex (1,4,5),true,(124607/1000000)⟩, ⟨areaIndex (3,5,9),true,(212491/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(57239/500000)⟩, ⟨areaIndex (1,3,9),true,(36571/250000)⟩, ⟨areaIndex (1,3,7),true,(27711/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 46,[220, 3, 198],⟨areaIndex (1,5,9),true,(11777/40000)⟩⟩, .regular ⟨.polynomial 18,[10, 7, 205],⟨areaIndex (2,3,4),true,(151733/500000)⟩⟩,
   .regular ⟨.polynomial 19,[206, 204, 7],⟨areaIndex (3,4,5),true,(299721/1000000)⟩⟩, .support 20 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [24, 34] ⟨areaIndex (0,1,4),true,(137247/1000000)⟩,
   .regular ⟨.polynomial 43,[16],⟨areaIndex (1,2,5),true,(6063/50000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(700279/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(348267/500000)⟩⟩, .regular ⟨.polynomial 22,[22],⟨areaIndex (2,3,4),false,(135199/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[203, 47, 244, 245, 242, 23, 5],⟨areaIndex (4,5,7),true,(138279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[204, 48, 245, 246, 36, 35, 211],⟨areaIndex (5,7,8),true,(123391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[204, 222, 14, 247, 30, 224, 213],⟨areaIndex (3,7,9),true,(138919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[205, 223, 15, 248, 43, 39, 210],⟨areaIndex (7,8,9),true,(125881/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(125881/1000000)⟩, ⟨areaIndex (3,7,9),true,(138919/1000000)⟩, ⟨areaIndex (5,7,8),true,(123391/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(138279/1000000)⟩, ⟨areaIndex (2,3,4),false,(135199/200000)⟩, ⟨areaIndex (2,4,5),false,(348267/500000)⟩,
   ⟨areaIndex (2,3,5),false,(700279/1000000)⟩, ⟨areaIndex (1,2,5),true,(6063/50000)⟩, ⟨areaIndex (0,1,4),true,(137247/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(299721/1000000)⟩, ⟨areaIndex (2,3,4),true,(151733/500000)⟩, ⟨areaIndex (1,5,9),true,(11777/40000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[203, 13, 241, 16, 254, 30, 238],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[203, 217, 30, 75, 20, 10],⟨areaIndex (4,5,8),true,(113981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[201, 15, 17, 236, 254, 248, 33],⟨areaIndex (0,5,7),true,(14323/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[152, 5, 233, 235, 27, 230, 24],⟨areaIndex (2,3,7),true,(152059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[153, 6, 234, 236, 242, 30, 44],⟨areaIndex (2,7,9),true,(25059/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[203, 215, 20, 237, 39, 14, 220],⟨areaIndex (3,4,7),true,(16121/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[204, 216, 21, 238, 35, 4, 217],⟨areaIndex (4,7,8),true,(115659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[48, 9, 44, 229, 261, 259, 40],⟨areaIndex (0,1,7),true,(129487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[203, 6, 222, 224, 256, 24, 5],⟨areaIndex (0,7,8),true,(25661/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[204, 7, 223, 225, 41, 21, 40],⟨areaIndex (0,8,9),true,(64673/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[205, 8, 224, 226, 212, 29],⟨areaIndex (1,4,8),false,(589651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[206, 9, 225, 227, 33, 25, 22],⟨areaIndex (1,8,9),true,(214163/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(214163/1000000)⟩, ⟨areaIndex (1,4,8),false,(589651/1000000)⟩, ⟨areaIndex (0,8,9),true,(64673/200000)⟩,
   ⟨areaIndex (0,7,8),true,(25661/250000)⟩, ⟨areaIndex (0,1,7),true,(129487/1000000)⟩, ⟨areaIndex (4,7,8),true,(115659/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(16121/50000)⟩, ⟨areaIndex (2,7,9),true,(25059/200000)⟩, ⟨areaIndex (2,3,7),true,(152059/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(14323/125000)⟩, ⟨areaIndex (4,5,8),true,(113981/1000000)⟩, ⟨areaIndex (1,2,7),true,(114973/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[207, 10, 226, 228, 22, 239],⟨areaIndex (2,3,8),true,(358/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[208, 11, 227, 229, 19, 18],⟨areaIndex (2,5,8),false,(588173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[209, 12, 228, 230, 240, 49, 40],⟨areaIndex (2,8,9),true,(143399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[209, 226, 228, 231, 51, 261, 46],⟨areaIndex (0,5,8),true,(8217/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[210, 227, 229, 232, 243, 43, 42],⟨areaIndex (2,5,8),true,(326499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[211, 228, 230, 233, 13, 241, 12],⟨areaIndex (2,7,8),true,(105241/1000000)⟩⟩,
   .support 23 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [49, 222] ⟨areaIndex (0,3,5),true,(172651/1000000)⟩, .support 24 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [45, 24] ⟨areaIndex (2,4,9),true,(193617/1000000)⟩,
   .regular ⟨.polynomial 26,[12, 11, 250],⟨areaIndex (0,1,8),true,(325131/1000000)⟩⟩, .regular ⟨.polynomial 27,[269, 262, 22],⟨areaIndex (0,3,9),true,(324919/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 263, 232],⟨areaIndex (0,5,9),true,(37573/125000)⟩⟩, .regular ⟨.polynomial 29,[22, 257, 247],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (0,5,9),true,(37573/125000)⟩, ⟨areaIndex (0,3,9),true,(324919/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(325131/1000000)⟩, ⟨areaIndex (2,4,9),true,(193617/1000000)⟩, ⟨areaIndex (0,3,5),true,(172651/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(105241/1000000)⟩, ⟨areaIndex (2,5,8),true,(326499/1000000)⟩, ⟨areaIndex (0,5,8),true,(8217/62500)⟩,
   ⟨areaIndex (2,8,9),true,(143399/1000000)⟩, ⟨areaIndex (2,5,8),false,(588173/1000000)⟩, ⟨areaIndex (2,3,8),true,(358/3125)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 30,[258, 254, 17],⟨areaIndex (1,4,8),true,(301659/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 43, 241],⟨areaIndex (2,3,4),true,(75887/250000)⟩⟩,
   .regular ⟨.polynomial 32,[250, 248, 29],⟨areaIndex (2,4,5),true,(324279/1000000)⟩⟩, .regular ⟨.polynomial 34,[249, 22, 237],⟨areaIndex (2,5,9),true,(62259/200000)⟩⟩,
   .regular ⟨.polynomial 1,[244, 242, 26],⟨areaIndex (3,4,5),true,(299981/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 51, 267, 63, 228],⟨areaIndex (1,2,3),true,(6107/50000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 245, 64, 256, 34],⟨areaIndex (1,3,9),true,(29373/200000)⟩⟩, .regular ⟨.polynomial 5,[5, 245, 258, 247, 226],⟨areaIndex (2,3,8),true,(114573/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[259, 247, 258, 3, 36],⟨areaIndex (3,5,9),true,(212949/1000000)⟩⟩, .regular ⟨.polynomial 7,[41, 4, 279, 67, 238],⟨areaIndex (1,4,5),true,(125317/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 245, 9, 14, 233],⟨areaIndex (2,4,8),true,(96607/1000000)⟩⟩, .regular ⟨.polynomial 36,[1, 251, 10, 6, 237],⟨areaIndex (4,5,8),true,(57109/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(57109/500000)⟩, ⟨areaIndex (2,4,8),true,(96607/1000000)⟩, ⟨areaIndex (1,4,5),true,(125317/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(212949/1000000)⟩, ⟨areaIndex (2,3,8),true,(114573/1000000)⟩, ⟨areaIndex (1,3,9),true,(29373/200000)⟩,
   ⟨areaIndex (1,2,3),true,(6107/50000)⟩, ⟨areaIndex (3,4,5),true,(299981/1000000)⟩, ⟨areaIndex (2,5,9),true,(62259/200000)⟩,
   ⟨areaIndex (2,4,5),true,(324279/1000000)⟩, ⟨areaIndex (2,3,4),true,(75887/250000)⟩, ⟨areaIndex (1,4,8),true,(301659/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 37,[10, 33, 7, 285, 9, 284, 42],⟨areaIndex (0,4,7),true,(33143/250000)⟩⟩, .regular ⟨.polynomial 45,[71, 9, 252, 44, 6, 10, 43],⟨areaIndex (1,4,9),true,(427983/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[268, 10, 38, 45, 26, 260, 24],⟨areaIndex (1,7,9),true,(21807/200000)⟩⟩, .regular ⟨.polynomial 15,[6, 263, 11, 33, 265, 42, 45],⟨areaIndex (4,7,9),true,(189969/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 281, 0],⟨areaIndex (0,4,9),true,(415541/1000000)⟩⟩, .regular ⟨.polynomial 46,[273, 2, 251],⟨areaIndex (1,5,9),true,(59007/200000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 7, 258],⟨areaIndex (2,3,4),true,(15209/50000)⟩⟩, .regular ⟨.polynomial 19,[259, 257, 7],⟨areaIndex (3,4,5),true,(150109/500000)⟩⟩,
   .support 20 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [23, 33] ⟨areaIndex (0,1,4),true,(137727/1000000)⟩, .regular ⟨.polynomial 43,[15],⟨areaIndex (1,2,5),true,(6107/50000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(349891/500000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(34791/50000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(34791/50000)⟩, ⟨areaIndex (2,3,5),false,(349891/500000)⟩, ⟨areaIndex (1,2,5),true,(6107/50000)⟩,
   ⟨areaIndex (0,1,4),true,(137727/1000000)⟩, ⟨areaIndex (3,4,5),true,(150109/500000)⟩, ⟨areaIndex (2,3,4),true,(15209/50000)⟩,
   ⟨areaIndex (1,5,9),true,(59007/200000)⟩, ⟨areaIndex (0,4,9),true,(415541/1000000)⟩, ⟨areaIndex (4,7,9),true,(189969/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(21807/200000)⟩, ⟨areaIndex (1,4,9),true,(427983/1000000)⟩, ⟨areaIndex (0,4,7),true,(33143/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[21],⟨areaIndex (2,3,4),false,(675721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[256, 45, 297, 298, 295, 22, 5],⟨areaIndex (4,5,7),true,(138359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[257, 46, 298, 299, 34, 33, 264],⟨areaIndex (5,7,8),true,(6183/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[257, 275, 14, 300, 29, 277, 266],⟨areaIndex (3,7,9),true,(5557/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[258, 276, 15, 301, 42, 37, 263],⟨areaIndex (7,8,9),true,(126209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[256, 13, 294, 16, 307, 29, 291],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[256, 270, 29, 128, 20, 10],⟨areaIndex (4,5,8),true,(57149/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[254, 15, 16, 289, 307, 301, 32],⟨areaIndex (0,5,7),true,(57293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[205, 5, 286, 288, 26, 283, 24],⟨areaIndex (2,3,7),true,(152271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[206, 6, 287, 289, 295, 29, 42],⟨areaIndex (2,7,9),true,(62761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[256, 268, 19, 290, 92, 14, 273],⟨areaIndex (3,4,7),true,(32249/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[257, 269, 20, 291, 34, 4, 270],⟨areaIndex (4,7,8),true,(115731/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(115731/1000000)⟩, ⟨areaIndex (3,4,7),true,(32249/100000)⟩, ⟨areaIndex (2,7,9),true,(62761/500000)⟩,
   ⟨areaIndex (2,3,7),true,(152271/1000000)⟩, ⟨areaIndex (0,5,7),true,(57293/500000)⟩, ⟨areaIndex (4,5,8),true,(57149/500000)⟩,
   ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (7,8,9),true,(126209/1000000)⟩, ⟨areaIndex (3,7,9),true,(5557/40000)⟩,
   ⟨areaIndex (5,7,8),true,(6183/50000)⟩, ⟨areaIndex (4,5,7),true,(138359/1000000)⟩, ⟨areaIndex (2,3,4),false,(675721/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[46, 9, 42, 282, 314, 312, 39],⟨areaIndex (0,1,7),true,(129703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[256, 6, 275, 277, 309, 24, 5],⟨areaIndex (0,7,8),true,(51369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[257, 7, 276, 278, 40, 21, 39],⟨areaIndex (0,8,9),true,(323651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[258, 8, 277, 279, 265, 29],⟨areaIndex (1,4,8),false,(589537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[259, 9, 278, 280, 33, 26, 22],⟨areaIndex (1,8,9),true,(215223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[260, 10, 279, 281, 22, 292],⟨areaIndex (2,3,8),true,(114673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[261, 11, 280, 282, 19, 18],⟨areaIndex (2,5,8),false,(14693/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[262, 12, 281, 283, 293, 47, 39],⟨areaIndex (2,8,9),true,(71891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[262, 279, 281, 284, 49, 314, 45],⟨areaIndex (0,5,8),true,(131491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[263, 280, 282, 285, 296, 42, 41],⟨areaIndex (2,5,8),true,(327061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[264, 281, 283, 286, 13, 294, 12],⟨areaIndex (2,7,8),true,(1053/10000)⟩⟩, .support 23 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (1156/625)⟩ [48, 275] ⟨areaIndex (0,3,5),true,(21583/125000)⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(21583/125000)⟩, ⟨areaIndex (2,7,8),true,(1053/10000)⟩, ⟨areaIndex (2,5,8),true,(327061/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(131491/1000000)⟩, ⟨areaIndex (2,8,9),true,(71891/500000)⟩, ⟨areaIndex (2,5,8),false,(14693/25000)⟩,
   ⟨areaIndex (2,3,8),true,(114673/1000000)⟩, ⟨areaIndex (1,8,9),true,(215223/1000000)⟩, ⟨areaIndex (1,4,8),false,(589537/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(323651/1000000)⟩, ⟨areaIndex (0,7,8),true,(51369/500000)⟩, ⟨areaIndex (0,1,7),true,(129703/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.support 24 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [44, 24] ⟨areaIndex (2,4,9),true,(38837/200000)⟩, .regular ⟨.polynomial 26,[12, 11, 303],⟨areaIndex (0,1,8),true,(325441/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[322, 315, 22],⟨areaIndex (0,3,9),true,(12997/40000)⟩⟩, .regular ⟨.polynomial 28,[19, 316, 285],⟨areaIndex (0,5,9),true,(150293/500000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 310, 300],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 30,[311, 307, 17],⟨areaIndex (1,4,8),true,(301731/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 43, 294],⟨areaIndex (2,3,4),true,(7607/25000)⟩⟩, .regular ⟨.polynomial 32,[303, 301, 29],⟨areaIndex (2,4,5),true,(324359/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[302, 22, 290],⟨areaIndex (2,5,9),true,(155761/500000)⟩⟩, .regular ⟨.polynomial 1,[297, 295, 26],⟨areaIndex (3,4,5),true,(150149/500000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 51, 320, 116, 281],⟨areaIndex (1,2,3),true,(3823/31250)⟩⟩, .regular ⟨.polynomial 3,[0, 298, 117, 309, 34],⟨areaIndex (1,3,9),true,(29401/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(29401/200000)⟩, ⟨areaIndex (1,2,3),true,(3823/31250)⟩, ⟨areaIndex (3,4,5),true,(150149/500000)⟩,
   ⟨areaIndex (2,5,9),true,(155761/500000)⟩, ⟨areaIndex (2,4,5),true,(324359/1000000)⟩, ⟨areaIndex (2,3,4),true,(7607/25000)⟩,
   ⟨areaIndex (1,4,8),true,(301731/1000000)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩, ⟨areaIndex (0,5,9),true,(150293/500000)⟩,
   ⟨areaIndex (0,3,9),true,(12997/40000)⟩, ⟨areaIndex (0,1,8),true,(325441/1000000)⟩, ⟨areaIndex (2,4,9),true,(38837/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 5,[5, 298, 311, 300, 279],⟨areaIndex (2,3,8),true,(114689/1000000)⟩⟩, .regular ⟨.polynomial 6,[312, 300, 311, 3, 36],⟨areaIndex (3,5,9),true,(106539/500000)⟩⟩,
   .regular ⟨.polynomial 7,[41, 4, 332, 120, 291],⟨areaIndex (1,4,5),true,(62769/500000)⟩⟩, .regular ⟨.polynomial 44,[10, 298, 9, 14, 286],⟨areaIndex (2,4,8),true,(19363/200000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 304, 10, 6, 290],⟨areaIndex (4,5,8),true,(28593/250000)⟩⟩, .regular ⟨.polynomial 37,[10, 33, 7, 338, 9, 337, 42],⟨areaIndex (0,4,7),true,(3321/25000)⟩⟩,
   .regular ⟨.polynomial 45,[124, 9, 305, 44, 6, 10, 43],⟨areaIndex (1,4,9),true,(428947/1000000)⟩⟩, .regular ⟨.polynomial 47,[321, 10, 38, 45, 26, 313, 24],⟨areaIndex (1,7,9),true,(5479/50000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 316, 11, 33, 318, 42, 45],⟨areaIndex (4,7,9),true,(47567/250000)⟩⟩, .regular ⟨.polynomial 42,[3, 334, 0],⟨areaIndex (0,4,9),true,(104027/250000)⟩⟩,
   .regular ⟨.polynomial 46,[326, 2, 304],⟨areaIndex (1,5,9),true,(14779/50000)⟩⟩, .regular ⟨.polynomial 18,[10, 7, 311],⟨areaIndex (2,3,4),true,(38063/125000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(38063/125000)⟩, ⟨areaIndex (1,5,9),true,(14779/50000)⟩, ⟨areaIndex (0,4,9),true,(104027/250000)⟩,
   ⟨areaIndex (4,7,9),true,(47567/250000)⟩, ⟨areaIndex (1,7,9),true,(5479/50000)⟩, ⟨areaIndex (1,4,9),true,(428947/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(3321/25000)⟩, ⟨areaIndex (4,5,8),true,(28593/250000)⟩, ⟨areaIndex (2,4,8),true,(19363/200000)⟩,
   ⟨areaIndex (1,4,5),true,(62769/500000)⟩, ⟨areaIndex (3,5,9),true,(106539/500000)⟩, ⟨areaIndex (2,3,8),true,(114689/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 19,[312, 310, 7],⟨areaIndex (3,4,5),true,(75093/250000)⟩⟩, .support 20 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [23, 33] ⟨areaIndex (0,1,4),true,(27579/200000)⟩,
   .regular ⟨.polynomial 43,[15],⟨areaIndex (1,2,5),true,(3823/31250)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(174907/250000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(86937/125000)⟩⟩, .regular ⟨.polynomial 22,[21],⟨areaIndex (2,3,4),false,(675641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[309, 45, 350, 351, 348, 22, 5],⟨areaIndex (4,5,7),true,(138383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[310, 46, 351, 352, 34, 33, 317],⟨areaIndex (5,7,8),true,(123731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[310, 328, 14, 353, 29, 330, 319],⟨areaIndex (3,7,9),true,(69463/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[311, 329, 15, 354, 42, 37, 316],⟨areaIndex (7,8,9),true,(126317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[308, 322, 28, 180, 19, 9],⟨areaIndex (4,5,8),true,(114397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[306, 14, 15, 341, 359, 353, 31],⟨areaIndex (0,5,7),true,(114587/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(114587/1000000)⟩, ⟨areaIndex (4,5,8),true,(114397/1000000)⟩, ⟨areaIndex (7,8,9),true,(126317/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(69463/500000)⟩, ⟨areaIndex (5,7,8),true,(123731/1000000)⟩, ⟨areaIndex (4,5,7),true,(138383/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(675641/1000000)⟩, ⟨areaIndex (2,4,5),false,(86937/125000)⟩, ⟨areaIndex (2,3,5),false,(174907/250000)⟩,
   ⟨areaIndex (1,2,5),true,(3823/31250)⟩, ⟨areaIndex (0,1,4),true,(27579/200000)⟩, ⟨areaIndex (3,4,5),true,(75093/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[257, 4, 338, 340, 25, 335, 23],⟨areaIndex (2,3,7),true,(152387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[258, 5, 339, 341, 347, 28, 41],⟨areaIndex (2,7,9),true,(31399/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[308, 320, 18, 342, 144, 13, 325],⟨areaIndex (3,4,7),true,(8063/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[309, 321, 19, 343, 33, 4, 322],⟨areaIndex (4,7,8),true,(57881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[45, 8, 41, 334, 366, 364, 38],⟨areaIndex (0,1,7),true,(129781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[308, 6, 327, 329, 361, 23, 5],⟨areaIndex (0,7,8),true,(102781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[309, 7, 328, 330, 39, 20, 38],⟨areaIndex (0,8,9),true,(80937/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[310, 8, 329, 331, 317, 28],⟨areaIndex (1,4,8),false,(294751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[311, 9, 330, 332, 32, 25, 21],⟨areaIndex (1,8,9),true,(215559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[312, 10, 331, 333, 21, 344],⟨areaIndex (2,3,8),true,(4589/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[313, 11, 332, 334, 18, 17],⟨areaIndex (2,5,8),false,(146891/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[314, 12, 333, 335, 345, 46, 38],⟨areaIndex (2,8,9),true,(143909/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(143909/1000000)⟩, ⟨areaIndex (2,5,8),false,(146891/250000)⟩, ⟨areaIndex (2,3,8),true,(4589/40000)⟩,
   ⟨areaIndex (1,8,9),true,(215559/1000000)⟩, ⟨areaIndex (1,4,8),false,(294751/500000)⟩, ⟨areaIndex (0,8,9),true,(80937/250000)⟩,
   ⟨areaIndex (0,7,8),true,(102781/1000000)⟩, ⟨areaIndex (0,1,7),true,(129781/1000000)⟩, ⟨areaIndex (4,7,8),true,(57881/500000)⟩,
   ⟨areaIndex (3,4,7),true,(8063/25000)⟩, ⟨areaIndex (2,7,9),true,(31399/250000)⟩, ⟨areaIndex (2,3,7),true,(152387/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[314, 331, 333, 336, 48, 366, 44],⟨areaIndex (0,5,8),true,(131493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[315, 332, 334, 337, 348, 41, 40],⟨areaIndex (2,5,8),true,(163619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[316, 333, 335, 338, 13, 346, 12],⟨areaIndex (2,7,8),true,(52663/500000)⟩⟩, .support 24 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [42, 22] ⟨areaIndex (2,4,9),true,(194381/1000000)⟩,
   .regular ⟨.polynomial 26,[11, 10, 354],⟨areaIndex (0,1,8),true,(162781/500000)⟩⟩, .regular ⟨.polynomial 27,[373, 366, 20],⟨areaIndex (0,3,9),true,(162463/500000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 367, 336],⟨areaIndex (0,5,9),true,(300587/1000000)⟩⟩, .regular ⟨.polynomial 30,[361, 357, 15],⟨areaIndex (1,4,8),true,(150881/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 40, 344],⟨areaIndex (2,3,4),true,(15227/50000)⟩⟩, .regular ⟨.polynomial 32,[353, 351, 26],⟨areaIndex (2,4,5),true,(324383/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[352, 20, 340],⟨areaIndex (2,5,9),true,(77899/250000)⟩⟩, .regular ⟨.polynomial 1,[347, 345, 24],⟨areaIndex (3,4,5),true,(300397/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(300397/1000000)⟩, ⟨areaIndex (2,5,9),true,(77899/250000)⟩, ⟨areaIndex (2,4,5),true,(324383/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(15227/50000)⟩, ⟨areaIndex (1,4,8),true,(150881/500000)⟩, ⟨areaIndex (0,5,9),true,(300587/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(162463/500000)⟩, ⟨areaIndex (0,1,8),true,(162781/500000)⟩, ⟨areaIndex (2,4,9),true,(194381/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(52663/500000)⟩, ⟨areaIndex (2,5,8),true,(163619/500000)⟩, ⟨areaIndex (0,5,8),true,(131493/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 2,[55, 48, 370, 166, 331],⟨areaIndex (1,2,3),true,(122383/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 348, 167, 359, 31],⟨areaIndex (1,3,9),true,(73521/500000)⟩⟩,
   .regular ⟨.polynomial 5,[5, 348, 361, 350, 329],⟨areaIndex (2,3,8),true,(114731/1000000)⟩⟩, .regular ⟨.polynomial 6,[362, 350, 361, 3, 33],⟨areaIndex (3,5,9),true,(213117/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[38, 4, 382, 170, 341],⟨areaIndex (1,4,5),true,(62807/500000)⟩⟩, .regular ⟨.polynomial 44,[60, 348, 9, 13, 336],⟨areaIndex (2,4,8),true,(12111/125000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 354, 10, 6, 340],⟨areaIndex (4,5,8),true,(14303/125000)⟩⟩, .regular ⟨.polynomial 37,[10, 31, 7, 388, 9, 387, 39],⟨areaIndex (0,4,7),true,(132929/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[174, 9, 355, 41, 6, 10, 40],⟨areaIndex (1,4,9),true,(13413/31250)⟩⟩, .regular ⟨.polynomial 47,[371, 10, 35, 42, 24, 363, 22],⟨areaIndex (1,7,9),true,(54869/500000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 366, 11, 31, 368, 39, 42],⟨areaIndex (4,7,9),true,(95183/500000)⟩⟩, .regular ⟨.polynomial 42,[3, 384, 0],⟨areaIndex (0,4,9),true,(83259/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(83259/200000)⟩, ⟨areaIndex (4,7,9),true,(95183/500000)⟩, ⟨areaIndex (1,7,9),true,(54869/500000)⟩,
   ⟨areaIndex (1,4,9),true,(13413/31250)⟩, ⟨areaIndex (0,4,7),true,(132929/1000000)⟩, ⟨areaIndex (4,5,8),true,(14303/125000)⟩,
   ⟨areaIndex (2,4,8),true,(12111/125000)⟩, ⟨areaIndex (1,4,5),true,(62807/500000)⟩, ⟨areaIndex (3,5,9),true,(213117/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(114731/1000000)⟩, ⟨areaIndex (1,3,9),true,(73521/500000)⟩, ⟨areaIndex (1,2,3),true,(122383/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 46,[376, 2, 354],⟨areaIndex (1,5,9),true,(147869/500000)⟩⟩, .regular ⟨.polynomial 18,[10, 7, 361],⟨areaIndex (2,3,4),true,(304619/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[362, 360, 7],⟨areaIndex (3,4,5),true,(37553/125000)⟩⟩, .support 20 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [22, 31] ⟨areaIndex (0,1,4),true,(137957/1000000)⟩,
   .regular ⟨.polynomial 43,[15],⟨areaIndex (1,2,5),true,(122383/1000000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(87447/125000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(695381/1000000)⟩⟩, .regular ⟨.polynomial 22,[21],⟨areaIndex (2,3,4),false,(675617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[359, 43, 400, 401, 398, 22, 5],⟨areaIndex (4,5,7),true,(138391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[360, 44, 401, 402, 32, 31, 367],⟨areaIndex (5,7,8),true,(61877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[360, 378, 14, 403, 39, 34, 365],⟨areaIndex (7,8,9),true,(126353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[357, 371, 27, 229, 18, 8],⟨areaIndex (4,5,8),true,(114433/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(114433/1000000)⟩, ⟨areaIndex (7,8,9),true,(126353/1000000)⟩, ⟨areaIndex (5,7,8),true,(61877/500000)⟩,
   ⟨areaIndex (4,5,7),true,(138391/1000000)⟩, ⟨areaIndex (2,3,4),false,(675617/1000000)⟩, ⟨areaIndex (2,4,5),false,(695381/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(87447/125000)⟩, ⟨areaIndex (1,2,5),true,(122383/1000000)⟩, ⟨areaIndex (0,1,4),true,(137957/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(37553/125000)⟩, ⟨areaIndex (2,3,4),true,(304619/1000000)⟩, ⟨areaIndex (1,5,9),true,(147869/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[305, 2, 386, 388, 23, 383, 21],⟨areaIndex (2,3,7),true,(6097/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[306, 3, 387, 389, 395, 26, 37],⟨areaIndex (2,7,9),true,(125621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[356, 368, 16, 390, 30, 2, 369],⟨areaIndex (4,7,8),true,(28943/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[40, 5, 36, 381, 413, 411, 34],⟨areaIndex (0,1,7),true,(12981/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[355, 4, 374, 376, 408, 20, 52],⟨areaIndex (0,7,8),true,(20559/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[356, 5, 375, 377, 35, 17, 34],⟨areaIndex (0,8,9),true,(16189/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[357, 6, 376, 378, 364, 25],⟨areaIndex (1,4,8),false,(58949/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[358, 7, 377, 379, 29, 22, 18],⟨areaIndex (1,8,9),true,(53913/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[359, 8, 378, 380, 18, 391],⟨areaIndex (2,3,8),true,(114743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[360, 9, 379, 381, 15, 14],⟨areaIndex (2,5,8),false,(58751/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[361, 10, 380, 382, 392, 42, 35],⟨areaIndex (2,8,9),true,(8997/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[361, 378, 380, 383, 394, 37, 36],⟨areaIndex (2,5,8),true,(65459/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(65459/200000)⟩, ⟨areaIndex (2,8,9),true,(8997/62500)⟩, ⟨areaIndex (2,5,8),false,(58751/100000)⟩,
   ⟨areaIndex (2,3,8),true,(114743/1000000)⟩, ⟨areaIndex (1,8,9),true,(53913/250000)⟩, ⟨areaIndex (1,4,8),false,(58949/100000)⟩,
   ⟨areaIndex (0,8,9),true,(16189/50000)⟩, ⟨areaIndex (0,7,8),true,(20559/200000)⟩, ⟨areaIndex (0,1,7),true,(12981/100000)⟩,
   ⟨areaIndex (4,7,8),true,(28943/250000)⟩, ⟨areaIndex (2,7,9),true,(125621/1000000)⟩, ⟨areaIndex (2,3,7),true,(6097/40000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.support 24 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [37, 17] ⟨areaIndex (2,4,9),true,(194447/1000000)⟩, .regular ⟨.polynomial 26,[9, 8, 399],⟨areaIndex (0,1,8),true,(65121/200000)⟩⟩,
   .regular ⟨.polynomial 30,[404, 400, 11],⟨areaIndex (1,4,8),true,(75443/250000)⟩⟩, .regular ⟨.polynomial 31,[6, 33, 387],⟨areaIndex (2,3,4),true,(304631/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[396, 394, 19],⟨areaIndex (2,4,5),true,(324391/1000000)⟩⟩, .regular ⟨.polynomial 34,[395, 15, 383],⟨areaIndex (2,5,9),true,(311621/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[390, 388, 18],⟨areaIndex (3,4,5),true,(300433/1000000)⟩⟩, .regular ⟨.polynomial 2,[98, 41, 413, 209, 374],⟨areaIndex (1,2,3),true,(24479/200000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 391, 210, 402, 24],⟨areaIndex (1,3,9),true,(36763/250000)⟩⟩, .regular ⟨.polynomial 5,[5, 391, 404, 393, 372],⟨areaIndex (2,3,8),true,(22949/200000)⟩⟩,
   .regular ⟨.polynomial 7,[30, 3, 424, 212, 383],⟨areaIndex (1,4,5),true,(125641/1000000)⟩⟩, .regular ⟨.polynomial 44,[102, 390, 8, 10, 378],⟨areaIndex (2,4,8),true,(6057/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(6057/62500)⟩, ⟨areaIndex (1,4,5),true,(125641/1000000)⟩, ⟨areaIndex (2,3,8),true,(22949/200000)⟩,
   ⟨areaIndex (1,3,9),true,(36763/250000)⟩, ⟨areaIndex (1,2,3),true,(24479/200000)⟩, ⟨areaIndex (3,4,5),true,(300433/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(311621/1000000)⟩, ⟨areaIndex (2,4,5),true,(324391/1000000)⟩, ⟨areaIndex (2,3,4),true,(304631/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(75443/250000)⟩, ⟨areaIndex (0,1,8),true,(65121/200000)⟩, ⟨areaIndex (2,4,9),true,(194447/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 36,[1, 396, 9, 5, 382],⟨areaIndex (4,5,8),true,(57221/500000)⟩⟩, .regular ⟨.polynomial 37,[9, 73, 6, 430, 8, 429, 31],⟨areaIndex (0,4,7),true,(132959/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[216, 8, 397, 33, 5, 9, 32],⟨areaIndex (1,4,9),true,(214649/500000)⟩⟩, .regular ⟨.polynomial 47,[413, 9, 28, 34, 19, 405, 17],⟨areaIndex (1,7,9),true,(21957/200000)⟩⟩,
   .regular ⟨.polynomial 46,[416, 0, 394],⟨areaIndex (1,5,9),true,(59157/200000)⟩⟩, .regular ⟨.polynomial 18,[7, 5, 401],⟨areaIndex (2,3,4),true,(304657/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[402, 400, 5],⟨areaIndex (3,4,5),true,(150221/500000)⟩⟩, .support 20 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [17, 24] ⟨areaIndex (0,1,4),true,(137979/1000000)⟩,
   .regular ⟨.polynomial 43,[12],⟨areaIndex (1,2,5),true,(24479/200000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(349779/500000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(695343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[398, 34, 439, 440, 70, 23, 405],⟨areaIndex (5,7,8),true,(61881/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(61881/500000)⟩, ⟨areaIndex (2,4,5),false,(695343/1000000)⟩, ⟨areaIndex (2,3,5),false,(349779/500000)⟩,
   ⟨areaIndex (1,2,5),true,(24479/200000)⟩, ⟨areaIndex (0,1,4),true,(137979/1000000)⟩, ⟨areaIndex (3,4,5),true,(150221/500000)⟩,
   ⟨areaIndex (2,3,4),true,(304657/1000000)⟩, ⟨areaIndex (1,5,9),true,(59157/200000)⟩, ⟨areaIndex (1,7,9),true,(21957/200000)⟩,
   ⟨areaIndex (1,4,9),true,(214649/500000)⟩, ⟨areaIndex (0,4,7),true,(132959/1000000)⟩, ⟨areaIndex (4,5,8),true,(57221/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[398, 416, 10, 441, 30, 25, 403],⟨areaIndex (7,8,9),true,(25273/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[395, 409, 22, 267, 14, 6],⟨areaIndex (4,5,8),true,(22889/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[343, 2, 424, 426, 432, 20, 27],⟨areaIndex (2,7,9),true,(125629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[393, 405, 11, 427, 24, 1, 406],⟨areaIndex (4,7,8),true,(1809/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,9, false⟩,[391, 2, 410, 412, 19, 13, 11],⟨areaIndex (1,8,9),true,(215679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[392, 3, 411, 413, 7, 6],⟨areaIndex (2,5,8),false,(146873/250000)⟩⟩,
   .regular ⟨.polynomial 30,[432, 428, 2],⟨areaIndex (1,4,8),true,(18861/62500)⟩⟩, .regular ⟨.polynomial 34,[421, 4, 409],⟨areaIndex (2,5,9),true,(311629/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[416, 414, 6],⟨areaIndex (3,4,5),true,(60089/200000)⟩⟩, .regular ⟨.polynomial 7,[13, 0, 447, 235, 406],⟨areaIndex (1,4,5),true,(125651/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 418, 3, 1, 404],⟨areaIndex (4,5,8),true,(114449/1000000)⟩⟩, .regular ⟨.polynomial 47,[433, 3, 10, 14, 6, 425, 5],⟨areaIndex (1,7,9),true,(109799/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(109799/1000000)⟩, ⟨areaIndex (4,5,8),true,(114449/1000000)⟩, ⟨areaIndex (1,4,5),true,(125651/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(60089/200000)⟩, ⟨areaIndex (2,5,9),true,(311629/1000000)⟩, ⟨areaIndex (1,4,8),true,(18861/62500)⟩,
   ⟨areaIndex (2,5,8),false,(146873/250000)⟩, ⟨areaIndex (1,8,9),true,(215679/1000000)⟩, ⟨areaIndex (4,7,8),true,(1809/15625)⟩,
   ⟨areaIndex (2,7,9),true,(125629/1000000)⟩, ⟨areaIndex (4,5,8),true,(22889/200000)⟩, ⟨areaIndex (7,8,9),true,(25273/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 19,[420, 418, 1],⟨areaIndex (3,4,5),true,(300449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[407, 421, 6, 279, 3, 0],⟨areaIndex (4,5,8),true,(2289/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[404, 416, 2, 438, 240, 1, 421],⟨areaIndex (3,4,7),true,(161267/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[405, 417, 3, 439, 8, 1, 418],⟨areaIndex (4,7,8),true,(115777/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[442, 438, 0],⟨areaIndex (1,4,8),true,(301777/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(301777/1000000)⟩, ⟨areaIndex (4,7,8),true,(115777/1000000)⟩, ⟨areaIndex (3,4,7),true,(161267/500000)⟩,
   ⟨areaIndex (4,5,8),true,(2289/20000)⟩, ⟨areaIndex (3,4,5),true,(300449/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(300587/1000000)⟩, ⟨areaIndex (1,3,4),true,(175277/250000)⟩, ⟨areaIndex (1,4,8),true,(301777/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(161267/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmmmpStage0
