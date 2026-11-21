module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmmmmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmmmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(13083/15625)), ((21139/200000),(571643/1000000)), ((415629/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(358761/500000)), ((60381/250000),(397161/500000)), ((76939/200000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(113013/200000))]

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
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(189479336569/250000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,8,9),false,(54750421771/100000000000)⟩, ⟨areaIndex (2,3,4),false,(432740569/500000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(293619/500000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(456797563/781250000)⟩, ⟨areaIndex (0,1,3),false,(109643582173/125000000000)⟩,
   ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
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
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (54750421771/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (432740569/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (456797563/781250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (109643582173/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,3,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 7 1 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 7 3 4 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,3,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-20164/15625),[(1,3,4)]), ((-20164/15625),[(1,4,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 1)
        (c := 2) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation21 : Relation := .fan (0,1,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,2,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,5,8) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (2,3,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,4,5) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (3,5,9) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (5,8,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨3,4,5,8,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 0 7 2 3 4 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 4 7 2 3 5 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,1,3,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,2,4,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,4,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (4,5,7,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (0,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (3,4,9) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 1 4 2 3 5 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 8 9 1 2 3 4

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,3,4,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 59, 53],⟨areaIndex (3,7,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 47, 29],⟨areaIndex (1,3,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 30, 28],⟨areaIndex (4,5,8),false,(79607/200000)⟩⟩, .regular ⟨.polynomial 3,[55, 51, 54, 53, 9],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 31, 54, 44, 9],⟨areaIndex (1,3,9),true,(107191/1000000)⟩⟩, .regular ⟨.polynomial 5,[55, 31, 54, 33, 8],⟨areaIndex (1,3,8),true,(176747/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 32, 47, 34, 9],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 7,[74, 37, 63, 57, 21],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 8,[74, 38, 64, 57, 15],⟨areaIndex (0,3,5),true,(5503/50000)⟩⟩, .regular ⟨.polynomial 9,[55, 35, 53, 37, 7],⟨areaIndex (4,5,8),true,(19871/200000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 65, 40, 75, 2, 69, 19],⟨areaIndex (0,4,7),true,(101791/1000000)⟩⟩, .regular ⟨.polynomial 11,[41, 54, 37, 58, 39, 56, 8],⟨areaIndex (1,3,7),true,(54323/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(54323/500000)⟩, ⟨areaIndex (0,4,7),true,(101791/1000000)⟩, ⟨areaIndex (4,5,8),true,(19871/200000)⟩,
   ⟨areaIndex (0,3,5),true,(5503/50000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (2,3,8),true,(13833/125000)⟩,
   ⟨areaIndex (1,3,8),true,(176747/1000000)⟩, ⟨areaIndex (1,3,9),true,(107191/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(79607/200000)⟩, ⟨areaIndex (1,3,8),false,(104461/200000)⟩, ⟨areaIndex (3,7,9),false,(601137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[22, 6, 40],⟨areaIndex (1,4,8),false,(312279/500000)⟩⟩, .regular ⟨.polynomial 13,[6, 50, 41],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩,
   .regular ⟨.polynomial 14,[42, 40, 4],⟨areaIndex (3,4,5),true,(57071/200000)⟩⟩, .support 15 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [79, 2] ⟨areaIndex (0,1,4),true,(54333/500000)⟩,
   .support 16 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [45, 19] ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, .regular ⟨.polynomial 17,[13],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (2,3,5),false,(142929/200000)⟩⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩,
   .regular ⟨.polynomial 19,[59],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[36, 59, 10, 83, 78, 61, 48],⟨areaIndex (3,7,9),true,(133879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[35, 0, 75, 81, 78, 7, 45],⟨areaIndex (4,5,7),true,(68851/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[36, 1, 76, 82, 77, 49, 41],⟨areaIndex (5,7,8),true,(4599/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(4599/40000)⟩, ⟨areaIndex (4,5,7),true,(68851/500000)⟩, ⟨areaIndex (3,7,9),true,(133879/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(142929/200000)⟩,
   ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, ⟨areaIndex (0,1,4),true,(54333/500000)⟩,
   ⟨areaIndex (3,4,5),true,(57071/200000)⟩, ⟨areaIndex (2,3,4),true,(37083/125000)⟩, ⟨areaIndex (1,4,8),false,(312279/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[34, 53, 71, 12, 90, 15, 80],⟨areaIndex (0,5,7),true,(47387/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,2, true⟩,[35, 54, 72, 13, 37, 36],⟨areaIndex (1,2,7),false,(8208/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,9, true⟩,[36, 55, 73, 14, 34, 32],⟨areaIndex (1,7,9),false,(595509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[37, 55, 73, 21, 93, 18, 83],⟨areaIndex (0,5,8),true,(49161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[38, 56, 74, 22, 20, 13],⟨areaIndex (4,5,8),true,(100543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[8, 57, 66, 22, 10, 9],⟨areaIndex (2,5,8),false,(620729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 7, 65, 68, 70, 57, 55],⟨areaIndex (3,7,9),true,(35547/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[11, 8, 66, 69, 62, 51, 49],⟨areaIndex (7,8,9),true,(58797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[2, 8, 65, 67, 100, 98, 96],⟨areaIndex (0,1,7),true,(120867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[36, 4, 59, 61, 92, 22, 8],⟨areaIndex (0,7,8),true,(47341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[37, 5, 60, 62, 44, 26],⟨areaIndex (1,4,8),false,(591853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, false⟩,[38, 6, 61, 63, 44, 42],⟨areaIndex (1,5,8),false,(768337/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(768337/1000000)⟩, ⟨areaIndex (1,4,8),false,(591853/1000000)⟩, ⟨areaIndex (0,7,8),true,(47341/500000)⟩,
   ⟨areaIndex (0,1,7),true,(120867/1000000)⟩, ⟨areaIndex (7,8,9),true,(58797/500000)⟩, ⟨areaIndex (3,7,9),true,(35547/250000)⟩,
   ⟨areaIndex (2,5,8),false,(620729/1000000)⟩, ⟨areaIndex (4,5,8),true,(100543/1000000)⟩, ⟨areaIndex (0,5,8),true,(49161/500000)⟩,
   ⟨areaIndex (1,7,9),false,(595509/1000000)⟩, ⟨areaIndex (1,2,7),false,(8208/15625)⟩, ⟨areaIndex (0,5,7),true,(47387/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[39, 7, 62, 64, 22, 77],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, true⟩,[40, 8, 63, 65, 38, 37],⟨areaIndex (5,8,9),false,(168881/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[38, 57, 59, 15, 90, 20, 89],⟨areaIndex (1,2,7),true,(116827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[1, 7, 58, 15, 102, 100, 99],⟨areaIndex (0,2,7),true,(59303/500000)⟩⟩,
   .support 20 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [90, 42] ⟨areaIndex (1,4,9),true,(160391/500000)⟩, .regular ⟨.polynomial 21,[8, 7, 84],⟨areaIndex (0,1,8),true,(308549/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[101, 95, 11],⟨areaIndex (0,3,9),true,(82047/250000)⟩⟩, .regular ⟨.polynomial 22,[4, 90, 81],⟨areaIndex (1,2,4),true,(302827/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[89, 87, 20],⟨areaIndex (1,5,8),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 24,[8, 82, 73],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩,
   .regular ⟨.polynomial 25,[84, 81, 23],⟨areaIndex (2,4,5),true,(161851/500000)⟩⟩, .regular ⟨.polynomial 2,[75, 73, 18],⟨areaIndex (3,4,5),true,(286543/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(286543/1000000)⟩, ⟨areaIndex (2,4,5),true,(161851/500000)⟩, ⟨areaIndex (2,3,4),true,(74869/250000)⟩,
   ⟨areaIndex (1,5,8),true,(12039/40000)⟩, ⟨areaIndex (1,2,4),true,(302827/1000000)⟩, ⟨areaIndex (0,3,9),true,(82047/250000)⟩,
   ⟨areaIndex (0,1,8),true,(308549/1000000)⟩, ⟨areaIndex (1,4,9),true,(160391/500000)⟩, ⟨areaIndex (0,2,7),true,(59303/500000)⟩,
   ⟨areaIndex (1,2,7),true,(116827/1000000)⟩, ⟨areaIndex (5,8,9),false,(168881/250000)⟩, ⟨areaIndex (2,3,8),true,(28369/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[31, 17, 67],⟨areaIndex (3,5,9),true,(70981/200000)⟩⟩, .regular ⟨.polynomial 27,[25, 68, 17],⟨areaIndex (5,8,9),true,(325569/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 45, 101, 100, 56],⟨areaIndex (1,2,3),true,(54233/500000)⟩⟩, .regular ⟨.polynomial 28,[101, 94, 45, 98, 16],⟨areaIndex (1,3,7),true,(136823/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 79, 102, 92, 31],⟨areaIndex (1,3,9),true,(131489/1000000)⟩⟩, .regular ⟨.polynomial 6,[7, 79, 94, 81, 56],⟨areaIndex (2,3,8),true,(28481/250000)⟩⟩,
   .regular ⟨.polynomial 29,[82, 5, 81, 80, 57],⟨areaIndex (3,8,9),true,(100941/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 7, 111, 105, 69],⟨areaIndex (1,4,5),true,(112717/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[122, 8, 112, 105, 63],⟨areaIndex (0,3,5),true,(22251/200000)⟩⟩, .regular ⟨.polynomial 9,[103, 83, 12, 85, 55],⟨areaIndex (4,5,8),true,(25817/250000)⟩⟩,
   .regular ⟨.polynomial 30,[12, 33, 10, 18, 11, 117, 39],⟨areaIndex (0,4,7),true,(32349/250000)⟩⟩, .regular ⟨.polynomial 31,[10, 97, 93, 88, 99, 36, 40],⟨areaIndex (4,7,9),true,(25103/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(25103/250000)⟩, ⟨areaIndex (0,4,7),true,(32349/250000)⟩, ⟨areaIndex (4,5,8),true,(25817/250000)⟩,
   ⟨areaIndex (0,3,5),true,(22251/200000)⟩, ⟨areaIndex (1,4,5),true,(112717/1000000)⟩, ⟨areaIndex (3,8,9),true,(100941/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(28481/250000)⟩, ⟨areaIndex (1,3,9),true,(131489/1000000)⟩, ⟨areaIndex (1,3,7),true,(136823/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(54233/500000)⟩, ⟨areaIndex (5,8,9),true,(325569/1000000)⟩, ⟨areaIndex (3,5,9),true,(70981/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 32,[27, 119, 8],⟨areaIndex (0,1,3),true,(35069/100000)⟩⟩, .regular ⟨.polynomial 33,[21, 2, 99],⟨areaIndex (0,2,4),true,(170501/500000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 99, 90],⟨areaIndex (2,3,4),true,(74981/250000)⟩⟩, .regular ⟨.polynomial 14,[91, 89, 5],⟨areaIndex (3,4,5),true,(72317/250000)⟩⟩,
   .regular ⟨.polynomial 34,[92, 9, 84],⟨areaIndex (3,4,9),true,(286941/1000000)⟩⟩, .regular ⟨.polynomial 35,[42, 5, 84],⟨areaIndex (4,5,9),true,(165557/500000)⟩⟩,
   .support 15 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [24, 31] ⟨areaIndex (0,1,4),true,(130039/1000000)⟩, .regular ⟨.polynomial 17,[16],⟨areaIndex (1,2,5),true,(54233/500000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (2,3,5),false,(177683/250000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (2,4,5),false,(175019/250000)⟩⟩,
   .regular ⟨.polynomial 19,[23],⟨areaIndex (2,3,4),false,(338149/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[86, 109, 12, 31, 28, 111, 6],⟨areaIndex (3,7,9),true,(5841/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(5841/40000)⟩, ⟨areaIndex (2,3,4),false,(338149/500000)⟩, ⟨areaIndex (2,4,5),false,(175019/250000)⟩,
   ⟨areaIndex (2,3,5),false,(177683/250000)⟩, ⟨areaIndex (1,2,5),true,(54233/500000)⟩, ⟨areaIndex (0,1,4),true,(130039/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(165557/500000)⟩, ⟨areaIndex (3,4,9),true,(286941/1000000)⟩, ⟨areaIndex (3,4,5),true,(72317/250000)⟩,
   ⟨areaIndex (2,3,4),true,(74981/250000)⟩, ⟨areaIndex (0,2,4),true,(170501/500000)⟩, ⟨areaIndex (0,1,3),true,(35069/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[85, 0, 125, 131, 128, 8, 6],⟨areaIndex (4,5,7),true,(72161/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[86, 1, 126, 132, 45, 99, 23],⟨areaIndex (5,7,8),true,(24293/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[84, 103, 121, 22, 140, 17, 130],⟨areaIndex (0,5,7),true,(47449/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[85, 103, 121, 69, 141, 18, 131],⟨areaIndex (0,5,8),true,(19739/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[40, 2, 119, 121, 25, 117, 22],⟨areaIndex (2,3,7),true,(73173/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 60, 112, 0, 145, 16, 143],⟨areaIndex (0,1,7),true,(63359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 5, 113, 116, 118, 13, 29],⟨areaIndex (3,7,9),true,(30711/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[9, 6, 114, 117, 110, 99, 29],⟨areaIndex (7,8,9),true,(24779/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[83, 22, 106, 108, 139, 21, 5],⟨areaIndex (0,7,8),true,(99097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[84, 23, 107, 109, 91, 25],⟨areaIndex (1,4,8),false,(73943/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[85, 24, 108, 110, 19, 123],⟨areaIndex (2,3,8),true,(28499/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[86, 25, 109, 111, 14, 13],⟨areaIndex (2,5,8),false,(595861/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(595861/1000000)⟩, ⟨areaIndex (2,3,8),true,(28499/250000)⟩, ⟨areaIndex (1,4,8),false,(73943/125000)⟩,
   ⟨areaIndex (0,7,8),true,(99097/1000000)⟩, ⟨areaIndex (7,8,9),true,(24779/200000)⟩, ⟨areaIndex (3,7,9),true,(30711/200000)⟩,
   ⟨areaIndex (0,1,7),true,(63359/500000)⟩, ⟨areaIndex (2,3,7),true,(73173/500000)⟩, ⟨areaIndex (0,5,8),true,(19739/200000)⟩,
   ⟨areaIndex (0,5,7),true,(47449/500000)⟩, ⟨areaIndex (5,7,8),true,(24293/200000)⟩, ⟨areaIndex (4,5,7),true,(72161/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[87, 26, 110, 112, 19, 35],⟨areaIndex (3,8,9),true,(20441/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[87, 105, 0, 113, 8, 123, 117],⟨areaIndex (2,7,8),true,(25037/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[86, 105, 26, 13, 24, 149, 146],⟨areaIndex (0,2,7),true,(123431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[87, 106, 27, 14, 43, 19, 138],⟨areaIndex (1,2,7),true,(24159/200000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 7, 131],⟨areaIndex (0,1,8),true,(63763/200000)⟩⟩, .regular ⟨.polynomial 36,[2, 8, 3],⟨areaIndex (0,2,8),true,(80669/250000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 137, 128],⟨areaIndex (1,2,4),true,(61359/200000)⟩⟩, .regular ⟨.polynomial 23,[136, 134, 17],⟨areaIndex (1,5,8),true,(61493/200000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 129, 120],⟨areaIndex (2,3,4),true,(74999/250000)⟩⟩, .regular ⟨.polynomial 25,[131, 128, 20],⟨areaIndex (2,4,5),true,(165161/500000)⟩⟩,
   .regular ⟨.polynomial 37,[122, 9, 114],⟨areaIndex (3,4,9),true,(57641/200000)⟩⟩, .regular ⟨.polynomial 26,[78, 16, 114],⟨areaIndex (3,5,9),true,(5723/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(5723/15625)⟩, ⟨areaIndex (3,4,9),true,(57641/200000)⟩, ⟨areaIndex (2,4,5),true,(165161/500000)⟩,
   ⟨areaIndex (2,3,4),true,(74999/250000)⟩, ⟨areaIndex (1,5,8),true,(61493/200000)⟩, ⟨areaIndex (1,2,4),true,(61359/200000)⟩,
   ⟨areaIndex (0,2,8),true,(80669/250000)⟩, ⟨areaIndex (0,1,8),true,(63763/200000)⟩, ⟨areaIndex (1,2,7),true,(24159/200000)⟩,
   ⟨areaIndex (0,2,7),true,(123431/1000000)⟩, ⟨areaIndex (2,7,8),true,(25037/250000)⟩, ⟨areaIndex (3,8,9),true,(20441/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[22, 115, 16],⟨areaIndex (5,8,9),true,(8459/25000)⟩⟩, .regular ⟨.polynomial 3,[6, 44, 148, 147, 103],⟨areaIndex (1,2,3),true,(117277/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[148, 141, 92, 145, 16],⟨areaIndex (1,3,7),true,(27379/200000)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 149, 139, 28],⟨areaIndex (1,3,9),true,(145411/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 126, 141, 128, 103],⟨areaIndex (2,3,8),true,(114007/1000000)⟩⟩, .regular ⟨.polynomial 29,[129, 5, 6, 127, 104],⟨areaIndex (3,8,9),true,(13027/125000)⟩⟩,
   .regular ⟨.polynomial 7,[35, 38, 158, 152, 116],⟨areaIndex (1,4,5),true,(2407/20000)⟩⟩, .regular ⟨.polynomial 8,[169, 39, 159, 152, 110],⟨areaIndex (0,3,5),true,(55843/500000)⟩⟩,
   .regular ⟨.polynomial 9,[150, 130, 12, 132, 102],⟨areaIndex (4,5,8),true,(13053/125000)⟩⟩, .regular ⟨.polynomial 30,[12, 30, 41, 18, 11, 164, 36],⟨areaIndex (0,4,7),true,(26703/200000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 144, 140, 135, 146, 33, 37],⟨areaIndex (4,7,9),true,(103319/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 144, 135],⟨areaIndex (2,3,4),true,(300007/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(300007/1000000)⟩, ⟨areaIndex (4,7,9),true,(103319/1000000)⟩, ⟨areaIndex (0,4,7),true,(26703/200000)⟩,
   ⟨areaIndex (4,5,8),true,(13053/125000)⟩, ⟨areaIndex (0,3,5),true,(55843/500000)⟩, ⟨areaIndex (1,4,5),true,(2407/20000)⟩,
   ⟨areaIndex (3,8,9),true,(13027/125000)⟩, ⟨areaIndex (2,3,8),true,(114007/1000000)⟩, ⟨areaIndex (1,3,9),true,(145411/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(27379/200000)⟩, ⟨areaIndex (1,2,3),true,(117277/1000000)⟩, ⟨areaIndex (5,8,9),true,(8459/25000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 14,[136, 134, 3],⟨areaIndex (3,4,5),true,(36303/125000)⟩⟩, .regular ⟨.polynomial 34,[137, 7, 129],⟨areaIndex (3,4,9),true,(36277/125000)⟩⟩,
   .regular ⟨.polynomial 35,[37, 3, 129],⟨areaIndex (4,5,9),true,(340641/1000000)⟩⟩, .support 15 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [22, 29] ⟨areaIndex (0,1,4),true,(67231/500000)⟩,
   .regular ⟨.polynomial 17,[14],⟨areaIndex (1,2,5),true,(117277/1000000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (2,3,5),false,(88697/125000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (2,4,5),false,(699993/1000000)⟩⟩, .regular ⟨.polynomial 19,[21],⟨areaIndex (2,3,4),false,(334839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[129, 37, 169, 175, 172, 7, 5],⟨areaIndex (4,5,7),true,(9099/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[130, 38, 170, 176, 41, 143, 20],⟨areaIndex (5,7,8),true,(1231/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[128, 147, 165, 19, 184, 14, 174],⟨areaIndex (0,5,7),true,(94943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[129, 147, 165, 113, 185, 15, 175],⟨areaIndex (0,5,8),true,(98829/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(98829/1000000)⟩, ⟨areaIndex (0,5,7),true,(94943/1000000)⟩, ⟨areaIndex (5,7,8),true,(1231/10000)⟩,
   ⟨areaIndex (4,5,7),true,(9099/62500)⟩, ⟨areaIndex (2,3,4),false,(334839/500000)⟩, ⟨areaIndex (2,4,5),false,(699993/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(88697/125000)⟩, ⟨areaIndex (1,2,5),true,(117277/1000000)⟩, ⟨areaIndex (0,1,4),true,(67231/500000)⟩,
   ⟨areaIndex (4,5,9),true,(340641/1000000)⟩, ⟨areaIndex (3,4,9),true,(36277/125000)⟩, ⟨areaIndex (3,4,5),true,(36303/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[84, 2, 163, 165, 22, 161, 19],⟨areaIndex (2,3,7),true,(3777/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 4, 156, 159, 161, 11, 25],⟨areaIndex (3,7,9),true,(38877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[7, 5, 157, 160, 153, 142, 25],⟨areaIndex (7,8,9),true,(62799/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[39, 5, 37, 158, 191, 189, 34],⟨areaIndex (0,1,7),true,(32061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[127, 19, 150, 152, 183, 18, 5],⟨areaIndex (0,7,8),true,(1247/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[128, 20, 151, 153, 135, 22],⟨areaIndex (1,4,8),false,(73791/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[129, 21, 152, 154, 18, 167],⟨areaIndex (2,3,8),true,(114009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[130, 22, 153, 155, 13, 12],⟨areaIndex (2,5,8),false,(29753/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[131, 23, 154, 156, 18, 32],⟨areaIndex (3,8,9),true,(104537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[131, 149, 0, 157, 8, 167, 161],⟨areaIndex (2,7,8),true,(100783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[130, 149, 23, 13, 39, 17, 181],⟨areaIndex (1,2,7),true,(122543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[93, 8, 150, 13, 194, 41, 191],⟨areaIndex (0,2,7),true,(124619/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(124619/1000000)⟩, ⟨areaIndex (1,2,7),true,(122543/1000000)⟩, ⟨areaIndex (2,7,8),true,(100783/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(104537/1000000)⟩, ⟨areaIndex (2,5,8),false,(29753/50000)⟩, ⟨areaIndex (2,3,8),true,(114009/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(73791/125000)⟩, ⟨areaIndex (0,7,8),true,(1247/12500)⟩, ⟨areaIndex (0,1,7),true,(32061/250000)⟩,
   ⟨areaIndex (7,8,9),true,(62799/500000)⟩, ⟨areaIndex (3,7,9),true,(38877/250000)⟩, ⟨areaIndex (2,3,7),true,(3777/25000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[8, 7, 175],⟨areaIndex (0,1,8),true,(80251/250000)⟩⟩, .regular ⟨.polynomial 36,[1, 8, 3],⟨areaIndex (0,2,8),true,(162581/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 181, 172],⟨areaIndex (1,2,4),true,(308543/1000000)⟩⟩, .regular ⟨.polynomial 23,[180, 178, 17],⟨areaIndex (1,5,8),true,(3091/10000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 173, 164],⟨areaIndex (2,3,4),true,(300009/1000000)⟩⟩, .regular ⟨.polynomial 25,[175, 172, 20],⟨areaIndex (2,4,5),true,(5181/15625)⟩⟩,
   .regular ⟨.polynomial 37,[166, 9, 158],⟨areaIndex (3,4,9),true,(290537/1000000)⟩⟩, .regular ⟨.polynomial 26,[122, 17, 158],⟨areaIndex (3,5,9),true,(14729/40000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 159, 17],⟨areaIndex (5,8,9),true,(170849/500000)⟩⟩, .regular ⟨.polynomial 3,[6, 41, 192, 191, 147],⟨areaIndex (1,2,3),true,(61169/500000)⟩⟩,
   .regular ⟨.polynomial 28,[192, 185, 136, 189, 16],⟨areaIndex (1,3,7),true,(137177/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 193, 183, 27],⟨areaIndex (1,3,9),true,(149453/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(149453/1000000)⟩, ⟨areaIndex (1,3,7),true,(137177/1000000)⟩, ⟨areaIndex (1,2,3),true,(61169/500000)⟩,
   ⟨areaIndex (5,8,9),true,(170849/500000)⟩, ⟨areaIndex (3,5,9),true,(14729/40000)⟩, ⟨areaIndex (3,4,9),true,(290537/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(5181/15625)⟩, ⟨areaIndex (2,3,4),true,(300009/1000000)⟩, ⟨areaIndex (1,5,8),true,(3091/10000)⟩,
   ⟨areaIndex (1,2,4),true,(308543/1000000)⟩, ⟨areaIndex (0,2,8),true,(162581/500000)⟩, ⟨areaIndex (0,1,8),true,(80251/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[172, 4, 5, 170, 147],⟨areaIndex (3,8,9),true,(104899/1000000)⟩⟩, .regular ⟨.polynomial 7,[33, 36, 201, 195, 159],⟨areaIndex (1,4,5),true,(3051/25000)⟩⟩,
   .regular ⟨.polynomial 8,[212, 37, 202, 195, 153],⟨areaIndex (0,3,5),true,(111869/1000000)⟩⟩, .regular ⟨.polynomial 9,[193, 173, 11, 175, 145],⟨areaIndex (4,5,8),true,(20943/200000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 29, 39, 16, 10, 207, 34],⟨areaIndex (0,4,7),true,(67303/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 187, 183, 178, 189, 32, 35],⟨areaIndex (4,7,9),true,(25977/250000)⟩⟩,
   .regular ⟨.polynomial 14,[178, 176, 2],⟨areaIndex (3,4,5),true,(58143/200000)⟩⟩, .regular ⟨.polynomial 34,[179, 6, 171],⟨areaIndex (3,4,9),true,(290899/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[35, 2, 171],⟨areaIndex (4,5,9),true,(85623/250000)⟩⟩, .support 15 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [20, 27] ⟨areaIndex (0,1,4),true,(67883/500000)⟩,
   .regular ⟨.polynomial 17,[12],⟨areaIndex (1,2,5),true,(61169/500000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (2,3,5),false,(141857/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(141857/200000)⟩, ⟨areaIndex (1,2,5),true,(61169/500000)⟩, ⟨areaIndex (0,1,4),true,(67883/500000)⟩,
   ⟨areaIndex (4,5,9),true,(85623/250000)⟩, ⟨areaIndex (3,4,9),true,(290899/1000000)⟩, ⟨areaIndex (3,4,5),true,(58143/200000)⟩,
   ⟨areaIndex (4,7,9),true,(25977/250000)⟩, ⟨areaIndex (0,4,7),true,(67303/500000)⟩, ⟨areaIndex (4,5,8),true,(20943/200000)⟩,
   ⟨areaIndex (0,3,5),true,(111869/1000000)⟩, ⟨areaIndex (1,4,5),true,(3051/25000)⟩, ⟨areaIndex (3,8,9),true,(104899/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 19,[19],⟨areaIndex (2,4,5),false,(699991/1000000)⟩⟩, .regular ⟨.polynomial 19,[19],⟨areaIndex (2,3,4),false,(10444/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[171, 36, 211, 217, 214, 7, 5],⟨areaIndex (4,5,7),true,(145837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[172, 37, 212, 218, 39, 185, 18],⟨areaIndex (5,7,8),true,(24707/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[170, 189, 207, 17, 226, 13, 216],⟨areaIndex (0,5,7),true,(47481/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[171, 189, 207, 155, 227, 14, 217],⟨areaIndex (0,5,8),true,(49443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[126, 2, 205, 207, 20, 203, 35],⟨areaIndex (2,3,7),true,(151897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 4, 198, 201, 203, 11, 23],⟨areaIndex (3,7,9),true,(77929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[7, 5, 199, 202, 195, 184, 23],⟨areaIndex (7,8,9),true,(126041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[37, 5, 35, 200, 233, 231, 32],⟨areaIndex (0,1,7),true,(64317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[169, 18, 192, 194, 225, 17, 5],⟨areaIndex (0,7,8),true,(99937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[170, 19, 193, 195, 177, 21],⟨areaIndex (1,4,8),false,(590059/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(590059/1000000)⟩, ⟨areaIndex (0,7,8),true,(99937/1000000)⟩, ⟨areaIndex (0,1,7),true,(64317/500000)⟩,
   ⟨areaIndex (7,8,9),true,(126041/1000000)⟩, ⟨areaIndex (3,7,9),true,(77929/500000)⟩, ⟨areaIndex (2,3,7),true,(151897/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(49443/500000)⟩, ⟨areaIndex (0,5,7),true,(47481/500000)⟩, ⟨areaIndex (5,7,8),true,(24707/200000)⟩,
   ⟨areaIndex (4,5,7),true,(145837/1000000)⟩, ⟨areaIndex (2,3,4),false,(10444/15625)⟩, ⟨areaIndex (2,4,5),false,(699991/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[171, 20, 194, 196, 12, 11],⟨areaIndex (2,5,8),false,(594861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[172, 21, 195, 197, 17, 29],⟨areaIndex (3,8,9),true,(26239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[172, 190, 0, 198, 7, 208, 202],⟨areaIndex (2,7,8),true,(25223/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[171, 190, 21, 12, 36, 16, 222],⟨areaIndex (1,2,7),true,(12347/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[134, 7, 191, 12, 235, 38, 232],⟨areaIndex (0,2,7),true,(124961/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 6, 216],⟨areaIndex (0,1,8),true,(321571/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 7, 3],⟨areaIndex (0,2,8),true,(32579/100000)⟩⟩, .regular ⟨.polynomial 22,[3, 222, 213],⟨areaIndex (1,2,4),true,(30947/100000)⟩⟩,
   .regular ⟨.polynomial 23,[221, 219, 16],⟨areaIndex (1,5,8),true,(61907/200000)⟩⟩, .regular ⟨.polynomial 25,[215, 212, 18],⟨areaIndex (2,4,5),true,(331837/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[206, 8, 198],⟨areaIndex (3,4,9),true,(72739/250000)⟩⟩, .regular ⟨.polynomial 26,[162, 15, 198],⟨areaIndex (3,5,9),true,(14743/40000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(14743/40000)⟩, ⟨areaIndex (3,4,9),true,(72739/250000)⟩, ⟨areaIndex (2,4,5),true,(331837/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(61907/200000)⟩, ⟨areaIndex (1,2,4),true,(30947/100000)⟩, ⟨areaIndex (0,2,8),true,(32579/100000)⟩,
   ⟨areaIndex (0,1,8),true,(321571/1000000)⟩, ⟨areaIndex (0,2,7),true,(124961/1000000)⟩, ⟨areaIndex (1,2,7),true,(12347/100000)⟩,
   ⟨areaIndex (2,7,8),true,(25223/250000)⟩, ⟨areaIndex (3,8,9),true,(26239/250000)⟩, ⟨areaIndex (2,5,8),false,(594861/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 27,[20, 199, 15],⟨areaIndex (5,8,9),true,(21411/62500)⟩⟩, .regular ⟨.polynomial 3,[5, 37, 232, 231, 187],⟨areaIndex (1,2,3),true,(123887/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[232, 225, 176, 229, 14],⟨areaIndex (1,3,7),true,(137239/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 4, 233, 223, 25],⟨areaIndex (1,3,9),true,(75243/500000)⟩⟩,
   .regular ⟨.polynomial 29,[212, 4, 5, 210, 187],⟨areaIndex (3,8,9),true,(105021/1000000)⟩⟩, .regular ⟨.polynomial 7,[31, 34, 241, 235, 199],⟨areaIndex (1,4,5),true,(122533/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[252, 35, 242, 235, 193],⟨areaIndex (0,3,5),true,(22383/200000)⟩⟩, .regular ⟨.polynomial 9,[233, 213, 10, 215, 185],⟨areaIndex (4,5,8),true,(13099/125000)⟩⟩,
   .regular ⟨.polynomial 30,[51, 27, 37, 15, 10, 247, 32],⟨areaIndex (0,4,7),true,(67447/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 227, 223, 218, 229, 30, 33],⟨areaIndex (4,7,9),true,(10403/100000)⟩⟩,
   .regular ⟨.polynomial 14,[218, 216, 2],⟨areaIndex (3,4,5),true,(36349/125000)⟩⟩, .regular ⟨.polynomial 34,[219, 6, 211],⟨areaIndex (3,4,9),true,(291021/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(291021/1000000)⟩, ⟨areaIndex (3,4,5),true,(36349/125000)⟩, ⟨areaIndex (4,7,9),true,(10403/100000)⟩,
   ⟨areaIndex (0,4,7),true,(67447/500000)⟩, ⟨areaIndex (4,5,8),true,(13099/125000)⟩, ⟨areaIndex (0,3,5),true,(22383/200000)⟩,
   ⟨areaIndex (1,4,5),true,(122533/1000000)⟩, ⟨areaIndex (3,8,9),true,(105021/1000000)⟩, ⟨areaIndex (1,3,9),true,(75243/500000)⟩,
   ⟨areaIndex (1,3,7),true,(137239/1000000)⟩, ⟨areaIndex (1,2,3),true,(123887/1000000)⟩, ⟨areaIndex (5,8,9),true,(21411/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 35,[33, 2, 211],⟨areaIndex (4,5,9),true,(342867/1000000)⟩⟩, .support 15 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [19, 25] ⟨areaIndex (0,1,4),true,(136091/1000000)⟩,
   .regular ⟨.polynomial 17,[12],⟨areaIndex (1,2,5),true,(123887/1000000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (2,3,5),false,(88651/125000)⟩⟩,
   .regular ⟨.polynomial 19,[18],⟨areaIndex (2,3,4),false,(668163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[210, 33, 250, 256, 253, 6, 4],⟨areaIndex (4,5,7),true,(14589/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[211, 34, 251, 257, 36, 224, 17],⟨areaIndex (5,7,8),true,(30913/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[209, 228, 246, 16, 265, 12, 255],⟨areaIndex (0,5,7),true,(47483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[210, 228, 246, 194, 266, 13, 256],⟨areaIndex (0,5,8),true,(989/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[165, 2, 244, 246, 19, 242, 74],⟨areaIndex (2,3,7),true,(152147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[45, 4, 237, 240, 242, 10, 22],⟨areaIndex (3,7,9),true,(155921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[46, 5, 238, 241, 234, 223, 22],⟨areaIndex (7,8,9),true,(63079/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(63079/500000)⟩, ⟨areaIndex (3,7,9),true,(155921/1000000)⟩, ⟨areaIndex (2,3,7),true,(152147/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(989/10000)⟩, ⟨areaIndex (0,5,7),true,(47483/500000)⟩, ⟨areaIndex (5,7,8),true,(30913/250000)⟩,
   ⟨areaIndex (4,5,7),true,(14589/100000)⟩, ⟨areaIndex (2,3,4),false,(668163/1000000)⟩, ⟨areaIndex (2,3,5),false,(88651/125000)⟩,
   ⟨areaIndex (1,2,5),true,(123887/1000000)⟩, ⟨areaIndex (0,1,4),true,(136091/1000000)⟩, ⟨areaIndex (4,5,9),true,(342867/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[35, 5, 33, 239, 272, 270, 30],⟨areaIndex (0,1,7),true,(64367/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[208, 17, 231, 233, 264, 16, 5],⟨areaIndex (0,7,8),true,(6249/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[209, 18, 232, 234, 216, 20],⟨areaIndex (1,4,8),false,(589981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[210, 19, 233, 235, 11, 50],⟨areaIndex (2,5,8),false,(594809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[211, 20, 234, 236, 16, 28],⟨areaIndex (3,8,9),true,(13129/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[211, 229, 0, 237, 7, 247, 241],⟨areaIndex (2,7,8),true,(50463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[210, 229, 20, 12, 34, 15, 261],⟨areaIndex (1,2,7),true,(123801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[173, 7, 230, 12, 274, 36, 271],⟨areaIndex (0,2,7),true,(15631/125000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 6, 255],⟨areaIndex (0,1,8),true,(160859/500000)⟩⟩, .regular ⟨.polynomial 36,[1, 7, 3],⟨areaIndex (0,2,8),true,(162979/500000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 261, 252],⟨areaIndex (1,2,4),true,(309801/1000000)⟩⟩, .regular ⟨.polynomial 23,[260, 258, 16],⟨areaIndex (1,5,8),true,(77413/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(77413/250000)⟩, ⟨areaIndex (1,2,4),true,(309801/1000000)⟩, ⟨areaIndex (0,2,8),true,(162979/500000)⟩,
   ⟨areaIndex (0,1,8),true,(160859/500000)⟩, ⟨areaIndex (0,2,7),true,(15631/125000)⟩, ⟨areaIndex (1,2,7),true,(123801/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(50463/500000)⟩, ⟨areaIndex (3,8,9),true,(13129/125000)⟩, ⟨areaIndex (2,5,8),false,(594809/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(589981/1000000)⟩, ⟨areaIndex (0,7,8),true,(6249/62500)⟩, ⟨areaIndex (0,1,7),true,(64367/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[254, 251, 18],⟨areaIndex (2,4,5),true,(33189/100000)⟩⟩, .regular ⟨.polynomial 37,[245, 8, 237],⟨areaIndex (3,4,9),true,(36379/125000)⟩⟩,
   .regular ⟨.polynomial 26,[201, 15, 237],⟨areaIndex (3,5,9),true,(184319/500000)⟩⟩, .regular ⟨.polynomial 27,[20, 238, 15],⟨areaIndex (5,8,9),true,(34281/100000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 36, 271, 270, 226],⟨areaIndex (1,2,3),true,(1243/10000)⟩⟩, .regular ⟨.polynomial 28,[271, 264, 215, 268, 14],⟨areaIndex (1,3,7),true,(137257/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 4, 272, 262, 25],⟨areaIndex (1,3,9),true,(150737/1000000)⟩⟩, .regular ⟨.polynomial 29,[251, 4, 5, 249, 226],⟨areaIndex (3,8,9),true,(105043/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[30, 33, 280, 274, 238],⟨areaIndex (1,4,5),true,(3833/31250)⟩⟩, .regular ⟨.polynomial 8,[291, 34, 281, 274, 232],⟨areaIndex (0,3,5),true,(13991/125000)⟩⟩,
   .regular ⟨.polynomial 9,[272, 252, 10, 254, 224],⟨areaIndex (4,5,8),true,(104813/1000000)⟩⟩, .regular ⟨.polynomial 30,[90, 27, 36, 15, 10, 286, 31],⟨areaIndex (0,4,7),true,(67483/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(67483/500000)⟩, ⟨areaIndex (4,5,8),true,(104813/1000000)⟩, ⟨areaIndex (0,3,5),true,(13991/125000)⟩,
   ⟨areaIndex (1,4,5),true,(3833/31250)⟩, ⟨areaIndex (3,8,9),true,(105043/1000000)⟩, ⟨areaIndex (1,3,9),true,(150737/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(137257/1000000)⟩, ⟨areaIndex (1,2,3),true,(1243/10000)⟩, ⟨areaIndex (5,8,9),true,(34281/100000)⟩,
   ⟨areaIndex (3,5,9),true,(184319/500000)⟩, ⟨areaIndex (3,4,9),true,(36379/125000)⟩, ⟨areaIndex (2,4,5),true,(33189/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 31,[9, 266, 262, 257, 268, 30, 32],⟨areaIndex (4,7,9),true,(104057/1000000)⟩⟩, .regular ⟨.polynomial 14,[257, 255, 2],⟨areaIndex (3,4,5),true,(290813/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[258, 6, 250],⟨areaIndex (3,4,9),true,(291043/1000000)⟩⟩, .regular ⟨.polynomial 35,[33, 2, 250],⟨areaIndex (4,5,9),true,(342947/1000000)⟩⟩,
   .support 15 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [19, 25] ⟨areaIndex (0,1,4),true,(136177/1000000)⟩, .regular ⟨.polynomial 17,[12],⟨areaIndex (1,2,5),true,(1243/10000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (2,3,5),false,(709187/1000000)⟩⟩, .regular ⟨.polynomial 19,[18],⟨areaIndex (2,3,4),false,(66811/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[249, 33, 289, 295, 292, 6, 4],⟨areaIndex (4,5,7),true,(72951/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[250, 34, 290, 296, 36, 263, 17],⟨areaIndex (5,7,8),true,(123683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[248, 267, 285, 16, 304, 12, 294],⟨areaIndex (0,5,7),true,(11871/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[249, 267, 285, 233, 305, 13, 295],⟨areaIndex (0,5,8),true,(19781/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(19781/200000)⟩, ⟨areaIndex (0,5,7),true,(11871/125000)⟩, ⟨areaIndex (5,7,8),true,(123683/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(72951/500000)⟩, ⟨areaIndex (2,3,4),false,(66811/100000)⟩, ⟨areaIndex (2,3,5),false,(709187/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(1243/10000)⟩, ⟨areaIndex (0,1,4),true,(136177/1000000)⟩, ⟨areaIndex (4,5,9),true,(342947/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(291043/1000000)⟩, ⟨areaIndex (3,4,5),true,(290813/1000000)⟩, ⟨areaIndex (4,7,9),true,(104057/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[204, 2, 283, 285, 19, 281, 113],⟨areaIndex (2,3,7),true,(76107/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[84, 4, 276, 279, 281, 10, 22],⟨areaIndex (3,7,9),true,(38983/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[85, 5, 277, 280, 273, 262, 22],⟨areaIndex (7,8,9),true,(126189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[35, 5, 33, 278, 311, 309, 30],⟨areaIndex (0,1,7),true,(3219/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[247, 17, 270, 272, 303, 16, 5],⟨areaIndex (0,7,8),true,(19999/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[248, 18, 271, 273, 255, 20],⟨areaIndex (1,4,8),false,(589961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[249, 19, 272, 274, 11, 89],⟨areaIndex (2,5,8),false,(297397/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[250, 20, 273, 275, 16, 28],⟨areaIndex (3,8,9),true,(21009/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[250, 268, 0, 276, 7, 286, 280],⟨areaIndex (2,7,8),true,(20187/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[249, 268, 20, 12, 34, 15, 300],⟨areaIndex (1,2,7),true,(123899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[212, 7, 269, 12, 313, 36, 310],⟨areaIndex (0,2,7),true,(125071/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 6, 294],⟨areaIndex (0,1,8),true,(64351/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(64351/200000)⟩, ⟨areaIndex (0,2,7),true,(125071/1000000)⟩, ⟨areaIndex (1,2,7),true,(123899/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(20187/200000)⟩, ⟨areaIndex (3,8,9),true,(21009/200000)⟩, ⟨areaIndex (2,5,8),false,(297397/500000)⟩,
   ⟨areaIndex (1,4,8),false,(589961/1000000)⟩, ⟨areaIndex (0,7,8),true,(19999/200000)⟩, ⟨areaIndex (0,1,7),true,(3219/25000)⟩,
   ⟨areaIndex (7,8,9),true,(126189/1000000)⟩, ⟨areaIndex (3,7,9),true,(38983/250000)⟩, ⟨areaIndex (2,3,7),true,(76107/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 36,[1, 7, 3],⟨areaIndex (0,2,8),true,(326001/1000000)⟩⟩, .regular ⟨.polynomial 22,[3, 300, 291],⟨areaIndex (1,2,4),true,(309899/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[299, 297, 16],⟨areaIndex (1,5,8),true,(309683/1000000)⟩⟩, .regular ⟨.polynomial 25,[293, 290, 18],⟨areaIndex (2,4,5),true,(165951/500000)⟩⟩,
   .regular ⟨.polynomial 37,[284, 8, 276],⟨areaIndex (3,4,9),true,(58209/200000)⟩⟩, .regular ⟨.polynomial 26,[240, 15, 276],⟨areaIndex (3,5,9),true,(368649/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 277, 15],⟨areaIndex (5,8,9),true,(42859/125000)⟩⟩, .regular ⟨.polynomial 3,[5, 36, 310, 309, 265],⟨areaIndex (1,2,3),true,(31101/250000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 3, 310, 300, 24],⟨areaIndex (1,3,9),true,(150797/1000000)⟩⟩, .regular ⟨.polynomial 29,[289, 3, 4, 287, 264],⟨areaIndex (3,8,9),true,(105047/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[29, 32, 318, 312, 276],⟨areaIndex (1,4,5),true,(122689/1000000)⟩⟩, .regular ⟨.polynomial 9,[309, 289, 8, 291, 261],⟨areaIndex (4,5,8),true,(104819/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(104819/1000000)⟩, ⟨areaIndex (1,4,5),true,(122689/1000000)⟩, ⟨areaIndex (3,8,9),true,(105047/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(150797/1000000)⟩, ⟨areaIndex (1,2,3),true,(31101/250000)⟩, ⟨areaIndex (5,8,9),true,(42859/125000)⟩,
   ⟨areaIndex (3,5,9),true,(368649/1000000)⟩, ⟨areaIndex (3,4,9),true,(58209/200000)⟩, ⟨areaIndex (2,4,5),true,(165951/500000)⟩,
   ⟨areaIndex (1,5,8),true,(309683/1000000)⟩, ⟨areaIndex (1,2,4),true,(309899/1000000)⟩, ⟨areaIndex (0,2,8),true,(326001/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 30,[127, 25, 34, 13, 8, 323, 29],⟨areaIndex (0,4,7),true,(67493/500000)⟩⟩, .regular ⟨.polynomial 31,[7, 303, 299, 294, 305, 28, 30],⟨areaIndex (4,7,9),true,(104063/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[294, 292, 2],⟨areaIndex (3,4,5),true,(290819/1000000)⟩⟩, .regular ⟨.polynomial 34,[295, 5, 287],⟨areaIndex (3,4,9),true,(291047/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[31, 2, 287],⟨areaIndex (4,5,9),true,(68593/200000)⟩⟩, .support 15 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [17, 23] ⟨areaIndex (0,1,4),true,(136199/1000000)⟩,
   .regular ⟨.polynomial 17,[10],⟨areaIndex (1,2,5),true,(31101/250000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (2,3,5),false,(709181/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[16],⟨areaIndex (2,3,4),false,(334049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[286, 31, 326, 332, 329, 6, 4],⟨areaIndex (4,5,7),true,(29181/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[287, 32, 327, 333, 34, 300, 15],⟨areaIndex (5,7,8),true,(30923/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[239, 0, 318, 320, 15, 316, 148],⟨areaIndex (2,3,7),true,(152231/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(152231/1000000)⟩, ⟨areaIndex (5,7,8),true,(30923/250000)⟩, ⟨areaIndex (4,5,7),true,(29181/200000)⟩,
   ⟨areaIndex (2,3,4),false,(334049/500000)⟩, ⟨areaIndex (2,3,5),false,(709181/1000000)⟩, ⟨areaIndex (1,2,5),true,(31101/250000)⟩,
   ⟨areaIndex (0,1,4),true,(136199/1000000)⟩, ⟨areaIndex (4,5,9),true,(68593/200000)⟩, ⟨areaIndex (3,4,9),true,(291047/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(290819/1000000)⟩, ⟨areaIndex (4,7,9),true,(104063/1000000)⟩, ⟨areaIndex (0,4,7),true,(67493/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[119, 2, 311, 314, 316, 8, 18],⟨areaIndex (3,7,9),true,(77967/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[120, 3, 312, 315, 308, 297, 18],⟨areaIndex (7,8,9),true,(126197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[31, 3, 29, 313, 346, 344, 26],⟨areaIndex (0,1,7),true,(128767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[282, 15, 305, 307, 338, 14, 40],⟨areaIndex (0,7,8),true,(99999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[283, 16, 306, 308, 290, 17],⟨areaIndex (1,4,8),false,(147489/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[284, 17, 307, 309, 9, 124],⟨areaIndex (2,5,8),false,(59479/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, true⟩,[285, 18, 308, 310, 14, 24],⟨areaIndex (3,8,9),true,(13131/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[285, 303, 0, 311, 7, 321, 315],⟨areaIndex (2,7,8),true,(100937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[284, 303, 18, 10, 30, 13, 335],⟨areaIndex (1,2,7),true,(61963/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[247, 7, 304, 10, 348, 32, 345],⟨areaIndex (0,2,7),true,(125077/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 6, 329],⟨areaIndex (0,1,8),true,(160883/500000)⟩⟩, .regular ⟨.polynomial 36,[1, 7, 3],⟨areaIndex (0,2,8),true,(326013/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(326013/1000000)⟩, ⟨areaIndex (0,1,8),true,(160883/500000)⟩, ⟨areaIndex (0,2,7),true,(125077/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(61963/500000)⟩, ⟨areaIndex (2,7,8),true,(100937/1000000)⟩, ⟨areaIndex (3,8,9),true,(13131/125000)⟩,
   ⟨areaIndex (2,5,8),false,(59479/100000)⟩, ⟨areaIndex (1,4,8),false,(147489/250000)⟩, ⟨areaIndex (0,7,8),true,(99999/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(128767/1000000)⟩, ⟨areaIndex (7,8,9),true,(126197/1000000)⟩, ⟨areaIndex (3,7,9),true,(77967/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 22,[3, 335, 326],⟨areaIndex (1,2,4),true,(154963/500000)⟩⟩, .regular ⟨.polynomial 23,[334, 332, 14],⟨areaIndex (1,5,8),true,(77423/250000)⟩⟩,
   .regular ⟨.polynomial 25,[328, 325, 16],⟨areaIndex (2,4,5),true,(66381/200000)⟩⟩, .regular ⟨.polynomial 37,[319, 8, 311],⟨areaIndex (3,4,9),true,(36381/125000)⟩⟩,
   .regular ⟨.polynomial 26,[275, 15, 311],⟨areaIndex (3,5,9),true,(368651/1000000)⟩⟩, .regular ⟨.polynomial 27,[18, 312, 15],⟨areaIndex (5,8,9),true,(342889/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 33, 345, 344, 300],⟨areaIndex (1,2,3),true,(124429/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 3, 345, 335, 22],⟨areaIndex (1,3,9),true,(150811/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[26, 29, 352, 346, 310],⟨areaIndex (1,4,5),true,(61349/500000)⟩⟩, .regular ⟨.polynomial 9,[343, 323, 7, 325, 295],⟨areaIndex (4,5,8),true,(5241/50000)⟩⟩,
   .regular ⟨.polynomial 31,[5, 336, 332, 327, 338, 24, 26],⟨areaIndex (4,7,9),true,(1626/15625)⟩⟩, .regular ⟨.polynomial 14,[327, 325, 1],⟨areaIndex (3,4,5),true,(14541/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(14541/50000)⟩, ⟨areaIndex (4,7,9),true,(1626/15625)⟩, ⟨areaIndex (4,5,8),true,(5241/50000)⟩,
   ⟨areaIndex (1,4,5),true,(61349/500000)⟩, ⟨areaIndex (1,3,9),true,(150811/1000000)⟩, ⟨areaIndex (1,2,3),true,(124429/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(342889/1000000)⟩, ⟨areaIndex (3,5,9),true,(368651/1000000)⟩, ⟨areaIndex (3,4,9),true,(36381/125000)⟩,
   ⟨areaIndex (2,4,5),true,(66381/200000)⟩, ⟨areaIndex (1,5,8),true,(77423/250000)⟩, ⟨areaIndex (1,2,4),true,(154963/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 35,[26, 1, 319],⟨areaIndex (4,5,9),true,(342969/1000000)⟩⟩, .regular ⟨.polynomial 17,[6],⟨areaIndex (1,2,5),true,(124429/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (2,3,5),false,(35459/50000)⟩⟩, .regular ⟨.polynomial 19,[12],⟨areaIndex (2,3,4),false,(133619/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[317, 27, 357, 363, 360, 4, 3],⟨areaIndex (4,5,7),true,(72953/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,5,8, true⟩,[318, 28, 358, 364, 65, 331, 11],⟨areaIndex (5,7,8),true,(61847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,4,5, true⟩,[25, 328, 349, 353, 313, 303],⟨areaIndex (4,5,7),false,(464841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,1,5, false⟩,[271, 1, 350, 352, 271],⟨areaIndex (1,5,7),false,(551643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[4, 336, 345, 181, 359, 316, 314],⟨areaIndex (1,8,9),false,(182593/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[152, 4, 344, 347, 349, 17, 16],⟨areaIndex (3,7,9),true,(31187/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[153, 5, 345, 348, 341, 330, 16],⟨areaIndex (7,8,9),true,(126199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[29, 5, 27, 346, 379, 377, 24],⟨areaIndex (0,1,7),true,(128769/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(128769/1000000)⟩, ⟨areaIndex (7,8,9),true,(126199/1000000)⟩, ⟨areaIndex (3,7,9),true,(31187/200000)⟩,
   ⟨areaIndex (1,8,9),false,(182593/250000)⟩, ⟨areaIndex (1,5,7),false,(551643/1000000)⟩, ⟨areaIndex (4,5,7),false,(464841/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(61847/500000)⟩, ⟨areaIndex (4,5,7),true,(72953/500000)⟩, ⟨areaIndex (2,3,4),false,(133619/200000)⟩,
   ⟨areaIndex (2,3,5),false,(35459/50000)⟩, ⟨areaIndex (1,2,5),true,(124429/1000000)⟩, ⟨areaIndex (4,5,9),true,(342969/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[30, 6, 28, 347, 9, 338],⟨areaIndex (3,5,7),false,(115851/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,4, false⟩,[316, 15, 339, 341, 323, 16],⟨areaIndex (1,4,8),false,(294977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[314, 333, 15, 9, 25, 12, 365],⟨areaIndex (1,2,7),true,(123933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,0,2, false⟩,[277, 4, 334, 9, 378, 27, 375],⟨areaIndex (0,2,7),true,(125079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,8,9, false⟩,[278, 5, 335, 10, 278],⟨areaIndex (7,8,9),false,(45883/100000)⟩⟩, .regular ⟨.polynomial 21,[5, 37, 360],⟨areaIndex (0,1,8),true,(40221/125000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 365, 356],⟨areaIndex (1,2,4),true,(309933/1000000)⟩⟩, .regular ⟨.polynomial 23,[364, 362, 13],⟨areaIndex (1,5,8),true,(154847/500000)⟩⟩,
   .regular ⟨.polynomial 25,[358, 355, 15],⟨areaIndex (2,4,5),true,(165953/500000)⟩⟩, .regular ⟨.polynomial 26,[304, 11, 340],⟨areaIndex (3,5,9),true,(92163/250000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 341, 11],⟨areaIndex (5,8,9),true,(342893/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 27, 374, 373, 329],⟨areaIndex (1,2,3),true,(24887/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(24887/200000)⟩, ⟨areaIndex (5,8,9),true,(342893/1000000)⟩, ⟨areaIndex (3,5,9),true,(92163/250000)⟩,
   ⟨areaIndex (2,4,5),true,(165953/500000)⟩, ⟨areaIndex (1,5,8),true,(154847/500000)⟩, ⟨areaIndex (1,2,4),true,(309933/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(40221/125000)⟩, ⟨areaIndex (7,8,9),false,(45883/100000)⟩, ⟨areaIndex (0,2,7),true,(125079/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(123933/1000000)⟩, ⟨areaIndex (1,4,8),false,(294977/500000)⟩, ⟨areaIndex (3,5,7),false,(115851/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 28,[374, 367, 318, 371, 10],⟨areaIndex (1,3,7),true,(8579/62500)⟩⟩, .regular ⟨.polynomial 4,[1, 33, 375, 365, 21],⟨areaIndex (1,3,9),true,(75407/500000)⟩⟩,
   .regular ⟨.polynomial 9,[372, 352, 6, 354, 324],⟨areaIndex (4,5,8),true,(104821/1000000)⟩⟩, .regular ⟨.polynomial 30,[190, 88, 27, 11, 6, 386, 24],⟨areaIndex (0,4,7),true,(8437/62500)⟩⟩,
   .regular ⟨.polynomial 31,[6, 366, 362, 357, 368, 23, 25],⟨areaIndex (4,7,9),true,(20813/200000)⟩⟩, .regular ⟨.polynomial 32,[17, 388, 4],⟨areaIndex (0,1,3),true,(359033/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[358, 356, 3],⟨areaIndex (3,4,5),true,(290821/1000000)⟩⟩, .regular ⟨.polynomial 35,[26, 2, 350],⟨areaIndex (4,5,9),true,(342971/1000000)⟩⟩,
   .support 15 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [14, 18] ⟨areaIndex (0,1,4),true,(136207/1000000)⟩, .regular ⟨.polynomial 17,[9],⟨areaIndex (1,2,5),true,(24887/200000)⟩⟩,
   .regular ⟨.polynomial 18,[3],⟨areaIndex (2,3,5),false,(709179/1000000)⟩⟩, .regular ⟨.polynomial 19,[14],⟨areaIndex (2,3,4),false,(334047/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(334047/500000)⟩, ⟨areaIndex (2,3,5),false,(709179/1000000)⟩, ⟨areaIndex (1,2,5),true,(24887/200000)⟩,
   ⟨areaIndex (0,1,4),true,(136207/1000000)⟩, ⟨areaIndex (4,5,9),true,(342971/1000000)⟩, ⟨areaIndex (3,4,5),true,(290821/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(359033/1000000)⟩, ⟨areaIndex (4,7,9),true,(20813/200000)⟩, ⟨areaIndex (0,4,7),true,(8437/62500)⟩,
   ⟨areaIndex (4,5,8),true,(104821/1000000)⟩, ⟨areaIndex (1,3,9),true,(75407/500000)⟩, ⟨areaIndex (1,3,7),true,(8579/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[300, 30, 379, 381, 12, 377, 209],⟨areaIndex (2,3,7),true,(38059/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,7, true⟩,[1, 365, 374, 210, 372, 24, 30],⟨areaIndex (5,7,8),false,(386989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[3, 321, 373, 1, 2, 341],⟨areaIndex (3,4,7),false,(281219/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[182, 34, 374, 377, 370, 359, 16],⟨areaIndex (7,8,9),true,(631/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[343, 13, 366, 368, 399, 12, 101],⟨areaIndex (0,7,8),true,(1/10)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[344, 14, 367, 369, 5, 20],⟨areaIndex (2,4,8),false,(50309/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[345, 15, 368, 370, 7, 185],⟨areaIndex (2,5,8),false,(594789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[343, 362, 14, 38, 24, 9, 394],⟨areaIndex (1,2,7),true,(61967/500000)⟩⟩,
   .regular ⟨.polynomial 21,[32, 3, 387],⟨areaIndex (0,1,8),true,(321769/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 392, 383],⟨areaIndex (1,2,4),true,(154967/500000)⟩⟩,
   .regular ⟨.polynomial 27,[40, 365, 6],⟨areaIndex (5,8,9),true,(171447/500000)⟩⟩, .regular ⟨.polynomial 3,[1, 21, 398, 397, 353],⟨areaIndex (1,2,3),true,(31109/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(31109/250000)⟩, ⟨areaIndex (5,8,9),true,(171447/500000)⟩, ⟨areaIndex (1,2,4),true,(154967/500000)⟩,
   ⟨areaIndex (0,1,8),true,(321769/1000000)⟩, ⟨areaIndex (1,2,7),true,(61967/500000)⟩, ⟨areaIndex (2,5,8),false,(594789/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(50309/125000)⟩, ⟨areaIndex (0,7,8),true,(1/10)⟩, ⟨areaIndex (7,8,9),true,(631/5000)⟩,
   ⟨areaIndex (3,4,7),false,(281219/500000)⟩, ⟨areaIndex (5,7,8),false,(386989/1000000)⟩, ⟨areaIndex (2,3,7),true,(38059/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 4,[0, 56, 398, 388, 12],⟨areaIndex (1,3,9),true,(30163/200000)⟩⟩, .regular ⟨.polynomial 7,[16, 18, 405, 399, 363],⟨areaIndex (1,4,5),true,(122701/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 378, 408, 396, 348],⟨areaIndex (0,4,8),true,(106971/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 357, 29, 5, 391, 1, 401],⟨areaIndex (2,5,9),false,(366393/500000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 372, 402, 383, 6, 69, 16],⟨areaIndex (1,8,9),true,(8133/50000)⟩⟩, .regular ⟨.polynomial 41,[411, 2, 381],⟨areaIndex (0,3,4),true,(292971/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[6],⟨areaIndex (1,2,5),true,(31109/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,8, false⟩,[20, 338, 390, 18, 13, 383, 352],⟨areaIndex (4,7,8),false,(67309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, true⟩,[13, 50, 72, 391, 4, 360],⟨areaIndex (2,7,9),false,(8616/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[357, 376, 28, 52, 11, 2, 408],⟨areaIndex (1,2,7),true,(24787/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(24787/200000)⟩, ⟨areaIndex (2,7,9),false,(8616/15625)⟩, ⟨areaIndex (4,7,8),false,(67309/200000)⟩,
   ⟨areaIndex (1,2,5),true,(31109/250000)⟩, ⟨areaIndex (0,3,4),true,(292971/1000000)⟩, ⟨areaIndex (1,8,9),true,(8133/50000)⟩,
   ⟨areaIndex (2,5,9),false,(366393/500000)⟩, ⟨areaIndex (0,4,8),true,(106971/1000000)⟩, ⟨areaIndex (1,4,5),true,(122701/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(30163/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(359033/1000000)⟩, ⟨areaIndex (0,1,3),false,(109643582173/125000000000)⟩,
   ⟨areaIndex (0,1,4),false,(456797563/781250000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(128769/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(292971/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(154967/500000)⟩, ⟨areaIndex (1,2,5),true,(31109/250000)⟩,
   ⟨areaIndex (1,2,7),true,(24787/200000)⟩, ⟨areaIndex (1,2,7),false,(8208/15625)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(83193/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,8),true,(176747/1000000)⟩, ⟨areaIndex (1,3,8),false,(104461/200000)⟩,
   ⟨areaIndex (1,3,9),true,(30163/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,4,5),true,(122701/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(293619/500000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),false,(294977/500000)⟩, ⟨areaIndex (1,4,9),true,(160391/500000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,5,7),false,(551643/1000000)⟩, ⟨areaIndex (1,5,8),true,(154847/500000)⟩, ⟨areaIndex (1,5,8),false,(768337/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,7,9),false,(595509/1000000)⟩, ⟨areaIndex (1,8,9),true,(8133/50000)⟩,
   ⟨areaIndex (1,8,9),false,(182593/250000)⟩, ⟨areaIndex (2,3,4),true,(300009/1000000)⟩, ⟨areaIndex (2,3,5),false,(709179/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(38059/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(165953/500000)⟩,
   ⟨areaIndex (2,4,5),false,(699991/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),false,(8616/15625)⟩,
   ⟨areaIndex (3,4,5),true,(290821/1000000)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),false,(281219/500000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(36381/125000)⟩,
   ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,7),true,(119717/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(92163/250000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(31187/200000)⟩, ⟨areaIndex (3,7,9),false,(601137/1000000)⟩, ⟨areaIndex (3,8,9),true,(13131/125000)⟩,
   ⟨areaIndex (4,5,7),false,(464841/1000000)⟩, ⟨areaIndex (4,5,8),true,(104821/1000000)⟩, ⟨areaIndex (4,5,8),false,(79607/200000)⟩,
   ⟨areaIndex (4,5,9),true,(342971/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(67309/200000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(61847/500000)⟩, ⟨areaIndex (5,7,8),false,(386989/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(171447/500000)⟩, ⟨areaIndex (7,8,9),true,(631/5000)⟩,
   ⟨areaIndex (7,8,9),false,(45883/100000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmmmmmStage2
