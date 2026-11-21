module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmmppm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmppmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(208599/250000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(135963/200000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(561563/1000000)), ((119863/1000000),(719291/1000000)), ((137607/500000),(907/1000)), ((101793/200000),(907/1000)), ((71/100),(1)), ((119863/1000000),(19537/31250))]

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
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) false, Bracket.fact (0,2,8) true,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(78532958113/100000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,5,9),false,(6723191/7812500)⟩, ⟨areaIndex (2,4,9),false,(4965560157/6250000000)⟩,
   ⟨areaIndex (2,4,5),false,(79765106967/100000000000)⟩, ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(7579203317/15625000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(224600504127/250000000000)⟩,
   ⟨areaIndex (0,1,9),false,(40614166883/50000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(83114699421/125000000000)⟩,
   ⟨areaIndex (0,1,3),false,(219305494407/250000000000)⟩, ⟨areaIndex (0,1,2),false,(80924104659/125000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (78532958113/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (6723191/7812500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (4965560157/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (79765106967/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (135963/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (7579203317/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (224600504127/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (40614166883/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (519154970409/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (83114699421/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (219305494407/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (80924104659/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (164275547/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 2 1 3 4 9

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 5 1 3 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 5 8 1 3 4 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (2,3,4,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def terms10 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((1156/625),[(2,5,9)]), ((-1156/625),[(2,4,9)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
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
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation13 : Relation := .fan (0,1,8) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (0,2,3) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (1,4,5) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (2,3,4) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (2,4,5) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (2,5,8) 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .fan (2,5,9) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 7 2 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 4 8 2 3 5 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 8 2 3 4 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 7 2 3 5 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,1,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,1,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,1,7,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[(3,4,7),(2,3,4)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(2,4,7)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation28 : Relation := .six 1 7 2 5 8 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,5) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,1,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 0 9 2 3 4 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 5 1 3 4 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,5,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((-1),[(0,3,4),(0,4,7)]), ((-20164/15625),[(0,3,4)]), ((20164/15625),[(3,4,7)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 7)
        (c := 9) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 7) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 7) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35]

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
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   clause10_holds S hs,
   clause11_holds S hs,
   clause12_holds S hs,
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[16, 68, 55],⟨areaIndex (2,7,9),false,(127/250)⟩⟩, .regular ⟨.polynomial 1,[71, 40, 67, 42, 18],⟨areaIndex (2,4,9),true,(4621/40000)⟩⟩,
   .regular ⟨.polynomial 2,[51, 30, 50, 32, 5],⟨areaIndex (1,3,8),true,(59277/500000)⟩⟩, .regular ⟨.polynomial 3,[44, 31, 43, 33, 6],⟨areaIndex (2,3,8),true,(13833/125000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 33, 43, 36, 12],⟨areaIndex (3,5,9),true,(81653/500000)⟩⟩, .regular ⟨.polynomial 5,[78, 37, 67, 53, 15],⟨areaIndex (0,3,5),true,(2971/31250)⟩⟩,
   .regular ⟨.polynomial 6,[55, 72, 35, 80, 53, 76, 23],⟨areaIndex (1,4,9),true,(79897/500000)⟩⟩, .regular ⟨.polynomial 7,[56, 42, 38, 60, 52, 47, 13],⟨areaIndex (1,3,7),true,(59667/500000)⟩⟩,
   .regular ⟨.polynomial 8,[37, 51, 1, 36, 55, 34, 20],⟨areaIndex (5,8,9),true,(113329/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 45, 39],⟨areaIndex (2,3,4),true,(37083/125000)⟩⟩,
   .regular ⟨.polynomial 10,[42],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 11,[1],⟨areaIndex (2,4,5),false,(87917/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,4),true,(37083/125000)⟩,
   ⟨areaIndex (5,8,9),true,(113329/1000000)⟩, ⟨areaIndex (1,3,7),true,(59667/500000)⟩, ⟨areaIndex (1,4,9),true,(79897/500000)⟩,
   ⟨areaIndex (0,3,5),true,(2971/31250)⟩, ⟨areaIndex (3,5,9),true,(81653/500000)⟩, ⟨areaIndex (2,3,8),true,(13833/125000)⟩,
   ⟨areaIndex (1,3,8),true,(59277/500000)⟩, ⟨areaIndex (2,4,9),true,(4621/40000)⟩, ⟨areaIndex (2,7,9),false,(127/250)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[50],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[34, 5, 77, 85, 75, 59, 45],⟨areaIndex (4,5,7),true,(66219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[34, 59, 75, 86, 81, 65, 50],⟨areaIndex (2,7,8),true,(23803/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[35, 60, 76, 87, 81, 65, 13],⟨areaIndex (2,7,9),true,(24433/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[34, 58, 71, 88, 81, 65, 45],⟨areaIndex (3,4,7),true,(284673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[35, 59, 72, 89, 80, 14, 44],⟨areaIndex (3,7,8),true,(3837/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,2, true⟩,[34, 2, 73, 86, 40, 31],⟨areaIndex (1,2,7),false,(538887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,3, true⟩,[35, 3, 74, 87, 40, 73, 66],⟨areaIndex (1,3,7),false,(77149/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[36, 4, 75, 88, 14, 60, 15],⟨areaIndex (3,5,7),true,(147217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[37, 5, 76, 89, 79, 55, 12],⟨areaIndex (5,7,8),true,(120649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[32, 8, 66, 67, 76, 12, 62],⟨areaIndex (2,3,7),true,(165043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, false⟩,[10, 53, 59, 19, 12, 11],⟨areaIndex (2,5,8),false,(625289/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(625289/1000000)⟩, ⟨areaIndex (2,3,7),true,(165043/1000000)⟩, ⟨areaIndex (5,7,8),true,(120649/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(147217/1000000)⟩, ⟨areaIndex (1,3,7),false,(77149/125000)⟩, ⟨areaIndex (1,2,7),false,(538887/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(3837/40000)⟩, ⟨areaIndex (3,4,7),true,(284673/1000000)⟩, ⟨areaIndex (2,7,9),true,(24433/200000)⟩,
   ⟨areaIndex (2,7,8),true,(23803/200000)⟩, ⟨areaIndex (4,5,7),true,(66219/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[13, 3, 59, 1, 11, 27],⟨areaIndex (3,4,7),false,(74581/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[1, 3, 10, 60, 99, 98, 96],⟨areaIndex (0,1,7),true,(15083/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[29, 52, 54, 56, 16, 66],⟨areaIndex (2,3,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[30, 53, 55, 57, 16, 15],⟨areaIndex (2,5,8),false,(301689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 53, 10, 58, 22, 90, 87],⟨areaIndex (0,5,8),true,(46661/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[31, 53, 56, 59, 21, 74, 71],⟨areaIndex (1,7,8),true,(6033/62500)⟩⟩,
   .support 12 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [63, 18] ⟨areaIndex (2,4,9),true,(86453/500000)⟩, .regular ⟨.polynomial 13,[5, 87, 1],⟨areaIndex (0,1,8),true,(19387/62500)⟩⟩,
   .regular ⟨.polynomial 14,[100, 96, 9],⟨areaIndex (0,2,3),true,(351043/1000000)⟩⟩, .regular ⟨.polynomial 0,[101, 88, 17],⟨areaIndex (0,2,9),true,(61633/200000)⟩⟩,
   .regular ⟨.polynomial 15,[79, 78, 20],⟨areaIndex (1,4,5),true,(159219/500000)⟩⟩, .regular ⟨.polynomial 16,[8, 71, 65],⟨areaIndex (2,3,4),true,(74869/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(74869/250000)⟩, ⟨areaIndex (1,4,5),true,(159219/500000)⟩, ⟨areaIndex (0,2,9),true,(61633/200000)⟩,
   ⟨areaIndex (0,2,3),true,(351043/1000000)⟩, ⟨areaIndex (0,1,8),true,(19387/62500)⟩, ⟨areaIndex (2,4,9),true,(86453/500000)⟩,
   ⟨areaIndex (1,7,8),true,(6033/62500)⟩, ⟨areaIndex (0,5,8),true,(46661/500000)⟩, ⟨areaIndex (2,5,8),false,(301689/500000)⟩,
   ⟨areaIndex (2,3,8),true,(28369/250000)⟩, ⟨areaIndex (0,1,7),true,(15083/125000)⟩, ⟨areaIndex (3,4,7),false,(74581/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 17,[73, 71, 22],⟨areaIndex (2,4,5),true,(159219/500000)⟩⟩, .regular ⟨.polynomial 18,[72, 22, 15],⟨areaIndex (2,5,8),true,(41583/125000)⟩⟩,
   .regular ⟨.polynomial 19,[73, 22, 61],⟨areaIndex (2,5,9),true,(61633/200000)⟩⟩, .regular ⟨.polynomial 3,[3, 67, 79, 69, 42],⟨areaIndex (2,3,8),true,(28481/250000)⟩⟩,
   .regular ⟨.polynomial 4,[80, 69, 79, 72, 27],⟨areaIndex (3,5,9),true,(3939/20000)⟩⟩, .regular ⟨.polynomial 20,[5, 100, 73, 109, 4, 105, 30],⟨areaIndex (0,4,7),true,(11569/100000)⟩⟩,
   .regular ⟨.polynomial 7,[91, 77, 25, 95, 87, 82, 30],⟨areaIndex (1,3,7),true,(68043/500000)⟩⟩, .regular ⟨.polynomial 21,[83, 67, 4, 73, 82, 69, 44],⟨areaIndex (2,4,8),true,(18669/200000)⟩⟩,
   .regular ⟨.polynomial 22,[73, 6, 13, 72, 83, 70, 31],⟨areaIndex (5,8,9),true,(163027/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 1, 75],⟨areaIndex (2,3,4),true,(300269/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[0],⟨areaIndex (2,4,5),false,(699731/1000000)⟩⟩, .regular ⟨.polynomial 11,[10],⟨areaIndex (2,3,4),false,(340781/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(340781/500000)⟩, ⟨areaIndex (2,4,5),false,(699731/1000000)⟩, ⟨areaIndex (2,3,4),true,(300269/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(163027/1000000)⟩, ⟨areaIndex (2,4,8),true,(18669/200000)⟩, ⟨areaIndex (1,3,7),true,(68043/500000)⟩,
   ⟨areaIndex (0,4,7),true,(11569/100000)⟩, ⟨areaIndex (3,5,9),true,(3939/20000)⟩, ⟨areaIndex (2,3,8),true,(28481/250000)⟩,
   ⟨areaIndex (2,5,9),true,(61633/200000)⟩, ⟨areaIndex (2,5,8),true,(41583/125000)⟩, ⟨areaIndex (2,4,5),true,(159219/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[69, 5, 112, 22, 110, 13, 80],⟨areaIndex (4,5,7),true,(35621/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[69, 94, 7, 23, 16, 103, 3],⟨areaIndex (2,3,7),true,(33341/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[70, 95, 8, 24, 16, 100, 19],⟨areaIndex (2,7,9),true,(27519/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[67, 0, 106, 119, 45, 91, 10],⟨areaIndex (3,5,7),true,(6069/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, true⟩,[68, 1, 107, 120, 112, 8, 76],⟨areaIndex (4,7,8),true,(46523/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[69, 2, 108, 121, 24, 15, 8],⟨areaIndex (5,7,8),true,(8421/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[64, 5, 98, 99, 105, 10, 16],⟨areaIndex (2,7,8),true,(125833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 85, 11, 15, 107, 12, 100],⟨areaIndex (1,7,8),true,(989/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[45, 4, 91, 6, 8, 59],⟨areaIndex (3,4,7),false,(5711/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[29, 3, 2, 92, 131, 130, 25],⟨areaIndex (0,1,7),true,(31619/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[61, 84, 86, 88, 122, 16, 117],⟨areaIndex (0,7,8),true,(96613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[62, 85, 87, 89, 13, 99],⟨areaIndex (2,3,8),true,(2281/20000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(2281/20000)⟩, ⟨areaIndex (0,7,8),true,(96613/1000000)⟩, ⟨areaIndex (0,1,7),true,(31619/250000)⟩,
   ⟨areaIndex (3,4,7),false,(5711/10000)⟩, ⟨areaIndex (1,7,8),true,(989/10000)⟩, ⟨areaIndex (2,7,8),true,(125833/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(8421/62500)⟩, ⟨areaIndex (4,7,8),true,(46523/500000)⟩, ⟨areaIndex (3,5,7),true,(6069/40000)⟩,
   ⟨areaIndex (2,7,9),true,(27519/200000)⟩, ⟨areaIndex (2,3,7),true,(33341/200000)⟩, ⟨areaIndex (4,5,7),true,(35621/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[63, 86, 88, 90, 49, 13],⟨areaIndex (2,5,8),false,(150701/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 8, 43, 91, 55, 123, 120],⟨areaIndex (0,5,8),true,(93337/1000000)⟩⟩,
   .support 12 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [23, 15] ⟨areaIndex (2,4,9),true,(191581/1000000)⟩, .regular ⟨.polynomial 13,[5, 4, 7],⟨areaIndex (0,1,8),true,(321989/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[132, 128, 14],⟨areaIndex (0,2,3),true,(70541/200000)⟩⟩, .regular ⟨.polynomial 0,[133, 120, 14],⟨areaIndex (0,2,9),true,(64719/200000)⟩⟩,
   .regular ⟨.polynomial 15,[111, 110, 17],⟨areaIndex (1,4,5),true,(82121/250000)⟩⟩, .regular ⟨.polynomial 16,[7, 23, 97],⟨areaIndex (2,3,4),true,(60079/200000)⟩⟩,
   .regular ⟨.polynomial 17,[105, 103, 19],⟨areaIndex (2,4,5),true,(82121/250000)⟩⟩, .regular ⟨.polynomial 18,[104, 14, 15],⟨areaIndex (2,5,8),true,(353569/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[105, 19, 93],⟨areaIndex (2,5,9),true,(64719/200000)⟩⟩, .regular ⟨.polynomial 3,[3, 99, 111, 101, 74],⟨areaIndex (2,3,8),true,(114071/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(114071/1000000)⟩, ⟨areaIndex (2,5,9),true,(64719/200000)⟩, ⟨areaIndex (2,5,8),true,(353569/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(82121/250000)⟩, ⟨areaIndex (2,3,4),true,(60079/200000)⟩, ⟨areaIndex (1,4,5),true,(82121/250000)⟩,
   ⟨areaIndex (0,2,9),true,(64719/200000)⟩, ⟨areaIndex (0,2,3),true,(70541/200000)⟩, ⟨areaIndex (0,1,8),true,(321989/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(191581/1000000)⟩, ⟨areaIndex (0,5,8),true,(93337/1000000)⟩, ⟨areaIndex (2,5,8),false,(150701/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 4,[112, 101, 111, 104, 24],⟨areaIndex (3,5,9),true,(104173/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 132, 105, 141, 4, 137, 62],⟨areaIndex (0,4,7),true,(23421/200000)⟩⟩,
   .regular ⟨.polynomial 23,[1, 126, 3, 31, 113, 118, 63],⟨areaIndex (1,7,9),true,(99947/1000000)⟩⟩, .regular ⟨.polynomial 7,[124, 110, 58, 128, 120, 115, 28],⟨areaIndex (1,3,7),true,(136787/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[116, 100, 5, 106, 115, 102, 77],⟨areaIndex (2,4,8),true,(95107/1000000)⟩⟩, .regular ⟨.polynomial 22,[106, 7, 14, 105, 116, 103, 29],⟨areaIndex (5,8,9),true,(91783/500000)⟩⟩,
   .regular ⟨.polynomial 24,[20, 142, 2],⟨areaIndex (0,1,3),true,(356263/1000000)⟩⟩, .regular ⟨.polynomial 25,[21, 5, 124],⟨areaIndex (0,1,4),true,(336581/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 135, 5],⟨areaIndex (0,1,9),true,(319423/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 4, 111],⟨areaIndex (2,3,4),true,(151089/500000)⟩⟩,
   .support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [65, 34] ⟨areaIndex (2,4,7),true,(23753/250000)⟩, .regular ⟨.polynomial 11,[1],⟨areaIndex (2,4,5),false,(348911/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(348911/500000)⟩, ⟨areaIndex (2,4,7),true,(23753/250000)⟩, ⟨areaIndex (2,3,4),true,(151089/500000)⟩,
   ⟨areaIndex (0,1,9),true,(319423/1000000)⟩, ⟨areaIndex (0,1,4),true,(336581/1000000)⟩, ⟨areaIndex (0,1,3),true,(356263/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(91783/500000)⟩, ⟨areaIndex (2,4,8),true,(95107/1000000)⟩, ⟨areaIndex (1,3,7),true,(136787/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(99947/1000000)⟩, ⟨areaIndex (0,4,7),true,(23421/200000)⟩, ⟨areaIndex (3,5,9),true,(104173/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 11,[15],⟨areaIndex (2,3,4),false,(167879/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[106, 9, 149, 27, 147, 18, 117],⟨areaIndex (4,5,7),true,(72391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[106, 131, 12, 28, 21, 140, 4],⟨areaIndex (2,3,7),true,(21139/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[107, 132, 13, 29, 21, 137, 24],⟨areaIndex (2,7,9),true,(36001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[104, 0, 143, 156, 82, 128, 15],⟨areaIndex (3,5,7),true,(38313/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, true⟩,[105, 1, 144, 157, 149, 12, 113],⟨areaIndex (4,7,8),true,(46641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[106, 2, 145, 158, 28, 20, 12],⟨areaIndex (5,7,8),true,(1403/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[101, 5, 135, 136, 142, 14, 21],⟨areaIndex (2,7,8),true,(64467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[81, 3, 127, 5, 7, 95],⟨areaIndex (3,4,7),false,(28219/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[32, 2, 1, 128, 167, 166, 29],⟨areaIndex (0,1,7),true,(16041/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[97, 120, 122, 124, 12, 134],⟨areaIndex (2,3,8),true,(57177/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[98, 121, 123, 125, 84, 11],⟨areaIndex (2,5,8),false,(241/400)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(241/400)⟩, ⟨areaIndex (2,3,8),true,(57177/500000)⟩, ⟨areaIndex (0,1,7),true,(16041/125000)⟩,
   ⟨areaIndex (3,4,7),false,(28219/50000)⟩, ⟨areaIndex (2,7,8),true,(64467/500000)⟩, ⟨areaIndex (5,7,8),true,(1403/10000)⟩,
   ⟨areaIndex (4,7,8),true,(46641/500000)⟩, ⟨areaIndex (3,5,7),true,(38313/250000)⟩, ⟨areaIndex (2,7,9),true,(36001/250000)⟩,
   ⟨areaIndex (2,3,7),true,(21139/125000)⟩, ⟨areaIndex (4,5,7),true,(72391/500000)⟩, ⟨areaIndex (2,3,4),false,(167879/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[99, 122, 124, 126, 135, 33, 25],⟨areaIndex (2,8,9),true,(145417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 7, 79, 127, 91, 159, 156],⟨areaIndex (0,5,8),true,(46671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[100, 122, 125, 128, 19, 18, 17],⟨areaIndex (0,1,8),true,(326659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[101, 123, 126, 129, 23, 144, 24],⟨areaIndex (1,7,8),true,(49899/500000)⟩⟩,
   .support 12 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [29, 16] ⟨areaIndex (2,4,9),true,(50377/250000)⟩, .regular ⟨.polynomial 14,[169, 165, 14],⟨areaIndex (0,2,3),true,(44389/125000)⟩⟩,
   .regular ⟨.polynomial 0,[170, 157, 14],⟨areaIndex (0,2,9),true,(82501/250000)⟩⟩, .regular ⟨.polynomial 15,[148, 147, 17],⟨areaIndex (1,4,5),true,(165391/500000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 27, 134],⟨areaIndex (2,3,4),true,(302461/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 140, 19],⟨areaIndex (2,4,5),true,(166397/500000)⟩⟩,
   .regular ⟨.polynomial 18,[141, 14, 15],⟨areaIndex (2,5,8),true,(181117/500000)⟩⟩, .regular ⟨.polynomial 19,[142, 19, 130],⟨areaIndex (2,5,9),true,(82501/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(82501/250000)⟩, ⟨areaIndex (2,5,8),true,(181117/500000)⟩, ⟨areaIndex (2,4,5),true,(166397/500000)⟩,
   ⟨areaIndex (2,3,4),true,(302461/1000000)⟩, ⟨areaIndex (1,4,5),true,(165391/500000)⟩, ⟨areaIndex (0,2,9),true,(82501/250000)⟩,
   ⟨areaIndex (0,2,3),true,(44389/125000)⟩, ⟨areaIndex (2,4,9),true,(50377/250000)⟩, ⟨areaIndex (1,7,8),true,(49899/500000)⟩,
   ⟨areaIndex (0,1,8),true,(326659/1000000)⟩, ⟨areaIndex (0,5,8),true,(46671/500000)⟩, ⟨areaIndex (2,8,9),true,(145417/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 3,[3, 136, 148, 138, 111],⟨areaIndex (2,3,8),true,(143/1250)⟩⟩, .regular ⟨.polynomial 4,[149, 138, 148, 141, 24],⟨areaIndex (3,5,9),true,(211463/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 169, 142, 178, 4, 174, 99],⟨areaIndex (0,4,7),true,(117927/1000000)⟩⟩, .regular ⟨.polynomial 28,[33, 163, 14, 155, 3, 11, 15],⟨areaIndex (1,7,9),true,(52721/500000)⟩⟩,
   .regular ⟨.polynomial 7,[161, 147, 95, 165, 157, 152, 28],⟨areaIndex (1,3,7),true,(137161/1000000)⟩⟩, .regular ⟨.polynomial 21,[153, 137, 5, 143, 152, 139, 114],⟨areaIndex (2,4,8),true,(599/6250)⟩⟩,
   .regular ⟨.polynomial 22,[143, 7, 13, 142, 153, 140, 29],⟨areaIndex (5,8,9),true,(191287/1000000)⟩⟩, .regular ⟨.polynomial 24,[21, 179, 2],⟨areaIndex (0,1,3),true,(358489/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 5, 161],⟨areaIndex (0,1,4),true,(67851/200000)⟩⟩, .regular ⟨.polynomial 26,[23, 172, 5],⟨areaIndex (0,1,9),true,(32677/100000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 4, 148],⟨areaIndex (2,3,4),true,(7581/25000)⟩⟩, .support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [102, 34] ⟨areaIndex (2,4,7),true,(6113/62500)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(6113/62500)⟩, ⟨areaIndex (2,3,4),true,(7581/25000)⟩, ⟨areaIndex (0,1,9),true,(32677/100000)⟩,
   ⟨areaIndex (0,1,4),true,(67851/200000)⟩, ⟨areaIndex (0,1,3),true,(358489/1000000)⟩, ⟨areaIndex (5,8,9),true,(191287/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(599/6250)⟩, ⟨areaIndex (1,3,7),true,(137161/1000000)⟩, ⟨areaIndex (1,7,9),true,(52721/500000)⟩,
   ⟨areaIndex (0,4,7),true,(117927/1000000)⟩, ⟨areaIndex (3,5,9),true,(211463/1000000)⟩, ⟨areaIndex (2,3,8),true,(143/1250)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 11,[1],⟨areaIndex (2,4,5),false,(17419/25000)⟩⟩, .regular ⟨.polynomial 11,[15],⟨areaIndex (2,3,4),false,(333603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[143, 9, 186, 28, 184, 18, 154],⟨areaIndex (4,5,7),true,(72709/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[143, 168, 12, 29, 21, 177, 4],⟨areaIndex (2,3,7),true,(42559/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[144, 169, 13, 30, 21, 174, 23],⟨areaIndex (2,7,9),true,(14709/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[141, 0, 180, 193, 119, 165, 15],⟨areaIndex (3,5,7),true,(15367/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, true⟩,[142, 1, 181, 194, 186, 12, 150],⟨areaIndex (4,7,8),true,(4669/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[143, 2, 182, 195, 29, 20, 12],⟨areaIndex (5,7,8),true,(57/400)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[138, 5, 172, 173, 179, 14, 21],⟨areaIndex (2,7,8),true,(6511/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[118, 3, 164, 5, 7, 132],⟨areaIndex (3,4,7),false,(140377/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[34, 2, 1, 165, 204, 203, 31],⟨areaIndex (0,1,7),true,(64533/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[134, 157, 159, 161, 12, 171],⟨areaIndex (2,3,8),true,(28631/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(28631/250000)⟩, ⟨areaIndex (0,1,7),true,(64533/500000)⟩, ⟨areaIndex (3,4,7),false,(140377/250000)⟩,
   ⟨areaIndex (2,7,8),true,(6511/50000)⟩, ⟨areaIndex (5,7,8),true,(57/400)⟩, ⟨areaIndex (4,7,8),true,(4669/50000)⟩,
   ⟨areaIndex (3,5,7),true,(15367/100000)⟩, ⟨areaIndex (2,7,9),true,(14709/100000)⟩, ⟨areaIndex (2,3,7),true,(42559/250000)⟩,
   ⟨areaIndex (4,5,7),true,(72709/500000)⟩, ⟨areaIndex (2,3,4),false,(333603/500000)⟩, ⟨areaIndex (2,4,5),false,(17419/25000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[135, 158, 160, 162, 121, 11],⟨areaIndex (2,5,8),false,(602331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[136, 159, 161, 163, 172, 32, 25],⟨areaIndex (2,8,9),true,(74009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 7, 116, 164, 128, 196, 193],⟨areaIndex (0,5,8),true,(2917/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[137, 159, 162, 165, 19, 18, 17],⟨areaIndex (0,1,8),true,(332693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[138, 160, 163, 166, 23, 181, 24],⟨areaIndex (1,7,8),true,(20117/200000)⟩⟩, .support 12 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [29, 16] ⟨areaIndex (2,4,9),true,(25711/125000)⟩,
   .regular ⟨.polynomial 14,[206, 202, 14],⟨areaIndex (0,2,3),true,(89059/250000)⟩⟩, .regular ⟨.polynomial 0,[207, 194, 14],⟨areaIndex (0,2,9),true,(33309/100000)⟩⟩,
   .regular ⟨.polynomial 15,[185, 184, 17],⟨areaIndex (1,4,5),true,(165709/500000)⟩⟩, .regular ⟨.polynomial 16,[9, 27, 171],⟨areaIndex (2,3,4),true,(75841/250000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 177, 16],⟨areaIndex (2,3,5),true,(208453/500000)⟩⟩, .regular ⟨.polynomial 17,[23, 178, 20],⟨areaIndex (2,4,5),true,(168113/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(168113/500000)⟩, ⟨areaIndex (2,3,5),true,(208453/500000)⟩, ⟨areaIndex (2,3,4),true,(75841/250000)⟩,
   ⟨areaIndex (1,4,5),true,(165709/500000)⟩, ⟨areaIndex (0,2,9),true,(33309/100000)⟩, ⟨areaIndex (0,2,3),true,(89059/250000)⟩,
   ⟨areaIndex (2,4,9),true,(25711/125000)⟩, ⟨areaIndex (1,7,8),true,(20117/200000)⟩, ⟨areaIndex (0,1,8),true,(332693/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(2917/31250)⟩, ⟨areaIndex (2,8,9),true,(74009/500000)⟩, ⟨areaIndex (2,5,8),false,(602331/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 18,[179, 15, 16],⟨areaIndex (2,5,8),true,(9143/25000)⟩⟩, .regular ⟨.polynomial 19,[180, 20, 168],⟨areaIndex (2,5,9),true,(33309/100000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 174, 3, 176, 149],⟨areaIndex (2,3,8),true,(114693/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 176, 186, 179, 25],⟨areaIndex (3,5,9),true,(213223/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 207, 180, 216, 4, 212, 137],⟨areaIndex (0,4,7),true,(59243/500000)⟩⟩, .regular ⟨.polynomial 28,[34, 201, 15, 193, 3, 12, 16],⟨areaIndex (1,7,9),true,(27003/250000)⟩⟩,
   .regular ⟨.polynomial 7,[199, 185, 133, 203, 195, 7, 29],⟨areaIndex (1,3,7),true,(17187/125000)⟩⟩, .regular ⟨.polynomial 21,[8, 175, 5, 181, 190, 177, 152],⟨areaIndex (2,4,8),true,(963/10000)⟩⟩,
   .regular ⟨.polynomial 22,[181, 7, 14, 180, 191, 178, 30],⟨areaIndex (5,8,9),true,(194563/1000000)⟩⟩, .regular ⟨.polynomial 24,[22, 217, 2],⟨areaIndex (0,1,3),true,(179781/500000)⟩⟩,
   .regular ⟨.polynomial 25,[23, 5, 199],⟨areaIndex (0,1,4),true,(42569/125000)⟩⟩, .regular ⟨.polynomial 26,[24, 210, 5],⟨areaIndex (0,1,9),true,(165039/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(165039/500000)⟩, ⟨areaIndex (0,1,4),true,(42569/125000)⟩, ⟨areaIndex (0,1,3),true,(179781/500000)⟩,
   ⟨areaIndex (5,8,9),true,(194563/1000000)⟩, ⟨areaIndex (2,4,8),true,(963/10000)⟩, ⟨areaIndex (1,3,7),true,(17187/125000)⟩,
   ⟨areaIndex (1,7,9),true,(27003/250000)⟩, ⟨areaIndex (0,4,7),true,(59243/500000)⟩, ⟨areaIndex (3,5,9),true,(213223/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(114693/1000000)⟩, ⟨areaIndex (2,5,9),true,(33309/100000)⟩, ⟨areaIndex (2,5,8),true,(9143/25000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 9,[9, 4, 186],⟨areaIndex (2,3,4),true,(303993/1000000)⟩⟩, .support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [140, 35] ⟨areaIndex (2,4,7),true,(99007/1000000)⟩,
   .regular ⟨.polynomial 10,[15],⟨areaIndex (3,4,5),false,(291547/500000)⟩⟩, .regular ⟨.polynomial 11,[2],⟨areaIndex (2,4,5),false,(696007/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[16],⟨areaIndex (2,3,4),false,(331887/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[182, 10, 225, 30, 223, 20, 193],⟨areaIndex (4,5,7),true,(72821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[182, 207, 13, 31, 23, 216, 5],⟨areaIndex (2,3,7),true,(170773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[183, 208, 14, 32, 23, 213, 25],⟨areaIndex (2,7,9),true,(74227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[180, 0, 219, 232, 158, 21, 16],⟨areaIndex (3,5,7),true,(9627/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, true⟩,[181, 1, 220, 233, 225, 13, 189],⟨areaIndex (4,7,8),true,(46721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[182, 2, 221, 234, 31, 21, 13],⟨areaIndex (5,7,8),true,(143407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[177, 5, 211, 212, 218, 15, 22],⟨areaIndex (2,7,8),true,(3269/25000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(3269/25000)⟩, ⟨areaIndex (5,7,8),true,(143407/1000000)⟩, ⟨areaIndex (4,7,8),true,(46721/500000)⟩,
   ⟨areaIndex (3,5,7),true,(9627/62500)⟩, ⟨areaIndex (2,7,9),true,(74227/500000)⟩, ⟨areaIndex (2,3,7),true,(170773/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(72821/500000)⟩, ⟨areaIndex (2,3,4),false,(331887/500000)⟩, ⟨areaIndex (2,4,5),false,(696007/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(291547/500000)⟩, ⟨areaIndex (2,4,7),true,(99007/1000000)⟩, ⟨areaIndex (2,3,4),true,(303993/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[157, 3, 203, 5, 7, 9],⟨areaIndex (3,4,7),false,(279523/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[36, 2, 1, 204, 243, 242, 33],⟨areaIndex (0,1,7),true,(16251/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[11, 196, 198, 200, 13, 27],⟨areaIndex (2,3,8),true,(114979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[12, 197, 199, 201, 160, 11],⟨areaIndex (2,5,8),false,(602019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[13, 198, 200, 202, 211, 34, 26],⟨areaIndex (2,8,9),true,(29853/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 7, 155, 203, 167, 235, 232],⟨areaIndex (0,5,8),true,(46673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[176, 198, 201, 204, 20, 19, 18],⟨areaIndex (0,1,8),true,(41929/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[177, 199, 202, 205, 24, 220, 25],⟨areaIndex (1,7,8),true,(50487/500000)⟩⟩,
   .support 12 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [30, 16] ⟨areaIndex (2,4,9),true,(207747/1000000)⟩, .regular ⟨.polynomial 14,[245, 241, 14],⟨areaIndex (0,2,3),true,(356773/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[246, 233, 14],⟨areaIndex (0,2,9),true,(167227/500000)⟩⟩, .regular ⟨.polynomial 15,[224, 223, 17],⟨areaIndex (1,4,5),true,(165821/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(165821/500000)⟩, ⟨areaIndex (0,2,9),true,(167227/500000)⟩, ⟨areaIndex (0,2,3),true,(356773/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(207747/1000000)⟩, ⟨areaIndex (1,7,8),true,(50487/500000)⟩, ⟨areaIndex (0,1,8),true,(41929/125000)⟩,
   ⟨areaIndex (0,5,8),true,(46673/500000)⟩, ⟨areaIndex (2,8,9),true,(29853/200000)⟩, ⟨areaIndex (2,5,8),false,(602019/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(114979/1000000)⟩, ⟨areaIndex (0,1,7),true,(16251/125000)⟩, ⟨areaIndex (3,4,7),false,(279523/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 16,[9, 28, 210],⟨areaIndex (2,3,4),true,(304279/1000000)⟩⟩, .regular ⟨.polynomial 29,[18, 216, 16],⟨areaIndex (2,3,5),true,(83561/200000)⟩⟩,
   .regular ⟨.polynomial 17,[24, 217, 20],⟨areaIndex (2,4,5),true,(337649/1000000)⟩⟩, .regular ⟨.polynomial 18,[218, 15, 16],⟨areaIndex (2,5,8),true,(367167/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[219, 20, 207],⟨areaIndex (2,5,9),true,(167227/500000)⟩⟩, .regular ⟨.polynomial 3,[4, 213, 3, 215, 26],⟨areaIndex (2,3,8),true,(3599/31250)⟩⟩,
   .regular ⟨.polynomial 4,[4, 215, 225, 218, 25],⟨areaIndex (3,5,9),true,(214703/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 246, 219, 255, 4, 251, 176],⟨areaIndex (0,4,7),true,(29697/250000)⟩⟩,
   .regular ⟨.polynomial 28,[35, 240, 15, 232, 3, 12, 16],⟨areaIndex (1,7,9),true,(109211/1000000)⟩⟩, .regular ⟨.polynomial 7,[238, 224, 172, 242, 234, 7, 29],⟨areaIndex (1,3,7),true,(27553/200000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 214, 5, 220, 229, 216, 191],⟨areaIndex (2,4,8),true,(48279/500000)⟩⟩, .regular ⟨.polynomial 22,[220, 7, 14, 219, 230, 217, 30],⟨areaIndex (5,8,9),true,(98233/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(98233/500000)⟩, ⟨areaIndex (2,4,8),true,(48279/500000)⟩, ⟨areaIndex (1,3,7),true,(27553/200000)⟩,
   ⟨areaIndex (1,7,9),true,(109211/1000000)⟩, ⟨areaIndex (0,4,7),true,(29697/250000)⟩, ⟨areaIndex (3,5,9),true,(214703/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(3599/31250)⟩, ⟨areaIndex (2,5,9),true,(167227/500000)⟩, ⟨areaIndex (2,5,8),true,(367167/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(337649/1000000)⟩, ⟨areaIndex (2,3,5),true,(83561/200000)⟩, ⟨areaIndex (2,3,4),true,(304279/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 24,[22, 256, 2],⟨areaIndex (0,1,3),true,(360773/1000000)⟩⟩, .regular ⟨.polynomial 25,[23, 5, 238],⟨areaIndex (0,1,4),true,(85449/250000)⟩⟩,
   .regular ⟨.polynomial 26,[24, 249, 5],⟨areaIndex (0,1,9),true,(332219/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 4, 225],⟨areaIndex (2,3,4),true,(152363/500000)⟩⟩,
   .support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [179, 35] ⟨areaIndex (2,4,7),true,(49981/500000)⟩, .regular ⟨.polynomial 10,[15],⟨areaIndex (3,4,5),false,(116439/200000)⟩⟩,
   .regular ⟨.polynomial 11,[2],⟨areaIndex (2,4,5),false,(347637/500000)⟩⟩, .regular ⟨.polynomial 11,[16],⟨areaIndex (2,3,4),false,(662351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[221, 10, 264, 30, 262, 20, 232],⟨areaIndex (4,5,7),true,(29173/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[221, 246, 13, 31, 23, 255, 5],⟨areaIndex (2,3,7),true,(17129/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[222, 247, 14, 32, 23, 252, 25],⟨areaIndex (2,7,9),true,(149207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[219, 0, 258, 271, 197, 21, 16],⟨areaIndex (3,5,7),true,(154351/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(154351/1000000)⟩, ⟨areaIndex (2,7,9),true,(149207/1000000)⟩, ⟨areaIndex (2,3,7),true,(17129/100000)⟩,
   ⟨areaIndex (4,5,7),true,(29173/200000)⟩, ⟨areaIndex (2,3,4),false,(662351/1000000)⟩, ⟨areaIndex (2,4,5),false,(347637/500000)⟩,
   ⟨areaIndex (3,4,5),false,(116439/200000)⟩, ⟨areaIndex (2,4,7),true,(49981/500000)⟩, ⟨areaIndex (2,3,4),true,(152363/500000)⟩,
   ⟨areaIndex (0,1,9),true,(332219/1000000)⟩, ⟨areaIndex (0,1,4),true,(85449/250000)⟩, ⟨areaIndex (0,1,3),true,(360773/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[220, 1, 259, 272, 267, 18, 231],⟨areaIndex (3,7,8),true,(9597/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, true⟩,[221, 2, 260, 273, 265, 14, 229],⟨areaIndex (4,7,8),true,(23369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[222, 3, 261, 274, 32, 22, 14],⟨areaIndex (5,7,8),true,(71929/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[217, 6, 251, 252, 258, 16, 23],⟨areaIndex (2,7,8),true,(130993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[197, 4, 243, 6, 8, 10],⟨areaIndex (3,4,7),false,(278937/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[37, 2, 1, 244, 283, 282, 34],⟨areaIndex (0,1,7),true,(2609/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[12, 236, 238, 240, 14, 28],⟨areaIndex (2,3,8),true,(115417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[13, 237, 239, 241, 200, 12],⟨areaIndex (2,5,8),false,(300859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[14, 238, 240, 242, 251, 35, 27],⟨areaIndex (2,8,9),true,(149899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 7, 8, 243, 207, 275, 272],⟨areaIndex (0,5,8),true,(93347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[216, 238, 241, 244, 21, 20, 19],⟨areaIndex (0,1,8),true,(21083/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[217, 239, 242, 245, 25, 260, 26],⟨areaIndex (1,7,8),true,(101171/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(101171/1000000)⟩, ⟨areaIndex (0,1,8),true,(21083/62500)⟩, ⟨areaIndex (0,5,8),true,(93347/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(149899/1000000)⟩, ⟨areaIndex (2,5,8),false,(300859/500000)⟩, ⟨areaIndex (2,3,8),true,(115417/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(2609/20000)⟩, ⟨areaIndex (3,4,7),false,(278937/500000)⟩, ⟨areaIndex (2,7,8),true,(130993/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(71929/500000)⟩, ⟨areaIndex (4,7,8),true,(23369/250000)⟩, ⟨areaIndex (3,7,8),true,(9597/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.support 12 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [31, 17] ⟨areaIndex (2,4,9),true,(208731/1000000)⟩, .regular ⟨.polynomial 14,[285, 281, 15],⟨areaIndex (0,2,3),true,(35729/100000)⟩⟩,
   .regular ⟨.polynomial 0,[286, 273, 15],⟨areaIndex (0,2,9),true,(335207/1000000)⟩⟩, .regular ⟨.polynomial 15,[264, 263, 18],⟨areaIndex (1,4,5),true,(66373/200000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 29, 250],⟨areaIndex (2,3,4),true,(12199/40000)⟩⟩, .regular ⟨.polynomial 29,[19, 256, 17],⟨areaIndex (2,3,5),true,(418641/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[25, 257, 21],⟨areaIndex (2,4,5),true,(338827/1000000)⟩⟩, .regular ⟨.polynomial 18,[258, 15, 16],⟨areaIndex (2,5,8),true,(367851/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[259, 21, 247],⟨areaIndex (2,5,9),true,(335207/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 253, 3, 255, 27],⟨areaIndex (2,3,8),true,(11559/100000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 255, 265, 258, 26],⟨areaIndex (3,5,9),true,(53879/250000)⟩⟩, .regular ⟨.polynomial 20,[6, 286, 259, 295, 4, 291, 216],⟨areaIndex (0,4,7),true,(119029/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(119029/1000000)⟩, ⟨areaIndex (3,5,9),true,(53879/250000)⟩, ⟨areaIndex (2,3,8),true,(11559/100000)⟩,
   ⟨areaIndex (2,5,9),true,(335207/1000000)⟩, ⟨areaIndex (2,5,8),true,(367851/1000000)⟩, ⟨areaIndex (2,4,5),true,(338827/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(418641/1000000)⟩, ⟨areaIndex (2,3,4),true,(12199/40000)⟩, ⟨areaIndex (1,4,5),true,(66373/200000)⟩,
   ⟨areaIndex (0,2,9),true,(335207/1000000)⟩, ⟨areaIndex (0,2,3),true,(35729/100000)⟩, ⟨areaIndex (2,4,9),true,(208731/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 28,[36, 280, 15, 272, 3, 12, 16],⟨areaIndex (1,7,9),true,(109893/1000000)⟩⟩, .regular ⟨.polynomial 7,[278, 264, 212, 282, 274, 7, 30],⟨areaIndex (1,3,7),true,(69011/500000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 254, 5, 260, 269, 256, 231],⟨areaIndex (2,4,8),true,(4837/50000)⟩⟩, .regular ⟨.polynomial 22,[260, 7, 14, 259, 270, 257, 31],⟨areaIndex (5,8,9),true,(98657/500000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 296, 2],⟨areaIndex (0,1,3),true,(5648/15625)⟩⟩, .regular ⟨.polynomial 25,[23, 5, 278],⟨areaIndex (0,1,4),true,(342479/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[24, 289, 5],⟨areaIndex (0,1,9),true,(333343/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 4, 265],⟨areaIndex (2,3,4),true,(30533/100000)⟩⟩,
   .support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [219, 36] ⟨areaIndex (2,4,7),true,(50179/500000)⟩, .regular ⟨.polynomial 10,[15],⟨areaIndex (3,4,5),false,(581359/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[2],⟨areaIndex (2,4,5),false,(69467/100000)⟩⟩, .regular ⟨.polynomial 11,[16],⟨areaIndex (2,3,4),false,(661173/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(661173/1000000)⟩, ⟨areaIndex (2,4,5),false,(69467/100000)⟩, ⟨areaIndex (3,4,5),false,(581359/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(50179/500000)⟩, ⟨areaIndex (2,3,4),true,(30533/100000)⟩, ⟨areaIndex (0,1,9),true,(333343/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(342479/1000000)⟩, ⟨areaIndex (0,1,3),true,(5648/15625)⟩, ⟨areaIndex (5,8,9),true,(98657/500000)⟩,
   ⟨areaIndex (2,4,8),true,(4837/50000)⟩, ⟨areaIndex (1,3,7),true,(69011/500000)⟩, ⟨areaIndex (1,7,9),true,(109893/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[261, 10, 304, 30, 302, 20, 272],⟨areaIndex (4,5,7),true,(145983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[261, 286, 13, 31, 23, 295, 5],⟨areaIndex (2,3,7),true,(85811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[262, 287, 14, 32, 23, 292, 25],⟨areaIndex (2,7,9),true,(149581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[259, 0, 298, 311, 237, 21, 16],⟨areaIndex (3,5,7),true,(38643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[260, 1, 299, 312, 30, 20, 12],⟨areaIndex (5,7,8),true,(2251/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[255, 4, 289, 290, 296, 14, 21],⟨areaIndex (2,7,8),true,(131111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[34, 1, 0, 281, 320, 319, 31],⟨areaIndex (0,1,7),true,(65381/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[9, 273, 275, 277, 11, 25],⟨areaIndex (2,3,8),true,(115813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[10, 274, 276, 278, 237, 9],⟨areaIndex (2,5,8),false,(12029/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[11, 275, 277, 279, 288, 32, 24],⟨areaIndex (2,8,9),true,(150259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[252, 274, 277, 280, 17, 16, 15],⟨areaIndex (0,1,8),true,(10573/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[253, 275, 278, 281, 21, 296, 22],⟨areaIndex (1,7,8),true,(6331/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(6331/62500)⟩, ⟨areaIndex (0,1,8),true,(10573/31250)⟩, ⟨areaIndex (2,8,9),true,(150259/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(12029/20000)⟩, ⟨areaIndex (2,3,8),true,(115813/1000000)⟩, ⟨areaIndex (0,1,7),true,(65381/500000)⟩,
   ⟨areaIndex (2,7,8),true,(131111/1000000)⟩, ⟨areaIndex (5,7,8),true,(2251/15625)⟩, ⟨areaIndex (3,5,7),true,(38643/250000)⟩,
   ⟨areaIndex (2,7,9),true,(149581/1000000)⟩, ⟨areaIndex (2,3,7),true,(85811/500000)⟩, ⟨areaIndex (4,5,7),true,(145983/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.support 12 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [27, 13] ⟨areaIndex (2,4,9),true,(20931/100000)⟩, .regular ⟨.polynomial 14,[321, 317, 11],⟨areaIndex (0,2,3),true,(178811/500000)⟩⟩,
   .regular ⟨.polynomial 0,[322, 309, 11],⟨areaIndex (0,2,9),true,(335581/1000000)⟩⟩, .regular ⟨.polynomial 15,[300, 299, 14],⟨areaIndex (1,4,5),true,(331983/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 25, 286],⟨areaIndex (2,3,4),true,(305553/1000000)⟩⟩, .regular ⟨.polynomial 29,[15, 292, 13],⟨areaIndex (2,3,5),true,(209597/500000)⟩⟩,
   .regular ⟨.polynomial 17,[21, 293, 17],⟨areaIndex (2,4,5),true,(339341/1000000)⟩⟩, .regular ⟨.polynomial 18,[294, 13, 14],⟨areaIndex (2,5,8),true,(14727/40000)⟩⟩,
   .regular ⟨.polynomial 19,[295, 17, 283],⟨areaIndex (2,5,9),true,(335581/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 289, 3, 291, 23],⟨areaIndex (2,3,8),true,(115937/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 291, 301, 294, 22],⟨areaIndex (3,5,9),true,(108067/500000)⟩⟩, .regular ⟨.polynomial 20,[6, 322, 295, 331, 4, 327, 252],⟨areaIndex (0,4,7),true,(11917/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(11917/100000)⟩, ⟨areaIndex (3,5,9),true,(108067/500000)⟩, ⟨areaIndex (2,3,8),true,(115937/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(335581/1000000)⟩, ⟨areaIndex (2,5,8),true,(14727/40000)⟩, ⟨areaIndex (2,4,5),true,(339341/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(209597/500000)⟩, ⟨areaIndex (2,3,4),true,(305553/1000000)⟩, ⟨areaIndex (1,4,5),true,(331983/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(335581/1000000)⟩, ⟨areaIndex (0,2,3),true,(178811/500000)⟩, ⟨areaIndex (2,4,9),true,(20931/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[32, 316, 14, 308, 3, 12, 15],⟨areaIndex (1,7,9),true,(55131/500000)⟩⟩, .regular ⟨.polynomial 7,[314, 300, 248, 318, 310, 7, 26],⟨areaIndex (1,3,7),true,(17277/125000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 290, 5, 296, 305, 292, 267],⟨areaIndex (2,4,8),true,(48423/500000)⟩⟩, .regular ⟨.polynomial 22,[296, 7, 14, 295, 306, 293, 27],⟨areaIndex (5,8,9),true,(49471/250000)⟩⟩,
   .regular ⟨.polynomial 24,[21, 332, 2],⟨areaIndex (0,1,3),true,(180989/500000)⟩⟩, .regular ⟨.polynomial 25,[22, 5, 314],⟨areaIndex (0,1,4),true,(85733/250000)⟩⟩,
   .regular ⟨.polynomial 26,[23, 325, 5],⟨areaIndex (0,1,9),true,(41753/125000)⟩⟩, .regular ⟨.polynomial 9,[9, 4, 301],⟨areaIndex (2,3,4),true,(305783/1000000)⟩⟩,
   .support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [255, 32] ⟨areaIndex (2,4,7),true,(50343/500000)⟩, .regular ⟨.polynomial 10,[15],⟨areaIndex (3,4,5),false,(290403/500000)⟩⟩,
   .regular ⟨.polynomial 11,[2],⟨areaIndex (2,4,5),false,(694217/1000000)⟩⟩, .regular ⟨.polynomial 11,[16],⟨areaIndex (2,3,4),false,(660659/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(660659/1000000)⟩, ⟨areaIndex (2,4,5),false,(694217/1000000)⟩, ⟨areaIndex (3,4,5),false,(290403/500000)⟩,
   ⟨areaIndex (2,4,7),true,(50343/500000)⟩, ⟨areaIndex (2,3,4),true,(305783/1000000)⟩, ⟨areaIndex (0,1,9),true,(41753/125000)⟩,
   ⟨areaIndex (0,1,4),true,(85733/250000)⟩, ⟨areaIndex (0,1,3),true,(180989/500000)⟩, ⟨areaIndex (5,8,9),true,(49471/250000)⟩,
   ⟨areaIndex (2,4,8),true,(48423/500000)⟩, ⟨areaIndex (1,3,7),true,(17277/125000)⟩, ⟨areaIndex (1,7,9),true,(55131/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[297, 10, 340, 29, 338, 20, 308],⟨areaIndex (4,5,7),true,(146061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[297, 322, 13, 30, 23, 331, 5],⟨areaIndex (2,3,7),true,(171857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[298, 323, 14, 31, 23, 328, 25],⟨areaIndex (2,7,9),true,(74901/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[295, 0, 334, 347, 273, 21, 16],⟨areaIndex (3,5,7),true,(154729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[296, 1, 335, 348, 343, 18, 307],⟨areaIndex (3,7,8),true,(96073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, true⟩,[297, 2, 336, 349, 341, 14, 305],⟨areaIndex (4,7,8),true,(18703/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[298, 3, 337, 350, 68, 22, 14],⟨areaIndex (5,7,8),true,(18023/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[293, 6, 327, 328, 334, 16, 23],⟨areaIndex (2,7,8),true,(13117/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[273, 4, 319, 6, 8, 10],⟨areaIndex (3,4,7),false,(556409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[36, 2, 1, 320, 359, 358, 34],⟨areaIndex (0,1,7),true,(26187/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[12, 312, 314, 316, 14, 28],⟨areaIndex (2,3,8),true,(29021/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[13, 313, 315, 317, 276, 12],⟨areaIndex (2,5,8),false,(37579/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(37579/62500)⟩, ⟨areaIndex (2,3,8),true,(29021/250000)⟩, ⟨areaIndex (0,1,7),true,(26187/200000)⟩,
   ⟨areaIndex (3,4,7),false,(556409/1000000)⟩, ⟨areaIndex (2,7,8),true,(13117/100000)⟩, ⟨areaIndex (5,7,8),true,(18023/125000)⟩,
   ⟨areaIndex (4,7,8),true,(18703/200000)⟩, ⟨areaIndex (3,7,8),true,(96073/1000000)⟩, ⟨areaIndex (3,5,7),true,(154729/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(74901/500000)⟩, ⟨areaIndex (2,3,7),true,(171857/1000000)⟩, ⟨areaIndex (4,5,7),true,(146061/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[14, 314, 316, 318, 327, 35, 27],⟨areaIndex (2,8,9),true,(75233/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 7, 8, 319, 283, 351, 348],⟨areaIndex (0,5,8),true,(23337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[292, 314, 317, 320, 21, 20, 19],⟨areaIndex (0,1,8),true,(338963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[293, 315, 318, 321, 25, 336, 26],⟨areaIndex (1,7,8),true,(25343/250000)⟩⟩,
   .support 12 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [31, 17] ⟨areaIndex (2,4,9),true,(104813/500000)⟩, .regular ⟨.polynomial 14,[361, 357, 15],⟨areaIndex (0,2,3),true,(357857/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[362, 349, 15],⟨areaIndex (0,2,9),true,(167901/500000)⟩⟩, .regular ⟨.polynomial 15,[340, 339, 18],⟨areaIndex (1,4,5),true,(332061/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 29, 326],⟨areaIndex (2,3,4),true,(30593/100000)⟩⟩, .regular ⟨.polynomial 29,[19, 332, 17],⟨areaIndex (2,3,5),true,(209793/500000)⟩⟩,
   .regular ⟨.polynomial 17,[25, 333, 21],⟨areaIndex (2,4,5),true,(339747/1000000)⟩⟩, .regular ⟨.polynomial 18,[334, 15, 16],⟨areaIndex (2,5,8),true,(184177/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(184177/500000)⟩, ⟨areaIndex (2,4,5),true,(339747/1000000)⟩, ⟨areaIndex (2,3,5),true,(209793/500000)⟩,
   ⟨areaIndex (2,3,4),true,(30593/100000)⟩, ⟨areaIndex (1,4,5),true,(332061/1000000)⟩, ⟨areaIndex (0,2,9),true,(167901/500000)⟩,
   ⟨areaIndex (0,2,3),true,(357857/1000000)⟩, ⟨areaIndex (2,4,9),true,(104813/500000)⟩, ⟨areaIndex (1,7,8),true,(25343/250000)⟩,
   ⟨areaIndex (0,1,8),true,(338963/1000000)⟩, ⟨areaIndex (0,5,8),true,(23337/250000)⟩, ⟨areaIndex (2,8,9),true,(75233/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 19,[335, 21, 323],⟨areaIndex (2,5,9),true,(167901/500000)⟩⟩, .regular ⟨.polynomial 3,[4, 329, 3, 331, 27],⟨areaIndex (2,3,8),true,(116171/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 331, 341, 334, 26],⟨areaIndex (3,5,9),true,(216467/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 362, 335, 371, 4, 367, 292],⟨areaIndex (0,4,7),true,(119271/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[36, 356, 15, 348, 3, 12, 16],⟨areaIndex (1,7,9),true,(3453/31250)⟩⟩, .regular ⟨.polynomial 7,[354, 340, 288, 358, 350, 7, 30],⟨areaIndex (1,3,7),true,(138359/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 330, 5, 336, 345, 332, 307],⟨areaIndex (2,4,8),true,(24229/250000)⟩⟩, .regular ⟨.polynomial 22,[336, 7, 14, 335, 346, 333, 31],⟨areaIndex (5,8,9),true,(99079/500000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 372, 2],⟨areaIndex (0,1,3),true,(181147/500000)⟩⟩, .regular ⟨.polynomial 25,[23, 5, 354],⟨areaIndex (0,1,4),true,(171603/500000)⟩⟩,
   .regular ⟨.polynomial 26,[24, 365, 5],⟨areaIndex (0,1,9),true,(334431/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 4, 341],⟨areaIndex (2,3,4),true,(306087/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(306087/1000000)⟩, ⟨areaIndex (0,1,9),true,(334431/1000000)⟩, ⟨areaIndex (0,1,4),true,(171603/500000)⟩,
   ⟨areaIndex (0,1,3),true,(181147/500000)⟩, ⟨areaIndex (5,8,9),true,(99079/500000)⟩, ⟨areaIndex (2,4,8),true,(24229/250000)⟩,
   ⟨areaIndex (1,3,7),true,(138359/1000000)⟩, ⟨areaIndex (1,7,9),true,(3453/31250)⟩, ⟨areaIndex (0,4,7),true,(119271/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(216467/1000000)⟩, ⟨areaIndex (2,3,8),true,(116171/1000000)⟩, ⟨areaIndex (2,5,9),true,(167901/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.support 27 ⟨areaIndex (3,4,7), areaIndex (2,3,4), areaIndex (2,4,7), (1023/1000)⟩ [295, 36] ⟨areaIndex (2,4,7),true,(100829/1000000)⟩, .regular ⟨.polynomial 10,[15],⟨areaIndex (3,4,5),false,(290207/500000)⟩⟩,
   .regular ⟨.polynomial 11,[2],⟨areaIndex (2,4,5),false,(693913/1000000)⟩⟩, .regular ⟨.polynomial 11,[16],⟨areaIndex (2,3,4),false,(660253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[337, 10, 380, 30, 378, 20, 348],⟨areaIndex (4,5,7),true,(73053/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[337, 362, 13, 31, 23, 371, 5],⟨areaIndex (2,3,7),true,(34401/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[338, 363, 14, 32, 23, 368, 25],⟨areaIndex (2,7,9),true,(5997/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[335, 0, 374, 387, 313, 21, 16],⟨areaIndex (3,5,7),true,(77413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[336, 1, 375, 388, 30, 20, 12],⟨areaIndex (5,7,8),true,(28849/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[331, 4, 365, 366, 372, 14, 21],⟨areaIndex (2,7,8),true,(32801/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[34, 1, 0, 357, 396, 395, 31],⟨areaIndex (0,1,7),true,(32761/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, false⟩,[9, 349, 351, 353, 11, 25],⟨areaIndex (2,3,8),true,(58137/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(58137/500000)⟩, ⟨areaIndex (0,1,7),true,(32761/250000)⟩, ⟨areaIndex (2,7,8),true,(32801/250000)⟩,
   ⟨areaIndex (5,7,8),true,(28849/200000)⟩, ⟨areaIndex (3,5,7),true,(77413/500000)⟩, ⟨areaIndex (2,7,9),true,(5997/40000)⟩,
   ⟨areaIndex (2,3,7),true,(34401/200000)⟩, ⟨areaIndex (4,5,7),true,(73053/500000)⟩, ⟨areaIndex (2,3,4),false,(660253/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(693913/1000000)⟩, ⟨areaIndex (3,4,5),false,(290207/500000)⟩, ⟨areaIndex (2,4,7),true,(100829/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[10, 350, 352, 354, 313, 9],⟨areaIndex (2,5,8),false,(300567/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[11, 351, 353, 355, 364, 32, 24],⟨areaIndex (2,8,9),true,(150591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[328, 350, 353, 356, 17, 16, 15],⟨areaIndex (0,1,8),true,(16967/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,7, true⟩,[329, 351, 354, 357, 21, 372, 22],⟨areaIndex (1,7,8),true,(50711/500000)⟩⟩,
   .support 12 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [27, 13] ⟨areaIndex (2,4,9),true,(209819/1000000)⟩, .regular ⟨.polynomial 30,[349, 6, 374],⟨areaIndex (0,4,7),false,(220437/500000)⟩⟩,
   .regular ⟨.polynomial 14,[398, 394, 12],⟨areaIndex (0,2,3),true,(71601/200000)⟩⟩, .regular ⟨.polynomial 0,[399, 386, 12],⟨areaIndex (0,2,9),true,(13437/40000)⟩⟩,
   .regular ⟨.polynomial 15,[377, 376, 15],⟨areaIndex (1,4,5),true,(166053/500000)⟩⟩, .regular ⟨.polynomial 16,[9, 26, 363],⟨areaIndex (2,3,4),true,(30619/100000)⟩⟩,
   .regular ⟨.polynomial 29,[16, 369, 14],⟨areaIndex (2,3,5),true,(419831/1000000)⟩⟩, .regular ⟨.polynomial 17,[22, 370, 18],⟨areaIndex (2,4,5),true,(67987/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(67987/200000)⟩, ⟨areaIndex (2,3,5),true,(419831/1000000)⟩, ⟨areaIndex (2,3,4),true,(30619/100000)⟩,
   ⟨areaIndex (1,4,5),true,(166053/500000)⟩, ⟨areaIndex (0,2,9),true,(13437/40000)⟩, ⟨areaIndex (0,2,3),true,(71601/200000)⟩,
   ⟨areaIndex (0,4,7),false,(220437/500000)⟩, ⟨areaIndex (2,4,9),true,(209819/1000000)⟩, ⟨areaIndex (1,7,8),true,(50711/500000)⟩,
   ⟨areaIndex (0,1,8),true,(16967/50000)⟩, ⟨areaIndex (2,8,9),true,(150591/1000000)⟩, ⟨areaIndex (2,5,8),false,(300567/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 18,[371, 14, 15],⟨areaIndex (2,5,8),true,(368449/1000000)⟩⟩, .regular ⟨.polynomial 19,[372, 18, 360],⟨areaIndex (2,5,9),true,(13437/40000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 367, 403, 377, 22],⟨areaIndex (0,3,9),true,(190579/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 367, 4, 369, 25],⟨areaIndex (2,3,8),true,(11633/100000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 369, 379, 372, 24],⟨areaIndex (3,5,9),true,(3386/15625)⟩⟩, .regular ⟨.polynomial 20,[7, 400, 373, 409, 5, 405, 330],⟨areaIndex (0,4,7),true,(119329/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 399, 374, 10, 6, 3, 331],⟨areaIndex (0,4,9),true,(129669/500000)⟩⟩, .regular ⟨.polynomial 28,[35, 395, 17, 387, 5, 15, 18],⟨areaIndex (1,7,9),true,(11063/100000)⟩⟩,
   .regular ⟨.polynomial 7,[393, 379, 327, 397, 389, 9, 29],⟨areaIndex (1,3,7),true,(34613/250000)⟩⟩, .regular ⟨.polynomial 33,[394, 7, 374, 398, 392, 9, 334],⟨areaIndex (1,4,9),true,(232911/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 370, 8, 376, 385, 372, 347],⟨areaIndex (2,4,8),true,(48479/500000)⟩⟩, .regular ⟨.polynomial 22,[376, 10, 18, 375, 386, 373, 31],⟨areaIndex (5,8,9),true,(198347/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(198347/1000000)⟩, ⟨areaIndex (2,4,8),true,(48479/500000)⟩, ⟨areaIndex (1,4,9),true,(232911/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(34613/250000)⟩, ⟨areaIndex (1,7,9),true,(11063/100000)⟩, ⟨areaIndex (0,4,9),true,(129669/500000)⟩,
   ⟨areaIndex (0,4,7),true,(119329/1000000)⟩, ⟨areaIndex (3,5,9),true,(3386/15625)⟩, ⟨areaIndex (2,3,8),true,(11633/100000)⟩,
   ⟨areaIndex (0,3,9),true,(190579/1000000)⟩, ⟨areaIndex (2,5,9),true,(13437/40000)⟩, ⟨areaIndex (2,5,8),true,(368449/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 24,[25, 412, 3],⟨areaIndex (0,1,3),true,(5664/15625)⟩⟩, .regular ⟨.polynomial 25,[369, 7, 394],⟨areaIndex (0,1,7),false,(452589/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[394, 6, 373],⟨areaIndex (1,5,9),true,(29663/100000)⟩⟩, .regular ⟨.polynomial 9,[11, 4, 381],⟨areaIndex (2,3,4),true,(19143/62500)⟩⟩,
   .regular ⟨.polynomial 10,[17],⟨areaIndex (3,4,5),false,(580169/1000000)⟩⟩, .regular ⟨.polynomial 11,[1],⟨areaIndex (2,4,5),false,(43357/62500)⟩⟩,
   .regular ⟨.polynomial 11,[18],⟨areaIndex (2,3,4),false,(132013/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[376, 10, 419, 32, 417, 22, 387],⟨areaIndex (4,5,7),true,(73067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,0,3, false⟩,[376, 401, 14, 33, 377, 421],⟨areaIndex (0,3,7),false,(8229/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[377, 402, 15, 34, 26, 411, 5],⟨areaIndex (2,3,7),true,(1721/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[378, 403, 16, 35, 26, 408, 29],⟨areaIndex (2,7,9),true,(3/20)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[379, 404, 17, 36, 20, 406, 388],⟨areaIndex (3,7,9),true,(28661/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(28661/200000)⟩, ⟨areaIndex (2,7,9),true,(3/20)⟩, ⟨areaIndex (2,3,7),true,(1721/10000)⟩,
   ⟨areaIndex (0,3,7),false,(8229/15625)⟩, ⟨areaIndex (4,5,7),true,(73067/500000)⟩, ⟨areaIndex (2,3,4),false,(132013/200000)⟩,
   ⟨areaIndex (2,4,5),false,(43357/62500)⟩, ⟨areaIndex (3,4,5),false,(580169/1000000)⟩, ⟨areaIndex (2,3,4),true,(19143/62500)⟩,
   ⟨areaIndex (1,5,9),true,(29663/100000)⟩, ⟨areaIndex (0,1,7),false,(452589/1000000)⟩, ⟨areaIndex (0,1,3),true,(5664/15625)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[376, 1, 415, 428, 354, 25, 19],⟨areaIndex (3,5,7),true,(15489/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[377, 2, 416, 429, 71, 24, 13],⟨areaIndex (5,7,8),true,(144283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[372, 6, 406, 407, 372],⟨areaIndex (1,5,7),false,(440681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[373, 7, 407, 408, 414, 16, 26],⟨areaIndex (2,7,8),true,(131223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 394, 17, 24, 9],⟨areaIndex (2,3,8),false,(470107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,9, true⟩,[10, 395, 18, 25, 27, 366, 365],⟨areaIndex (5,8,9),false,(323501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[355, 5, 401, 8, 11, 13],⟨areaIndex (3,4,7),false,(277927/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[356, 6, 402, 9, 372, 396, 367],⟨areaIndex (4,7,9),false,(653837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[43, 6, 4, 403, 442, 441, 41],⟨areaIndex (0,1,7),true,(13111/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[44, 7, 5, 404, 358, 397],⟨areaIndex (3,5,7),false,(5471/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,5,9, false⟩,[45, 8, 6, 405, 374, 22],⟨areaIndex (5,7,9),false,(508891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, false⟩,[18, 397, 399, 401, 16, 35],⟨areaIndex (2,4,8),false,(9849/25000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(9849/25000)⟩, ⟨areaIndex (5,7,9),false,(508891/1000000)⟩, ⟨areaIndex (3,5,7),false,(5471/12500)⟩,
   ⟨areaIndex (0,1,7),true,(13111/100000)⟩, ⟨areaIndex (4,7,9),false,(653837/1000000)⟩, ⟨areaIndex (3,4,7),false,(277927/500000)⟩,
   ⟨areaIndex (5,8,9),false,(323501/500000)⟩, ⟨areaIndex (2,3,8),false,(470107/1000000)⟩, ⟨areaIndex (2,7,8),true,(131223/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(440681/1000000)⟩, ⟨areaIndex (5,7,8),true,(144283/1000000)⟩, ⟨areaIndex (3,5,7),true,(15489/100000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,4,5, true⟩,[19, 398, 400, 402, 19],⟨areaIndex (4,5,8),false,(394169/1000000)⟩⟩, .support 35 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (20164/15625)⟩ [6, 43] ⟨areaIndex (0,3,4),false,(844291/1000000)⟩,
   .support 12 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [36, 20] ⟨areaIndex (2,4,9),true,(52483/250000)⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(52483/250000)⟩, ⟨areaIndex (0,3,4),false,(844291/1000000)⟩, ⟨areaIndex (4,5,8),false,(394169/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(5664/15625)⟩, ⟨areaIndex (0,1,4),false,(83114699421/125000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(13111/100000)⟩,
   ⟨areaIndex (0,1,7),false,(452589/1000000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(13437/40000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,3,4),false,(844291/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),false,(8229/15625)⟩, ⟨areaIndex (0,3,9),true,(190579/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(119329/1000000)⟩, ⟨areaIndex (0,4,9),true,(129669/500000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),false,(538887/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,7),true,(34613/250000)⟩, ⟨areaIndex (1,3,7),false,(77149/125000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,4,5),true,(166053/500000)⟩,
   ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(232911/1000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),false,(440681/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(29663/100000)⟩, ⟨areaIndex (1,7,9),true,(11063/100000)⟩, ⟨areaIndex (2,3,4),true,(19143/62500)⟩,
   ⟨areaIndex (2,3,4),false,(132013/200000)⟩, ⟨areaIndex (2,3,5),true,(419831/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,7),true,(1721/10000)⟩, ⟨areaIndex (2,3,8),false,(470107/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,4,5),true,(67987/200000)⟩, ⟨areaIndex (2,4,5),false,(43357/62500)⟩,
   ⟨areaIndex (2,4,8),false,(9849/25000)⟩, ⟨areaIndex (2,4,9),true,(52483/250000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(13437/40000)⟩, ⟨areaIndex (2,5,9),false,(6723191/7812500)⟩, ⟨areaIndex (2,7,9),true,(3/20)⟩,
   ⟨areaIndex (2,7,9),false,(127/250)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,5),false,(580169/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(284673/1000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,7),true,(15489/100000)⟩, ⟨areaIndex (3,5,7),false,(5471/12500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(3386/15625)⟩, ⟨areaIndex (3,7,9),true,(28661/200000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(394169/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(653837/1000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),false,(508891/1000000)⟩, ⟨areaIndex (5,8,9),true,(198347/1000000)⟩, ⟨areaIndex (5,8,9),false,(323501/500000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmmppmStage2
