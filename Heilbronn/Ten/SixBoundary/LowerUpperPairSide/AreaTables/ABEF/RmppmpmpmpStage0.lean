module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(679507/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(135963/200000)), ((110089/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(34989/62500)), ((212863/1000000),(699949/1000000)), ((14699/50000),(907/1000)), ((404557/1000000),(879669/1000000)), ((71/100),(1)), ((119863/1000000),(271819/500000))]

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
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(103779167/125000000)⟩,
   ⟨areaIndex (2,4,5),false,(99091236591/125000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩,
   ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,1,8),false,(367189902917/500000000000)⟩, ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(325492045353/500000000000)⟩, ⟨areaIndex (0,1,3),false,(813695338501/1000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(164275547/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (103779167/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (99091236591/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (367189902917/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (325492045353/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (813695338501/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 0 3 1 4 5 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 1 4 2 3 5 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 2 5 1 3 4 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 4 7 1 2 3 5

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 4 8 1 3 5 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 4 8 2 3 5 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 8 9 2 3 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,2,3,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,4,5,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,5,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,5,8,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,3,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,3,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (0,8,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (1,3,4) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,5,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (2,3,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,5) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,8) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,5,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (3,4,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (3,5,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 7 2 3 4 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 1 7 2 3 5 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 3 5 1 2 4 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 4 7 2 3 5 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 4 8 0 3 5 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,1,3,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,4,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,4,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 5 0 3 4 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 3 5 0 4 8 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,3,5,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def terms47 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   clause47_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[59, 20, 53, 31, 9],⟨areaIndex (2,3,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 1,[46, 20, 39, 31, 5],⟨areaIndex (1,3,9),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 23, 40, 30, 6],⟨areaIndex (1,5,7),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 3,[40, 57, 0, 59, 39, 58, 16],⟨areaIndex (4,5,7),true,(47957/500000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 40, 25, 48, 32, 43, 10],⟨areaIndex (2,3,7),true,(89027/500000)⟩⟩, .regular ⟨.polynomial 5,[44, 33, 29, 48, 41, 36, 8],⟨areaIndex (1,3,7),true,(38173/250000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 2, 37, 42, 49, 30, 13],⟨areaIndex (2,4,7),true,(20079/200000)⟩⟩, .regular ⟨.polynomial 7,[45, 22, 42, 30, 5, 23, 7],⟨areaIndex (1,4,8),true,(60929/500000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 23, 35, 31, 38, 24, 8],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 9,[34, 35, 38, 26, 40, 24, 14],⟨areaIndex (5,8,9),true,(28503/250000)⟩⟩,
   .regular ⟨.polynomial 10,[68, 64, 5],⟨areaIndex (0,2,3),true,(182027/500000)⟩⟩, .regular ⟨.polynomial 11,[47, 8, 7],⟨areaIndex (1,4,5),true,(56529/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(56529/200000)⟩, ⟨areaIndex (0,2,3),true,(182027/500000)⟩, ⟨areaIndex (5,8,9),true,(28503/250000)⟩,
   ⟨areaIndex (2,4,8),true,(4871/40000)⟩, ⟨areaIndex (1,4,8),true,(60929/500000)⟩, ⟨areaIndex (2,4,7),true,(20079/200000)⟩,
   ⟨areaIndex (1,3,7),true,(38173/250000)⟩, ⟨areaIndex (2,3,7),true,(89027/500000)⟩, ⟨areaIndex (4,5,7),true,(47957/500000)⟩,
   ⟨areaIndex (1,5,7),true,(93731/1000000)⟩, ⟨areaIndex (1,3,9),true,(93731/1000000)⟩, ⟨areaIndex (2,3,8),true,(25703/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[9, 45, 26],⟨areaIndex (1,5,9),true,(279731/1000000)⟩⟩, .regular ⟨.polynomial 13,[12, 4, 36],⟨areaIndex (2,3,4),true,(317587/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 42, 10],⟨areaIndex (2,4,5),true,(289309/1000000)⟩⟩, .regular ⟨.polynomial 15,[35, 32, 5],⟨areaIndex (3,5,9),true,(75003/250000)⟩⟩,
   .regular ⟨.polynomial 16,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,5),false,(682413/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,4),false,(710691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[31, 55, 70, 79, 76, 60, 10],⟨areaIndex (2,7,8),true,(61841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[32, 56, 71, 80, 66, 52, 35],⟨areaIndex (7,8,9),true,(29893/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[31, 55, 69, 81, 73, 9, 37],⟨areaIndex (4,5,7),true,(14627/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[31, 42, 72, 75, 35, 33],⟨areaIndex (0,1,8),false,(348297/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[32, 43, 73, 76, 12, 54],⟨areaIndex (2,3,8),true,(111799/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(111799/1000000)⟩, ⟨areaIndex (0,1,8),false,(348297/500000)⟩, ⟨areaIndex (4,5,7),true,(14627/125000)⟩,
   ⟨areaIndex (7,8,9),true,(29893/250000)⟩, ⟨areaIndex (2,7,8),true,(61841/500000)⟩, ⟨areaIndex (2,3,4),false,(710691/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(682413/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(75003/250000)⟩,
   ⟨areaIndex (2,4,5),true,(289309/1000000)⟩, ⟨areaIndex (2,3,4),true,(317587/1000000)⟩, ⟨areaIndex (1,5,9),true,(279731/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[31, 45, 21, 18, 64, 54, 51],⟨areaIndex (2,7,9),true,(60841/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[31, 3, 22, 61, 70, 11, 56],⟨areaIndex (2,3,7),true,(206183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 49, 17, 2, 68, 20, 62],⟨areaIndex (1,7,8),true,(25807/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[10, 48, 55, 1, 70, 65],⟨areaIndex (1,5,7),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[11, 49, 56, 2, 11],⟨areaIndex (3,5,7),false,(607817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[11, 7, 57, 22, 92, 91, 90],⟨areaIndex (0,1,7),true,(29587/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[12, 8, 58, 23, 60, 52, 14],⟨areaIndex (3,7,9),true,(148803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[33, 45, 6, 59, 22, 47, 46],⟨areaIndex (4,7,8),true,(96223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[33, 47, 49, 55, 87, 84, 81],⟨areaIndex (0,5,8),true,(2857/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[34, 48, 50, 56, 54, 11, 47],⟨areaIndex (5,7,8),true,(121143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 0, 52, 54, 72, 28],⟨areaIndex (1,3,8),true,(129549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[6, 1, 53, 55, 33, 22, 68],⟨areaIndex (1,8,9),true,(30429/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(30429/250000)⟩, ⟨areaIndex (1,3,8),true,(129549/1000000)⟩, ⟨areaIndex (5,7,8),true,(121143/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(2857/20000)⟩, ⟨areaIndex (4,7,8),true,(96223/1000000)⟩, ⟨areaIndex (3,7,9),true,(148803/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(29587/250000)⟩, ⟨areaIndex (3,5,7),false,(607817/1000000)⟩, ⟨areaIndex (1,5,7),true,(99767/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(25807/250000)⟩, ⟨areaIndex (2,3,7),true,(206183/1000000)⟩, ⟨areaIndex (2,7,9),true,(60841/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[7, 2, 54, 56, 67, 10],⟨areaIndex (2,3,8),true,(137733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[8, 3, 55, 57, 67, 64, 12],⟨areaIndex (2,8,9),true,(125847/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 56],⟨areaIndex (1,3,5),true,(351539/500000)⟩⟩, .regular ⟨.polynomial 19,[19, 57],⟨areaIndex (2,3,5),true,(180883/250000)⟩⟩,
   .regular ⟨.polynomial 20,[93, 7, 60],⟨areaIndex (0,3,5),true,(6577/20000)⟩⟩, .regular ⟨.polynomial 21,[95, 88, 10],⟨areaIndex (0,3,9),true,(334803/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[90, 89, 21],⟨areaIndex (0,8,9),true,(76393/250000)⟩⟩, .regular ⟨.polynomial 23,[8, 35, 66],⟨areaIndex (1,3,4),true,(344407/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 77, 58],⟨areaIndex (1,5,9),true,(285767/1000000)⟩⟩, .regular ⟨.polynomial 25,[8, 36, 68],⟨areaIndex (2,3,4),true,(88127/250000)⟩⟩,
   .regular ⟨.polynomial 26,[39, 74, 24],⟨areaIndex (2,4,5),true,(310411/1000000)⟩⟩, .regular ⟨.polynomial 27,[75, 27, 13],⟨areaIndex (2,5,8),true,(13513/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(13513/40000)⟩, ⟨areaIndex (2,4,5),true,(310411/1000000)⟩, ⟨areaIndex (2,3,4),true,(88127/250000)⟩,
   ⟨areaIndex (1,5,9),true,(285767/1000000)⟩, ⟨areaIndex (1,3,4),true,(344407/1000000)⟩, ⟨areaIndex (0,8,9),true,(76393/250000)⟩,
   ⟨areaIndex (0,3,9),true,(334803/1000000)⟩, ⟨areaIndex (0,3,5),true,(6577/20000)⟩, ⟨areaIndex (2,3,5),true,(180883/250000)⟩,
   ⟨areaIndex (1,3,5),true,(351539/500000)⟩, ⟨areaIndex (2,8,9),true,(125847/1000000)⟩, ⟨areaIndex (2,3,8),true,(137733/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[76, 23, 62],⟨areaIndex (2,5,9),true,(153841/500000)⟩⟩, .regular ⟨.polynomial 29,[72, 67, 17],⟨areaIndex (3,4,7),true,(282223/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[70, 68, 16],⟨areaIndex (3,5,7),true,(307143/1000000)⟩⟩, .regular ⟨.polynomial 1,[96, 35, 12, 81, 34],⟨areaIndex (1,3,9),true,(25713/250000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 70, 26, 72, 23],⟨areaIndex (2,3,8),true,(35563/250000)⟩⟩, .regular ⟨.polynomial 2,[96, 2, 14, 81, 36],⟨areaIndex (1,5,7),true,(103583/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 0, 79, 96, 14, 90, 36],⟨areaIndex (1,3,7),true,(10299/62500)⟩⟩, .regular ⟨.polynomial 33,[39, 97, 6, 0, 85, 1, 38],⟨areaIndex (1,7,9),true,(48641/500000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 84, 6, 99, 92, 16, 38],⟨areaIndex (1,3,7),true,(184001/1000000)⟩⟩, .regular ⟨.polynomial 34,[101, 6, 93, 17, 99, 82, 64],⟨areaIndex (2,4,7),true,(105539/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[42, 0, 9, 8, 88, 36, 41],⟨areaIndex (4,7,9),true,(71323/500000)⟩⟩, .regular ⟨.polynomial 36,[18, 74, 108, 82, 17, 75, 59],⟨areaIndex (0,4,8),true,(26921/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(26921/250000)⟩, ⟨areaIndex (4,7,9),true,(71323/500000)⟩, ⟨areaIndex (2,4,7),true,(105539/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(184001/1000000)⟩, ⟨areaIndex (1,7,9),true,(48641/500000)⟩, ⟨areaIndex (1,3,7),true,(10299/62500)⟩,
   ⟨areaIndex (1,5,7),true,(103583/1000000)⟩, ⟨areaIndex (2,3,8),true,(35563/250000)⟩, ⟨areaIndex (1,3,9),true,(25713/250000)⟩,
   ⟨areaIndex (3,5,7),true,(307143/1000000)⟩, ⟨areaIndex (3,4,7),true,(282223/1000000)⟩, ⟨areaIndex (2,5,9),true,(153841/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 7,[21, 75, 15, 83, 8, 76, 60],⟨areaIndex (1,4,8),true,(12471/100000)⟩⟩, .regular ⟨.polynomial 8,[21, 76, 12, 84, 91, 77, 61],⟨areaIndex (2,4,8),true,(5137/40000)⟩⟩,
   .regular ⟨.polynomial 9,[87, 24, 15, 79, 22, 77, 43],⟨areaIndex (5,8,9),true,(18971/125000)⟩⟩, .regular ⟨.polynomial 37,[33, 117, 6],⟨areaIndex (0,1,3),true,(395349/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[117, 4, 87],⟨areaIndex (0,3,4),true,(73421/250000)⟩⟩, .regular ⟨.polynomial 39,[116, 112, 6],⟨areaIndex (0,4,9),true,(164323/500000)⟩⟩,
   .regular ⟨.polynomial 11,[102, 12, 44],⟨areaIndex (1,4,5),true,(313599/1000000)⟩⟩, .regular ⟨.polynomial 12,[13, 11, 81],⟨areaIndex (1,5,9),true,(58773/200000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 6, 91],⟨areaIndex (2,3,4),true,(363677/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 97, 47],⟨areaIndex (2,4,5),true,(63111/200000)⟩⟩,
   .regular ⟨.polynomial 15,[90, 87, 7],⟨areaIndex (3,5,9),true,(42221/125000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(636323/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(636323/1000000)⟩, ⟨areaIndex (3,5,9),true,(42221/125000)⟩, ⟨areaIndex (2,4,5),true,(63111/200000)⟩,
   ⟨areaIndex (2,3,4),true,(363677/1000000)⟩, ⟨areaIndex (1,5,9),true,(58773/200000)⟩, ⟨areaIndex (1,4,5),true,(313599/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(164323/500000)⟩, ⟨areaIndex (0,3,4),true,(73421/250000)⟩, ⟨areaIndex (0,1,3),true,(395349/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(18971/125000)⟩, ⟨areaIndex (2,4,8),true,(5137/40000)⟩, ⟨areaIndex (1,4,8),true,(12471/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(136889/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[85, 109, 124, 43, 31, 21, 95],⟨areaIndex (3,7,9),true,(42003/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[86, 110, 125, 44, 31, 38, 89],⟨areaIndex (7,8,9),true,(12747/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[52, 48, 123, 45, 127, 8, 91],⟨areaIndex (4,5,7),true,(122451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[83, 25, 22, 19, 116, 106, 27],⟨areaIndex (2,7,9),true,(132893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[83, 1, 23, 113, 122, 8, 37],⟨areaIndex (2,3,7),true,(441/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[84, 2, 24, 114, 119, 16, 30],⟨areaIndex (2,7,8),true,(13189/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[6, 102, 17, 26, 121, 22, 115],⟨areaIndex (1,7,8),true,(55037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[63, 29, 108, 2, 143, 16, 141],⟨areaIndex (0,1,7),true,(124001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[64, 30, 109, 3, 64],⟨areaIndex (3,5,7),false,(1187/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[84, 96, 5, 110, 20, 98, 97],⟨areaIndex (4,7,8),true,(12121/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[84, 98, 100, 106, 42, 135, 132],⟨areaIndex (0,5,8),true,(14953/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(14953/100000)⟩, ⟨areaIndex (4,7,8),true,(12121/125000)⟩, ⟨areaIndex (3,5,7),false,(1187/2000)⟩,
   ⟨areaIndex (0,1,7),true,(124001/1000000)⟩, ⟨areaIndex (1,7,8),true,(55037/500000)⟩, ⟨areaIndex (2,7,8),true,(13189/100000)⟩,
   ⟨areaIndex (2,3,7),true,(441/2000)⟩, ⟨areaIndex (2,7,9),true,(132893/1000000)⟩, ⟨areaIndex (4,5,7),true,(122451/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(12747/100000)⟩, ⟨areaIndex (3,7,9),true,(42003/250000)⟩, ⟨areaIndex (2,3,4),false,(136889/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[85, 99, 101, 107, 45, 17, 16],⟨areaIndex (1,5,8),true,(175673/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[86, 100, 102, 108, 45, 15, 36],⟨areaIndex (2,5,8),true,(364463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[87, 101, 103, 109, 35, 10, 100],⟨areaIndex (5,7,8),true,(125643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 0, 105, 107, 48, 30],⟨areaIndex (1,3,8),true,(139003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[6, 1, 106, 108, 36, 20, 32],⟨areaIndex (1,8,9),true,(25853/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 2, 107, 109, 119, 40, 12],⟨areaIndex (2,8,9),true,(132891/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 108],⟨areaIndex (1,3,5),true,(177481/250000)⟩⟩, .regular ⟨.polynomial 19,[12, 109],⟨areaIndex (2,3,5),true,(36587/50000)⟩⟩,
   .regular ⟨.polynomial 20,[145, 8, 112],⟨areaIndex (0,3,5),true,(33553/100000)⟩⟩, .regular ⟨.polynomial 21,[147, 140, 19],⟨areaIndex (0,3,9),true,(88503/250000)⟩⟩,
   .regular ⟨.polynomial 22,[142, 141, 19],⟨areaIndex (0,8,9),true,(31347/100000)⟩⟩, .regular ⟨.polynomial 23,[7, 34, 118],⟨areaIndex (1,3,4),true,(356713/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(356713/1000000)⟩, ⟨areaIndex (0,8,9),true,(31347/100000)⟩, ⟨areaIndex (0,3,9),true,(88503/250000)⟩,
   ⟨areaIndex (0,3,5),true,(33553/100000)⟩, ⟨areaIndex (2,3,5),true,(36587/50000)⟩, ⟨areaIndex (1,3,5),true,(177481/250000)⟩,
   ⟨areaIndex (2,8,9),true,(132891/1000000)⟩, ⟨areaIndex (1,8,9),true,(25853/200000)⟩, ⟨areaIndex (1,3,8),true,(139003/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(125643/1000000)⟩, ⟨areaIndex (2,5,8),true,(364463/1000000)⟩, ⟨areaIndex (1,5,8),true,(175673/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[38, 124, 20],⟨areaIndex (2,4,5),true,(32099/100000)⟩⟩, .regular ⟨.polynomial 28,[125, 20, 111],⟨areaIndex (2,5,9),true,(318893/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[121, 116, 15],⟨areaIndex (3,4,7),true,(35371/125000)⟩⟩, .regular ⟨.polynomial 30,[119, 117, 12],⟨areaIndex (3,5,7),true,(311643/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[145, 29, 9, 130, 83],⟨areaIndex (1,3,9),true,(4297/40000)⟩⟩, .regular ⟨.polynomial 40,[10, 119, 44, 121, 19],⟨areaIndex (1,3,8),true,(5603/40000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 120, 24, 122, 20],⟨areaIndex (2,3,8),true,(149213/1000000)⟩⟩, .regular ⟨.polynomial 41,[164, 11, 10, 146, 110],⟨areaIndex (0,2,5),true,(100241/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[147, 4, 13, 132, 87],⟨areaIndex (1,5,7),true,(104747/1000000)⟩⟩, .regular ⟨.polynomial 33,[34, 147, 7, 48, 135, 0, 88],⟨areaIndex (1,7,9),true,(55033/500000)⟩⟩,
   .regular ⟨.polynomial 42,[41, 134, 7, 2, 160, 9, 89],⟨areaIndex (0,4,7),true,(94299/1000000)⟩⟩, .regular ⟨.polynomial 5,[11, 135, 8, 150, 143, 15, 35],⟨areaIndex (1,3,7),true,(50109/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(50109/250000)⟩, ⟨areaIndex (0,4,7),true,(94299/1000000)⟩, ⟨areaIndex (1,7,9),true,(55033/500000)⟩,
   ⟨areaIndex (1,5,7),true,(104747/1000000)⟩, ⟨areaIndex (0,2,5),true,(100241/1000000)⟩, ⟨areaIndex (2,3,8),true,(149213/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(5603/40000)⟩, ⟨areaIndex (1,3,9),true,(4297/40000)⟩, ⟨areaIndex (3,5,7),true,(311643/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(35371/125000)⟩, ⟨areaIndex (2,5,9),true,(318893/1000000)⟩, ⟨areaIndex (2,4,5),true,(32099/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 43,[123, 15, 13, 133, 42, 128, 108],⟨areaIndex (0,4,8),true,(111681/1000000)⟩⟩, .regular ⟨.polynomial 6,[154, 33, 17, 145, 152, 10, 116],⟨areaIndex (2,4,7),true,(21361/200000)⟩⟩,
   .regular ⟨.polynomial 35,[39, 0, 12, 11, 140, 34, 93],⟨areaIndex (4,7,9),true,(75909/500000)⟩⟩, .regular ⟨.polynomial 7,[20, 126, 43, 134, 10, 127, 111],⟨areaIndex (1,4,8),true,(6347/50000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 127, 14, 135, 142, 128, 112],⟨areaIndex (2,4,8),true,(130643/1000000)⟩⟩, .regular ⟨.polynomial 9,[138, 23, 16, 130, 21, 128, 40],⟨areaIndex (5,8,9),true,(80549/500000)⟩⟩,
   .regular ⟨.polynomial 37,[33, 168, 6],⟨areaIndex (0,1,3),true,(417437/1000000)⟩⟩, .regular ⟨.polynomial 38,[168, 6, 138],⟨areaIndex (0,3,4),true,(297681/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 163, 5],⟨areaIndex (0,4,9),true,(339117/1000000)⟩⟩, .regular ⟨.polynomial 11,[153, 12, 41],⟨areaIndex (1,4,5),true,(160099/500000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 12, 132],⟨areaIndex (1,5,9),true,(307813/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 6, 142],⟨areaIndex (2,3,4),true,(46607/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(46607/125000)⟩, ⟨areaIndex (1,5,9),true,(307813/1000000)⟩, ⟨areaIndex (1,4,5),true,(160099/500000)⟩,
   ⟨areaIndex (0,4,9),true,(339117/1000000)⟩, ⟨areaIndex (0,3,4),true,(297681/1000000)⟩, ⟨areaIndex (0,1,3),true,(417437/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(80549/500000)⟩, ⟨areaIndex (2,4,8),true,(130643/1000000)⟩, ⟨areaIndex (1,4,8),true,(6347/50000)⟩,
   ⟨areaIndex (4,7,9),true,(75909/500000)⟩, ⟨areaIndex (2,4,7),true,(21361/200000)⟩, ⟨areaIndex (0,4,8),true,(111681/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 14,[10, 148, 44],⟨areaIndex (2,4,5),true,(20141/62500)⟩⟩, .regular ⟨.polynomial 15,[141, 138, 7],⟨areaIndex (3,5,9),true,(173549/500000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(78393/125000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(42359/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[136, 160, 17, 43, 30, 23, 146],⟨areaIndex (3,7,9),true,(87667/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[137, 161, 18, 44, 30, 36, 140],⟨areaIndex (7,8,9),true,(129749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[103, 46, 174, 45, 178, 8, 142],⟨areaIndex (4,5,7),true,(30833/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[134, 27, 22, 19, 167, 157, 29],⟨areaIndex (2,7,9),true,(69363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[135, 148, 43, 26, 141, 139],⟨areaIndex (0,1,8),false,(173901/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[135, 2, 24, 165, 174, 9, 37],⟨areaIndex (2,3,7),true,(223501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[136, 3, 25, 166, 171, 17, 44],⟨areaIndex (2,7,8),true,(2124/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 154, 18, 28, 173, 23, 167],⟨areaIndex (1,7,8),true,(113709/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(113709/1000000)⟩, ⟨areaIndex (2,7,8),true,(2124/15625)⟩, ⟨areaIndex (2,3,7),true,(223501/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(173901/250000)⟩, ⟨areaIndex (2,7,9),true,(69363/500000)⟩, ⟨areaIndex (4,5,7),true,(30833/250000)⟩,
   ⟨areaIndex (7,8,9),true,(129749/1000000)⟩, ⟨areaIndex (3,7,9),true,(87667/500000)⟩, ⟨areaIndex (2,3,4),false,(42359/62500)⟩,
   ⟨areaIndex (2,4,5),false,(78393/125000)⟩, ⟨areaIndex (3,5,9),true,(173549/500000)⟩, ⟨areaIndex (2,4,5),true,(20141/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[115, 32, 160, 2, 195, 17, 193],⟨areaIndex (0,1,7),true,(63133/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[116, 33, 161, 3, 116],⟨areaIndex (3,5,7),false,(590499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[136, 148, 6, 162, 21, 150, 149],⟨areaIndex (4,7,8),true,(1519/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[136, 150, 152, 158, 42, 187, 184],⟨areaIndex (0,5,8),true,(6017/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[137, 151, 153, 159, 45, 18, 17],⟨areaIndex (1,5,8),true,(363357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[138, 152, 154, 160, 45, 16, 39],⟨areaIndex (2,5,8),true,(374667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[139, 153, 155, 161, 38, 11, 152],⟨areaIndex (5,7,8),true,(31591/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 0, 157, 159, 48, 31],⟨areaIndex (1,3,8),true,(8961/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[6, 1, 158, 160, 39, 21, 34],⟨areaIndex (1,8,9),true,(697/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 2, 159, 161, 171, 43, 13],⟨areaIndex (2,8,9),true,(67889/500000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 160],⟨areaIndex (1,3,5),true,(713559/1000000)⟩⟩, .regular ⟨.polynomial 19,[12, 161],⟨areaIndex (2,3,5),true,(367893/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(367893/500000)⟩, ⟨areaIndex (1,3,5),true,(713559/1000000)⟩, ⟨areaIndex (2,8,9),true,(67889/500000)⟩,
   ⟨areaIndex (1,8,9),true,(697/5000)⟩, ⟨areaIndex (1,3,8),true,(8961/62500)⟩, ⟨areaIndex (5,7,8),true,(31591/250000)⟩,
   ⟨areaIndex (2,5,8),true,(374667/1000000)⟩, ⟨areaIndex (1,5,8),true,(363357/1000000)⟩, ⟨areaIndex (0,5,8),true,(6017/40000)⟩,
   ⟨areaIndex (4,7,8),true,(1519/15625)⟩, ⟨areaIndex (3,5,7),false,(590499/1000000)⟩, ⟨areaIndex (0,1,7),true,(63133/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[197, 8, 164],⟨areaIndex (0,3,5),true,(13457/40000)⟩⟩, .regular ⟨.polynomial 21,[199, 192, 20],⟨areaIndex (0,3,9),true,(180667/500000)⟩⟩,
   .regular ⟨.polynomial 22,[194, 193, 20],⟨areaIndex (0,8,9),true,(315749/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 35, 170],⟨areaIndex (1,3,4),true,(90829/250000)⟩⟩,
   .regular ⟨.polynomial 26,[38, 176, 21],⟨areaIndex (2,4,5),true,(323137/1000000)⟩⟩, .regular ⟨.polynomial 28,[177, 21, 163],⟨areaIndex (2,5,9),true,(162363/500000)⟩⟩,
   .regular ⟨.polynomial 29,[173, 168, 15],⟨areaIndex (3,4,7),true,(17701/62500)⟩⟩, .regular ⟨.polynomial 30,[171, 169, 12],⟨areaIndex (3,5,7),true,(78091/250000)⟩⟩,
   .regular ⟨.polynomial 1,[197, 30, 9, 182, 135],⟨areaIndex (1,3,9),true,(21751/200000)⟩⟩, .regular ⟨.polynomial 40,[10, 171, 45, 173, 19],⟨areaIndex (1,3,8),true,(35987/250000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 172, 24, 174, 20],⟨areaIndex (2,3,8),true,(151081/1000000)⟩⟩, .regular ⟨.polynomial 41,[216, 11, 10, 198, 162],⟨areaIndex (0,2,5),true,(20141/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(20141/200000)⟩, ⟨areaIndex (2,3,8),true,(151081/1000000)⟩, ⟨areaIndex (1,3,8),true,(35987/250000)⟩,
   ⟨areaIndex (1,3,9),true,(21751/200000)⟩, ⟨areaIndex (3,5,7),true,(78091/250000)⟩, ⟨areaIndex (3,4,7),true,(17701/62500)⟩,
   ⟨areaIndex (2,5,9),true,(162363/500000)⟩, ⟨areaIndex (2,4,5),true,(323137/1000000)⟩, ⟨areaIndex (1,3,4),true,(90829/250000)⟩,
   ⟨areaIndex (0,8,9),true,(315749/1000000)⟩, ⟨areaIndex (0,3,9),true,(180667/500000)⟩, ⟨areaIndex (0,3,5),true,(13457/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 2,[199, 4, 13, 184, 139],⟨areaIndex (1,5,7),true,(105193/1000000)⟩⟩, .regular ⟨.polynomial 33,[35, 199, 7, 49, 187, 0, 140],⟨areaIndex (1,7,9),true,(14767/125000)⟩⟩,
   .regular ⟨.polynomial 42,[42, 186, 7, 2, 212, 9, 141],⟨areaIndex (0,4,7),true,(95101/1000000)⟩⟩, .regular ⟨.polynomial 5,[11, 187, 8, 202, 195, 15, 36],⟨areaIndex (1,3,7),true,(40997/200000)⟩⟩,
   .regular ⟨.polynomial 43,[175, 15, 13, 185, 43, 180, 160],⟨areaIndex (0,4,8),true,(2831/25000)⟩⟩, .regular ⟨.polynomial 6,[206, 34, 17, 197, 204, 10, 168],⟨areaIndex (2,4,7),true,(107291/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[40, 0, 12, 11, 192, 35, 145],⟨areaIndex (4,7,9),true,(77551/500000)⟩⟩, .regular ⟨.polynomial 7,[20, 178, 44, 186, 10, 179, 163],⟨areaIndex (1,4,8),true,(1291/10000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 179, 14, 187, 194, 180, 164],⟨areaIndex (2,4,8),true,(32943/250000)⟩⟩, .regular ⟨.polynomial 9,[190, 23, 16, 182, 21, 180, 41],⟨areaIndex (5,8,9),true,(5123/31250)⟩⟩,
   .regular ⟨.polynomial 37,[33, 220, 6],⟨areaIndex (0,1,3),true,(424251/1000000)⟩⟩, .regular ⟨.polynomial 38,[220, 6, 190],⟨areaIndex (0,3,4),true,(7481/25000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(7481/25000)⟩, ⟨areaIndex (0,1,3),true,(424251/1000000)⟩, ⟨areaIndex (5,8,9),true,(5123/31250)⟩,
   ⟨areaIndex (2,4,8),true,(32943/250000)⟩, ⟨areaIndex (1,4,8),true,(1291/10000)⟩, ⟨areaIndex (4,7,9),true,(77551/500000)⟩,
   ⟨areaIndex (2,4,7),true,(107291/1000000)⟩, ⟨areaIndex (0,4,8),true,(2831/25000)⟩, ⟨areaIndex (1,3,7),true,(40997/200000)⟩,
   ⟨areaIndex (0,4,7),true,(95101/1000000)⟩, ⟨areaIndex (1,7,9),true,(14767/125000)⟩, ⟨areaIndex (1,5,7),true,(105193/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[9, 215, 5],⟨areaIndex (0,4,9),true,(343203/1000000)⟩⟩, .regular ⟨.polynomial 11,[205, 12, 42],⟨areaIndex (1,4,5),true,(12861/40000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 12, 184],⟨areaIndex (1,5,9),true,(316329/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 6, 194],⟨areaIndex (2,3,4),true,(375853/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 200, 45],⟨areaIndex (2,4,5),true,(323623/1000000)⟩⟩, .regular ⟨.polynomial 15,[193, 190, 7],⟨areaIndex (3,5,9),true,(21871/62500)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(624147/1000000)⟩⟩, .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(676377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[188, 212, 17, 43, 30, 23, 198],⟨areaIndex (3,7,9),true,(177859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[189, 213, 18, 44, 30, 36, 192],⟨areaIndex (7,8,9),true,(329/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[49, 46, 226, 45, 230, 8, 194],⟨areaIndex (4,5,7),true,(123553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[186, 27, 22, 19, 219, 209, 29],⟨areaIndex (2,7,9),true,(140971/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(140971/1000000)⟩, ⟨areaIndex (4,5,7),true,(123553/1000000)⟩, ⟨areaIndex (7,8,9),true,(329/2500)⟩,
   ⟨areaIndex (3,7,9),true,(177859/1000000)⟩, ⟨areaIndex (2,3,4),false,(676377/1000000)⟩, ⟨areaIndex (2,4,5),false,(624147/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(21871/62500)⟩, ⟨areaIndex (2,4,5),true,(323623/1000000)⟩, ⟨areaIndex (2,3,4),true,(375853/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(316329/1000000)⟩, ⟨areaIndex (1,4,5),true,(12861/40000)⟩, ⟨areaIndex (0,4,9),true,(343203/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[187, 200, 43, 26, 193, 191],⟨areaIndex (0,1,8),false,(173613/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[187, 2, 24, 217, 226, 9, 37],⟨areaIndex (2,3,7),true,(112351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[188, 3, 25, 218, 223, 17, 44],⟨areaIndex (2,7,8),true,(34383/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 206, 18, 28, 225, 23, 219],⟨areaIndex (1,7,8),true,(1794/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[167, 32, 212, 2, 247, 17, 245],⟨areaIndex (0,1,7),true,(25393/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[168, 33, 213, 3, 168],⟨areaIndex (3,5,7),false,(294649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[188, 200, 6, 214, 21, 202, 201],⟨areaIndex (4,7,8),true,(97343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[188, 202, 204, 210, 42, 239, 236],⟨areaIndex (0,5,8),true,(30109/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[189, 203, 205, 211, 45, 18, 17],⟨areaIndex (1,5,8),true,(23141/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[190, 204, 206, 212, 45, 16, 39],⟨areaIndex (2,5,8),true,(379003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[191, 205, 207, 213, 38, 11, 204],⟨areaIndex (5,7,8),true,(12649/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 0, 209, 211, 48, 31],⟨areaIndex (1,3,8),true,(144959/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(144959/1000000)⟩, ⟨areaIndex (5,7,8),true,(12649/100000)⟩, ⟨areaIndex (2,5,8),true,(379003/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(23141/62500)⟩, ⟨areaIndex (0,5,8),true,(30109/200000)⟩, ⟨areaIndex (4,7,8),true,(97343/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(294649/500000)⟩, ⟨areaIndex (0,1,7),true,(25393/200000)⟩, ⟨areaIndex (1,7,8),true,(1794/15625)⟩,
   ⟨areaIndex (2,7,8),true,(34383/250000)⟩, ⟨areaIndex (2,3,7),true,(112351/500000)⟩, ⟨areaIndex (0,1,8),false,(173613/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[6, 1, 210, 212, 39, 21, 34],⟨areaIndex (1,8,9),true,(142993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 2, 211, 213, 223, 43, 13],⟨areaIndex (2,8,9),true,(6857/50000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 212],⟨areaIndex (1,3,5),true,(357333/500000)⟩⟩, .regular ⟨.polynomial 19,[12, 213],⟨areaIndex (2,3,5),true,(368691/500000)⟩⟩,
   .regular ⟨.polynomial 20,[249, 8, 216],⟨areaIndex (0,3,5),true,(67309/200000)⟩⟩, .regular ⟨.polynomial 21,[251, 244, 20],⟨areaIndex (0,3,9),true,(363859/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[246, 245, 20],⟨areaIndex (0,8,9),true,(397/1250)⟩⟩, .regular ⟨.polynomial 23,[7, 35, 222],⟨areaIndex (1,3,4),true,(367059/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[38, 228, 21],⟨areaIndex (2,4,5),true,(80961/250000)⟩⟩, .regular ⟨.polynomial 28,[229, 21, 215],⟨areaIndex (2,5,9),true,(326971/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[225, 220, 15],⟨areaIndex (3,4,7),true,(283343/1000000)⟩⟩, .regular ⟨.polynomial 30,[223, 221, 12],⟨areaIndex (3,5,7),true,(31249/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(31249/100000)⟩, ⟨areaIndex (3,4,7),true,(283343/1000000)⟩, ⟨areaIndex (2,5,9),true,(326971/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(80961/250000)⟩, ⟨areaIndex (1,3,4),true,(367059/1000000)⟩, ⟨areaIndex (0,8,9),true,(397/1250)⟩,
   ⟨areaIndex (0,3,9),true,(363859/1000000)⟩, ⟨areaIndex (0,3,5),true,(67309/200000)⟩, ⟨areaIndex (2,3,5),true,(368691/500000)⟩,
   ⟨areaIndex (1,3,5),true,(357333/500000)⟩, ⟨areaIndex (2,8,9),true,(6857/50000)⟩, ⟨areaIndex (1,8,9),true,(142993/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 44,[247, 234, 244, 8, 206],⟨areaIndex (1,2,3),true,(11627/125000)⟩⟩, .regular ⟨.polynomial 1,[0, 31, 10, 235, 188],⟨areaIndex (1,3,9),true,(54583/500000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 224, 46, 226, 20],⟨areaIndex (1,3,8),true,(72567/500000)⟩⟩, .regular ⟨.polynomial 31,[11, 225, 25, 227, 21],⟨areaIndex (2,3,8),true,(151831/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[269, 12, 11, 251, 215],⟨areaIndex (0,2,5),true,(50433/500000)⟩⟩, .regular ⟨.polynomial 45,[0, 229, 12, 19, 192],⟨areaIndex (0,5,8),true,(37743/250000)⟩⟩,
   .regular ⟨.polynomial 2,[253, 6, 15, 238, 193],⟨areaIndex (1,5,7),true,(2633/25000)⟩⟩, .regular ⟨.polynomial 33,[37, 253, 9, 51, 241, 0, 194],⟨areaIndex (1,7,9),true,(1884/15625)⟩⟩,
   .regular ⟨.polynomial 42,[44, 240, 9, 3, 266, 11, 195],⟨areaIndex (0,4,7),true,(47699/500000)⟩⟩, .regular ⟨.polynomial 5,[13, 241, 10, 256, 249, 17, 38],⟨areaIndex (1,3,7),true,(3231/15625)⟩⟩,
   .regular ⟨.polynomial 43,[229, 17, 15, 239, 45, 234, 214],⟨areaIndex (0,4,8),true,(28483/250000)⟩⟩, .regular ⟨.polynomial 6,[10, 36, 19, 251, 258, 12, 222],⟨areaIndex (2,4,7),true,(26869/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(26869/250000)⟩, ⟨areaIndex (0,4,8),true,(28483/250000)⟩, ⟨areaIndex (1,3,7),true,(3231/15625)⟩,
   ⟨areaIndex (0,4,7),true,(47699/500000)⟩, ⟨areaIndex (1,7,9),true,(1884/15625)⟩, ⟨areaIndex (1,5,7),true,(2633/25000)⟩,
   ⟨areaIndex (0,5,8),true,(37743/250000)⟩, ⟨areaIndex (0,2,5),true,(50433/500000)⟩, ⟨areaIndex (2,3,8),true,(151831/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(72567/500000)⟩, ⟨areaIndex (1,3,9),true,(54583/500000)⟩, ⟨areaIndex (1,2,3),true,(11627/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[42, 0, 14, 13, 246, 37, 199],⟨areaIndex (4,7,9),true,(156279/1000000)⟩⟩, .regular ⟨.polynomial 7,[22, 232, 46, 240, 11, 233, 217],⟨areaIndex (1,4,8),true,(65123/500000)⟩⟩,
   .regular ⟨.polynomial 8,[22, 233, 16, 241, 248, 234, 218],⟨areaIndex (2,4,8),true,(13221/100000)⟩⟩, .regular ⟨.polynomial 9,[244, 25, 18, 236, 23, 234, 43],⟨areaIndex (5,8,9),true,(41193/250000)⟩⟩,
   .regular ⟨.polynomial 37,[35, 274, 6],⟨areaIndex (0,1,3),true,(426749/1000000)⟩⟩, .regular ⟨.polynomial 38,[274, 6, 244],⟨areaIndex (0,3,4),true,(74983/250000)⟩⟩,
   .regular ⟨.polynomial 46,[275, 12, 242],⟨areaIndex (0,3,5),true,(84243/250000)⟩⟩, .regular ⟨.polynomial 39,[10, 270, 6],⟨areaIndex (0,4,9),true,(344677/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[260, 13, 45],⟨areaIndex (1,4,5),true,(321873/1000000)⟩⟩, .regular ⟨.polynomial 12,[14, 13, 239],⟨areaIndex (1,5,9),true,(19931/62500)⟩⟩,
   .regular ⟨.polynomial 13,[18, 7, 249],⟨areaIndex (2,3,4),true,(377041/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 255, 48],⟨areaIndex (2,4,5),true,(324029/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(324029/1000000)⟩, ⟨areaIndex (2,3,4),true,(377041/1000000)⟩, ⟨areaIndex (1,5,9),true,(19931/62500)⟩,
   ⟨areaIndex (1,4,5),true,(321873/1000000)⟩, ⟨areaIndex (0,4,9),true,(344677/1000000)⟩, ⟨areaIndex (0,3,5),true,(84243/250000)⟩,
   ⟨areaIndex (0,3,4),true,(74983/250000)⟩, ⟨areaIndex (0,1,3),true,(426749/1000000)⟩, ⟨areaIndex (5,8,9),true,(41193/250000)⟩,
   ⟨areaIndex (2,4,8),true,(13221/100000)⟩, ⟨areaIndex (1,4,8),true,(65123/500000)⟩, ⟨areaIndex (4,7,9),true,(156279/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 15,[248, 245, 8],⟨areaIndex (3,5,9),true,(87693/250000)⟩⟩, .regular ⟨.polynomial 47,[24],⟨areaIndex (1,2,5),true,(11627/125000)⟩⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,5),false,(622959/1000000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,4),false,(675971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[244, 268, 19, 47, 34, 26, 254],⟨areaIndex (3,7,9),true,(7147/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[245, 269, 20, 48, 34, 40, 248],⟨areaIndex (7,8,9),true,(33103/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[53, 50, 282, 49, 286, 9, 250],⟨areaIndex (4,5,7),true,(2473/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[244, 255, 25, 288, 298, 30, 5],⟨areaIndex (1,2,8),true,(23251/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[244, 3, 283, 290, 299, 31, 276],⟨areaIndex (1,2,7),true,(93001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[244, 33, 26, 23, 277, 267, 35],⟨areaIndex (2,7,9),true,(141861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[245, 258, 49, 31, 251, 249],⟨areaIndex (0,1,8),false,(694099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[245, 4, 28, 275, 34, 12, 43],⟨areaIndex (2,3,7),true,(14073/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(14073/62500)⟩, ⟨areaIndex (0,1,8),false,(694099/1000000)⟩, ⟨areaIndex (2,7,9),true,(141861/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(93001/1000000)⟩, ⟨areaIndex (1,2,8),true,(23251/250000)⟩, ⟨areaIndex (4,5,7),true,(2473/20000)⟩,
   ⟨areaIndex (7,8,9),true,(33103/250000)⟩, ⟨areaIndex (3,7,9),true,(7147/40000)⟩, ⟨areaIndex (2,3,4),false,(675971/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(622959/1000000)⟩, ⟨areaIndex (1,2,5),true,(11627/125000)⟩, ⟨areaIndex (3,5,9),true,(87693/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[246, 5, 29, 276, 4, 21, 50],⟨areaIndex (2,7,8),true,(138203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 264, 22, 33, 4, 27, 277],⟨areaIndex (1,7,8),true,(57627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[225, 38, 270, 2, 305, 21, 303],⟨areaIndex (0,1,7),true,(127221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[226, 39, 271, 3, 13, 48],⟨areaIndex (1,5,7),true,(4213/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[227, 40, 272, 4, 227],⟨areaIndex (3,5,7),false,(18401/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[228, 265, 55, 37, 36, 22],⟨areaIndex (0,5,8),true,(3023/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[248, 260, 8, 274, 27, 262, 261],⟨areaIndex (4,7,8),true,(6087/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[248, 262, 264, 270, 52, 22, 21],⟨areaIndex (1,5,8),true,(37233/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[249, 263, 265, 271, 52, 20, 46],⟨areaIndex (2,5,8),true,(189907/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[250, 264, 266, 272, 45, 14, 263],⟨areaIndex (5,7,8),true,(3163/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[5, 0, 268, 270, 55, 36],⟨areaIndex (1,3,8),true,(145533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[6, 1, 269, 271, 45, 25, 39],⟨areaIndex (1,8,9),true,(36023/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(36023/250000)⟩, ⟨areaIndex (1,3,8),true,(145533/1000000)⟩, ⟨areaIndex (5,7,8),true,(3163/25000)⟩,
   ⟨areaIndex (2,5,8),true,(189907/500000)⟩, ⟨areaIndex (1,5,8),true,(37233/100000)⟩, ⟨areaIndex (4,7,8),true,(6087/62500)⟩,
   ⟨areaIndex (0,5,8),true,(3023/20000)⟩, ⟨areaIndex (3,5,7),false,(18401/31250)⟩, ⟨areaIndex (1,5,7),true,(4213/40000)⟩,
   ⟨areaIndex (0,1,7),true,(127221/1000000)⟩, ⟨areaIndex (1,7,8),true,(57627/500000)⟩, ⟨areaIndex (2,7,8),true,(138203/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 2, 270, 272, 282, 50, 14],⟨areaIndex (2,8,9),true,(13767/100000)⟩⟩, .regular ⟨.polynomial 18,[11, 271],⟨areaIndex (1,3,5),true,(22347/31250)⟩⟩,
   .regular ⟨.polynomial 19,[13, 272],⟨areaIndex (2,3,5),true,(738053/1000000)⟩⟩, .regular ⟨.polynomial 20,[308, 9, 275],⟨areaIndex (0,3,5),true,(6743/20000)⟩⟩,
   .regular ⟨.polynomial 21,[310, 303, 23],⟨areaIndex (0,3,9),true,(14587/40000)⟩⟩, .regular ⟨.polynomial 22,[305, 304, 23],⟨areaIndex (0,8,9),true,(79603/250000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 40, 281],⟨areaIndex (1,3,4),true,(368779/1000000)⟩⟩, .regular ⟨.polynomial 24,[15, 47, 273],⟨areaIndex (1,5,9),true,(318901/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[44, 288, 25],⟨areaIndex (2,4,5),true,(162063/500000)⟩⟩, .regular ⟨.polynomial 28,[289, 23, 275],⟨areaIndex (2,5,9),true,(327861/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[285, 280, 15],⟨areaIndex (3,4,7),true,(4428/15625)⟩⟩, .regular ⟨.polynomial 30,[283, 281, 13],⟨areaIndex (3,5,7),true,(7813/25000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(7813/25000)⟩, ⟨areaIndex (3,4,7),true,(4428/15625)⟩, ⟨areaIndex (2,5,9),true,(327861/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(162063/500000)⟩, ⟨areaIndex (1,5,9),true,(318901/1000000)⟩, ⟨areaIndex (1,3,4),true,(368779/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(79603/250000)⟩, ⟨areaIndex (0,3,9),true,(14587/40000)⟩, ⟨areaIndex (0,3,5),true,(6743/20000)⟩,
   ⟨areaIndex (2,3,5),true,(738053/1000000)⟩, ⟨areaIndex (1,3,5),true,(22347/31250)⟩, ⟨areaIndex (2,8,9),true,(13767/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 44,[34, 294, 304, 9, 266],⟨areaIndex (1,2,3),true,(93093/1000000)⟩⟩, .regular ⟨.polynomial 1,[0, 36, 11, 295, 248],⟨areaIndex (1,3,9),true,(54663/500000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 284, 52, 286, 21],⟨areaIndex (1,3,8),true,(72801/500000)⟩⟩, .regular ⟨.polynomial 31,[12, 285, 27, 287, 22],⟨areaIndex (2,3,8),true,(15213/100000)⟩⟩,
   .regular ⟨.polynomial 41,[329, 13, 12, 38, 275],⟨areaIndex (0,2,5),true,(100991/1000000)⟩⟩, .regular ⟨.polynomial 45,[0, 289, 13, 20, 252],⟨areaIndex (0,5,8),true,(151539/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 6, 16, 298, 253],⟨areaIndex (1,5,7),true,(105373/1000000)⟩⟩, .regular ⟨.polynomial 33,[42, 34, 9, 57, 301, 0, 254],⟨areaIndex (1,7,9),true,(121519/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[50, 300, 9, 3, 326, 11, 255],⟨areaIndex (0,4,7),true,(47771/500000)⟩⟩, .regular ⟨.polynomial 5,[14, 301, 10, 43, 309, 18, 42],⟨areaIndex (1,3,7),true,(4151/20000)⟩⟩,
   .regular ⟨.polynomial 43,[289, 18, 16, 299, 50, 294, 274],⟨areaIndex (0,4,8),true,(57131/500000)⟩⟩, .regular ⟨.polynomial 6,[10, 40, 20, 311, 45, 12, 282],⟨areaIndex (2,4,7),true,(107567/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(107567/1000000)⟩, ⟨areaIndex (0,4,8),true,(57131/500000)⟩, ⟨areaIndex (1,3,7),true,(4151/20000)⟩,
   ⟨areaIndex (0,4,7),true,(47771/500000)⟩, ⟨areaIndex (1,7,9),true,(121519/1000000)⟩, ⟨areaIndex (1,5,7),true,(105373/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(151539/1000000)⟩, ⟨areaIndex (0,2,5),true,(100991/1000000)⟩, ⟨areaIndex (2,3,8),true,(15213/100000)⟩,
   ⟨areaIndex (1,3,8),true,(72801/500000)⟩, ⟨areaIndex (1,3,9),true,(54663/500000)⟩, ⟨areaIndex (1,2,3),true,(93093/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 35,[47, 0, 14, 13, 306, 41, 259],⟨areaIndex (4,7,9),true,(78359/500000)⟩⟩, .regular ⟨.polynomial 7,[23, 292, 17, 300, 11, 293, 277],⟨areaIndex (1,4,8),true,(130609/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[23, 293, 16, 301, 308, 294, 278],⟨areaIndex (2,4,8),true,(132389/1000000)⟩⟩, .regular ⟨.polynomial 9,[304, 26, 18, 296, 24, 294, 47],⟨areaIndex (5,8,9),true,(6603/40000)⟩⟩,
   .regular ⟨.polynomial 37,[37, 334, 6],⟨areaIndex (0,1,3),true,(427771/1000000)⟩⟩, .regular ⟨.polynomial 38,[334, 6, 304],⟨areaIndex (0,3,4),true,(150131/500000)⟩⟩,
   .regular ⟨.polynomial 46,[335, 12, 302],⟨areaIndex (0,3,5),true,(337539/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 330, 6],⟨areaIndex (0,4,9),true,(17263/50000)⟩⟩,
   .regular ⟨.polynomial 11,[320, 13, 49],⟨areaIndex (1,4,5),true,(322023/1000000)⟩⟩, .regular ⟨.polynomial 12,[14, 13, 299],⟨areaIndex (1,5,9),true,(79973/250000)⟩⟩,
   .regular ⟨.polynomial 13,[18, 7, 309],⟨areaIndex (2,3,4),true,(377519/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 315, 52],⟨areaIndex (2,4,5),true,(324217/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(324217/1000000)⟩, ⟨areaIndex (2,3,4),true,(377519/1000000)⟩, ⟨areaIndex (1,5,9),true,(79973/250000)⟩,
   ⟨areaIndex (1,4,5),true,(322023/1000000)⟩, ⟨areaIndex (0,4,9),true,(17263/50000)⟩, ⟨areaIndex (0,3,5),true,(337539/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(150131/500000)⟩, ⟨areaIndex (0,1,3),true,(427771/1000000)⟩, ⟨areaIndex (5,8,9),true,(6603/40000)⟩,
   ⟨areaIndex (2,4,8),true,(132389/1000000)⟩, ⟨areaIndex (1,4,8),true,(130609/1000000)⟩, ⟨areaIndex (4,7,9),true,(78359/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 15,[308, 305, 8],⟨areaIndex (3,5,9),true,(14043/40000)⟩⟩, .regular ⟨.polynomial 47,[24],⟨areaIndex (1,2,5),true,(93093/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,5),false,(622481/1000000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,4),false,(675783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[304, 328, 19, 49, 35, 26, 314],⟨areaIndex (3,7,9),true,(44741/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[305, 329, 20, 50, 35, 41, 308],⟨areaIndex (7,8,9),true,(132701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[55, 52, 342, 51, 346, 9, 310],⟨areaIndex (4,5,7),true,(61843/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[304, 315, 25, 348, 358, 30, 5],⟨areaIndex (1,2,8),true,(3721/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[304, 3, 343, 350, 359, 31, 336],⟨areaIndex (1,2,7),true,(9301/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[304, 33, 26, 23, 337, 327, 35],⟨areaIndex (2,7,9),true,(142229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[305, 318, 50, 31, 311, 309],⟨areaIndex (0,1,8),false,(17349/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[305, 4, 28, 335, 34, 12, 44],⟨areaIndex (2,3,7),true,(225411/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(225411/1000000)⟩, ⟨areaIndex (0,1,8),false,(17349/25000)⟩, ⟨areaIndex (2,7,9),true,(142229/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(9301/100000)⟩, ⟨areaIndex (1,2,8),true,(3721/40000)⟩, ⟨areaIndex (4,5,7),true,(61843/500000)⟩,
   ⟨areaIndex (7,8,9),true,(132701/1000000)⟩, ⟨areaIndex (3,7,9),true,(44741/250000)⟩, ⟨areaIndex (2,3,4),false,(675783/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(622481/1000000)⟩, ⟨areaIndex (1,2,5),true,(93093/1000000)⟩, ⟨areaIndex (3,5,9),true,(14043/40000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[306, 5, 29, 336, 4, 21, 51],⟨areaIndex (2,7,8),true,(138359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[9, 324, 22, 33, 4, 27, 337],⟨areaIndex (1,7,8),true,(57721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[285, 38, 330, 2, 365, 21, 363],⟨areaIndex (0,1,7),true,(63663/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[286, 39, 331, 3, 13, 49],⟨areaIndex (1,5,7),true,(527/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[287, 40, 332, 4, 287],⟨areaIndex (3,5,7),false,(588589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[288, 325, 56, 37, 36, 22],⟨areaIndex (0,5,8),true,(75851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[308, 320, 8, 334, 27, 322, 321],⟨areaIndex (4,7,8),true,(24353/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[308, 322, 324, 330, 53, 22, 21],⟨areaIndex (1,5,8),true,(186569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[309, 323, 325, 331, 53, 20, 46],⟨areaIndex (2,5,8),true,(380161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[310, 324, 326, 332, 45, 14, 323],⟨areaIndex (5,7,8),true,(126529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 0, 328, 330, 45, 20, 13],⟨areaIndex (1,2,8),true,(1163/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[6, 1, 329, 331, 57, 37],⟨areaIndex (1,3,8),true,(145783/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(145783/1000000)⟩, ⟨areaIndex (1,2,8),true,(1163/12500)⟩, ⟨areaIndex (5,7,8),true,(126529/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(380161/1000000)⟩, ⟨areaIndex (1,5,8),true,(186569/500000)⟩, ⟨areaIndex (4,7,8),true,(24353/250000)⟩,
   ⟨areaIndex (0,5,8),true,(75851/500000)⟩, ⟨areaIndex (3,5,7),false,(588589/1000000)⟩, ⟨areaIndex (1,5,7),true,(527/5000)⟩,
   ⟨areaIndex (0,1,7),true,(63663/500000)⟩, ⟨areaIndex (1,7,8),true,(57721/500000)⟩, ⟨areaIndex (2,7,8),true,(138359/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[7, 2, 330, 332, 46, 26, 40],⟨areaIndex (1,8,9),true,(144523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[8, 3, 331, 333, 343, 51, 15],⟨areaIndex (2,8,9),true,(137887/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 332],⟨areaIndex (1,3,5),true,(178823/250000)⟩⟩, .regular ⟨.polynomial 19,[14, 333],⟨areaIndex (2,3,5),true,(738209/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[369, 10, 336],⟨areaIndex (0,3,5),true,(168851/500000)⟩⟩, .regular ⟨.polynomial 21,[371, 364, 24],⟨areaIndex (0,3,9),true,(91241/250000)⟩⟩,
   .regular ⟨.polynomial 22,[366, 365, 24],⟨areaIndex (0,8,9),true,(318701/1000000)⟩⟩, .regular ⟨.polynomial 23,[7, 41, 342],⟨areaIndex (1,3,4),true,(23087/62500)⟩⟩,
   .regular ⟨.polynomial 24,[16, 48, 334],⟨areaIndex (1,5,9),true,(319919/1000000)⟩⟩, .regular ⟨.polynomial 26,[45, 349, 26],⟨areaIndex (2,4,5),true,(324253/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[350, 24, 336],⟨areaIndex (2,5,9),true,(328229/1000000)⟩⟩, .regular ⟨.polynomial 29,[346, 341, 16],⟨areaIndex (3,4,7),true,(70853/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(70853/250000)⟩, ⟨areaIndex (2,5,9),true,(328229/1000000)⟩, ⟨areaIndex (2,4,5),true,(324253/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(319919/1000000)⟩, ⟨areaIndex (1,3,4),true,(23087/62500)⟩, ⟨areaIndex (0,8,9),true,(318701/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(91241/250000)⟩, ⟨areaIndex (0,3,5),true,(168851/500000)⟩, ⟨areaIndex (2,3,5),true,(738209/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(178823/250000)⟩, ⟨areaIndex (2,8,9),true,(137887/1000000)⟩, ⟨areaIndex (1,8,9),true,(144523/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 30,[344, 342, 14],⟨areaIndex (3,5,7),true,(312529/1000000)⟩⟩, .regular ⟨.polynomial 44,[35, 355, 365, 9, 327],⟨areaIndex (1,2,3),true,(93119/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 37, 11, 356, 309],⟨areaIndex (1,3,9),true,(54693/500000)⟩⟩, .regular ⟨.polynomial 40,[12, 345, 53, 347, 22],⟨areaIndex (1,3,8),true,(145813/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 346, 28, 348, 23],⟨areaIndex (2,3,8),true,(2379/15625)⟩⟩, .regular ⟨.polynomial 41,[390, 13, 12, 39, 336],⟨areaIndex (0,2,5),true,(25271/250000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 350, 13, 21, 313],⟨areaIndex (0,5,8),true,(151909/1000000)⟩⟩, .regular ⟨.polynomial 2,[41, 6, 16, 359, 314],⟨areaIndex (1,5,7),true,(5271/50000)⟩⟩,
   .regular ⟨.polynomial 33,[43, 35, 9, 58, 362, 0, 315],⟨areaIndex (1,7,9),true,(381/3125)⟩⟩, .regular ⟨.polynomial 42,[51, 361, 9, 3, 387, 11, 316],⟨areaIndex (0,4,7),true,(95621/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[14, 362, 10, 44, 370, 18, 43],⟨areaIndex (1,3,7),true,(103931/500000)⟩⟩, .regular ⟨.polynomial 43,[350, 18, 16, 360, 51, 355, 335],⟨areaIndex (0,4,8),true,(4577/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(4577/40000)⟩, ⟨areaIndex (1,3,7),true,(103931/500000)⟩, ⟨areaIndex (0,4,7),true,(95621/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(381/3125)⟩, ⟨areaIndex (1,5,7),true,(5271/50000)⟩, ⟨areaIndex (0,5,8),true,(151909/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(25271/250000)⟩, ⟨areaIndex (2,3,8),true,(2379/15625)⟩, ⟨areaIndex (1,3,8),true,(145813/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(54693/500000)⟩, ⟨areaIndex (1,2,3),true,(93119/1000000)⟩, ⟨areaIndex (3,5,7),true,(312529/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 6,[10, 41, 20, 372, 46, 12, 343],⟨areaIndex (2,4,7),true,(26903/250000)⟩⟩, .regular ⟨.polynomial 35,[48, 0, 14, 13, 367, 42, 320],⟨areaIndex (4,7,9),true,(78449/500000)⟩⟩,
   .regular ⟨.polynomial 7,[23, 353, 17, 361, 11, 354, 338],⟨areaIndex (1,4,8),true,(130753/1000000)⟩⟩, .regular ⟨.polynomial 8,[23, 354, 16, 362, 369, 355, 339],⟨areaIndex (2,4,8),true,(132449/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[365, 26, 18, 357, 24, 355, 48],⟨areaIndex (5,8,9),true,(165189/1000000)⟩⟩, .regular ⟨.polynomial 37,[38, 395, 6],⟨areaIndex (0,1,3),true,(107047/250000)⟩⟩,
   .regular ⟨.polynomial 38,[395, 6, 365],⟨areaIndex (0,3,4),true,(12017/40000)⟩⟩, .regular ⟨.polynomial 46,[396, 12, 363],⟨areaIndex (0,3,5),true,(337909/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 391, 6],⟨areaIndex (0,4,9),true,(345519/1000000)⟩⟩, .regular ⟨.polynomial 11,[381, 13, 50],⟨areaIndex (1,4,5),true,(161053/500000)⟩⟩,
   .regular ⟨.polynomial 12,[14, 13, 360],⟨areaIndex (1,5,9),true,(16017/50000)⟩⟩, .regular ⟨.polynomial 13,[18, 7, 370],⟨areaIndex (2,3,4),true,(75541/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(75541/200000)⟩, ⟨areaIndex (1,5,9),true,(16017/50000)⟩, ⟨areaIndex (1,4,5),true,(161053/500000)⟩,
   ⟨areaIndex (0,4,9),true,(345519/1000000)⟩, ⟨areaIndex (0,3,5),true,(337909/1000000)⟩, ⟨areaIndex (0,3,4),true,(12017/40000)⟩,
   ⟨areaIndex (0,1,3),true,(107047/250000)⟩, ⟨areaIndex (5,8,9),true,(165189/1000000)⟩, ⟨areaIndex (2,4,8),true,(132449/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(130753/1000000)⟩, ⟨areaIndex (4,7,9),true,(78449/500000)⟩, ⟨areaIndex (2,4,7),true,(26903/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 14,[11, 376, 53],⟨areaIndex (2,4,5),true,(162149/500000)⟩⟩, .regular ⟨.polynomial 15,[369, 366, 8],⟨areaIndex (3,5,9),true,(351189/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[24],⟨areaIndex (1,2,5),true,(93119/1000000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,5),false,(124459/200000)⟩⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (2,3,4),false,(337851/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[365, 389, 19, 50, 35, 26, 375],⟨areaIndex (3,7,9),true,(2798/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[366, 390, 20, 51, 35, 41, 369],⟨areaIndex (7,8,9),true,(132811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[56, 53, 403, 52, 407, 9, 371],⟨areaIndex (4,5,7),true,(123703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[364, 2, 403, 410, 419, 30, 396],⟨areaIndex (1,2,7),true,(46507/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[364, 32, 25, 22, 397, 387, 34],⟨areaIndex (2,7,9),true,(7119/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[365, 378, 50, 30, 371, 369],⟨areaIndex (0,1,8),false,(693897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[365, 3, 27, 395, 33, 11, 43],⟨areaIndex (2,3,7),true,(225499/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(225499/1000000)⟩, ⟨areaIndex (0,1,8),false,(693897/1000000)⟩, ⟨areaIndex (2,7,9),true,(7119/50000)⟩,
   ⟨areaIndex (1,2,7),true,(46507/500000)⟩, ⟨areaIndex (4,5,7),true,(123703/1000000)⟩, ⟨areaIndex (7,8,9),true,(132811/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(2798/15625)⟩, ⟨areaIndex (2,3,4),false,(337851/500000)⟩, ⟨areaIndex (2,4,5),false,(124459/200000)⟩,
   ⟨areaIndex (1,2,5),true,(93119/1000000)⟩, ⟨areaIndex (3,5,9),true,(351189/1000000)⟩, ⟨areaIndex (2,4,5),true,(162149/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[366, 4, 28, 396, 49, 20, 51],⟨areaIndex (2,7,8),true,(138429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 384, 21, 32, 4, 26, 397],⟨areaIndex (1,7,8),true,(28879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[345, 37, 390, 2, 425, 20, 423],⟨areaIndex (0,1,7),true,(15921/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[346, 38, 391, 3, 346],⟨areaIndex (3,5,7),false,(588501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[347, 384, 55, 35, 34, 20],⟨areaIndex (0,5,8),true,(37999/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[367, 379, 7, 393, 25, 381, 380],⟨areaIndex (4,7,8),true,(48709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[367, 381, 383, 389, 51, 20, 19],⟨areaIndex (1,5,8),true,(186751/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[368, 382, 384, 390, 51, 18, 44],⟨areaIndex (2,5,8),true,(380291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[369, 383, 385, 391, 43, 12, 382],⟨areaIndex (5,7,8),true,(31633/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[5, 0, 387, 389, 43, 18, 12],⟨areaIndex (1,2,8),true,(93053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[6, 1, 388, 390, 55, 35],⟨areaIndex (1,3,8),true,(36471/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[7, 2, 389, 391, 44, 24, 38],⟨areaIndex (1,8,9),true,(144703/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(144703/1000000)⟩, ⟨areaIndex (1,3,8),true,(36471/250000)⟩, ⟨areaIndex (1,2,8),true,(93053/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(31633/250000)⟩, ⟨areaIndex (2,5,8),true,(380291/1000000)⟩, ⟨areaIndex (1,5,8),true,(186751/500000)⟩,
   ⟨areaIndex (4,7,8),true,(48709/500000)⟩, ⟨areaIndex (0,5,8),true,(37999/250000)⟩, ⟨areaIndex (3,5,7),false,(588501/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(15921/125000)⟩, ⟨areaIndex (1,7,8),true,(28879/250000)⟩, ⟨areaIndex (2,7,8),true,(138429/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[8, 3, 390, 392, 402, 49, 14],⟨areaIndex (2,8,9),true,(17247/125000)⟩⟩, .regular ⟨.polynomial 18,[11, 391],⟨areaIndex (1,3,5),true,(357683/500000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 392],⟨areaIndex (2,3,5),true,(738279/1000000)⟩⟩, .regular ⟨.polynomial 20,[428, 10, 395],⟨areaIndex (0,3,5),true,(84499/250000)⟩⟩,
   .regular ⟨.polynomial 21,[430, 423, 22],⟨areaIndex (0,3,9),true,(22817/62500)⟩⟩, .regular ⟨.polynomial 22,[425, 424, 22],⟨areaIndex (0,8,9),true,(318811/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 39, 401],⟨areaIndex (1,3,4),true,(369637/1000000)⟩⟩, .regular ⟨.polynomial 26,[42, 407, 23],⟨areaIndex (2,4,5),true,(64863/200000)⟩⟩,
   .regular ⟨.polynomial 28,[408, 22, 394],⟨areaIndex (2,5,9),true,(16419/50000)⟩⟩, .regular ⟨.polynomial 29,[404, 399, 15],⟨areaIndex (3,4,7),true,(141709/500000)⟩⟩,
   .regular ⟨.polynomial 30,[402, 400, 13],⟨areaIndex (3,5,7),true,(78133/250000)⟩⟩, .regular ⟨.polynomial 44,[32, 413, 423, 8, 385],⟨areaIndex (1,2,3),true,(9313/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(9313/100000)⟩, ⟨areaIndex (3,5,7),true,(78133/250000)⟩, ⟨areaIndex (3,4,7),true,(141709/500000)⟩,
   ⟨areaIndex (2,5,9),true,(16419/50000)⟩, ⟨areaIndex (2,4,5),true,(64863/200000)⟩, ⟨areaIndex (1,3,4),true,(369637/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(318811/1000000)⟩, ⟨areaIndex (0,3,9),true,(22817/62500)⟩, ⟨areaIndex (0,3,5),true,(84499/250000)⟩,
   ⟨areaIndex (2,3,5),true,(738279/1000000)⟩, ⟨areaIndex (1,3,5),true,(357683/500000)⟩, ⟨areaIndex (2,8,9),true,(17247/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 1,[0, 34, 10, 414, 367],⟨areaIndex (1,3,9),true,(10941/100000)⟩⟩, .regular ⟨.polynomial 40,[11, 403, 50, 405, 21],⟨areaIndex (1,3,8),true,(18237/125000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 404, 26, 406, 22],⟨areaIndex (2,3,8),true,(9519/62500)⟩⟩, .regular ⟨.polynomial 41,[448, 12, 11, 36, 394],⟨areaIndex (0,2,5),true,(101127/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 408, 12, 20, 371],⟨areaIndex (0,5,8),true,(30417/200000)⟩⟩, .regular ⟨.polynomial 2,[38, 6, 15, 417, 372],⟨areaIndex (1,5,7),true,(105437/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[40, 33, 9, 55, 420, 0, 373],⟨areaIndex (1,7,9),true,(61041/500000)⟩⟩, .regular ⟨.polynomial 42,[48, 419, 9, 3, 445, 11, 374],⟨areaIndex (0,4,7),true,(47829/500000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 420, 10, 41, 428, 17, 40],⟨areaIndex (1,3,7),true,(12999/62500)⟩⟩, .regular ⟨.polynomial 43,[408, 17, 15, 418, 48, 413, 393],⟨areaIndex (0,4,8),true,(114501/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 38, 19, 430, 43, 12, 401],⟨areaIndex (2,4,7),true,(107629/1000000)⟩⟩, .regular ⟨.polynomial 8,[20, 410, 14, 418, 425, 411, 395],⟨areaIndex (2,4,8),true,(66237/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(66237/500000)⟩, ⟨areaIndex (2,4,7),true,(107629/1000000)⟩, ⟨areaIndex (0,4,8),true,(114501/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(12999/62500)⟩, ⟨areaIndex (0,4,7),true,(47829/500000)⟩, ⟨areaIndex (1,7,9),true,(61041/500000)⟩,
   ⟨areaIndex (1,5,7),true,(105437/1000000)⟩, ⟨areaIndex (0,5,8),true,(30417/200000)⟩, ⟨areaIndex (0,2,5),true,(101127/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(9519/62500)⟩, ⟨areaIndex (1,3,8),true,(18237/125000)⟩, ⟨areaIndex (1,3,9),true,(10941/100000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 9,[421, 23, 16, 413, 21, 411, 43],⟨areaIndex (5,8,9),true,(4131/25000)⟩⟩, .regular ⟨.polynomial 37,[34, 451, 4],⟨areaIndex (0,1,3),true,(6693/15625)⟩⟩,
   .regular ⟨.polynomial 38,[451, 4, 421],⟨areaIndex (0,3,4),true,(300501/1000000)⟩⟩, .regular ⟨.polynomial 46,[452, 10, 419],⟨areaIndex (0,3,5),true,(67617/200000)⟩⟩,
   .regular ⟨.polynomial 11,[436, 10, 44],⟨areaIndex (1,4,5),true,(16107/50000)⟩⟩, .regular ⟨.polynomial 12,[11, 10, 415],⟨areaIndex (1,5,9),true,(320519/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 6, 425],⟨areaIndex (2,3,4),true,(188889/500000)⟩⟩, .regular ⟨.polynomial 14,[8, 431, 47],⟨areaIndex (2,4,5),true,(81083/250000)⟩⟩,
   .regular ⟨.polynomial 15,[424, 421, 7],⟨areaIndex (3,5,9),true,(8781/25000)⟩⟩, .regular ⟨.polynomial 47,[21],⟨areaIndex (1,2,5),true,(9313/100000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,3,4),false,(168917/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[419, 443, 15, 44, 30, 22, 429],⟨areaIndex (3,7,9),true,(35823/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(35823/200000)⟩, ⟨areaIndex (2,3,4),false,(168917/250000)⟩, ⟨areaIndex (1,2,5),true,(9313/100000)⟩,
   ⟨areaIndex (3,5,9),true,(8781/25000)⟩, ⟨areaIndex (2,4,5),true,(81083/250000)⟩, ⟨areaIndex (2,3,4),true,(188889/500000)⟩,
   ⟨areaIndex (1,5,9),true,(320519/1000000)⟩, ⟨areaIndex (1,4,5),true,(16107/50000)⟩, ⟨areaIndex (0,3,5),true,(67617/200000)⟩,
   ⟨areaIndex (0,3,4),true,(300501/1000000)⟩, ⟨areaIndex (0,1,3),true,(6693/15625)⟩, ⟨areaIndex (5,8,9),true,(4131/25000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[420, 444, 16, 45, 30, 36, 423],⟨areaIndex (7,8,9),true,(16607/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[50, 47, 457, 46, 461, 8, 425],⟨areaIndex (4,5,7),true,(12371/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[418, 2, 457, 464, 473, 26, 450],⟨areaIndex (1,2,7),true,(18603/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[418, 28, 21, 18, 451, 441, 30],⟨areaIndex (2,7,9),true,(142441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,0,1, true⟩,[419, 432, 45, 26, 425, 423],⟨areaIndex (0,1,8),false,(43367/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[419, 3, 23, 449, 29, 10, 38],⟨areaIndex (2,3,7),true,(45107/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[420, 4, 24, 450, 44, 18, 46],⟨areaIndex (2,7,8),true,(138461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[8, 438, 19, 28, 4, 22, 451],⟨areaIndex (1,7,8),true,(57773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[399, 33, 444, 2, 479, 18, 477],⟨areaIndex (0,1,7),true,(25477/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[400, 34, 445, 3, 400],⟨areaIndex (3,5,7),false,(117693/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[401, 438, 50, 31, 30, 18],⟨areaIndex (0,5,8),true,(76061/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[421, 433, 7, 447, 23, 435, 434],⟨areaIndex (4,7,8),true,(97421/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(97421/1000000)⟩, ⟨areaIndex (0,5,8),true,(76061/500000)⟩, ⟨areaIndex (3,5,7),false,(117693/200000)⟩,
   ⟨areaIndex (0,1,7),true,(25477/200000)⟩, ⟨areaIndex (1,7,8),true,(57773/500000)⟩, ⟨areaIndex (2,7,8),true,(138461/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(45107/200000)⟩, ⟨areaIndex (0,1,8),false,(43367/62500)⟩, ⟨areaIndex (2,7,9),true,(142441/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(18603/200000)⟩, ⟨areaIndex (4,5,7),true,(12371/100000)⟩, ⟨areaIndex (7,8,9),true,(16607/125000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[421, 435, 437, 443, 45, 16, 39],⟨areaIndex (2,5,8),true,(76069/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[422, 436, 438, 444, 38, 11, 435],⟨areaIndex (5,7,8),true,(126533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 0, 440, 442, 38, 16, 11],⟨areaIndex (1,2,8),true,(93057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[5, 1, 441, 443, 38, 21, 32],⟨areaIndex (1,8,9),true,(5791/40000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 442],⟨areaIndex (1,3,5),true,(178849/250000)⟩⟩, .regular ⟨.polynomial 19,[10, 443],⟨areaIndex (2,3,5),true,(738311/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[479, 7, 446],⟨areaIndex (0,3,5),true,(169061/500000)⟩⟩, .regular ⟨.polynomial 21,[481, 474, 19],⟨areaIndex (0,3,9),true,(73023/200000)⟩⟩,
   .regular ⟨.polynomial 22,[476, 475, 19],⟨areaIndex (0,8,9),true,(39857/125000)⟩⟩, .regular ⟨.polynomial 26,[34, 457, 19],⟨areaIndex (2,4,5),true,(324339/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[458, 18, 444],⟨areaIndex (2,5,9),true,(328441/1000000)⟩⟩, .regular ⟨.polynomial 29,[454, 449, 11],⟨areaIndex (3,4,7),true,(283421/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(283421/1000000)⟩, ⟨areaIndex (2,5,9),true,(328441/1000000)⟩, ⟨areaIndex (2,4,5),true,(324339/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(39857/125000)⟩, ⟨areaIndex (0,3,9),true,(73023/200000)⟩, ⟨areaIndex (0,3,5),true,(169061/500000)⟩,
   ⟨areaIndex (2,3,5),true,(738311/1000000)⟩, ⟨areaIndex (1,3,5),true,(178849/250000)⟩, ⟨areaIndex (1,8,9),true,(5791/40000)⟩,
   ⟨areaIndex (1,2,8),true,(93057/1000000)⟩, ⟨areaIndex (5,7,8),true,(126533/1000000)⟩, ⟨areaIndex (2,5,8),true,(76069/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 30,[452, 450, 10],⟨areaIndex (3,5,7),true,(312533/1000000)⟩⟩, .regular ⟨.polynomial 44,[27, 463, 473, 7, 435],⟨areaIndex (1,2,3),true,(18627/200000)⟩⟩,
   .regular ⟨.polynomial 1,[0, 29, 9, 464, 417],⟨areaIndex (1,3,9),true,(5471/50000)⟩⟩, .regular ⟨.polynomial 31,[9, 453, 21, 455, 17],⟨areaIndex (2,3,8),true,(38081/250000)⟩⟩,
   .regular ⟨.polynomial 41,[497, 10, 9, 30, 443],⟨areaIndex (0,2,5),true,(50573/500000)⟩⟩, .regular ⟨.polynomial 45,[0, 457, 10, 16, 420],⟨areaIndex (0,5,8),true,(951/6250)⟩⟩,
   .regular ⟨.polynomial 2,[32, 5, 13, 466, 421],⟨areaIndex (1,5,7),true,(26361/250000)⟩⟩, .regular ⟨.polynomial 42,[40, 467, 7, 2, 493, 9, 422],⟨areaIndex (0,4,7),true,(47837/500000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 30, 14, 476, 34, 8, 447],⟨areaIndex (2,4,7),true,(107637/1000000)⟩⟩, .regular ⟨.polynomial 8,[15, 456, 10, 464, 471, 457, 441],⟨areaIndex (2,4,8),true,(33121/250000)⟩⟩,
   .regular ⟨.polynomial 46,[495, 4, 462],⟨areaIndex (0,3,5),true,(4227/12500)⟩⟩, .regular ⟨.polynomial 11,[479, 4, 33],⟨areaIndex (1,4,5),true,(161077/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(161077/500000)⟩, ⟨areaIndex (0,3,5),true,(4227/12500)⟩, ⟨areaIndex (2,4,8),true,(33121/250000)⟩,
   ⟨areaIndex (2,4,7),true,(107637/1000000)⟩, ⟨areaIndex (0,4,7),true,(47837/500000)⟩, ⟨areaIndex (1,5,7),true,(26361/250000)⟩,
   ⟨areaIndex (0,5,8),true,(951/6250)⟩, ⟨areaIndex (0,2,5),true,(50573/500000)⟩, ⟨areaIndex (2,3,8),true,(38081/250000)⟩,
   ⟨areaIndex (1,3,9),true,(5471/50000)⟩, ⟨areaIndex (1,2,3),true,(18627/200000)⟩, ⟨areaIndex (3,5,7),true,(312533/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 14,[3, 472, 34],⟨areaIndex (2,4,5),true,(324347/1000000)⟩⟩, .regular ⟨.polynomial 47,[11],⟨areaIndex (1,2,5),true,(18627/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[458, 482, 6, 29, 18, 11, 468],⟨areaIndex (3,7,9),true,(44783/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[459, 483, 7, 30, 18, 23, 462],⟨areaIndex (7,8,9),true,(1063/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,5, false⟩,[35, 32, 496, 31, 500, 4, 464],⟨areaIndex (4,5,7),true,(123713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[455, 0, 10, 485, 26, 7, 28],⟨areaIndex (2,7,8),true,(138473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[433, 470, 29, 14, 13, 7],⟨areaIndex (0,5,8),true,(9511/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[452, 466, 468, 474, 25, 6, 20],⟨areaIndex (2,5,8),true,(380369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[453, 467, 469, 475, 19, 3, 466],⟨areaIndex (5,7,8),true,(63267/500000)⟩⟩, .regular ⟨.polynomial 19,[3, 471],⟨areaIndex (2,3,5),true,(738323/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[507, 3, 474],⟨areaIndex (0,3,5),true,(5284/15625)⟩⟩, .regular ⟨.polynomial 21,[509, 502, 8],⟨areaIndex (0,3,9),true,(91283/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(91283/250000)⟩, ⟨areaIndex (0,3,5),true,(5284/15625)⟩, ⟨areaIndex (2,3,5),true,(738323/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(63267/500000)⟩, ⟨areaIndex (2,5,8),true,(380369/1000000)⟩, ⟨areaIndex (0,5,8),true,(9511/62500)⟩,
   ⟨areaIndex (2,7,8),true,(138473/1000000)⟩, ⟨areaIndex (4,5,7),true,(123713/1000000)⟩, ⟨areaIndex (7,8,9),true,(1063/8000)⟩,
   ⟨areaIndex (3,7,9),true,(44783/250000)⟩, ⟨areaIndex (1,2,5),true,(18627/200000)⟩, ⟨areaIndex (2,4,5),true,(324347/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 22,[504, 503, 8],⟨areaIndex (0,8,9),true,(2551/8000)⟩⟩, .regular ⟨.polynomial 30,[477, 475, 4],⟨areaIndex (3,5,7),true,(156267/500000)⟩⟩,
   .regular ⟨.polynomial 41,[519, 4, 3, 12, 465],⟨areaIndex (0,2,5),true,(50577/500000)⟩⟩, .regular ⟨.polynomial 45,[0, 479, 4, 7, 442],⟨areaIndex (0,5,8),true,(2378/15625)⟩⟩,
   .regular ⟨.polynomial 46,[513, 0, 480],⟨areaIndex (0,3,5),true,(21137/62500)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(21137/62500)⟩, ⟨areaIndex (0,5,8),true,(2378/15625)⟩, ⟨areaIndex (0,2,5),true,(50577/500000)⟩,
   ⟨areaIndex (3,5,7),true,(156267/500000)⟩, ⟨areaIndex (0,8,9),true,(2551/8000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(21137/62500)⟩, ⟨areaIndex (0,3,9),true,(91283/250000)⟩, ⟨areaIndex (0,8,9),true,(2551/8000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(156267/500000)⟩]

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
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmpmpStage0
