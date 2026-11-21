module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmppmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmppmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(684181/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(135963/200000)), ((217841/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((176647/500000),(907/1000)), ((90851/500000),(793281/1000000)), ((21133/200000),(574207/1000000)), ((4883/20000),(859841/1000000)), ((71/100),(1)), ((119863/1000000),(553649/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) true, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(208489357/250000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,3),false,(880613105563/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(519154970409/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(325702277199/500000000000)⟩, ⟨areaIndex (0,1,3),false,(815612346883/1000000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (208489357/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (119666066931/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (880613105563/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (325702277199/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (815612346883/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .six 0 1 2 3 5 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 2 5 1 3 8 9

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 2 9 1 3 5 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 4 7 2 3 5 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 7 9 2 3 4 5

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .affine (0,1,3,7)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (1,5,8,9)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,3,4,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,5,8,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,1,3) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,1,4) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,3,4) 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,3,5) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,4,7) 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (0,5,7) 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (1,3,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,3,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,5,9) 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (3,5,9) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 1 7 2 3 5 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 1 8 2 3 5 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 7 9 0 1 3 4

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation37 : Relation := .fan (3,8,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 5 0 3 8 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 9 1 2 3 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 7 9 1 3 4 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 8 9 2 3 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,4,8,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[(3,8,9),(1,3,8)]), ((-1023/1000),[(3,8,9)]), ((-1023/1000),[(1,3,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation44 : Relation := .six 1 3 0 4 7 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 4 7 1 3 5 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,3,4,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (3,5,7,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 8 1 2 3 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 5 1 3 4 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 7 0 1 3 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,2,3,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,2,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def terms53 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((20164/15625),[(2,5,9)]), ((-20164/15625),[(2,4,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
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
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hbox hs,
   clause14_holds S hbox hs,
   clause15_holds S hbox hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[58, 43, 57, 44, 14],⟨areaIndex (3,5,7),true,(55473/500000)⟩⟩, .regular ⟨.polynomial 1,[50, 24, 45, 34, 4],⟨areaIndex (1,3,9),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[38, 17, 31, 25, 4],⟨areaIndex (3,5,8),true,(21701/200000)⟩⟩, .regular ⟨.polynomial 3,[2, 68, 33, 67, 38, 65, 6],⟨areaIndex (0,1,7),true,(100277/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 32, 24, 52, 2, 33, 7],⟨areaIndex (1,8,9),true,(14567/125000)⟩⟩, .regular ⟨.polynomial 5,[2, 50, 43, 38, 47, 33, 11],⟨areaIndex (2,8,9),true,(97539/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 23, 34, 31, 39, 25, 6],⟨areaIndex (2,4,7),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 7,[33, 34, 39, 28, 43, 24, 11],⟨areaIndex (5,7,9),true,(28503/250000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 65, 51],⟨areaIndex (0,1,3),true,(286277/1000000)⟩⟩, .regular ⟨.polynomial 9,[65, 61, 6],⟨areaIndex (0,3,5),true,(58901/200000)⟩⟩,
   .regular ⟨.polynomial 10,[48, 5, 25],⟨areaIndex (1,5,9),true,(37817/125000)⟩⟩, .regular ⟨.polynomial 11,[46, 4, 36],⟨areaIndex (2,3,4),true,(12311/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(12311/40000)⟩, ⟨areaIndex (1,5,9),true,(37817/125000)⟩, ⟨areaIndex (0,3,5),true,(58901/200000)⟩,
   ⟨areaIndex (0,1,3),true,(286277/1000000)⟩, ⟨areaIndex (5,7,9),true,(28503/250000)⟩, ⟨areaIndex (2,4,7),true,(4871/40000)⟩,
   ⟨areaIndex (2,8,9),true,(97539/1000000)⟩, ⟨areaIndex (1,8,9),true,(14567/125000)⟩, ⟨areaIndex (0,1,7),true,(100277/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(21701/200000)⟩, ⟨areaIndex (1,3,9),true,(93731/1000000)⟩, ⟨areaIndex (3,5,7),true,(55473/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[41, 6, 27],⟨areaIndex (2,5,9),true,(283539/1000000)⟩⟩, .regular ⟨.polynomial 13,[72],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 14,[77],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 15,[41],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 17,[5],⟨areaIndex (2,4,5),false,(27689/40000)⟩⟩,
   .regular ⟨.polynomial 17,[50],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 62, 76, 15, 79, 67, 2],⟨areaIndex (2,5,7),false,(25961/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 63, 77, 16, 10, 64],⟨areaIndex (3,5,7),true,(7969/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[7, 64, 78, 17, 76, 62, 47],⟨areaIndex (4,5,7),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[35, 62, 75, 83, 8, 7],⟨areaIndex (1,3,8),false,(38629/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[30, 38, 73, 75, 77, 1, 40],⟨areaIndex (4,7,8),true,(28797/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(28797/250000)⟩, ⟨areaIndex (1,3,8),false,(38629/62500)⟩, ⟨areaIndex (4,5,7),true,(116991/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(7969/62500)⟩, ⟨areaIndex (2,5,7),false,(25961/40000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(27689/40000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,5,9),true,(283539/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[30, 3, 63, 67, 69, 57, 11],⟨areaIndex (2,7,9),true,(6931/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[31, 22, 63, 67, 70, 58, 12],⟨areaIndex (2,8,9),true,(2292/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[3, 48, 63, 69, 67, 52, 44],⟨areaIndex (4,5,7),true,(120987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[32, 45, 65, 67, 74, 20, 57],⟨areaIndex (2,7,8),true,(122381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[9, 53, 21, 63, 74, 70, 68],⟨areaIndex (1,7,8),true,(62207/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 8, 59, 64, 94, 20, 91],⟨areaIndex (0,1,7),true,(152453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 48, 59, 61, 95, 93, 92],⟨areaIndex (0,1,8),true,(29497/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 47, 3, 60, 67, 10],⟨areaIndex (3,5,8),true,(58857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[34, 47, 6, 61, 20, 58, 56],⟨areaIndex (3,4,8),true,(137693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[34, 50, 54, 58, 77, 74, 22],⟨areaIndex (1,5,7),true,(168883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[35, 51, 55, 59, 70, 66, 21],⟨areaIndex (2,5,7),true,(16761/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[36, 52, 56, 60, 69, 66, 9],⟨areaIndex (2,7,8),true,(125119/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(125119/1000000)⟩, ⟨areaIndex (2,5,7),true,(16761/50000)⟩, ⟨areaIndex (1,5,7),true,(168883/500000)⟩,
   ⟨areaIndex (3,4,8),true,(137693/1000000)⟩, ⟨areaIndex (3,5,8),true,(58857/500000)⟩, ⟨areaIndex (0,1,8),true,(29497/250000)⟩,
   ⟨areaIndex (0,1,7),true,(152453/1000000)⟩, ⟨areaIndex (1,7,8),true,(62207/500000)⟩, ⟨areaIndex (2,7,8),true,(122381/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(120987/1000000)⟩, ⟨areaIndex (2,8,9),true,(2292/15625)⟩, ⟨areaIndex (2,7,9),true,(6931/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[37, 53, 57, 61, 4, 54, 51],⟨areaIndex (5,7,8),true,(96311/1000000)⟩⟩, .regular ⟨.polynomial 18,[59, 0],⟨areaIndex (1,3,5),true,(696161/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[60, 1],⟨areaIndex (2,3,5),true,(696161/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 96, 82],⟨areaIndex (0,1,3),true,(338453/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 93, 80],⟨areaIndex (0,1,4),true,(75997/250000)⟩⟩, .regular ⟨.polynomial 22,[97, 94, 8],⟨areaIndex (0,3,4),true,(323693/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[98, 94, 10],⟨areaIndex (0,3,5),true,(151857/500000)⟩⟩, .regular ⟨.polynomial 24,[96, 94, 19],⟨areaIndex (0,4,7),true,(75297/250000)⟩⟩,
   .regular ⟨.polynomial 25,[96, 95, 7],⟨areaIndex (0,5,7),true,(282311/1000000)⟩⟩, .regular ⟨.polynomial 26,[88, 16, 67],⟨areaIndex (1,3,8),true,(155207/500000)⟩⟩,
   .regular ⟨.polynomial 27,[81, 10, 68],⟨areaIndex (2,3,8),true,(311119/1000000)⟩⟩, .regular ⟨.polynomial 28,[76, 21, 62],⟨areaIndex (2,5,9),true,(20793/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(20793/62500)⟩, ⟨areaIndex (2,3,8),true,(311119/1000000)⟩, ⟨areaIndex (1,3,8),true,(155207/500000)⟩,
   ⟨areaIndex (0,5,7),true,(282311/1000000)⟩, ⟨areaIndex (0,4,7),true,(75297/250000)⟩, ⟨areaIndex (0,3,5),true,(151857/500000)⟩,
   ⟨areaIndex (0,3,4),true,(323693/1000000)⟩, ⟨areaIndex (0,1,4),true,(75997/250000)⟩, ⟨areaIndex (0,1,3),true,(338453/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(696161/1000000)⟩, ⟨areaIndex (1,3,5),true,(696161/1000000)⟩, ⟨areaIndex (5,7,8),true,(96311/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[27, 69, 40],⟨areaIndex (3,5,9),true,(83629/250000)⟩⟩, .regular ⟨.polynomial 30,[114, 11, 111, 98, 35],⟨areaIndex (1,2,5),true,(101791/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 93, 107, 12, 36],⟨areaIndex (3,5,7),true,(128971/1000000)⟩⟩, .regular ⟨.polynomial 31,[12, 14, 80, 0, 31],⟨areaIndex (3,5,8),true,(60893/500000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 99, 4, 95, 85, 18, 35],⟨areaIndex (1,7,9),true,(20609/200000)⟩⟩, .regular ⟨.polynomial 33,[4, 99, 5, 7, 86, 91, 36],⟨areaIndex (1,8,9),true,(31539/200000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 71, 6, 79, 87, 27, 38],⟨areaIndex (2,4,7),true,(33963/250000)⟩⟩, .regular ⟨.polynomial 34,[15, 72, 13, 2, 14, 76, 40],⟨areaIndex (0,7,9),true,(16141/125000)⟩⟩,
   .regular ⟨.polynomial 7,[82, 31, 88, 77, 17, 73, 37],⟨areaIndex (5,7,9),true,(140087/1000000)⟩⟩, .regular ⟨.polynomial 9,[113, 109, 5],⟨areaIndex (0,3,5),true,(153893/500000)⟩⟩,
   .regular ⟨.polynomial 35,[115, 2, 79],⟨areaIndex (0,3,9),true,(39391/125000)⟩⟩, .regular ⟨.polynomial 10,[97, 5, 74],⟨areaIndex (1,5,9),true,(68739/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(68739/200000)⟩, ⟨areaIndex (0,3,9),true,(39391/125000)⟩, ⟨areaIndex (0,3,5),true,(153893/500000)⟩,
   ⟨areaIndex (5,7,9),true,(140087/1000000)⟩, ⟨areaIndex (0,7,9),true,(16141/125000)⟩, ⟨areaIndex (2,4,7),true,(33963/250000)⟩,
   ⟨areaIndex (1,8,9),true,(31539/200000)⟩, ⟨areaIndex (1,7,9),true,(20609/200000)⟩, ⟨areaIndex (3,5,8),true,(60893/500000)⟩,
   ⟨areaIndex (3,5,7),true,(128971/1000000)⟩, ⟨areaIndex (1,2,5),true,(101791/1000000)⟩, ⟨areaIndex (3,5,9),true,(83629/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 11,[95, 5, 85],⟨areaIndex (2,3,4),true,(80463/250000)⟩⟩, .regular ⟨.polynomial 13,[19],⟨areaIndex (0,1,3),false,(676307/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[21],⟨areaIndex (1,3,4),false,(174003/250000)⟩⟩, .support 36 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [18, 43] ⟨areaIndex (0,2,5),true,(103203/1000000)⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,5),false,(169537/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[3, 108, 122, 35, 77, 75],⟨areaIndex (0,5,7),false,(709469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[4, 109, 123, 36, 2, 16, 49],⟨areaIndex (2,5,7),false,(314683/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 110, 124, 37, 9, 29],⟨areaIndex (3,5,7),true,(69027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,3, true⟩,[81, 108, 121, 37, 6, 5],⟨areaIndex (1,3,8),false,(593831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[3, 32, 120, 121, 134, 19, 116],⟨areaIndex (1,2,8),true,(11769/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[77, 85, 120, 122, 26, 43, 87],⟨areaIndex (4,7,8),true,(23591/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[77, 3, 37, 114, 116, 104, 23],⟨areaIndex (2,7,9),true,(14439/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(14439/125000)⟩, ⟨areaIndex (4,7,8),true,(23591/200000)⟩, ⟨areaIndex (1,2,8),true,(11769/125000)⟩,
   ⟨areaIndex (1,3,8),false,(593831/1000000)⟩, ⟨areaIndex (3,5,7),true,(69027/500000)⟩, ⟨areaIndex (2,5,7),false,(314683/500000)⟩,
   ⟨areaIndex (0,5,7),false,(709469/1000000)⟩, ⟨areaIndex (2,4,5),false,(169537/250000)⟩, ⟨areaIndex (0,2,5),true,(103203/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(174003/250000)⟩, ⟨areaIndex (0,1,3),false,(676307/1000000)⟩, ⟨areaIndex (2,3,4),true,(80463/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[78, 20, 110, 26, 117, 105, 24],⟨areaIndex (2,8,9),true,(168141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[4, 95, 44, 116, 114, 99, 91],⟨areaIndex (4,5,7),true,(122129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[79, 92, 112, 114, 121, 19, 39],⟨areaIndex (2,7,8),true,(65999/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[56, 100, 20, 110, 5, 29, 115],⟨areaIndex (1,7,8),true,(67057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[59, 8, 41, 111, 141, 36, 138],⟨areaIndex (0,1,7),true,(183717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 95, 106, 108, 142, 36, 139],⟨areaIndex (0,1,8),true,(60967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[13, 96, 107, 109, 6, 95, 21],⟨areaIndex (7,8,9),true,(6409/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 42, 4, 108, 40, 11],⟨areaIndex (3,5,8),true,(31733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[82, 95, 7, 109, 19, 106, 104],⟨areaIndex (3,4,8),true,(69631/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[82, 98, 102, 106, 43, 122, 21],⟨areaIndex (1,5,7),true,(343571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[83, 99, 103, 107, 43, 114, 34],⟨areaIndex (2,5,7),true,(21381/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[84, 100, 104, 108, 36, 114, 10],⟨areaIndex (2,7,8),true,(66149/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(66149/500000)⟩, ⟨areaIndex (2,5,7),true,(21381/62500)⟩, ⟨areaIndex (1,5,7),true,(343571/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(69631/500000)⟩, ⟨areaIndex (3,5,8),true,(31733/250000)⟩, ⟨areaIndex (7,8,9),true,(6409/62500)⟩,
   ⟨areaIndex (0,1,8),true,(60967/500000)⟩, ⟨areaIndex (0,1,7),true,(183717/1000000)⟩, ⟨areaIndex (1,7,8),true,(67057/500000)⟩,
   ⟨areaIndex (2,7,8),true,(65999/500000)⟩, ⟨areaIndex (4,5,7),true,(122129/1000000)⟩, ⟨areaIndex (2,8,9),true,(168141/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[85, 101, 105, 109, 4, 102, 99],⟨areaIndex (5,7,8),true,(97547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[69, 28, 106, 17, 134, 35, 130],⟨areaIndex (1,2,7),true,(47019/500000)⟩⟩,
   .regular ⟨.polynomial 18,[108, 1],⟨areaIndex (1,3,5),true,(697397/1000000)⟩⟩, .regular ⟨.polynomial 19,[109, 2],⟨areaIndex (2,3,5),true,(697397/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 145, 131],⟨areaIndex (0,1,3),true,(369717/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 142, 129],⟨areaIndex (0,1,4),true,(153967/500000)⟩⟩,
   .regular ⟨.polynomial 22,[146, 143, 9],⟨areaIndex (0,3,4),true,(162631/500000)⟩⟩, .regular ⟨.polynomial 23,[147, 143, 11],⟨areaIndex (0,3,5),true,(78233/250000)⟩⟩,
   .regular ⟨.polynomial 24,[145, 143, 21],⟨areaIndex (0,4,7),true,(60791/200000)⟩⟩, .regular ⟨.polynomial 25,[145, 144, 8],⟨areaIndex (0,5,7),true,(283547/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[137, 18, 116],⟨areaIndex (1,3,8),true,(160057/500000)⟩⟩, .regular ⟨.polynomial 27,[130, 11, 117],⟨areaIndex (2,3,8),true,(159149/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(159149/500000)⟩, ⟨areaIndex (1,3,8),true,(160057/500000)⟩, ⟨areaIndex (0,5,7),true,(283547/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(60791/200000)⟩, ⟨areaIndex (0,3,5),true,(78233/250000)⟩, ⟨areaIndex (0,3,4),true,(162631/500000)⟩,
   ⟨areaIndex (0,1,4),true,(153967/500000)⟩, ⟨areaIndex (0,1,3),true,(369717/1000000)⟩, ⟨areaIndex (2,3,5),true,(697397/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(697397/1000000)⟩, ⟨areaIndex (1,2,7),true,(47019/500000)⟩, ⟨areaIndex (5,7,8),true,(97547/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[125, 23, 111],⟨areaIndex (2,5,9),true,(354141/1000000)⟩⟩, .regular ⟨.polynomial 29,[29, 118, 40],⟨areaIndex (3,5,9),true,(371141/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[120, 119, 19],⟨areaIndex (3,8,9),true,(9017/31250)⟩⟩, .regular ⟨.polynomial 30,[164, 12, 161, 148, 37],⟨areaIndex (1,2,5),true,(6793/62500)⟩⟩,
   .regular ⟨.polynomial 0,[8, 143, 157, 13, 38],⟨areaIndex (3,5,7),true,(138931/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 16, 130, 0, 34],⟨areaIndex (3,5,8),true,(6431/50000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 16, 5, 145, 135, 20, 85],⟨areaIndex (1,7,9),true,(5501/50000)⟩⟩, .regular ⟨.polynomial 33,[5, 33, 6, 8, 136, 141, 86],⟨areaIndex (1,8,9),true,(173051/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[160, 7, 5, 40, 45, 133, 87],⟨areaIndex (0,8,9),true,(6341/62500)⟩⟩, .regular ⟨.polynomial 6,[17, 122, 8, 130, 138, 31, 89],⟨areaIndex (2,4,7),true,(34667/250000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 123, 15, 3, 16, 127, 43],⟨areaIndex (0,7,9),true,(141961/1000000)⟩⟩, .regular ⟨.polynomial 39,[156, 50, 20, 35, 7, 128, 90],⟨areaIndex (1,7,9),true,(57163/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(57163/500000)⟩, ⟨areaIndex (0,7,9),true,(141961/1000000)⟩, ⟨areaIndex (2,4,7),true,(34667/250000)⟩,
   ⟨areaIndex (0,8,9),true,(6341/62500)⟩, ⟨areaIndex (1,8,9),true,(173051/1000000)⟩, ⟨areaIndex (1,7,9),true,(5501/50000)⟩,
   ⟨areaIndex (3,5,8),true,(6431/50000)⟩, ⟨areaIndex (3,5,7),true,(138931/1000000)⟩, ⟨areaIndex (1,2,5),true,(6793/62500)⟩,
   ⟨areaIndex (3,8,9),true,(9017/31250)⟩, ⟨areaIndex (3,5,9),true,(371141/1000000)⟩, ⟨areaIndex (2,5,9),true,(354141/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 40,[134, 0, 149, 129, 21, 125, 45],⟨areaIndex (5,7,9),true,(7287/50000)⟩⟩, .regular ⟨.polynomial 41,[48, 124, 135, 36, 141, 10, 92],⟨areaIndex (4,8,9),true,(139/1000)⟩⟩,
   .regular ⟨.polynomial 9,[166, 162, 8],⟨areaIndex (0,3,5),true,(15731/50000)⟩⟩, .regular ⟨.polynomial 35,[168, 4, 132],⟨areaIndex (0,3,9),true,(327961/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[165, 7, 2],⟨areaIndex (0,4,9),true,(20841/62500)⟩⟩, .regular ⟨.polynomial 10,[151, 9, 128],⟨areaIndex (1,5,9),true,(359051/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[149, 8, 139],⟨areaIndex (2,3,4),true,(81167/250000)⟩⟩, .regular ⟨.polynomial 13,[24],⟨areaIndex (0,1,3),false,(337369/500000)⟩⟩,
   .regular ⟨.polynomial 13,[27],⟨areaIndex (0,3,4),false,(630283/1000000)⟩⟩, .regular ⟨.polynomial 14,[27],⟨areaIndex (1,3,4),false,(346033/500000)⟩⟩,
   .support 36 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [24, 51] ⟨areaIndex (0,2,5),true,(6819/62500)⟩, .support 43 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [20, 50] ⟨areaIndex (1,3,9),true,(121049/1000000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(121049/1000000)⟩, ⟨areaIndex (0,2,5),true,(6819/62500)⟩, ⟨areaIndex (1,3,4),false,(346033/500000)⟩,
   ⟨areaIndex (0,3,4),false,(630283/1000000)⟩, ⟨areaIndex (0,1,3),false,(337369/500000)⟩, ⟨areaIndex (2,3,4),true,(81167/250000)⟩,
   ⟨areaIndex (1,5,9),true,(359051/1000000)⟩, ⟨areaIndex (0,4,9),true,(20841/62500)⟩, ⟨areaIndex (0,3,9),true,(327961/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(15731/50000)⟩, ⟨areaIndex (4,8,9),true,(139/1000)⟩, ⟨areaIndex (5,7,9),true,(7287/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 17,[5],⟨areaIndex (2,4,5),false,(168833/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[5, 164, 178, 44, 133, 131],⟨areaIndex (0,5,7),false,(44317/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[6, 165, 179, 45, 3, 22, 105],⟨areaIndex (2,5,7),false,(156739/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 166, 180, 46, 12, 36],⟨areaIndex (3,5,7),true,(139487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[7, 43, 177, 180, 8, 6],⟨areaIndex (1,3,8),false,(293061/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[3, 40, 176, 177, 190, 25, 39],⟨areaIndex (1,2,8),true,(95193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[133, 141, 21, 178, 33, 52, 143],⟨areaIndex (4,7,8),true,(14831/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[133, 3, 45, 170, 172, 160, 30],⟨areaIndex (2,7,9),true,(117527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[134, 26, 166, 33, 173, 161, 31],⟨areaIndex (2,8,9),true,(11089/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[4, 151, 53, 172, 170, 155, 147],⟨areaIndex (4,5,7),true,(7657/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[135, 148, 168, 170, 44, 24, 47],⟨areaIndex (2,7,8),true,(67039/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[112, 156, 25, 166, 5, 36, 171],⟨areaIndex (1,7,8),true,(136963/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(136963/1000000)⟩, ⟨areaIndex (2,7,8),true,(67039/500000)⟩, ⟨areaIndex (4,5,7),true,(7657/62500)⟩,
   ⟨areaIndex (2,8,9),true,(11089/62500)⟩, ⟨areaIndex (2,7,9),true,(117527/1000000)⟩, ⟨areaIndex (4,7,8),true,(14831/125000)⟩,
   ⟨areaIndex (1,2,8),true,(95193/1000000)⟩, ⟨areaIndex (1,3,8),false,(293061/500000)⟩, ⟨areaIndex (3,5,7),true,(139487/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(156739/250000)⟩, ⟨areaIndex (0,5,7),false,(44317/62500)⟩, ⟨areaIndex (2,4,5),false,(168833/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[115, 8, 49, 167, 197, 43, 194],⟨areaIndex (0,1,7),true,(19737/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[12, 151, 162, 164, 198, 43, 195],⟨areaIndex (0,1,8),true,(61299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[13, 152, 163, 165, 6, 151, 25],⟨areaIndex (7,8,9),true,(2591/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 50, 4, 164, 47, 11],⟨areaIndex (3,5,8),true,(129197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[138, 151, 7, 165, 21, 162, 160],⟨areaIndex (3,4,8),true,(17447/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[138, 154, 158, 162, 50, 178, 23],⟨areaIndex (1,5,7),true,(172897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[139, 155, 159, 163, 50, 170, 41],⟨areaIndex (2,5,7),true,(21571/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[140, 156, 160, 164, 43, 170, 10],⟨areaIndex (2,7,8),true,(16813/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[141, 157, 161, 165, 4, 158, 155],⟨areaIndex (5,7,8),true,(1957/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[125, 32, 162, 17, 190, 41, 186],⟨areaIndex (1,2,7),true,(94853/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[164, 1],⟨areaIndex (1,3,5),true,(6977/10000)⟩⟩, .regular ⟨.polynomial 19,[165, 2],⟨areaIndex (2,3,5),true,(6977/10000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(6977/10000)⟩, ⟨areaIndex (1,3,5),true,(6977/10000)⟩, ⟨areaIndex (1,2,7),true,(94853/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(1957/20000)⟩, ⟨areaIndex (2,7,8),true,(16813/125000)⟩, ⟨areaIndex (2,5,7),true,(21571/62500)⟩,
   ⟨areaIndex (1,5,7),true,(172897/500000)⟩, ⟨areaIndex (3,4,8),true,(17447/125000)⟩, ⟨areaIndex (3,5,8),true,(129197/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(2591/25000)⟩, ⟨areaIndex (0,1,8),true,(61299/500000)⟩, ⟨areaIndex (0,1,7),true,(19737/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[11, 201, 187],⟨areaIndex (0,1,3),true,(38337/100000)⟩⟩, .regular ⟨.polynomial 21,[11, 198, 185],⟨areaIndex (0,1,4),true,(154299/500000)⟩⟩,
   .regular ⟨.polynomial 22,[202, 199, 9],⟨areaIndex (0,3,4),true,(40697/125000)⟩⟩, .regular ⟨.polynomial 23,[203, 199, 11],⟨areaIndex (0,3,5),true,(315197/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[201, 199, 21],⟨areaIndex (0,4,7),true,(38081/125000)⟩⟩, .regular ⟨.polynomial 25,[201, 200, 8],⟨areaIndex (0,5,7),true,(5677/20000)⟩⟩,
   .regular ⟨.polynomial 26,[193, 18, 172],⟨areaIndex (1,3,8),true,(322963/1000000)⟩⟩, .regular ⟨.polynomial 27,[186, 11, 173],⟨areaIndex (2,3,8),true,(40063/125000)⟩⟩,
   .regular ⟨.polynomial 28,[181, 23, 167],⟨areaIndex (2,5,9),true,(11357/31250)⟩⟩, .regular ⟨.polynomial 29,[29, 174, 44],⟨areaIndex (3,5,9),true,(378227/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[176, 175, 19],⟨areaIndex (3,8,9),true,(7241/25000)⟩⟩, .regular ⟨.polynomial 30,[220, 12, 217, 204, 39],⟨areaIndex (1,2,5),true,(108983/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(108983/1000000)⟩, ⟨areaIndex (3,8,9),true,(7241/25000)⟩, ⟨areaIndex (3,5,9),true,(378227/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(11357/31250)⟩, ⟨areaIndex (2,3,8),true,(40063/125000)⟩, ⟨areaIndex (1,3,8),true,(322963/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(5677/20000)⟩, ⟨areaIndex (0,4,7),true,(38081/125000)⟩, ⟨areaIndex (0,3,5),true,(315197/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(40697/125000)⟩, ⟨areaIndex (0,1,4),true,(154299/500000)⟩, ⟨areaIndex (0,1,3),true,(38337/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 0,[8, 199, 213, 13, 40],⟨areaIndex (3,5,7),true,(17451/125000)⟩⟩, .regular ⟨.polynomial 31,[13, 16, 186, 0, 34],⟨areaIndex (3,5,8),true,(129599/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 38, 175, 13, 45, 201, 40],⟨areaIndex (0,7,9),true,(149613/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 33, 6, 8, 192, 197, 142],⟨areaIndex (1,8,9),true,(178639/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[216, 7, 5, 41, 48, 189, 143],⟨areaIndex (0,8,9),true,(26433/250000)⟩⟩, .regular ⟨.polynomial 6,[17, 178, 8, 186, 194, 31, 145],⟨areaIndex (2,4,7),true,(69923/500000)⟩⟩,
   .regular ⟨.polynomial 39,[211, 53, 19, 34, 6, 183, 145],⟨areaIndex (1,7,9),true,(29131/250000)⟩⟩, .regular ⟨.polynomial 40,[189, 0, 204, 184, 20, 180, 45],⟨areaIndex (5,7,9),true,(146907/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[49, 179, 190, 35, 196, 9, 147],⟨areaIndex (4,8,9),true,(140577/1000000)⟩⟩, .regular ⟨.polynomial 9,[221, 217, 7],⟨areaIndex (0,3,5),true,(315599/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[223, 7, 187],⟨areaIndex (0,3,9),true,(335613/1000000)⟩⟩, .regular ⟨.polynomial 42,[220, 6, 2],⟨areaIndex (0,4,9),true,(339309/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(339309/1000000)⟩, ⟨areaIndex (0,3,9),true,(335613/1000000)⟩, ⟨areaIndex (0,3,5),true,(315599/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(140577/1000000)⟩, ⟨areaIndex (5,7,9),true,(146907/1000000)⟩, ⟨areaIndex (1,7,9),true,(29131/250000)⟩,
   ⟨areaIndex (2,4,7),true,(69923/500000)⟩, ⟨areaIndex (0,8,9),true,(26433/250000)⟩, ⟨areaIndex (1,8,9),true,(178639/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(149613/1000000)⟩, ⟨areaIndex (3,5,8),true,(129599/1000000)⟩, ⟨areaIndex (3,5,7),true,(17451/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 10,[206, 8, 183],⟨areaIndex (1,5,9),true,(364639/1000000)⟩⟩, .regular ⟨.polynomial 11,[204, 7, 194],⟨areaIndex (2,3,4),true,(162923/500000)⟩⟩,
   .regular ⟨.polynomial 13,[23],⟨areaIndex (0,1,3),false,(84303/125000)⟩⟩, .regular ⟨.polynomial 13,[26],⟨areaIndex (0,3,4),false,(61663/100000)⟩⟩,
   .regular ⟨.polynomial 14,[26],⟨areaIndex (1,3,4),false,(345701/500000)⟩⟩, .support 36 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [23, 50] ⟨areaIndex (0,2,5),true,(109889/1000000)⟩,
   .support 43 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [19, 49] ⟨areaIndex (1,3,9),true,(30923/250000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[4, 218, 232, 42, 187, 185],⟨areaIndex (0,5,7),false,(708993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 219, 233, 43, 2, 20, 159],⟨areaIndex (2,5,7),false,(626677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 220, 234, 44, 11, 34],⟨areaIndex (3,5,7),true,(139729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[191, 218, 231, 44, 19, 15, 195],⟨areaIndex (7,8,9),true,(104441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[7, 42, 232, 235, 8, 6],⟨areaIndex (1,3,8),false,(291641/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(291641/500000)⟩, ⟨areaIndex (7,8,9),true,(104441/1000000)⟩, ⟨areaIndex (3,5,7),true,(139729/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(626677/1000000)⟩, ⟨areaIndex (0,5,7),false,(708993/1000000)⟩, ⟨areaIndex (1,3,9),true,(30923/250000)⟩,
   ⟨areaIndex (0,2,5),true,(109889/1000000)⟩, ⟨areaIndex (1,3,4),false,(345701/500000)⟩, ⟨areaIndex (0,3,4),false,(61663/100000)⟩,
   ⟨areaIndex (0,1,3),false,(84303/125000)⟩, ⟨areaIndex (2,3,4),true,(162923/500000)⟩, ⟨areaIndex (1,5,9),true,(364639/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[4, 39, 231, 232, 245, 24, 38],⟨areaIndex (1,2,8),true,(95339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[188, 196, 20, 233, 32, 51, 198],⟨areaIndex (4,7,8),true,(118909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[188, 4, 44, 225, 227, 215, 29],⟨areaIndex (2,7,9),true,(118399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[189, 25, 221, 32, 228, 216, 30],⟨areaIndex (2,8,9),true,(181203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[4, 206, 52, 227, 225, 210, 202],⟨areaIndex (4,5,7),true,(3833/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[190, 203, 223, 225, 43, 23, 46],⟨areaIndex (2,7,8),true,(135247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[167, 211, 24, 221, 5, 35, 226],⟨areaIndex (1,7,8),true,(27581/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[170, 9, 48, 222, 252, 42, 249],⟨areaIndex (0,1,7),true,(50873/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[171, 30, 217, 36, 253, 43, 250],⟨areaIndex (0,1,8),true,(122773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 48, 3, 218, 45, 11],⟨areaIndex (3,5,8),true,(5187/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[192, 205, 6, 219, 20, 216, 214],⟨areaIndex (3,4,8),true,(34927/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[192, 208, 212, 216, 48, 232, 22],⟨areaIndex (1,5,7),true,(43323/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(43323/125000)⟩, ⟨areaIndex (3,4,8),true,(34927/250000)⟩, ⟨areaIndex (3,5,8),true,(5187/40000)⟩,
   ⟨areaIndex (0,1,8),true,(122773/1000000)⟩, ⟨areaIndex (0,1,7),true,(50873/250000)⟩, ⟨areaIndex (1,7,8),true,(27581/200000)⟩,
   ⟨areaIndex (2,7,8),true,(135247/1000000)⟩, ⟨areaIndex (4,5,7),true,(3833/31250)⟩, ⟨areaIndex (2,8,9),true,(181203/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(118399/1000000)⟩, ⟨areaIndex (4,7,8),true,(118909/1000000)⟩, ⟨areaIndex (1,2,8),true,(95339/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[193, 209, 213, 217, 48, 224, 39],⟨areaIndex (2,5,7),true,(346421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[194, 210, 214, 218, 41, 224, 9],⟨areaIndex (2,7,8),true,(67653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[195, 211, 215, 219, 4, 212, 209],⟨areaIndex (5,7,8),true,(48957/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[179, 31, 216, 17, 244, 39, 240],⟨areaIndex (1,2,7),true,(11861/125000)⟩⟩,
   .regular ⟨.polynomial 18,[218, 1],⟨areaIndex (1,3,5),true,(174441/250000)⟩⟩, .regular ⟨.polynomial 19,[219, 2],⟨areaIndex (2,3,5),true,(174441/250000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 255, 241],⟨areaIndex (0,1,3),true,(97373/250000)⟩⟩, .regular ⟨.polynomial 21,[10, 252, 239],⟨areaIndex (0,1,4),true,(308773/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[256, 253, 9],⟨areaIndex (0,3,4),true,(81427/250000)⟩⟩, .regular ⟨.polynomial 23,[257, 253, 11],⟨areaIndex (0,3,5),true,(12627/40000)⟩⟩,
   .regular ⟨.polynomial 24,[255, 253, 20],⟨areaIndex (0,4,7),true,(304909/1000000)⟩⟩, .regular ⟨.polynomial 25,[255, 254, 8],⟨areaIndex (0,5,7),true,(141957/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(141957/500000)⟩, ⟨areaIndex (0,4,7),true,(304909/1000000)⟩, ⟨areaIndex (0,3,5),true,(12627/40000)⟩,
   ⟨areaIndex (0,3,4),true,(81427/250000)⟩, ⟨areaIndex (0,1,4),true,(308773/1000000)⟩, ⟨areaIndex (0,1,3),true,(97373/250000)⟩,
   ⟨areaIndex (2,3,5),true,(174441/250000)⟩, ⟨areaIndex (1,3,5),true,(174441/250000)⟩, ⟨areaIndex (1,2,7),true,(11861/125000)⟩,
   ⟨areaIndex (5,7,8),true,(48957/500000)⟩, ⟨areaIndex (2,7,8),true,(67653/500000)⟩, ⟨areaIndex (2,5,7),true,(346421/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 26,[247, 17, 226],⟨areaIndex (1,3,8),true,(64781/200000)⟩⟩, .regular ⟨.polynomial 27,[240, 11, 227],⟨areaIndex (2,3,8),true,(160653/500000)⟩⟩,
   .regular ⟨.polynomial 28,[235, 22, 221],⟨areaIndex (2,5,9),true,(367203/1000000)⟩⟩, .regular ⟨.polynomial 29,[29, 228, 43],⟨areaIndex (3,5,9),true,(94909/250000)⟩⟩,
   .regular ⟨.polynomial 37,[230, 229, 29],⟨areaIndex (3,8,9),true,(290441/1000000)⟩⟩, .regular ⟨.polynomial 30,[274, 12, 271, 258, 38],⟨areaIndex (1,2,5),true,(54521/500000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 253, 267, 13, 39],⟨areaIndex (3,5,7),true,(34937/250000)⟩⟩, .regular ⟨.polynomial 31,[13, 16, 240, 0, 34],⟨areaIndex (3,5,8),true,(129759/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 37, 229, 13, 44, 255, 39],⟨areaIndex (0,7,9),true,(76289/500000)⟩⟩, .regular ⟨.polynomial 33,[5, 32, 6, 8, 246, 251, 196],⟨areaIndex (1,8,9),true,(7223/40000)⟩⟩,
   .regular ⟨.polynomial 38,[270, 7, 5, 40, 47, 243, 197],⟨areaIndex (0,8,9),true,(26813/250000)⟩⟩, .regular ⟨.polynomial 6,[17, 232, 8, 240, 248, 30, 199],⟨areaIndex (2,4,7),true,(140317/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(140317/1000000)⟩, ⟨areaIndex (0,8,9),true,(26813/250000)⟩, ⟨areaIndex (1,8,9),true,(7223/40000)⟩,
   ⟨areaIndex (0,7,9),true,(76289/500000)⟩, ⟨areaIndex (3,5,8),true,(129759/1000000)⟩, ⟨areaIndex (3,5,7),true,(34937/250000)⟩,
   ⟨areaIndex (1,2,5),true,(54521/500000)⟩, ⟨areaIndex (3,8,9),true,(290441/1000000)⟩, ⟨areaIndex (3,5,9),true,(94909/250000)⟩,
   ⟨areaIndex (2,5,9),true,(367203/1000000)⟩, ⟨areaIndex (2,3,8),true,(160653/500000)⟩, ⟨areaIndex (1,3,8),true,(64781/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 39,[265, 52, 19, 33, 6, 237, 199],⟨areaIndex (1,7,9),true,(117329/1000000)⟩⟩, .regular ⟨.polynomial 40,[243, 0, 258, 238, 20, 234, 44],⟨areaIndex (5,7,9),true,(29433/200000)⟩⟩,
   .regular ⟨.polynomial 41,[48, 233, 244, 34, 250, 9, 201],⟨areaIndex (4,8,9),true,(35333/250000)⟩⟩, .regular ⟨.polynomial 9,[275, 271, 7],⟨areaIndex (0,3,5),true,(315759/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[277, 7, 241],⟨areaIndex (0,3,9),true,(169289/500000)⟩⟩, .regular ⟨.polynomial 42,[274, 6, 2],⟨areaIndex (0,4,9),true,(21349/62500)⟩⟩,
   .regular ⟨.polynomial 10,[260, 8, 237],⟨areaIndex (1,5,9),true,(14663/40000)⟩⟩, .regular ⟨.polynomial 11,[258, 7, 248],⟨areaIndex (2,3,4),true,(326317/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[23],⟨areaIndex (0,1,3),false,(168573/250000)⟩⟩, .regular ⟨.polynomial 13,[26],⟨areaIndex (0,3,4),false,(152627/250000)⟩⟩,
   .regular ⟨.polynomial 14,[26],⟨areaIndex (1,3,4),false,(691227/1000000)⟩⟩, .support 36 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [23, 50] ⟨areaIndex (0,2,5),true,(109991/1000000)⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(109991/1000000)⟩, ⟨areaIndex (1,3,4),false,(691227/1000000)⟩, ⟨areaIndex (0,3,4),false,(152627/250000)⟩,
   ⟨areaIndex (0,1,3),false,(168573/250000)⟩, ⟨areaIndex (2,3,4),true,(326317/1000000)⟩, ⟨areaIndex (1,5,9),true,(14663/40000)⟩,
   ⟨areaIndex (0,4,9),true,(21349/62500)⟩, ⟨areaIndex (0,3,9),true,(169289/500000)⟩, ⟨areaIndex (0,3,5),true,(315759/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(35333/250000)⟩, ⟨areaIndex (5,7,9),true,(29433/200000)⟩, ⟨areaIndex (1,7,9),true,(117329/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.support 43 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [19, 48] ⟨areaIndex (1,3,9),true,(3121/25000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[4, 272, 286, 41, 241, 239],⟨areaIndex (0,5,7),false,(708959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 273, 287, 42, 2, 20, 213],⟨areaIndex (2,5,7),false,(3133/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 274, 288, 43, 11, 34],⟨areaIndex (3,5,7),true,(139787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[245, 272, 285, 43, 19, 15, 249],⟨areaIndex (7,8,9),true,(104979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[7, 42, 286, 289, 8, 6],⟨areaIndex (1,3,8),false,(72757/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[4, 39, 285, 286, 299, 24, 38],⟨areaIndex (1,2,8),true,(11919/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[242, 250, 20, 287, 32, 50, 252],⟨areaIndex (4,7,8),true,(23801/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[242, 4, 44, 279, 281, 269, 29],⟨areaIndex (2,7,9),true,(59377/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[243, 25, 275, 32, 282, 270, 30],⟨areaIndex (2,8,9),true,(182697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[4, 260, 51, 281, 279, 264, 256],⟨areaIndex (4,5,7),true,(61359/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[244, 257, 277, 279, 43, 23, 46],⟨areaIndex (2,7,8),true,(16939/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(16939/125000)⟩, ⟨areaIndex (4,5,7),true,(61359/500000)⟩, ⟨areaIndex (2,8,9),true,(182697/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(59377/500000)⟩, ⟨areaIndex (4,7,8),true,(23801/200000)⟩, ⟨areaIndex (1,2,8),true,(11919/125000)⟩,
   ⟨areaIndex (1,3,8),false,(72757/125000)⟩, ⟨areaIndex (7,8,9),true,(104979/1000000)⟩, ⟨areaIndex (3,5,7),true,(139787/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(3133/5000)⟩, ⟨areaIndex (0,5,7),false,(708959/1000000)⟩, ⟨areaIndex (1,3,9),true,(3121/25000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[221, 265, 24, 275, 5, 35, 280],⟨areaIndex (1,7,8),true,(432/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[224, 9, 48, 276, 306, 42, 303],⟨areaIndex (0,1,7),true,(103121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[225, 30, 271, 36, 307, 43, 304],⟨areaIndex (0,1,8),true,(123401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 48, 3, 272, 45, 11],⟨areaIndex (3,5,8),true,(129781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[246, 259, 6, 273, 20, 270, 268],⟨areaIndex (3,4,8),true,(1747/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[246, 262, 266, 270, 48, 286, 22],⟨areaIndex (1,5,7),true,(86713/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[247, 263, 267, 271, 48, 278, 39],⟨areaIndex (2,5,7),true,(43367/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[248, 264, 268, 272, 41, 278, 9],⟨areaIndex (2,7,8),true,(67807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[249, 265, 269, 273, 4, 266, 263],⟨areaIndex (5,7,8),true,(12241/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[233, 31, 270, 17, 298, 39, 294],⟨areaIndex (1,2,7),true,(18979/200000)⟩⟩,
   .regular ⟨.polynomial 18,[272, 1],⟨areaIndex (1,3,5),true,(348889/500000)⟩⟩, .regular ⟨.polynomial 19,[273, 2],⟨areaIndex (2,3,5),true,(348889/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(348889/500000)⟩, ⟨areaIndex (1,3,5),true,(348889/500000)⟩, ⟨areaIndex (1,2,7),true,(18979/200000)⟩,
   ⟨areaIndex (5,7,8),true,(12241/125000)⟩, ⟨areaIndex (2,7,8),true,(67807/500000)⟩, ⟨areaIndex (2,5,7),true,(43367/125000)⟩,
   ⟨areaIndex (1,5,7),true,(86713/250000)⟩, ⟨areaIndex (3,4,8),true,(1747/12500)⟩, ⟨areaIndex (3,5,8),true,(129781/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(123401/1000000)⟩, ⟨areaIndex (0,1,7),true,(103121/500000)⟩, ⟨areaIndex (1,7,8),true,(432/3125)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 20,[10, 309, 295],⟨areaIndex (0,1,3),true,(196121/500000)⟩⟩, .regular ⟨.polynomial 21,[10, 306, 293],⟨areaIndex (0,1,4),true,(309401/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[310, 307, 9],⟨areaIndex (0,3,4),true,(1018/3125)⟩⟩, .regular ⟨.polynomial 23,[311, 307, 11],⟨areaIndex (0,3,5),true,(315781/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[309, 307, 20],⟨areaIndex (0,4,7),true,(61001/200000)⟩⟩, .regular ⟨.polynomial 25,[309, 308, 8],⟨areaIndex (0,5,7),true,(35491/125000)⟩⟩,
   .regular ⟨.polynomial 26,[301, 17, 280],⟨areaIndex (1,3,8),true,(4053/12500)⟩⟩, .regular ⟨.polynomial 27,[294, 11, 281],⟨areaIndex (2,3,8),true,(160807/500000)⟩⟩,
   .regular ⟨.polynomial 28,[289, 22, 275],⟨areaIndex (2,5,9),true,(368697/1000000)⟩⟩, .regular ⟨.polynomial 29,[29, 282, 43],⟨areaIndex (3,5,9),true,(23747/62500)⟩⟩,
   .regular ⟨.polynomial 37,[284, 283, 29],⟨areaIndex (3,8,9),true,(290979/1000000)⟩⟩, .regular ⟨.polynomial 30,[328, 12, 325, 312, 38],⟨areaIndex (1,2,5),true,(54533/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(54533/500000)⟩, ⟨areaIndex (3,8,9),true,(290979/1000000)⟩, ⟨areaIndex (3,5,9),true,(23747/62500)⟩,
   ⟨areaIndex (2,5,9),true,(368697/1000000)⟩, ⟨areaIndex (2,3,8),true,(160807/500000)⟩, ⟨areaIndex (1,3,8),true,(4053/12500)⟩,
   ⟨areaIndex (0,5,7),true,(35491/125000)⟩, ⟨areaIndex (0,4,7),true,(61001/200000)⟩, ⟨areaIndex (0,3,5),true,(315781/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(1018/3125)⟩, ⟨areaIndex (0,1,4),true,(309401/1000000)⟩, ⟨areaIndex (0,1,3),true,(196121/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 0,[8, 307, 321, 13, 39],⟨areaIndex (3,5,7),true,(8737/62500)⟩⟩, .regular ⟨.polynomial 31,[13, 16, 294, 0, 34],⟨areaIndex (3,5,8),true,(129799/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 37, 283, 13, 44, 309, 39],⟨areaIndex (0,7,9),true,(153817/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 32, 6, 8, 300, 305, 250],⟨areaIndex (1,8,9),true,(181283/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[324, 7, 5, 40, 47, 297, 251],⟨areaIndex (0,8,9),true,(107807/1000000)⟩⟩, .regular ⟨.polynomial 6,[17, 286, 8, 294, 302, 30, 253],⟨areaIndex (2,4,7),true,(70251/500000)⟩⟩,
   .regular ⟨.polynomial 39,[319, 52, 19, 33, 6, 291, 253],⟨areaIndex (1,7,9),true,(117633/1000000)⟩⟩, .regular ⟨.polynomial 40,[297, 0, 312, 292, 20, 288, 44],⟨areaIndex (5,7,9),true,(29449/200000)⟩⟩,
   .regular ⟨.polynomial 41,[48, 287, 298, 34, 304, 9, 255],⟨areaIndex (4,8,9),true,(141699/1000000)⟩⟩, .regular ⟨.polynomial 9,[329, 325, 7],⟨areaIndex (0,3,5),true,(315799/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[331, 7, 295],⟨areaIndex (0,3,9),true,(339817/1000000)⟩⟩, .regular ⟨.polynomial 42,[328, 6, 2],⟨areaIndex (0,4,9),true,(171253/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(171253/500000)⟩, ⟨areaIndex (0,3,9),true,(339817/1000000)⟩, ⟨areaIndex (0,3,5),true,(315799/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(141699/1000000)⟩, ⟨areaIndex (5,7,9),true,(29449/200000)⟩, ⟨areaIndex (1,7,9),true,(117633/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(70251/500000)⟩, ⟨areaIndex (0,8,9),true,(107807/1000000)⟩, ⟨areaIndex (1,8,9),true,(181283/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(153817/1000000)⟩, ⟨areaIndex (3,5,8),true,(129799/1000000)⟩, ⟨areaIndex (3,5,7),true,(8737/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 10,[314, 8, 291],⟨areaIndex (1,5,9),true,(367283/1000000)⟩⟩, .regular ⟨.polynomial 11,[312, 7, 302],⟨areaIndex (2,3,4),true,(163251/500000)⟩⟩,
   .regular ⟨.polynomial 13,[23],⟨areaIndex (0,1,3),false,(2107/3125)⟩⟩, .regular ⟨.polynomial 13,[26],⟨areaIndex (0,3,4),false,(303879/500000)⟩⟩,
   .regular ⟨.polynomial 14,[26],⟨areaIndex (1,3,4),false,(690599/1000000)⟩⟩, .support 36 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [23, 50] ⟨areaIndex (0,2,5),true,(55009/500000)⟩,
   .support 43 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [19, 48] ⟨areaIndex (1,3,9),true,(6271/50000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[4, 326, 340, 41, 295, 293],⟨areaIndex (0,5,7),false,(354473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 327, 341, 42, 2, 20, 267],⟨areaIndex (2,5,7),false,(626571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 328, 342, 43, 11, 34],⟨areaIndex (3,5,7),true,(27961/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[299, 326, 339, 43, 19, 15, 303],⟨areaIndex (7,8,9),true,(105199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[7, 42, 340, 343, 8, 6],⟨areaIndex (1,3,8),false,(581161/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(581161/1000000)⟩, ⟨areaIndex (7,8,9),true,(105199/1000000)⟩, ⟨areaIndex (3,5,7),true,(27961/200000)⟩,
   ⟨areaIndex (2,5,7),false,(626571/1000000)⟩, ⟨areaIndex (0,5,7),false,(354473/500000)⟩, ⟨areaIndex (1,3,9),true,(6271/50000)⟩,
   ⟨areaIndex (0,2,5),true,(55009/500000)⟩, ⟨areaIndex (1,3,4),false,(690599/1000000)⟩, ⟨areaIndex (0,3,4),false,(303879/500000)⟩,
   ⟨areaIndex (0,1,3),false,(2107/3125)⟩, ⟨areaIndex (2,3,4),true,(163251/500000)⟩, ⟨areaIndex (1,5,9),true,(367283/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[4, 39, 339, 340, 353, 24, 38],⟨areaIndex (1,2,8),true,(23839/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[296, 304, 20, 341, 32, 50, 306],⟨areaIndex (4,7,8),true,(119041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[296, 4, 44, 333, 335, 323, 29],⟨areaIndex (2,7,9),true,(59447/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[297, 25, 329, 32, 336, 324, 30],⟨areaIndex (2,8,9),true,(183279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[4, 314, 51, 335, 333, 318, 310],⟨areaIndex (4,5,7),true,(30691/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[274, 318, 23, 328, 4, 34, 333],⟨areaIndex (1,7,8),true,(27673/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[277, 8, 47, 329, 359, 41, 356],⟨areaIndex (0,1,7),true,(103731/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[278, 29, 324, 35, 360, 42, 357],⟨areaIndex (0,1,8),true,(123683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 47, 48, 325, 44, 10],⟨areaIndex (3,5,8),true,(129807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[299, 312, 5, 326, 19, 323, 321],⟨areaIndex (3,4,8),true,(139781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[299, 315, 319, 323, 47, 339, 21],⟨areaIndex (1,5,7),true,(346949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[300, 316, 320, 324, 47, 331, 38],⟨areaIndex (2,5,7),true,(173569/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(173569/500000)⟩, ⟨areaIndex (1,5,7),true,(346949/1000000)⟩, ⟨areaIndex (3,4,8),true,(139781/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(129807/1000000)⟩, ⟨areaIndex (0,1,8),true,(123683/1000000)⟩, ⟨areaIndex (0,1,7),true,(103731/500000)⟩,
   ⟨areaIndex (1,7,8),true,(27673/200000)⟩, ⟨areaIndex (4,5,7),true,(30691/250000)⟩, ⟨areaIndex (2,8,9),true,(183279/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(59447/500000)⟩, ⟨areaIndex (4,7,8),true,(119041/1000000)⟩, ⟨areaIndex (1,2,8),true,(23839/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[301, 317, 321, 325, 40, 331, 8],⟨areaIndex (2,7,8),true,(135733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[302, 318, 322, 326, 4, 319, 316],⟨areaIndex (5,7,8),true,(24483/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[286, 30, 323, 16, 351, 38, 347],⟨areaIndex (1,2,7),true,(47449/500000)⟩⟩, .regular ⟨.polynomial 18,[325, 1],⟨areaIndex (1,3,5),true,(348891/500000)⟩⟩,
   .regular ⟨.polynomial 19,[326, 2],⟨areaIndex (2,3,5),true,(348891/500000)⟩⟩, .regular ⟨.polynomial 20,[10, 362, 348],⟨areaIndex (0,1,3),true,(196731/500000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 359, 346],⟨areaIndex (0,1,4),true,(309683/1000000)⟩⟩, .regular ⟨.polynomial 22,[363, 360, 9],⟨areaIndex (0,3,4),true,(325781/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[364, 360, 11],⟨areaIndex (0,3,5),true,(315807/1000000)⟩⟩, .regular ⟨.polynomial 24,[362, 360, 19],⟨areaIndex (0,4,7),true,(305041/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[362, 361, 8],⟨areaIndex (0,5,7),true,(70983/250000)⟩⟩, .regular ⟨.polynomial 26,[354, 17, 333],⟨areaIndex (1,3,8),true,(64873/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(64873/200000)⟩, ⟨areaIndex (0,5,7),true,(70983/250000)⟩, ⟨areaIndex (0,4,7),true,(305041/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(315807/1000000)⟩, ⟨areaIndex (0,3,4),true,(325781/1000000)⟩, ⟨areaIndex (0,1,4),true,(309683/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(196731/500000)⟩, ⟨areaIndex (2,3,5),true,(348891/500000)⟩, ⟨areaIndex (1,3,5),true,(348891/500000)⟩,
   ⟨areaIndex (1,2,7),true,(47449/500000)⟩, ⟨areaIndex (5,7,8),true,(24483/250000)⟩, ⟨areaIndex (2,7,8),true,(135733/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 27,[347, 11, 334],⟨areaIndex (2,3,8),true,(321733/1000000)⟩⟩, .regular ⟨.polynomial 28,[342, 21, 328],⟨areaIndex (2,5,9),true,(369279/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[28, 335, 42],⟨areaIndex (3,5,9),true,(7601/20000)⟩⟩, .regular ⟨.polynomial 37,[337, 336, 28],⟨areaIndex (3,8,9),true,(291199/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[381, 12, 378, 365, 37],⟨areaIndex (1,2,5),true,(54537/500000)⟩⟩, .regular ⟨.polynomial 0,[8, 360, 374, 13, 38],⟨areaIndex (3,5,7),true,(139807/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 16, 347, 0, 33],⟨areaIndex (3,5,8),true,(129813/1000000)⟩⟩, .regular ⟨.polynomial 44,[9, 36, 336, 13, 43, 362, 38],⟨areaIndex (0,7,9),true,(38627/250000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 31, 6, 8, 353, 358, 303],⟨areaIndex (1,8,9),true,(90777/500000)⟩⟩, .regular ⟨.polynomial 38,[377, 7, 5, 39, 46, 350, 304],⟨areaIndex (0,8,9),true,(108029/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[17, 339, 8, 347, 355, 29, 306],⟨areaIndex (2,4,7),true,(140577/1000000)⟩⟩, .regular ⟨.polynomial 39,[372, 51, 19, 32, 6, 344, 306],⟨areaIndex (1,7,9),true,(471/4000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(471/4000)⟩, ⟨areaIndex (2,4,7),true,(140577/1000000)⟩, ⟨areaIndex (0,8,9),true,(108029/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(90777/500000)⟩, ⟨areaIndex (0,7,9),true,(38627/250000)⟩, ⟨areaIndex (3,5,8),true,(129813/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(139807/1000000)⟩, ⟨areaIndex (1,2,5),true,(54537/500000)⟩, ⟨areaIndex (3,8,9),true,(291199/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(7601/20000)⟩, ⟨areaIndex (2,5,9),true,(369279/1000000)⟩, ⟨areaIndex (2,3,8),true,(321733/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 40,[350, 0, 365, 345, 20, 341, 43],⟨areaIndex (5,7,9),true,(29479/200000)⟩⟩, .regular ⟨.polynomial 41,[47, 340, 351, 33, 357, 9, 308],⟨areaIndex (4,8,9),true,(28369/200000)⟩⟩,
   .regular ⟨.polynomial 9,[382, 378, 7],⟨areaIndex (0,3,5),true,(315813/1000000)⟩⟩, .regular ⟨.polynomial 35,[384, 7, 348],⟨areaIndex (0,3,9),true,(85127/250000)⟩⟩,
   .regular ⟨.polynomial 42,[381, 6, 2],⟨areaIndex (0,4,9),true,(171437/500000)⟩⟩, .regular ⟨.polynomial 10,[367, 8, 344],⟨areaIndex (1,5,9),true,(183777/500000)⟩⟩,
   .regular ⟨.polynomial 11,[365, 7, 355],⟨areaIndex (2,3,4),true,(326577/1000000)⟩⟩, .regular ⟨.polynomial 13,[23],⟨areaIndex (0,1,3),false,(674219/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[26],⟨areaIndex (0,3,4),false,(303269/500000)⟩⟩, .regular ⟨.polynomial 14,[26],⟨areaIndex (1,3,4),false,(690317/1000000)⟩⟩,
   .support 36 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [23, 49] ⟨areaIndex (0,2,5),true,(27507/250000)⟩, .support 43 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [19, 47] ⟨areaIndex (1,3,9),true,(12577/100000)⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(12577/100000)⟩, ⟨areaIndex (0,2,5),true,(27507/250000)⟩, ⟨areaIndex (1,3,4),false,(690317/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(303269/500000)⟩, ⟨areaIndex (0,1,3),false,(674219/1000000)⟩, ⟨areaIndex (2,3,4),true,(326577/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(183777/500000)⟩, ⟨areaIndex (0,4,9),true,(171437/500000)⟩, ⟨areaIndex (0,3,9),true,(85127/250000)⟩,
   ⟨areaIndex (0,3,5),true,(315813/1000000)⟩, ⟨areaIndex (4,8,9),true,(28369/200000)⟩, ⟨areaIndex (5,7,9),true,(29479/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[4, 379, 393, 41, 348, 346],⟨areaIndex (0,5,7),false,(708941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 380, 394, 42, 2, 20, 320],⟨areaIndex (2,5,7),false,(1958/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 381, 395, 43, 11, 34],⟨areaIndex (3,5,7),true,(34953/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[352, 379, 392, 43, 19, 15, 356],⟨areaIndex (7,8,9),true,(52657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[7, 42, 393, 396, 8, 6],⟨areaIndex (1,3,8),false,(290381/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[4, 39, 392, 393, 406, 24, 38],⟨areaIndex (1,2,8),true,(95357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[349, 357, 20, 394, 32, 49, 359],⟨areaIndex (4,7,8),true,(59529/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[349, 4, 44, 386, 388, 376, 29],⟨areaIndex (2,7,9),true,(118949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[350, 25, 382, 32, 389, 377, 30],⟨areaIndex (2,8,9),true,(11469/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[4, 367, 51, 388, 386, 371, 363],⟨areaIndex (4,5,7),true,(24557/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[327, 371, 23, 381, 4, 34, 386],⟨areaIndex (1,7,8),true,(69207/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[330, 8, 47, 382, 412, 41, 409],⟨areaIndex (0,1,7),true,(51999/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(51999/250000)⟩, ⟨areaIndex (1,7,8),true,(69207/500000)⟩, ⟨areaIndex (4,5,7),true,(24557/200000)⟩,
   ⟨areaIndex (2,8,9),true,(11469/62500)⟩, ⟨areaIndex (2,7,9),true,(118949/1000000)⟩, ⟨areaIndex (4,7,8),true,(59529/500000)⟩,
   ⟨areaIndex (1,2,8),true,(95357/1000000)⟩, ⟨areaIndex (1,3,8),false,(290381/500000)⟩, ⟨areaIndex (7,8,9),true,(52657/500000)⟩,
   ⟨areaIndex (3,5,7),true,(34953/250000)⟩, ⟨areaIndex (2,5,7),false,(1958/3125)⟩, ⟨areaIndex (0,5,7),false,(708941/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[331, 29, 377, 35, 413, 42, 410],⟨areaIndex (0,1,8),true,(3869/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 47, 48, 378, 44, 10],⟨areaIndex (3,5,8),true,(16227/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[352, 365, 5, 379, 19, 376, 374],⟨areaIndex (3,4,8),true,(139789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[352, 368, 372, 376, 47, 392, 21],⟨areaIndex (1,5,7),true,(69397/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[353, 369, 373, 377, 47, 384, 38],⟨areaIndex (2,5,7),true,(347217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[354, 370, 374, 378, 40, 384, 8],⟨areaIndex (2,7,8),true,(135779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[355, 371, 375, 379, 4, 372, 369],⟨areaIndex (5,7,8),true,(97933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[339, 30, 376, 16, 404, 38, 400],⟨areaIndex (1,2,7),true,(94899/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[378, 1],⟨areaIndex (1,3,5),true,(697783/1000000)⟩⟩, .regular ⟨.polynomial 19,[379, 2],⟨areaIndex (2,3,5),true,(697783/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 415, 401],⟨areaIndex (0,1,3),true,(98499/250000)⟩⟩, .regular ⟨.polynomial 21,[10, 412, 399],⟨areaIndex (0,1,4),true,(19363/62500)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(19363/62500)⟩, ⟨areaIndex (0,1,3),true,(98499/250000)⟩, ⟨areaIndex (2,3,5),true,(697783/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(697783/1000000)⟩, ⟨areaIndex (1,2,7),true,(94899/1000000)⟩, ⟨areaIndex (5,7,8),true,(97933/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(135779/1000000)⟩, ⟨areaIndex (2,5,7),true,(347217/1000000)⟩, ⟨areaIndex (1,5,7),true,(69397/200000)⟩,
   ⟨areaIndex (3,4,8),true,(139789/1000000)⟩, ⟨areaIndex (3,5,8),true,(16227/125000)⟩, ⟨areaIndex (0,1,8),true,(3869/31250)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 22,[416, 413, 9],⟨areaIndex (0,3,4),true,(325789/1000000)⟩⟩, .regular ⟨.polynomial 23,[417, 413, 11],⟨areaIndex (0,3,5),true,(39477/125000)⟩⟩,
   .regular ⟨.polynomial 24,[415, 413, 19],⟨areaIndex (0,4,7),true,(152529/500000)⟩⟩, .regular ⟨.polynomial 25,[415, 414, 8],⟨areaIndex (0,5,7),true,(283933/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[407, 17, 386],⟨areaIndex (1,3,8),true,(162207/500000)⟩⟩, .regular ⟨.polynomial 27,[400, 11, 387],⟨areaIndex (2,3,8),true,(321779/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[395, 21, 381],⟨areaIndex (2,5,9),true,(11547/31250)⟩⟩, .regular ⟨.polynomial 29,[28, 388, 42],⟨areaIndex (3,5,9),true,(380207/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[390, 389, 28],⟨areaIndex (3,8,9),true,(145657/500000)⟩⟩, .regular ⟨.polynomial 30,[434, 12, 431, 418, 37],⟨areaIndex (1,2,5),true,(54539/500000)⟩⟩,
   .regular ⟨.polynomial 0,[8, 413, 427, 13, 38],⟨areaIndex (3,5,7),true,(139813/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 16, 400, 0, 33],⟨areaIndex (3,5,8),true,(129817/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(129817/1000000)⟩, ⟨areaIndex (3,5,7),true,(139813/1000000)⟩, ⟨areaIndex (1,2,5),true,(54539/500000)⟩,
   ⟨areaIndex (3,8,9),true,(145657/500000)⟩, ⟨areaIndex (3,5,9),true,(380207/1000000)⟩, ⟨areaIndex (2,5,9),true,(11547/31250)⟩,
   ⟨areaIndex (2,3,8),true,(321779/1000000)⟩, ⟨areaIndex (1,3,8),true,(162207/500000)⟩, ⟨areaIndex (0,5,7),true,(283933/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(152529/500000)⟩, ⟨areaIndex (0,3,5),true,(39477/125000)⟩, ⟨areaIndex (0,3,4),true,(325789/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 44,[9, 36, 389, 13, 43, 415, 38],⟨areaIndex (0,7,9),true,(3097/20000)⟩⟩, .regular ⟨.polynomial 33,[5, 31, 6, 8, 406, 411, 356],⟨areaIndex (1,8,9),true,(22709/125000)⟩⟩,
   .regular ⟨.polynomial 38,[430, 7, 5, 39, 46, 403, 357],⟨areaIndex (0,8,9),true,(5407/50000)⟩⟩, .regular ⟨.polynomial 6,[17, 392, 8, 400, 408, 29, 359],⟨areaIndex (2,4,7),true,(70303/500000)⟩⟩,
   .regular ⟨.polynomial 39,[425, 51, 19, 32, 6, 397, 359],⟨areaIndex (1,7,9),true,(7363/62500)⟩⟩, .regular ⟨.polynomial 40,[403, 0, 418, 398, 20, 394, 43],⟨areaIndex (5,7,9),true,(18433/125000)⟩⟩,
   .regular ⟨.polynomial 41,[47, 393, 404, 33, 410, 9, 361],⟨areaIndex (4,8,9),true,(141911/1000000)⟩⟩, .regular ⟨.polynomial 9,[435, 431, 7],⟨areaIndex (0,3,5),true,(315817/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[437, 7, 401],⟨areaIndex (0,3,9),true,(6817/20000)⟩⟩, .regular ⟨.polynomial 42,[434, 6, 2],⟨areaIndex (0,4,9),true,(343051/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[420, 8, 397],⟨areaIndex (1,5,9),true,(45959/125000)⟩⟩, .regular ⟨.polynomial 11,[418, 7, 408],⟨areaIndex (2,3,4),true,(163303/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(163303/500000)⟩, ⟨areaIndex (1,5,9),true,(45959/125000)⟩, ⟨areaIndex (0,4,9),true,(343051/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(6817/20000)⟩, ⟨areaIndex (0,3,5),true,(315817/1000000)⟩, ⟨areaIndex (4,8,9),true,(141911/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(18433/125000)⟩, ⟨areaIndex (1,7,9),true,(7363/62500)⟩, ⟨areaIndex (2,4,7),true,(70303/500000)⟩,
   ⟨areaIndex (0,8,9),true,(5407/50000)⟩, ⟨areaIndex (1,8,9),true,(22709/125000)⟩, ⟨areaIndex (0,7,9),true,(3097/20000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 13,[23],⟨areaIndex (0,1,3),false,(674211/1000000)⟩⟩, .regular ⟨.polynomial 13,[26],⟨areaIndex (0,3,4),false,(151501/250000)⟩⟩,
   .regular ⟨.polynomial 14,[26],⟨areaIndex (1,3,4),false,(43137/62500)⟩⟩, .support 36 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [23, 49] ⟨areaIndex (0,2,5),true,(110031/1000000)⟩,
   .support 43 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [19, 47] ⟨areaIndex (1,3,9),true,(125933/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,5, false⟩,[4, 432, 446, 41, 401, 399],⟨areaIndex (0,5,7),false,(708939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[5, 433, 447, 42, 2, 20, 373],⟨areaIndex (2,5,7),false,(125311/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 434, 448, 43, 11, 34],⟨areaIndex (3,5,7),true,(69907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[405, 432, 445, 43, 19, 15, 409],⟨areaIndex (7,8,9),true,(26343/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[7, 42, 446, 449, 8, 6],⟨areaIndex (1,3,8),false,(290293/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[4, 39, 445, 446, 459, 24, 38],⟨areaIndex (1,2,8),true,(47679/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[402, 410, 20, 447, 32, 49, 412],⟨areaIndex (4,7,8),true,(59533/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(59533/500000)⟩, ⟨areaIndex (1,2,8),true,(47679/500000)⟩, ⟨areaIndex (1,3,8),false,(290293/500000)⟩,
   ⟨areaIndex (7,8,9),true,(26343/250000)⟩, ⟨areaIndex (3,5,7),true,(69907/500000)⟩, ⟨areaIndex (2,5,7),false,(125311/200000)⟩,
   ⟨areaIndex (0,5,7),false,(708939/1000000)⟩, ⟨areaIndex (1,3,9),true,(125933/1000000)⟩, ⟨areaIndex (0,2,5),true,(110031/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(43137/62500)⟩, ⟨areaIndex (0,3,4),false,(151501/250000)⟩, ⟨areaIndex (0,1,3),false,(674211/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[402, 4, 44, 439, 441, 429, 29],⟨areaIndex (2,7,9),true,(11897/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[403, 25, 435, 32, 442, 430, 30],⟨areaIndex (2,8,9),true,(22949/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[4, 420, 51, 441, 439, 424, 416],⟨areaIndex (4,5,7),true,(61397/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[380, 424, 23, 434, 4, 34, 439],⟨areaIndex (1,7,8),true,(138433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[383, 8, 47, 435, 465, 41, 462],⟨areaIndex (0,1,7),true,(208227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[384, 29, 430, 35, 466, 42, 463],⟨areaIndex (0,1,8),true,(61931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[11, 47, 48, 431, 44, 10],⟨areaIndex (3,5,8),true,(64909/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[405, 418, 5, 432, 19, 429, 427],⟨areaIndex (3,4,8),true,(8737/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[405, 421, 425, 429, 47, 445, 21],⟨areaIndex (1,5,7),true,(347001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[406, 422, 426, 430, 47, 437, 38],⟨areaIndex (2,5,7),true,(347247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[407, 423, 427, 431, 40, 437, 8],⟨areaIndex (2,7,8),true,(135797/1000000)⟩⟩, .regular ⟨.polynomial 20,[6, 464, 450],⟨areaIndex (0,1,3),true,(394227/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(394227/1000000)⟩, ⟨areaIndex (2,7,8),true,(135797/1000000)⟩, ⟨areaIndex (2,5,7),true,(347247/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(347001/1000000)⟩, ⟨areaIndex (3,4,8),true,(8737/62500)⟩, ⟨areaIndex (3,5,8),true,(64909/500000)⟩,
   ⟨areaIndex (0,1,8),true,(61931/500000)⟩, ⟨areaIndex (0,1,7),true,(208227/1000000)⟩, ⟨areaIndex (1,7,8),true,(138433/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(61397/500000)⟩, ⟨areaIndex (2,8,9),true,(22949/125000)⟩, ⟨areaIndex (2,7,9),true,(11897/100000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 21,[6, 461, 448],⟨areaIndex (0,1,4),true,(154931/500000)⟩⟩, .regular ⟨.polynomial 22,[465, 462, 5],⟨areaIndex (0,3,4),true,(10181/31250)⟩⟩,
   .regular ⟨.polynomial 23,[466, 462, 7],⟨areaIndex (0,3,5),true,(157909/500000)⟩⟩, .regular ⟨.polynomial 24,[464, 462, 15],⟨areaIndex (0,4,7),true,(152533/500000)⟩⟩,
   .regular ⟨.polynomial 26,[455, 12, 434],⟨areaIndex (1,3,8),true,(324433/1000000)⟩⟩, .regular ⟨.polynomial 27,[448, 6, 435],⟨areaIndex (2,3,8),true,(321797/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[443, 16, 429],⟨areaIndex (2,5,9),true,(46199/125000)⟩⟩, .regular ⟨.polynomial 29,[23, 436, 37],⟨areaIndex (3,5,9),true,(190139/500000)⟩⟩,
   .regular ⟨.polynomial 37,[438, 437, 23],⟨areaIndex (3,8,9),true,(72843/250000)⟩⟩, .regular ⟨.polynomial 30,[482, 60, 479, 466, 32],⟨areaIndex (1,2,5),true,(109079/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 461, 475, 61, 33],⟨areaIndex (3,5,7),true,(27963/200000)⟩⟩, .regular ⟨.polynomial 31,[61, 64, 448, 0, 28],⟨areaIndex (3,5,8),true,(129819/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(129819/1000000)⟩, ⟨areaIndex (3,5,7),true,(27963/200000)⟩, ⟨areaIndex (1,2,5),true,(109079/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(72843/250000)⟩, ⟨areaIndex (3,5,9),true,(190139/500000)⟩, ⟨areaIndex (2,5,9),true,(46199/125000)⟩,
   ⟨areaIndex (2,3,8),true,(321797/1000000)⟩, ⟨areaIndex (1,3,8),true,(324433/1000000)⟩, ⟨areaIndex (0,4,7),true,(152533/500000)⟩,
   ⟨areaIndex (0,3,5),true,(157909/500000)⟩, ⟨areaIndex (0,3,4),true,(10181/31250)⟩, ⟨areaIndex (0,1,4),true,(154931/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 44,[8, 31, 437, 12, 38, 463, 33],⟨areaIndex (0,7,9),true,(155007/1000000)⟩⟩, .regular ⟨.polynomial 33,[5, 26, 6, 8, 454, 459, 404],⟨areaIndex (1,8,9),true,(181719/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[478, 7, 5, 34, 41, 451, 405],⟨areaIndex (0,8,9),true,(108193/1000000)⟩⟩, .regular ⟨.polynomial 45,[66, 440, 40, 448, 34, 24, 407],⟨areaIndex (1,4,7),true,(18191/125000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 441, 9, 449, 457, 25, 408],⟨areaIndex (2,4,7),true,(70309/500000)⟩⟩, .regular ⟨.polynomial 39,[474, 47, 68, 28, 7, 446, 408],⟨areaIndex (1,7,9),true,(14729/125000)⟩⟩,
   .regular ⟨.polynomial 40,[452, 0, 467, 447, 69, 443, 39],⟨areaIndex (5,7,9),true,(73747/500000)⟩⟩, .regular ⟨.polynomial 41,[43, 442, 453, 29, 459, 10, 410],⟨areaIndex (4,8,9),true,(141941/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[484, 480, 8],⟨areaIndex (0,3,5),true,(315819/1000000)⟩⟩, .regular ⟨.polynomial 35,[486, 8, 450],⟨areaIndex (0,3,9),true,(341007/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[483, 7, 2],⟨areaIndex (0,4,9),true,(171567/500000)⟩⟩, .regular ⟨.polynomial 46,[474, 7, 456],⟨areaIndex (1,3,4),true,(41441/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(41441/125000)⟩, ⟨areaIndex (0,4,9),true,(171567/500000)⟩, ⟨areaIndex (0,3,9),true,(341007/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(315819/1000000)⟩, ⟨areaIndex (4,8,9),true,(141941/1000000)⟩, ⟨areaIndex (5,7,9),true,(73747/500000)⟩,
   ⟨areaIndex (1,7,9),true,(14729/125000)⟩, ⟨areaIndex (2,4,7),true,(70309/500000)⟩, ⟨areaIndex (1,4,7),true,(18191/125000)⟩,
   ⟨areaIndex (0,8,9),true,(108193/1000000)⟩, ⟨areaIndex (1,8,9),true,(181719/1000000)⟩, ⟨areaIndex (0,7,9),true,(155007/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 10,[470, 10, 447],⟨areaIndex (1,5,9),true,(367719/1000000)⟩⟩, .regular ⟨.polynomial 11,[468, 8, 458],⟨areaIndex (2,3,4),true,(163309/500000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 455, 7],⟨areaIndex (3,5,9),true,(380309/1000000)⟩⟩, .regular ⟨.polynomial 13,[25],⟨areaIndex (0,1,3),false,(21069/31250)⟩⟩,
   .regular ⟨.polynomial 13,[28],⟨areaIndex (0,3,4),false,(605773/1000000)⟩⟩, .regular ⟨.polynomial 14,[28],⟨areaIndex (1,3,4),false,(345069/500000)⟩⟩,
   .support 36 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [74, 47] ⟨areaIndex (0,2,5),true,(110033/1000000)⟩, .support 43 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [22, 45] ⟨areaIndex (1,3,9),true,(15751/125000)⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,7,9, true⟩,[453, 480, 493, 38, 19, 14, 457],⟨areaIndex (7,8,9),true,(105397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[4, 37, 494, 497, 5, 3],⟨areaIndex (1,3,8),false,(58051/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[449, 457, 19, 494, 30, 43, 459],⟨areaIndex (4,7,8),true,(11907/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[449, 24, 38, 486, 488, 476, 28],⟨areaIndex (2,7,9),true,(59489/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(59489/500000)⟩, ⟨areaIndex (4,7,8),true,(11907/100000)⟩, ⟨areaIndex (1,3,8),false,(58051/100000)⟩,
   ⟨areaIndex (7,8,9),true,(105397/1000000)⟩, ⟨areaIndex (1,3,9),true,(15751/125000)⟩, ⟨areaIndex (0,2,5),true,(110033/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(345069/500000)⟩, ⟨areaIndex (0,3,4),false,(605773/1000000)⟩, ⟨areaIndex (0,1,3),false,(21069/31250)⟩,
   ⟨areaIndex (3,5,9),true,(380309/1000000)⟩, ⟨areaIndex (2,3,4),true,(163309/500000)⟩, ⟨areaIndex (1,5,9),true,(367719/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[450, 24, 482, 31, 489, 477, 29],⟨areaIndex (2,8,9),true,(91813/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[3, 467, 45, 488, 486, 471, 463],⟨areaIndex (4,5,7),true,(122797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[427, 471, 21, 481, 51, 33, 486],⟨areaIndex (1,7,8),true,(3461/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[430, 28, 41, 482, 512, 39, 509],⟨areaIndex (0,1,7),true,(8333/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[431, 28, 477, 34, 513, 40, 510],⟨areaIndex (0,1,8),true,(61943/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[451, 464, 4, 478, 15, 475, 473],⟨areaIndex (3,4,8),true,(69897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,1,5, true⟩,[451, 467, 471, 475, 93, 491, 17],⟨areaIndex (1,5,7),true,(5422/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[452, 468, 472, 476, 93, 483, 36],⟨areaIndex (2,5,7),true,(347259/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 509, 495],⟨areaIndex (0,1,3),true,(15773/40000)⟩⟩, .regular ⟨.polynomial 21,[4, 506, 493],⟨areaIndex (0,1,4),true,(154943/500000)⟩⟩,
   .regular ⟨.polynomial 22,[510, 507, 4],⟨areaIndex (0,3,4),true,(162897/500000)⟩⟩, .regular ⟨.polynomial 24,[508, 506, 12],⟨areaIndex (0,4,7),true,(30507/100000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(30507/100000)⟩, ⟨areaIndex (0,3,4),true,(162897/500000)⟩, ⟨areaIndex (0,1,4),true,(154943/500000)⟩,
   ⟨areaIndex (0,1,3),true,(15773/40000)⟩, ⟨areaIndex (2,5,7),true,(347259/1000000)⟩, ⟨areaIndex (1,5,7),true,(5422/15625)⟩,
   ⟨areaIndex (3,4,8),true,(69897/500000)⟩, ⟨areaIndex (0,1,8),true,(61943/500000)⟩, ⟨areaIndex (0,1,7),true,(8333/40000)⟩,
   ⟨areaIndex (1,7,8),true,(3461/25000)⟩, ⟨areaIndex (4,5,7),true,(122797/1000000)⟩, ⟨areaIndex (2,8,9),true,(91813/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 26,[499, 9, 478],⟨areaIndex (1,3,8),true,(8111/25000)⟩⟩, .regular ⟨.polynomial 28,[486, 12, 472],⟨areaIndex (2,5,9),true,(184813/500000)⟩⟩,
   .regular ⟨.polynomial 37,[480, 479, 17],⟨areaIndex (3,8,9),true,(291397/1000000)⟩⟩, .regular ⟨.polynomial 30,[524, 102, 521, 508, 23],⟨areaIndex (1,2,5),true,(2727/25000)⟩⟩,
   .regular ⟨.polynomial 48,[509, 512, 102, 11, 0, 516, 466],⟨areaIndex (0,2,8),true,(106283/1000000)⟩⟩, .regular ⟨.polynomial 44,[5, 21, 478, 8, 30, 504, 23],⟨areaIndex (0,7,9),true,(155077/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[27, 67, 4, 5, 495, 500, 445],⟨areaIndex (1,8,9),true,(181737/1000000)⟩⟩, .regular ⟨.polynomial 38,[519, 5, 4, 24, 33, 492, 446],⟨areaIndex (0,8,9),true,(13527/125000)⟩⟩,
   .regular ⟨.polynomial 49,[32, 6, 488, 4, 24, 496, 447],⟨areaIndex (1,4,9),true,(207421/1000000)⟩⟩, .regular ⟨.polynomial 50,[12, 13, 36, 109, 527, 500, 471],⟨areaIndex (0,2,7),true,(35459/200000)⟩⟩,
   .regular ⟨.polynomial 6,[108, 483, 8, 491, 499, 20, 450],⟨areaIndex (2,4,7),true,(70311/500000)⟩⟩, .regular ⟨.polynomial 39,[516, 40, 110, 23, 7, 488, 450],⟨areaIndex (1,7,9),true,(117841/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(117841/1000000)⟩, ⟨areaIndex (2,4,7),true,(70311/500000)⟩, ⟨areaIndex (0,2,7),true,(35459/200000)⟩,
   ⟨areaIndex (1,4,9),true,(207421/1000000)⟩, ⟨areaIndex (0,8,9),true,(13527/125000)⟩, ⟨areaIndex (1,8,9),true,(181737/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(155077/1000000)⟩, ⟨areaIndex (0,2,8),true,(106283/1000000)⟩, ⟨areaIndex (1,2,5),true,(2727/25000)⟩,
   ⟨areaIndex (3,8,9),true,(291397/1000000)⟩, ⟨areaIndex (2,5,9),true,(184813/500000)⟩, ⟨areaIndex (1,3,8),true,(8111/25000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 40,[494, 0, 509, 489, 111, 485, 30],⟨areaIndex (5,7,9),true,(73753/500000)⟩⟩, .regular ⟨.polynomial 41,[35, 484, 495, 24, 501, 10, 452],⟨areaIndex (4,8,9),true,(70977/500000)⟩⟩,
   .regular ⟨.polynomial 51,[4, 527, 505],⟨areaIndex (0,2,3),true,(72659/200000)⟩⟩, .regular ⟨.polynomial 52,[10, 524, 502],⟨areaIndex (0,2,4),true,(292283/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[529, 10, 493],⟨areaIndex (0,3,9),true,(341077/1000000)⟩⟩, .regular ⟨.polynomial 42,[526, 9, 3],⟨areaIndex (0,4,9),true,(34317/100000)⟩⟩,
   .regular ⟨.polynomial 11,[509, 7, 499],⟨areaIndex (2,3,4),true,(163311/500000)⟩⟩, .regular ⟨.polynomial 13,[20],⟨areaIndex (0,1,3),false,(337103/500000)⟩⟩,
   .regular ⟨.polynomial 13,[23],⟨areaIndex (0,3,4),false,(24227/40000)⟩⟩, .regular ⟨.polynomial 14,[23],⟨areaIndex (1,3,4),false,(345057/500000)⟩⟩,
   .support 43 ⟨areaIndex (3,8,9), areaIndex (1,3,8), areaIndex (1,3,9), (1023/1000)⟩ [19, 36] ⟨areaIndex (1,3,9),true,(126041/1000000)⟩, .regular ⟨.polynomial 17,[4],⟨areaIndex (2,4,5),false,(336689/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(336689/500000)⟩, ⟨areaIndex (1,3,9),true,(126041/1000000)⟩, ⟨areaIndex (1,3,4),false,(345057/500000)⟩,
   ⟨areaIndex (0,3,4),false,(24227/40000)⟩, ⟨areaIndex (0,1,3),false,(337103/500000)⟩, ⟨areaIndex (2,3,4),true,(163311/500000)⟩,
   ⟨areaIndex (0,4,9),true,(34317/100000)⟩, ⟨areaIndex (0,3,9),true,(341077/1000000)⟩, ⟨areaIndex (0,2,4),true,(292283/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(72659/200000)⟩, ⟨areaIndex (4,8,9),true,(70977/500000)⟩, ⟨areaIndex (5,7,9),true,(73753/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[4, 523, 537, 32, 493, 3],⟨areaIndex (0,4,7),false,(27371/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[5, 524, 538, 33, 52, 124],⟨areaIndex (3,5,7),true,(17477/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[5, 32, 535, 538, 6, 4],⟨areaIndex (1,3,8),false,(580477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,4, false⟩,[2, 40, 534, 536, 2],⟨areaIndex (0,4,8),false,(6707/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[491, 499, 20, 536, 28, 38, 501],⟨areaIndex (4,7,8),true,(3721/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[491, 3, 34, 528, 530, 518, 27],⟨areaIndex (2,7,9),true,(118981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[492, 66, 524, 29, 531, 519, 28],⟨areaIndex (2,8,9),true,(183639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, false⟩,[4, 509, 40, 530, 9, 527],⟨areaIndex (1,4,7),false,(113521/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,5, false⟩,[5, 510, 41, 531, 529, 514, 506],⟨areaIndex (4,5,7),true,(122799/1000000)⟩⟩, .support 53 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (20164/15625)⟩ [31, 9] ⟨areaIndex (2,4,9),true,(35351/200000)⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(35351/200000)⟩, ⟨areaIndex (4,5,7),true,(122799/1000000)⟩, ⟨areaIndex (1,4,7),false,(113521/250000)⟩,
   ⟨areaIndex (2,8,9),true,(183639/1000000)⟩, ⟨areaIndex (2,7,9),true,(118981/1000000)⟩, ⟨areaIndex (4,7,8),true,(3721/31250)⟩,
   ⟨areaIndex (0,4,8),false,(6707/20000)⟩, ⟨areaIndex (1,3,8),false,(580477/1000000)⟩, ⟨areaIndex (3,5,7),true,(17477/125000)⟩,
   ⟨areaIndex (0,4,7),false,(27371/50000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(15773/40000)⟩, ⟨areaIndex (0,2,3),true,(72659/200000)⟩,
   ⟨areaIndex (0,2,3),false,(880613105563/1000000000000)⟩, ⟨areaIndex (0,2,4),true,(292283/1000000)⟩, ⟨areaIndex (0,2,8),true,(106283/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(162897/500000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(341077/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),false,(6707/20000)⟩,
   ⟨areaIndex (0,4,9),true,(34317/100000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(155077/1000000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(2727/25000)⟩,
   ⟨areaIndex (1,2,7),true,(94899/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),false,(345057/500000)⟩,
   ⟨areaIndex (1,3,5),true,(697783/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(8111/25000)⟩, ⟨areaIndex (1,3,9),true,(126041/1000000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),false,(113521/250000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(207421/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(117841/1000000)⟩, ⟨areaIndex (1,8,9),true,(181737/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(163311/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),true,(697783/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(70311/500000)⟩, ⟨areaIndex (2,4,9),true,(35351/200000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(184813/500000)⟩, ⟨areaIndex (2,5,9),false,(208489357/250000000)⟩, ⟨areaIndex (2,7,9),true,(118981/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(183639/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(129819/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(291397/1000000)⟩, ⟨areaIndex (4,5,7),true,(122799/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(3721/31250)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(70977/500000)⟩, ⟨areaIndex (5,7,9),true,(73753/500000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hsub : exported.all (state40.contains) = true := by decide +kernel
  intro e he
  exact hb41 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmppmpStage2
