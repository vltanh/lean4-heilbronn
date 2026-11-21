module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmmmpH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmphStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(627547/1000000)), ((21139/200000),(580603/1000000)), ((406669/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((123079/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((924619/2000000),(181481/250000)), ((212863/1000000),(8371/12500)), ((50597/125000),(907/1000)), ((411847/1000000),(217339/250000)), ((71/100),(1)), ((119863/1000000),(565487/1000000))]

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
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,7),false,(134155081257/200000000000)⟩,
   ⟨areaIndex (2,3,7),false,(22979056857/50000000000)⟩, ⟨areaIndex (2,3,5),false,(962179783/1000000000)⟩, ⟨areaIndex (2,3,4),false,(433157209/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(190814829693/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,8),false,(782358381793/1000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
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
   box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (134155081257/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true false
      [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3])] (22979056857/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190814829693/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (782358381793/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (1,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 0 3 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 8 2 3 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 5 1 3 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 3 5 0 1 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 4 7 2 3 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 8 2 3 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 8 9 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,1,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,3,5) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,2,4) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,4,8) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (2,4,5) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,5,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,4,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 7 1 3 4 5

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,3,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,3,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,1,3) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 1 7 2 3 5 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 4 7 0 1 3 5

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,3,4) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,3,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 42, 24],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[9, 43, 22],⟨areaIndex (1,5,8),false,(804171/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 36, 23],⟨areaIndex (2,5,8),false,(38809/50000)⟩⟩, .regular ⟨.polynomial 3,[51, 44, 48, 47, 10],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[48, 41, 46, 43, 3],⟨areaIndex (1,3,7),true,(25833/250000)⟩⟩, .regular ⟨.polynomial 5,[64, 26, 59, 40, 17],⟨areaIndex (2,3,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 29, 50, 39, 11],⟨areaIndex (1,3,9),true,(6693/62500)⟩⟩, .regular ⟨.polynomial 7,[51, 26, 2, 31, 9],⟨areaIndex (1,3,8),true,(55273/500000)⟩⟩,
   .regular ⟨.polynomial 8,[55, 30, 51, 38, 12],⟨areaIndex (1,5,7),true,(18809/200000)⟩⟩, .regular ⟨.polynomial 9,[40, 31, 39, 34, 12],⟨areaIndex (4,5,7),true,(22583/200000)⟩⟩,
   .regular ⟨.polynomial 10,[66, 48, 31, 72, 64, 50, 19],⟨areaIndex (0,5,8),true,(109023/1000000)⟩⟩, .regular ⟨.polynomial 11,[46, 48, 33, 57, 41, 3, 9],⟨areaIndex (2,3,7),true,(31327/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(31327/250000)⟩, ⟨areaIndex (0,5,8),true,(109023/1000000)⟩, ⟨areaIndex (4,5,7),true,(22583/200000)⟩,
   ⟨areaIndex (1,5,7),true,(18809/200000)⟩, ⟨areaIndex (1,3,8),true,(55273/500000)⟩, ⟨areaIndex (1,3,9),true,(6693/62500)⟩,
   ⟨areaIndex (2,3,8),true,(25703/250000)⟩, ⟨areaIndex (1,3,7),true,(25833/250000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(38809/50000)⟩, ⟨areaIndex (1,5,8),false,(804171/1000000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[31, 59, 49, 47, 4, 42, 9],⟨areaIndex (1,3,7),true,(107541/1000000)⟩⟩, .regular ⟨.polynomial 13,[75, 34, 51, 69, 73, 39, 21],⟨areaIndex (0,4,8),true,(22949/200000)⟩⟩,
   .regular ⟨.polynomial 14,[34, 45, 43, 39, 47, 4, 18],⟨areaIndex (4,7,9),true,(118781/1000000)⟩⟩, .regular ⟨.polynomial 15,[50, 31, 44, 39, 48, 32, 15],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩,
   .regular ⟨.polynomial 16,[42, 43, 48, 34, 51, 32, 21],⟨areaIndex (5,8,9),true,(28609/250000)⟩⟩, .regular ⟨.polynomial 17,[74, 72, 5],⟨areaIndex (0,2,3),true,(77827/250000)⟩⟩,
   .regular ⟨.polynomial 18,[72, 7, 39],⟨areaIndex (0,3,5),true,(295023/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 56, 34],⟨areaIndex (1,5,8),true,(56009/200000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 4, 44],⟨areaIndex (2,3,4),true,(317587/1000000)⟩⟩, .regular ⟨.polynomial 21,[52, 51, 11],⟨areaIndex (2,4,5),true,(59783/200000)⟩⟩,
   .regular ⟨.polynomial 22,[43, 40, 5],⟨areaIndex (3,5,9),true,(75109/250000)⟩⟩, .regular ⟨.polynomial 23,[19],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (3,5,9),true,(75109/250000)⟩, ⟨areaIndex (2,4,5),true,(59783/200000)⟩,
   ⟨areaIndex (2,3,4),true,(317587/1000000)⟩, ⟨areaIndex (1,5,8),true,(56009/200000)⟩, ⟨areaIndex (0,3,5),true,(295023/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(77827/250000)⟩, ⟨areaIndex (5,8,9),true,(28609/250000)⟩, ⟨areaIndex (2,4,8),true,(4871/40000)⟩,
   ⟨areaIndex (4,7,9),true,(118781/1000000)⟩, ⟨areaIndex (0,4,8),true,(22949/200000)⟩, ⟨areaIndex (1,3,7),true,(107541/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 24,[60],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(682413/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,3,4),false,(140217/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[41, 56, 78, 85, 81, 6, 45],⟨areaIndex (4,5,7),true,(117477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[41, 50, 18, 83, 91, 38, 69],⟨areaIndex (1,4,8),false,(27319/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[42, 51, 19, 84, 91, 38],⟨areaIndex (1,5,8),false,(771091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[43, 52, 20, 85, 13, 66],⟨areaIndex (2,3,8),true,(53113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[44, 53, 21, 86, 90, 7],⟨areaIndex (2,5,8),false,(705497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[44, 18, 82, 85, 96, 81, 78],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[44, 48, 83, 85, 20, 51, 50],⟨areaIndex (4,7,8),true,(95297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[44, 60, 74, 22, 96, 16, 88],⟨areaIndex (0,5,7),true,(14251/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(14251/125000)⟩, ⟨areaIndex (4,7,8),true,(95297/1000000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(705497/1000000)⟩, ⟨areaIndex (2,3,8),true,(53113/500000)⟩, ⟨areaIndex (1,5,8),false,(771091/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(27319/40000)⟩, ⟨areaIndex (4,5,7),true,(117477/1000000)⟩, ⟨areaIndex (2,3,4),false,(140217/200000)⟩,
   ⟨areaIndex (2,4,5),false,(682413/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[45, 60, 74, 28, 97, 17, 89],⟨areaIndex (0,5,8),true,(6241/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[45, 58, 17, 29, 82, 70, 66],⟨areaIndex (2,8,9),true,(22753/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[8, 3, 75, 77, 82, 30],⟨areaIndex (1,3,7),true,(54777/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[8, 54, 76, 30, 35, 74, 7],⟨areaIndex (2,3,7),true,(10831/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[9, 55, 77, 31, 85, 69, 2],⟨areaIndex (2,7,9),true,(23593/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[47, 55, 77, 32, 79, 58, 57],⟨areaIndex (4,7,8),true,(11113/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[17, 64, 72, 2, 17],⟨areaIndex (3,5,7),false,(10011/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 14, 73, 74, 15, 17],⟨areaIndex (3,4,7),false,(275849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[11, 59, 72, 74, 107, 105, 104],⟨areaIndex (0,1,7),true,(58759/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 3, 64, 69, 89, 6],⟨areaIndex (1,3,8),true,(27091/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[47, 62, 64, 70, 6, 77, 5],⟨areaIndex (2,7,8),true,(21421/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[48, 63, 65, 71, 69, 18, 61],⟨areaIndex (5,7,8),true,(24241/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(24241/200000)⟩, ⟨areaIndex (2,7,8),true,(21421/200000)⟩, ⟨areaIndex (1,3,8),true,(27091/200000)⟩,
   ⟨areaIndex (0,1,7),true,(58759/500000)⟩, ⟨areaIndex (3,4,7),false,(275849/500000)⟩, ⟨areaIndex (3,5,7),false,(10011/15625)⟩,
   ⟨areaIndex (4,7,8),true,(11113/100000)⟩, ⟨areaIndex (2,7,9),true,(23593/200000)⟩, ⟨areaIndex (2,3,7),true,(10831/62500)⟩,
   ⟨areaIndex (1,3,7),true,(54777/500000)⟩, ⟨areaIndex (2,8,9),true,(22753/200000)⟩, ⟨areaIndex (0,5,8),true,(6241/40000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 67, 69, 83, 8],⟨areaIndex (2,3,8),true,(12589/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 68, 70, 82, 78, 8],⟨areaIndex (2,8,9),true,(61811/500000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 69],⟨areaIndex (2,3,5),true,(141391/200000)⟩⟩, .regular ⟨.polynomial 27,[6, 101, 88],⟨areaIndex (0,1,8),true,(151759/500000)⟩⟩,
   .regular ⟨.polynomial 28,[106, 15, 73],⟨areaIndex (0,3,5),true,(13681/40000)⟩⟩, .regular ⟨.polynomial 29,[19, 92, 84],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[63, 8, 78],⟨areaIndex (1,4,8),false,(13317/20000)⟩⟩, .regular ⟨.polynomial 30,[94, 92, 13],⟨areaIndex (1,4,8),true,(29713/100000)⟩⟩,
   .regular ⟨.polynomial 2,[31, 7, 77],⟨areaIndex (2,5,8),false,(68811/100000)⟩⟩, .regular ⟨.polynomial 31,[88, 87, 28],⟨areaIndex (2,4,5),true,(303477/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[88, 17, 72],⟨areaIndex (2,5,9),true,(60793/200000)⟩⟩, .regular ⟨.polynomial 33,[83, 78, 17],⟨areaIndex (3,4,7),true,(29713/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(29713/100000)⟩, ⟨areaIndex (2,5,9),true,(60793/200000)⟩, ⟨areaIndex (2,4,5),true,(303477/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(68811/100000)⟩, ⟨areaIndex (1,4,8),true,(29713/100000)⟩, ⟨areaIndex (1,4,8),false,(13317/20000)⟩,
   ⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,3,5),true,(13681/40000)⟩, ⟨areaIndex (0,1,8),true,(151759/500000)⟩,
   ⟨areaIndex (2,3,5),true,(141391/200000)⟩, ⟨areaIndex (2,8,9),true,(61811/500000)⟩, ⟨areaIndex (2,3,8),true,(12589/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[81, 79, 12],⟨areaIndex (3,5,7),true,(61441/200000)⟩⟩, .regular ⟨.polynomial 3,[7, 54, 106, 105, 68],⟨areaIndex (1,2,3),true,(26983/250000)⟩⟩,
   .regular ⟨.polynomial 4,[106, 99, 16, 101, 7],⟨areaIndex (1,3,7),true,(2317/20000)⟩⟩, .regular ⟨.polynomial 6,[1, 86, 107, 96, 35],⟨areaIndex (1,3,9),true,(33753/250000)⟩⟩,
   .regular ⟨.polynomial 7,[108, 83, 1, 88, 20],⟨areaIndex (1,3,8),true,(34129/250000)⟩⟩, .regular ⟨.polynomial 35,[14, 84, 25, 86, 22],⟨areaIndex (2,3,8),true,(12777/100000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 5, 109, 96, 41],⟨areaIndex (1,5,7),true,(105431/1000000)⟩⟩, .regular ⟨.polynomial 9,[98, 6, 97, 7, 70],⟨areaIndex (4,5,7),true,(30573/250000)⟩⟩,
   .regular ⟨.polynomial 36,[112, 32, 94, 23, 108, 123, 76],⟨areaIndex (0,4,7),true,(100871/1000000)⟩⟩, .regular ⟨.polynomial 12,[88, 45, 106, 18, 4, 99, 12],⟨areaIndex (1,3,7),true,(15959/125000)⟩⟩,
   .regular ⟨.polynomial 14,[47, 101, 11, 10, 103, 2, 45],⟨areaIndex (4,7,9),true,(71461/500000)⟩⟩, .regular ⟨.polynomial 15,[20, 87, 12, 95, 104, 88, 71],⟨areaIndex (2,4,8),true,(63053/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(63053/500000)⟩, ⟨areaIndex (4,7,9),true,(71461/500000)⟩, ⟨areaIndex (1,3,7),true,(15959/125000)⟩,
   ⟨areaIndex (0,4,7),true,(100871/1000000)⟩, ⟨areaIndex (4,5,7),true,(30573/250000)⟩, ⟨areaIndex (1,5,7),true,(105431/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(12777/100000)⟩, ⟨areaIndex (1,3,8),true,(34129/250000)⟩, ⟨areaIndex (1,3,9),true,(33753/250000)⟩,
   ⟨areaIndex (1,3,7),true,(2317/20000)⟩, ⟨areaIndex (1,2,3),true,(26983/250000)⟩, ⟨areaIndex (3,5,7),true,(61441/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[98, 22, 14, 90, 21, 88, 44],⟨areaIndex (5,8,9),true,(75217/500000)⟩⟩, .regular ⟨.polynomial 37,[81, 8, 94],⟨areaIndex (1,5,8),false,(152131/200000)⟩⟩,
   .regular ⟨.polynomial 20,[8, 2, 98],⟨areaIndex (2,3,4),true,(86719/250000)⟩⟩, .regular ⟨.polynomial 38,[50, 9, 96],⟨areaIndex (2,5,8),false,(68623/100000)⟩⟩,
   .regular ⟨.polynomial 21,[107, 106, 8],⟨areaIndex (2,4,5),true,(77073/250000)⟩⟩, .regular ⟨.polynomial 22,[98, 95, 4],⟨areaIndex (3,5,9),true,(168217/500000)⟩⟩,
   .regular ⟨.polynomial 23,[16],⟨areaIndex (1,2,5),true,(26983/250000)⟩⟩, .regular ⟨.polynomial 24,[28],⟨areaIndex (3,4,5),false,(58609/200000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(163281/250000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(172927/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[93, 11, 131, 13, 145, 28, 127],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[92, 107, 27, 18, 144, 30, 136],⟨areaIndex (0,5,8),true,(175737/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(175737/1000000)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (2,3,4),false,(172927/250000)⟩,
   ⟨areaIndex (2,4,5),false,(163281/250000)⟩, ⟨areaIndex (3,4,5),false,(58609/200000)⟩, ⟨areaIndex (1,2,5),true,(26983/250000)⟩,
   ⟨areaIndex (3,5,9),true,(168217/500000)⟩, ⟨areaIndex (2,4,5),true,(77073/250000)⟩, ⟨areaIndex (2,5,8),false,(68623/100000)⟩,
   ⟨areaIndex (2,3,4),true,(86719/250000)⟩, ⟨areaIndex (1,5,8),false,(152131/200000)⟩, ⟨areaIndex (5,8,9),true,(75217/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[10, 36, 121, 17, 22, 33, 18],⟨areaIndex (2,3,7),true,(2299/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[11, 37, 122, 18, 130, 26, 35],⟨areaIndex (2,7,9),true,(123037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[92, 100, 122, 19, 30, 103, 102],⟨areaIndex (4,7,8),true,(112897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[62, 26, 117, 2, 62],⟨areaIndex (3,5,7),false,(1969/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 20, 118, 119, 6, 8],⟨areaIndex (3,4,7),false,(8382/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[13, 41, 42, 119, 152, 150, 37],⟨areaIndex (0,1,7),true,(12153/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 3, 109, 114, 134, 20],⟨areaIndex (1,3,8),true,(142447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[92, 107, 109, 115, 6, 122, 5],⟨areaIndex (2,7,8),true,(13651/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[93, 108, 110, 116, 31, 24, 106],⟨areaIndex (5,7,8),true,(12563/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 112, 114, 42, 8],⟨areaIndex (2,3,8),true,(131493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 113, 115, 127, 35, 8],⟨areaIndex (2,8,9),true,(128571/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 114],⟨areaIndex (2,3,5),true,(354529/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(354529/500000)⟩, ⟨areaIndex (2,8,9),true,(128571/1000000)⟩, ⟨areaIndex (2,3,8),true,(131493/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(12563/100000)⟩, ⟨areaIndex (2,7,8),true,(13651/125000)⟩, ⟨areaIndex (1,3,8),true,(142447/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(12153/100000)⟩, ⟨areaIndex (3,4,7),false,(8382/15625)⟩, ⟨areaIndex (3,5,7),false,(1969/3125)⟩,
   ⟨areaIndex (4,7,8),true,(112897/1000000)⟩, ⟨areaIndex (2,7,9),true,(123037/1000000)⟩, ⟨areaIndex (2,3,7),true,(2299/12500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 39,[6, 151, 26],⟨areaIndex (0,1,3),true,(171101/500000)⟩⟩, .regular ⟨.polynomial 27,[7, 147, 134],⟨areaIndex (0,1,8),true,(30753/100000)⟩⟩,
   .regular ⟨.polynomial 28,[152, 14, 119],⟨areaIndex (0,3,5),true,(361737/1000000)⟩⟩, .regular ⟨.polynomial 29,[16, 138, 130],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩,
   .regular ⟨.polynomial 1,[108, 9, 121],⟨areaIndex (1,5,8),false,(188681/250000)⟩⟩, .regular ⟨.polynomial 30,[140, 138, 14],⟨areaIndex (1,4,8),true,(298897/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[77, 8, 123],⟨areaIndex (2,5,8),false,(682507/1000000)⟩⟩, .regular ⟨.polynomial 32,[133, 17, 117],⟨areaIndex (2,5,9),true,(309037/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[128, 123, 17],⟨areaIndex (3,4,7),true,(298897/1000000)⟩⟩, .regular ⟨.polynomial 34,[126, 124, 12],⟨areaIndex (3,5,7),true,(31163/100000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 42, 151, 150, 113],⟨areaIndex (1,2,3),true,(11757/100000)⟩⟩, .regular ⟨.polynomial 6,[0, 130, 151, 140, 25],⟨areaIndex (1,3,9),true,(140729/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(140729/1000000)⟩, ⟨areaIndex (1,2,3),true,(11757/100000)⟩, ⟨areaIndex (3,5,7),true,(31163/100000)⟩,
   ⟨areaIndex (3,4,7),true,(298897/1000000)⟩, ⟨areaIndex (2,5,9),true,(309037/1000000)⟩, ⟨areaIndex (2,5,8),false,(682507/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(298897/1000000)⟩, ⟨areaIndex (1,5,8),false,(188681/250000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩,
   ⟨areaIndex (0,3,5),true,(361737/1000000)⟩, ⟨areaIndex (0,1,8),true,(30753/100000)⟩, ⟨areaIndex (0,1,3),true,(171101/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[12, 127, 23, 129, 20],⟨areaIndex (2,3,8),true,(131803/1000000)⟩⟩, .regular ⟨.polynomial 8,[30, 3, 152, 139, 84],⟨areaIndex (1,5,7),true,(108243/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[141, 4, 140, 5, 113],⟨areaIndex (4,5,7),true,(24709/200000)⟩⟩, .regular ⟨.polynomial 40,[33, 28, 7, 41, 144, 1, 86],⟨areaIndex (1,7,9),true,(24289/250000)⟩⟩,
   .regular ⟨.polynomial 12,[131, 33, 149, 16, 21, 142, 9],⟨areaIndex (1,3,7),true,(26147/200000)⟩⟩, .regular ⟨.polynomial 41,[16, 2, 14, 152, 174, 8, 121],⟨areaIndex (0,4,7),true,(20949/200000)⟩⟩,
   .regular ⟨.polynomial 14,[36, 145, 10, 9, 147, 3, 89],⟨areaIndex (4,7,9),true,(29801/200000)⟩⟩, .regular ⟨.polynomial 15,[19, 131, 11, 139, 148, 132, 115],⟨areaIndex (2,4,8),true,(63463/500000)⟩⟩,
   .regular ⟨.polynomial 16,[142, 21, 39, 134, 20, 132, 34],⟨areaIndex (5,8,9),true,(38517/250000)⟩⟩, .regular ⟨.polynomial 19,[7, 154, 24],⟨areaIndex (1,5,8),true,(326873/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[9, 2, 142],⟨areaIndex (2,3,4),true,(351729/1000000)⟩⟩, .regular ⟨.polynomial 21,[150, 149, 8],⟨areaIndex (2,4,5),true,(61909/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(61909/200000)⟩, ⟨areaIndex (2,3,4),true,(351729/1000000)⟩, ⟨areaIndex (1,5,8),true,(326873/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(38517/250000)⟩, ⟨areaIndex (2,4,8),true,(63463/500000)⟩, ⟨areaIndex (4,7,9),true,(29801/200000)⟩,
   ⟨areaIndex (0,4,7),true,(20949/200000)⟩, ⟨areaIndex (1,3,7),true,(26147/200000)⟩, ⟨areaIndex (1,7,9),true,(24289/250000)⟩,
   ⟨areaIndex (4,5,7),true,(24709/200000)⟩, ⟨areaIndex (1,5,7),true,(108243/1000000)⟩, ⟨areaIndex (2,3,8),true,(131803/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 22,[141, 138, 3],⟨areaIndex (3,5,9),true,(85017/250000)⟩⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (1,2,5),true,(11757/100000)⟩⟩,
   .regular ⟨.polynomial 24,[26],⟨areaIndex (3,4,5),false,(145471/500000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(648271/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(138091/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[136, 10, 174, 11, 188, 25, 170],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[135, 21, 165, 13, 187, 27, 179],⟨areaIndex (0,5,7),true,(60473/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[136, 151, 25, 36, 188, 28, 180],⟨areaIndex (0,5,8),true,(182817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[136, 149, 10, 37, 6, 103],⟨areaIndex (2,5,8),false,(21259/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[28, 36, 166, 19, 22, 33, 20],⟨areaIndex (2,3,7),true,(12031/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[29, 37, 167, 20, 175, 26, 35],⟨areaIndex (2,7,9),true,(62361/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[137, 145, 19, 21, 29, 148, 147],⟨areaIndex (4,7,8),true,(11307/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(11307/100000)⟩, ⟨areaIndex (2,7,9),true,(62361/500000)⟩, ⟨areaIndex (2,3,7),true,(12031/62500)⟩,
   ⟨areaIndex (2,5,8),false,(21259/31250)⟩, ⟨areaIndex (0,5,8),true,(182817/1000000)⟩, ⟨areaIndex (0,5,7),true,(60473/500000)⟩,
   ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (2,3,4),false,(138091/200000)⟩, ⟨areaIndex (2,4,5),false,(648271/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(145471/500000)⟩, ⟨areaIndex (1,2,5),true,(11757/100000)⟩, ⟨areaIndex (3,5,9),true,(85017/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[107, 26, 162, 2, 107],⟨areaIndex (3,5,7),false,(9711/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 22, 163, 164, 8, 10],⟨areaIndex (3,4,7),false,(53409/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 41, 42, 164, 197, 195, 36],⟨areaIndex (0,1,7),true,(122327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 3, 154, 159, 179, 22],⟨areaIndex (1,3,8),true,(143609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[137, 152, 154, 160, 6, 167, 5],⟨areaIndex (2,7,8),true,(110583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[138, 153, 155, 161, 31, 26, 151],⟨areaIndex (5,7,8),true,(12639/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 157, 159, 42, 8],⟨areaIndex (2,3,8),true,(26981/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 158, 160, 172, 35, 8],⟨areaIndex (2,8,9),true,(130073/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 159],⟨areaIndex (2,3,5),true,(710433/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 191, 178],⟨areaIndex (0,1,8),true,(308327/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[196, 14, 163],⟨areaIndex (0,3,5),true,(368817/1000000)⟩⟩, .regular ⟨.polynomial 29,[17, 182, 174],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,3,5),true,(368817/1000000)⟩, ⟨areaIndex (0,1,8),true,(308327/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(710433/1000000)⟩, ⟨areaIndex (2,8,9),true,(130073/1000000)⟩, ⟨areaIndex (2,3,8),true,(26981/200000)⟩,
   ⟨areaIndex (5,7,8),true,(12639/100000)⟩, ⟨areaIndex (2,7,8),true,(110583/1000000)⟩, ⟨areaIndex (1,3,8),true,(143609/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(122327/1000000)⟩, ⟨areaIndex (3,4,7),false,(53409/100000)⟩, ⟨areaIndex (3,5,7),false,(9711/15625)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 1,[152, 8, 165],⟨areaIndex (1,5,8),false,(376781/500000)⟩⟩, .regular ⟨.polynomial 30,[184, 182, 13],⟨areaIndex (1,4,8),true,(29907/100000)⟩⟩,
   .regular ⟨.polynomial 2,[121, 7, 167],⟨areaIndex (2,5,8),false,(135819/200000)⟩⟩, .regular ⟨.polynomial 32,[177, 16, 161],⟨areaIndex (2,5,9),true,(155361/500000)⟩⟩,
   .regular ⟨.polynomial 33,[172, 167, 16],⟨areaIndex (3,4,7),true,(29907/100000)⟩⟩, .regular ⟨.polynomial 34,[170, 168, 11],⟨areaIndex (3,5,7),true,(31239/100000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 42, 195, 194, 157],⟨areaIndex (1,2,3),true,(119527/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 174, 195, 184, 26],⟨areaIndex (1,3,9),true,(8861/62500)⟩⟩,
   .regular ⟨.polynomial 35,[11, 171, 22, 173, 19],⟨areaIndex (2,3,8),true,(135111/1000000)⟩⟩, .regular ⟨.polynomial 8,[31, 3, 196, 183, 128],⟨areaIndex (1,5,7),true,(111653/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[185, 4, 184, 5, 157],⟨areaIndex (4,5,7),true,(123733/1000000)⟩⟩, .regular ⟨.polynomial 36,[199, 28, 181, 20, 195, 210, 163],⟨areaIndex (0,4,7),true,(53093/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(53093/500000)⟩, ⟨areaIndex (4,5,7),true,(123733/1000000)⟩, ⟨areaIndex (1,5,7),true,(111653/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(135111/1000000)⟩, ⟨areaIndex (1,3,9),true,(8861/62500)⟩, ⟨areaIndex (1,2,3),true,(119527/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(31239/100000)⟩, ⟨areaIndex (3,4,7),true,(29907/100000)⟩, ⟨areaIndex (2,5,9),true,(155361/500000)⟩,
   ⟨areaIndex (2,5,8),false,(135819/200000)⟩, ⟨areaIndex (1,4,8),true,(29907/100000)⟩, ⟨areaIndex (1,5,8),false,(376781/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 40,[35, 30, 8, 43, 189, 2, 131],⟨areaIndex (1,7,9),true,(49667/500000)⟩⟩, .regular ⟨.polynomial 12,[176, 35, 194, 16, 21, 187, 10],⟨areaIndex (1,3,7),true,(133059/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[37, 189, 10, 9, 191, 3, 133],⟨areaIndex (4,7,9),true,(37503/250000)⟩⟩, .regular ⟨.polynomial 15,[18, 175, 11, 183, 192, 176, 159],⟨areaIndex (2,4,8),true,(31819/250000)⟩⟩,
   .regular ⟨.polynomial 16,[186, 20, 40, 178, 19, 176, 35],⟨areaIndex (5,8,9),true,(19363/125000)⟩⟩, .regular ⟨.polynomial 20,[8, 1, 185],⟨areaIndex (2,3,4),true,(355387/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[137, 9, 183],⟨areaIndex (2,5,8),false,(678889/1000000)⟩⟩, .regular ⟨.polynomial 21,[194, 193, 8],⟨areaIndex (2,4,5),true,(309733/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[185, 182, 3],⟨areaIndex (3,5,9),true,(42613/125000)⟩⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (1,2,5),true,(119527/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[25],⟨areaIndex (3,4,5),false,(289567/1000000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(644613/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(644613/1000000)⟩, ⟨areaIndex (3,4,5),false,(289567/1000000)⟩, ⟨areaIndex (1,2,5),true,(119527/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(42613/125000)⟩, ⟨areaIndex (2,4,5),true,(309733/1000000)⟩, ⟨areaIndex (2,5,8),false,(678889/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(355387/1000000)⟩, ⟨areaIndex (5,8,9),true,(19363/125000)⟩, ⟨areaIndex (2,4,8),true,(31819/250000)⟩,
   ⟨areaIndex (4,7,9),true,(37503/250000)⟩, ⟨areaIndex (1,3,7),true,(133059/1000000)⟩, ⟨areaIndex (1,7,9),true,(49667/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 25,[4],⟨areaIndex (2,3,4),false,(690267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[180, 10, 218, 13, 232, 25, 214],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[179, 21, 209, 12, 231, 27, 223],⟨areaIndex (0,5,7),true,(60841/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[26, 33, 208, 17, 20, 30, 18],⟨areaIndex (2,3,7),true,(97381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[27, 34, 209, 18, 217, 24, 32],⟨areaIndex (2,7,9),true,(62681/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[179, 187, 16, 19, 27, 190, 189],⟨areaIndex (4,7,8),true,(113087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[149, 24, 204, 2, 149],⟨areaIndex (3,5,7),false,(309619/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 20, 205, 206, 6, 8],⟨areaIndex (3,4,7),false,(532871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[13, 38, 39, 206, 239, 237, 34],⟨areaIndex (0,1,7),true,(122497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 3, 196, 201, 221, 19],⟨areaIndex (1,3,8),true,(144343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[179, 194, 196, 202, 6, 209, 5],⟨areaIndex (2,7,8),true,(110973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[180, 195, 197, 203, 29, 24, 193],⟨areaIndex (5,7,8),true,(126517/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(126517/1000000)⟩, ⟨areaIndex (2,7,8),true,(110973/1000000)⟩, ⟨areaIndex (1,3,8),true,(144343/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(122497/1000000)⟩, ⟨areaIndex (3,4,7),false,(532871/1000000)⟩, ⟨areaIndex (3,5,7),false,(309619/500000)⟩,
   ⟨areaIndex (4,7,8),true,(113087/1000000)⟩, ⟨areaIndex (2,7,9),true,(62681/500000)⟩, ⟨areaIndex (2,3,7),true,(97381/500000)⟩,
   ⟨areaIndex (0,5,7),true,(60841/500000)⟩, ⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (2,3,4),false,(690267/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 199, 201, 39, 8],⟨areaIndex (2,3,8),true,(67973/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 200, 202, 214, 33, 8],⟨areaIndex (2,8,9),true,(65279/500000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 201],⟨areaIndex (2,3,5),true,(710823/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 222, 214],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[192, 6, 205],⟨areaIndex (1,5,8),false,(188207/250000)⟩⟩, .regular ⟨.polynomial 30,[224, 222, 11],⟨areaIndex (1,4,8),true,(299087/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[161, 5, 207],⟨areaIndex (2,5,8),false,(339027/500000)⟩⟩, .regular ⟨.polynomial 32,[217, 14, 201],⟨areaIndex (2,5,9),true,(155681/500000)⟩⟩,
   .regular ⟨.polynomial 33,[212, 207, 14],⟨areaIndex (3,4,7),true,(299087/1000000)⟩⟩, .regular ⟨.polynomial 34,[210, 208, 9],⟨areaIndex (3,5,7),true,(312517/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 38, 235, 234, 197],⟨areaIndex (1,2,3),true,(119883/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 214, 235, 224, 22],⟨areaIndex (1,3,9),true,(70979/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(70979/500000)⟩, ⟨areaIndex (1,2,3),true,(119883/1000000)⟩, ⟨areaIndex (3,5,7),true,(312517/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(299087/1000000)⟩, ⟨areaIndex (2,5,9),true,(155681/500000)⟩, ⟨areaIndex (2,5,8),false,(339027/500000)⟩,
   ⟨areaIndex (1,4,8),true,(299087/1000000)⟩, ⟨areaIndex (1,5,8),false,(188207/250000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(710823/1000000)⟩, ⟨areaIndex (2,8,9),true,(65279/500000)⟩, ⟨areaIndex (2,3,8),true,(67973/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 35,[9, 211, 20, 213, 17],⟨areaIndex (2,3,8),true,(34001/250000)⟩⟩, .regular ⟨.polynomial 8,[27, 3, 236, 223, 168],⟨areaIndex (1,5,7),true,(14043/125000)⟩⟩,
   .regular ⟨.polynomial 9,[225, 4, 224, 5, 197],⟨areaIndex (4,5,7),true,(123763/1000000)⟩⟩, .regular ⟨.polynomial 36,[239, 24, 221, 18, 235, 250, 203],⟨areaIndex (0,4,7),true,(53359/500000)⟩⟩,
   .regular ⟨.polynomial 40,[31, 26, 8, 38, 229, 2, 171],⟨areaIndex (1,7,9),true,(10041/100000)⟩⟩, .regular ⟨.polynomial 12,[216, 31, 234, 14, 19, 227, 10],⟨areaIndex (1,3,7),true,(66843/500000)⟩⟩,
   .regular ⟨.polynomial 14,[33, 229, 10, 9, 231, 3, 173],⟨areaIndex (4,7,9),true,(150317/1000000)⟩⟩, .regular ⟨.polynomial 15,[16, 215, 11, 223, 232, 216, 199],⟨areaIndex (2,4,8),true,(127393/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 0, 224],⟨areaIndex (2,3,4),true,(356397/1000000)⟩⟩, .regular ⟨.polynomial 21,[232, 231, 6],⟨areaIndex (2,4,5),true,(309763/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11],⟨areaIndex (1,2,5),true,(119883/1000000)⟩⟩, .regular ⟨.polynomial 24,[20],⟨areaIndex (3,4,5),false,(289177/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(289177/1000000)⟩, ⟨areaIndex (1,2,5),true,(119883/1000000)⟩, ⟨areaIndex (2,4,5),true,(309763/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(356397/1000000)⟩, ⟨areaIndex (2,4,8),true,(127393/1000000)⟩, ⟨areaIndex (4,7,9),true,(150317/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(66843/500000)⟩, ⟨areaIndex (1,7,9),true,(10041/100000)⟩, ⟨areaIndex (0,4,7),true,(53359/500000)⟩,
   ⟨areaIndex (4,5,7),true,(123763/1000000)⟩, ⟨areaIndex (1,5,7),true,(14043/125000)⟩, ⟨areaIndex (2,3,8),true,(34001/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,5),false,(643603/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(690237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[217, 7, 255, 10, 269, 22, 251],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[22, 27, 244, 13, 16, 24, 14],⟨areaIndex (2,3,7),true,(19529/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[23, 28, 245, 14, 253, 20, 26],⟨areaIndex (2,7,9),true,(125579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[215, 223, 12, 15, 23, 226, 225],⟨areaIndex (4,7,8),true,(1767/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[185, 20, 240, 2, 185],⟨areaIndex (3,5,7),false,(61871/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 16, 241, 242, 5, 7],⟨areaIndex (3,4,7),false,(266273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[0, 2, 231, 236, 256, 14],⟨areaIndex (1,3,8),true,(144541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[214, 229, 231, 237, 5, 244, 4],⟨areaIndex (2,7,8),true,(111073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[215, 230, 232, 238, 24, 19, 228],⟨areaIndex (5,7,8),true,(63269/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 0, 234, 236, 32, 7],⟨areaIndex (2,3,8),true,(681/5000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(681/5000)⟩, ⟨areaIndex (5,7,8),true,(63269/500000)⟩, ⟨areaIndex (2,7,8),true,(111073/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(144541/1000000)⟩, ⟨areaIndex (3,4,7),false,(266273/500000)⟩, ⟨areaIndex (3,5,7),false,(61871/100000)⟩,
   ⟨areaIndex (4,7,8),true,(1767/15625)⟩, ⟨areaIndex (2,7,9),true,(125579/1000000)⟩, ⟨areaIndex (2,3,7),true,(19529/100000)⟩,
   ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (2,3,4),false,(690237/1000000)⟩, ⟨areaIndex (2,4,5),false,(643603/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 1, 235, 237, 249, 28, 7],⟨areaIndex (2,8,9),true,(130719/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 236],⟨areaIndex (2,3,5),true,(710923/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 257, 249],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 1,[227, 6, 240],⟨areaIndex (1,5,8),false,(75263/100000)⟩⟩,
   .regular ⟨.polynomial 2,[195, 4, 241],⟨areaIndex (2,5,8),false,(3389/5000)⟩⟩, .regular ⟨.polynomial 32,[251, 12, 235],⟨areaIndex (2,5,9),true,(311579/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[246, 241, 12],⟨areaIndex (3,4,7),true,(18693/62500)⟩⟩, .regular ⟨.polynomial 34,[244, 242, 8],⟨areaIndex (3,5,7),true,(156269/500000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 32, 269, 268, 231],⟨areaIndex (1,2,3),true,(23989/200000)⟩⟩, .regular ⟨.polynomial 6,[0, 248, 269, 258, 19],⟨areaIndex (1,3,9),true,(141989/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 245, 18, 247, 15],⟨areaIndex (2,3,8),true,(27243/200000)⟩⟩, .regular ⟨.polynomial 8,[24, 3, 270, 257, 202],⟨areaIndex (1,5,7),true,(112469/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(112469/1000000)⟩, ⟨areaIndex (2,3,8),true,(27243/200000)⟩, ⟨areaIndex (1,3,9),true,(141989/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(23989/200000)⟩, ⟨areaIndex (3,5,7),true,(156269/500000)⟩, ⟨areaIndex (3,4,7),true,(18693/62500)⟩,
   ⟨areaIndex (2,5,9),true,(311579/1000000)⟩, ⟨areaIndex (2,5,8),false,(3389/5000)⟩, ⟨areaIndex (1,5,8),false,(75263/100000)⟩,
   ⟨areaIndex (1,2,4),true,(12039/40000)⟩, ⟨areaIndex (2,3,5),true,(710923/1000000)⟩, ⟨areaIndex (2,8,9),true,(130719/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 9,[259, 4, 258, 5, 231],⟨areaIndex (4,5,7),true,(123767/1000000)⟩⟩, .regular ⟨.polynomial 12,[248, 26, 266, 11, 16, 259, 8],⟨areaIndex (1,3,7),true,(66913/500000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 246, 8, 254, 263, 247, 230],⟨areaIndex (2,4,8),true,(12743/100000)⟩⟩, .regular ⟨.polynomial 20,[4, 0, 255],⟨areaIndex (2,3,4),true,(71329/200000)⟩⟩,
   .regular ⟨.polynomial 21,[263, 262, 3],⟨areaIndex (2,4,5),true,(309767/1000000)⟩⟩, .regular ⟨.polynomial 23,[8],⟨areaIndex (1,2,5),true,(23989/200000)⟩⟩,
   .regular ⟨.polynomial 24,[16],⟨areaIndex (3,4,5),false,(289077/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,5),false,(128671/200000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(690233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[17, 22, 274, 9, 12, 19, 10],⟨areaIndex (2,3,7),true,(195401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[18, 23, 275, 10, 283, 16, 21],⟨areaIndex (2,7,9),true,(25129/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[214, 15, 269, 1, 5, 282],⟨areaIndex (1,5,7),true,(112491/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(112491/1000000)⟩, ⟨areaIndex (2,7,9),true,(25129/200000)⟩, ⟨areaIndex (2,3,7),true,(195401/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(690233/1000000)⟩, ⟨areaIndex (2,4,5),false,(128671/200000)⟩, ⟨areaIndex (3,4,5),false,(289077/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(23989/200000)⟩, ⟨areaIndex (2,4,5),true,(309767/1000000)⟩, ⟨areaIndex (2,3,4),true,(71329/200000)⟩,
   ⟨areaIndex (2,4,8),true,(12743/100000)⟩, ⟨areaIndex (1,3,7),true,(66913/500000)⟩, ⟨areaIndex (4,5,7),true,(123767/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[215, 16, 270, 2, 215],⟨areaIndex (3,5,7),false,(618599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[5, 12, 271, 272, 4, 6],⟨areaIndex (3,4,7),false,(133117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[0, 32, 261, 266, 286, 12],⟨areaIndex (1,3,8),true,(72293/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[244, 259, 261, 267, 5, 274, 4],⟨areaIndex (2,7,8),true,(13887/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[245, 260, 262, 268, 20, 15, 258],⟨areaIndex (5,7,8),true,(63271/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 0, 264, 266, 27, 7],⟨areaIndex (2,3,8),true,(2129/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 1, 265, 267, 279, 24, 7],⟨areaIndex (2,8,9),true,(8173/62500)⟩⟩, .regular ⟨.polynomial 26,[3, 266],⟨areaIndex (2,3,5),true,(355473/500000)⟩⟩,
   .regular ⟨.polynomial 1,[256, 5, 269],⟨areaIndex (1,5,8),false,(150517/200000)⟩⟩, .regular ⟨.polynomial 2,[224, 3, 270],⟨areaIndex (2,5,8),false,(42359/62500)⟩⟩,
   .regular ⟨.polynomial 32,[280, 11, 264],⟨areaIndex (2,5,9),true,(62329/200000)⟩⟩, .regular ⟨.polynomial 34,[272, 270, 6],⟨areaIndex (3,5,7),true,(156271/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(156271/500000)⟩, ⟨areaIndex (2,5,9),true,(62329/200000)⟩, ⟨areaIndex (2,5,8),false,(42359/62500)⟩,
   ⟨areaIndex (1,5,8),false,(150517/200000)⟩, ⟨areaIndex (2,3,5),true,(355473/500000)⟩, ⟨areaIndex (2,8,9),true,(8173/62500)⟩,
   ⟨areaIndex (2,3,8),true,(2129/15625)⟩, ⟨areaIndex (5,7,8),true,(63271/500000)⟩, ⟨areaIndex (2,7,8),true,(13887/125000)⟩,
   ⟨areaIndex (1,3,8),true,(72293/500000)⟩, ⟨areaIndex (3,4,7),false,(133117/250000)⟩, ⟨areaIndex (3,5,7),false,(618599/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 3,[33, 26, 297, 296, 259],⟨areaIndex (1,2,3),true,(23991/200000)⟩⟩, .regular ⟨.polynomial 6,[0, 276, 297, 286, 16],⟨areaIndex (1,3,9),true,(70997/500000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 273, 16, 275, 13],⟨areaIndex (2,3,8),true,(136259/1000000)⟩⟩, .regular ⟨.polynomial 9,[286, 3, 285, 32, 258],⟨areaIndex (4,5,7),true,(15471/125000)⟩⟩,
   .regular ⟨.polynomial 12,[275, 22, 293, 8, 13, 286, 6],⟨areaIndex (1,3,7),true,(66927/500000)⟩⟩, .regular ⟨.polynomial 15,[9, 273, 6, 281, 290, 274, 257],⟨areaIndex (2,4,8),true,(1593/12500)⟩⟩,
   .regular ⟨.polynomial 20,[3, 0, 282],⟨areaIndex (2,3,4),true,(356699/1000000)⟩⟩, .regular ⟨.polynomial 21,[290, 289, 3],⟨areaIndex (2,4,5),true,(38721/125000)⟩⟩,
   .regular ⟨.polynomial 23,[7],⟨areaIndex (1,2,5),true,(23991/200000)⟩⟩, .regular ⟨.polynomial 24,[13],⟨areaIndex (3,4,5),false,(144527/500000)⟩⟩,
   .regular ⟨.polynomial 25,[3],⟨areaIndex (2,4,5),false,(643301/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (2,3,4),false,(86279/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(86279/125000)⟩, ⟨areaIndex (2,4,5),false,(643301/1000000)⟩, ⟨areaIndex (3,4,5),false,(144527/500000)⟩,
   ⟨areaIndex (1,2,5),true,(23991/200000)⟩, ⟨areaIndex (2,4,5),true,(38721/125000)⟩, ⟨areaIndex (2,3,4),true,(356699/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(1593/12500)⟩, ⟨areaIndex (1,3,7),true,(66927/500000)⟩, ⟨areaIndex (4,5,7),true,(15471/125000)⟩,
   ⟨areaIndex (2,3,8),true,(136259/1000000)⟩, ⟨areaIndex (1,3,9),true,(70997/500000)⟩, ⟨areaIndex (1,2,3),true,(23991/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[15, 19, 301, 24, 11, 16, 9],⟨areaIndex (2,3,7),true,(195423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[16, 20, 302, 25, 310, 14, 18],⟨areaIndex (2,7,9),true,(3927/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[241, 14, 296, 1, 5, 309],⟨areaIndex (1,5,7),true,(22499/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[242, 15, 297, 2, 242],⟨areaIndex (3,5,7),false,(618577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[5, 12, 298, 299, 4, 6],⟨areaIndex (3,4,7),false,(532451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[0, 59, 288, 293, 313, 12],⟨areaIndex (1,3,8),true,(36149/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[271, 286, 288, 294, 5, 301, 4],⟨areaIndex (2,7,8),true,(55551/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 26, 290, 292, 304, 20, 5],⟨areaIndex (2,8,9),true,(130783/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[1, 291],⟨areaIndex (2,3,5),true,(88869/125000)⟩⟩, .regular ⟨.polynomial 1,[281, 3, 294],⟨areaIndex (1,5,8),false,(30103/40000)⟩⟩,
   .regular ⟨.polynomial 32,[304, 8, 288],⟨areaIndex (2,5,9),true,(19479/62500)⟩⟩, .regular ⟨.polynomial 3,[56, 21, 320, 319, 282],⟨areaIndex (1,2,3),true,(119957/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(119957/1000000)⟩, ⟨areaIndex (2,5,9),true,(19479/62500)⟩, ⟨areaIndex (1,5,8),false,(30103/40000)⟩,
   ⟨areaIndex (2,3,5),true,(88869/125000)⟩, ⟨areaIndex (2,8,9),true,(130783/1000000)⟩, ⟨areaIndex (2,7,8),true,(55551/500000)⟩,
   ⟨areaIndex (1,3,8),true,(36149/250000)⟩, ⟨areaIndex (3,4,7),false,(532451/1000000)⟩, ⟨areaIndex (3,5,7),false,(618577/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(22499/200000)⟩, ⟨areaIndex (2,7,9),true,(3927/31250)⟩, ⟨areaIndex (2,3,7),true,(195423/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 35,[3, 295, 11, 297, 8],⟨areaIndex (2,3,8),true,(136269/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 293, 2, 301, 310, 294, 277],⟨areaIndex (2,4,8),true,(127443/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[304, 6, 18, 296, 5, 294, 14],⟨areaIndex (5,8,9),true,(3103/20000)⟩⟩, .regular ⟨.polynomial 22,[300, 297, 0],⟨areaIndex (3,5,9),true,(6823/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[6, 35, 317, 13, 4, 7, 3],⟨areaIndex (2,3,7),true,(195427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[7, 36, 318, 14, 326, 6, 9],⟨areaIndex (2,7,9),true,(125669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[257, 30, 312, 1, 257],⟨areaIndex (3,5,7),false,(618573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[284, 299, 301, 307, 2, 314, 1],⟨areaIndex (2,7,8),true,(111103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 39, 303, 305, 11, 3],⟨areaIndex (2,3,8),true,(13627/100000)⟩⟩, .regular ⟨.polynomial 26,[1, 304],⟨areaIndex (2,3,5),true,(710953/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[1, 8, 310],⟨areaIndex (2,3,4),true,(356713/1000000)⟩⟩, .regular ⟨.polynomial 25,[0],⟨areaIndex (2,4,5),false,(643287/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(643287/1000000)⟩, ⟨areaIndex (2,3,4),true,(356713/1000000)⟩, ⟨areaIndex (2,3,5),true,(710953/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(13627/100000)⟩, ⟨areaIndex (2,7,8),true,(111103/1000000)⟩, ⟨areaIndex (3,5,7),false,(618573/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(125669/1000000)⟩, ⟨areaIndex (2,3,7),true,(195427/1000000)⟩, ⟨areaIndex (3,5,9),true,(6823/20000)⟩,
   ⟨areaIndex (5,8,9),true,(3103/20000)⟩, ⟨areaIndex (2,4,8),true,(127443/1000000)⟩, ⟨areaIndex (2,3,8),true,(136269/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[0, 32, 318, 319, 321, 311, 8],⟨areaIndex (3,7,9),true,(31153/200000)⟩⟩, .regular ⟨.polynomial 43,[344, 338, 0],⟨areaIndex (0,3,9),true,(68353/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(68353/200000)⟩, ⟨areaIndex (3,7,9),true,(31153/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(68353/200000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(710953/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(18693/62500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmphStage0
