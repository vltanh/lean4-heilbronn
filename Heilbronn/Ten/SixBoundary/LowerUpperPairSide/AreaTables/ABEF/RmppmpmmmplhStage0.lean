module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmmmpLH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmplhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((74741/200000),(627547/1000000)), ((21139/200000),(580603/1000000)), ((406669/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((123079/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(924619/2000000)), ((212863/1000000),(663741/1000000)), ((50597/125000),(907/1000)), ((411847/1000000),(217339/250000)), ((71/100),(1)), ((119863/1000000),(565487/1000000))]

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
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(962179783/1000000000)⟩,
   ⟨areaIndex (2,3,4),false,(433157209/500000000)⟩, ⟨areaIndex (1,5,9),false,(190814829693/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,5,9),false,(125259/200000)⟩,
   ⟨areaIndex (0,4,9),false,(193840167099/250000000000)⟩, ⟨areaIndex (0,3,5),false,(125259/200000)⟩, ⟨areaIndex (0,3,4),false,(6218283293/10000000000)⟩,
   ⟨areaIndex (0,2,8),false,(782358381793/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(110425453443/200000000000)⟩, ⟨areaIndex (0,2,3),false,(873906337381/1000000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(19544541597/50000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(3781716707/10000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[5, 12]), ((-1),[0, 12])] (125259/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (193840167099/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (125259/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (6218283293/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (110425453443/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (873906337381/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (19544541597/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (3781716707/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 5 1 3 4 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 4 7 2 3 5 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 4 8 0 1 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 8 2 3 5 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 8 9 2 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,3,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,5,7,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,5,8,9)

def clause14 : Clause := [(relation14.index facts false).getD []]

def terms15 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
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

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,3,5) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,3,9) 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (1,2,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,4,8) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (2,4,5) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,5,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (3,4,7) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (3,5,7) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 7 2 3 5 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 5 1 3 7 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 2 7 0 1 3 5

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 4 7 0 1 3 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,4,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[(2,5,9),(0,5,9)]), ((1023/1000),[(2,5,9)]), ((1023/1000),[(0,2,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation36 : Relation := .fan (3,4,9) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (3,5,9) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,2,3,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,5,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[46, 41, 44, 43, 5],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 1,[61, 27, 53, 44, 12],⟨areaIndex (1,3,8),true,(5011/31250)⟩⟩,
   .regular ⟨.polynomial 2,[59, 25, 54, 38, 12],⟨areaIndex (2,3,8),true,(161097/1000000)⟩⟩, .regular ⟨.polynomial 3,[2, 28, 46, 38, 6],⟨areaIndex (1,3,9),true,(6693/62500)⟩⟩,
   .regular ⟨.polynomial 4,[63, 32, 55, 47, 15],⟨areaIndex (1,4,5),true,(119601/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 29, 47, 37, 7],⟨areaIndex (1,5,7),true,(18809/200000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 64, 45, 60, 4, 57, 13],⟨areaIndex (0,5,8),true,(113387/1000000)⟩⟩, .regular ⟨.polynomial 7,[29, 40, 38, 34, 42, 26, 9],⟨areaIndex (4,7,9),true,(14607/125000)⟩⟩,
   .regular ⟨.polynomial 8,[68, 26, 62, 47, 66, 34, 14],⟨areaIndex (0,4,8),true,(122867/1000000)⟩⟩, .regular ⟨.polynomial 9,[45, 26, 40, 35, 44, 27, 9],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 39, 44, 30, 46, 27, 13],⟨areaIndex (5,8,9),true,(28609/250000)⟩⟩, .regular ⟨.polynomial 11,[63, 4, 34],⟨areaIndex (0,3,5),true,(299387/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(299387/1000000)⟩, ⟨areaIndex (5,8,9),true,(28609/250000)⟩, ⟨areaIndex (2,4,8),true,(4871/40000)⟩,
   ⟨areaIndex (0,4,8),true,(122867/1000000)⟩, ⟨areaIndex (4,7,9),true,(14607/125000)⟩, ⟨areaIndex (0,5,8),true,(113387/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(18809/200000)⟩, ⟨areaIndex (1,4,5),true,(119601/1000000)⟩, ⟨areaIndex (1,3,9),true,(6693/62500)⟩,
   ⟨areaIndex (2,3,8),true,(161097/1000000)⟩, ⟨areaIndex (1,3,8),true,(5011/31250)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[6, 50, 28],⟨areaIndex (1,5,8),true,(56009/200000)⟩⟩, .regular ⟨.polynomial 13,[10, 3, 39],⟨areaIndex (2,3,4),true,(5873/15625)⟩⟩,
   .regular ⟨.polynomial 14,[37, 34, 3],⟨areaIndex (3,5,9),true,(75109/250000)⟩⟩, .regular ⟨.polynomial 15,[14],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[44],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,5),false,(9752/15625)⟩⟩,
   .regular ⟨.polynomial 17,[52],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[31, 49, 67, 74, 70, 53, 37],⟨areaIndex (4,5,7),true,(11511/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[30, 43, 13, 72, 34, 33],⟨areaIndex (0,2,8),false,(696357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[31, 44, 14, 73, 80, 28, 16],⟨areaIndex (1,4,8),false,(74407/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[32, 45, 15, 74, 80, 28],⟨areaIndex (1,5,8),false,(85287/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[33, 46, 16, 75, 79, 6],⟨areaIndex (2,5,8),false,(311913/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(311913/500000)⟩, ⟨areaIndex (1,5,8),false,(85287/125000)⟩, ⟨areaIndex (1,4,8),false,(74407/125000)⟩,
   ⟨areaIndex (0,2,8),false,(696357/1000000)⟩, ⟨areaIndex (4,5,7),true,(11511/100000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),false,(9752/15625)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(75109/250000)⟩, ⟨areaIndex (2,3,4),true,(5873/15625)⟩, ⟨areaIndex (1,5,8),true,(56009/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[33, 16, 71, 74, 85, 70, 68],⟨areaIndex (1,2,7),true,(115309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[33, 40, 72, 74, 16, 43, 42],⟨areaIndex (4,7,8),true,(19487/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[33, 52, 65, 24, 84, 14, 77],⟨areaIndex (0,5,8),true,(157387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[33, 50, 14, 25, 71, 62, 58],⟨areaIndex (2,8,9),true,(123121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[6, 2, 66, 68, 71, 26],⟨areaIndex (1,3,7),true,(133479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[6, 45, 67, 23, 28, 65, 26],⟨areaIndex (2,3,7),true,(47561/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[7, 46, 68, 24, 74, 61, 2],⟨areaIndex (2,7,9),true,(15313/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[35, 46, 68, 25, 70, 49, 48],⟨areaIndex (4,7,8),true,(11113/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 12, 64, 65, 15, 60],⟨areaIndex (3,5,7),false,(311421/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 13, 65, 66, 68, 58, 18],⟨areaIndex (3,7,9),true,(1213/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[35, 51, 54, 60, 4, 67, 3],⟨areaIndex (2,7,8),true,(3437/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[36, 52, 55, 61, 59, 15, 50],⟨areaIndex (5,7,8),true,(120887/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(120887/1000000)⟩, ⟨areaIndex (2,7,8),true,(3437/31250)⟩, ⟨areaIndex (3,7,9),true,(1213/8000)⟩,
   ⟨areaIndex (3,5,7),false,(311421/500000)⟩, ⟨areaIndex (4,7,8),true,(11113/100000)⟩, ⟨areaIndex (2,7,9),true,(15313/125000)⟩,
   ⟨areaIndex (2,3,7),true,(47561/250000)⟩, ⟨areaIndex (1,3,7),true,(133479/1000000)⟩, ⟨areaIndex (2,8,9),true,(123121/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(157387/1000000)⟩, ⟨areaIndex (4,7,8),true,(19487/200000)⟩, ⟨areaIndex (1,2,7),true,(115309/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 57, 59, 71, 67, 5],⟨areaIndex (2,8,9),true,(62589/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 58],⟨areaIndex (2,3,5),true,(354917/500000)⟩⟩,
   .regular ⟨.polynomial 19,[90, 11, 61],⟨areaIndex (0,3,5),true,(343387/1000000)⟩⟩, .regular ⟨.polynomial 20,[92, 86, 5],⟨areaIndex (0,3,9),true,(2701/8000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 80, 73],⟨areaIndex (1,2,4),true,(301309/1000000)⟩⟩, .regular ⟨.polynomial 22,[81, 79, 9],⟨areaIndex (1,4,8),true,(29713/100000)⟩⟩,
   .regular ⟨.polynomial 23,[75, 74, 22],⟨areaIndex (2,4,5),true,(30111/100000)⟩⟩, .regular ⟨.polynomial 24,[75, 12, 58],⟨areaIndex (2,5,9),true,(38563/125000)⟩⟩,
   .regular ⟨.polynomial 25,[70, 65, 12],⟨areaIndex (3,4,7),true,(29713/100000)⟩⟩, .regular ⟨.polynomial 26,[68, 66, 9],⟨areaIndex (3,5,7),true,(306887/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[5, 42, 90, 89, 51],⟨areaIndex (1,2,3),true,(433/4000)⟩⟩, .regular ⟨.polynomial 2,[104, 70, 99, 9, 57],⟨areaIndex (2,3,8),true,(163449/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(163449/1000000)⟩, ⟨areaIndex (1,2,3),true,(433/4000)⟩, ⟨areaIndex (3,5,7),true,(306887/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(29713/100000)⟩, ⟨areaIndex (2,5,9),true,(38563/125000)⟩, ⟨areaIndex (2,4,5),true,(30111/100000)⟩,
   ⟨areaIndex (1,4,8),true,(29713/100000)⟩, ⟨areaIndex (1,2,4),true,(301309/1000000)⟩, ⟨areaIndex (0,3,9),true,(2701/8000)⟩,
   ⟨areaIndex (0,3,5),true,(343387/1000000)⟩, ⟨areaIndex (2,3,5),true,(354917/500000)⟩, ⟨areaIndex (2,8,9),true,(62589/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[100, 33, 8, 71, 58],⟨areaIndex (3,8,9),true,(94747/1000000)⟩⟩, .regular ⟨.polynomial 3,[2, 74, 92, 84, 30],⟨areaIndex (1,3,9),true,(65703/500000)⟩⟩,
   .regular ⟨.polynomial 28,[108, 12, 11, 34, 56],⟨areaIndex (0,2,5),true,(101759/1000000)⟩⟩, .regular ⟨.polynomial 5,[35, 5, 93, 83, 34],⟨areaIndex (1,5,7),true,(21079/200000)⟩⟩,
   .regular ⟨.polynomial 29,[37, 27, 8, 23, 87, 0, 35],⟨areaIndex (1,7,9),true,(47201/500000)⟩⟩, .regular ⟨.polynomial 30,[74, 37, 91, 15, 51, 85, 29],⟨areaIndex (1,3,7),true,(144811/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[114, 86, 15, 29, 112, 24, 60],⟨areaIndex (0,2,7),true,(1459/15625)⟩⟩, .regular ⟨.polynomial 32,[115, 35, 16, 95, 113, 10, 61],⟨areaIndex (0,4,7),true,(52061/500000)⟩⟩,
   .regular ⟨.polynomial 7,[41, 89, 12, 11, 91, 36, 39],⟨areaIndex (4,7,9),true,(143673/1000000)⟩⟩, .regular ⟨.polynomial 9,[19, 74, 13, 83, 92, 75, 57],⟨areaIndex (2,4,8),true,(63477/500000)⟩⟩,
   .regular ⟨.polynomial 10,[86, 21, 15, 9, 20, 75, 39],⟨areaIndex (5,8,9),true,(5891/40000)⟩⟩, .regular ⟨.polynomial 13,[11, 1, 85],⟨areaIndex (2,3,4),true,(383403/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(383403/1000000)⟩, ⟨areaIndex (5,8,9),true,(5891/40000)⟩, ⟨areaIndex (2,4,8),true,(63477/500000)⟩,
   ⟨areaIndex (4,7,9),true,(143673/1000000)⟩, ⟨areaIndex (0,4,7),true,(52061/500000)⟩, ⟨areaIndex (0,2,7),true,(1459/15625)⟩,
   ⟨areaIndex (1,3,7),true,(144811/1000000)⟩, ⟨areaIndex (1,7,9),true,(47201/500000)⟩, ⟨areaIndex (1,5,7),true,(21079/200000)⟩,
   ⟨areaIndex (0,2,5),true,(101759/1000000)⟩, ⟨areaIndex (1,3,9),true,(65703/500000)⟩, ⟨areaIndex (3,8,9),true,(94747/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[86, 11, 77],⟨areaIndex (3,4,9),true,(280747/1000000)⟩⟩, .regular ⟨.polynomial 14,[84, 12, 2],⟨areaIndex (3,5,9),true,(167511/500000)⟩⟩,
   .support 34 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [21, 44] ⟨areaIndex (1,2,5),true,(117481/1000000)⟩, .support 35 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [19, 71] ⟨areaIndex (0,2,9),true,(119633/1000000)⟩,
   .regular ⟨.polynomial 17,[4],⟨areaIndex (2,4,5),false,(616597/1000000)⟩⟩, .regular ⟨.polynomial 17,[22],⟨areaIndex (2,3,4),false,(69889/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[45, 31, 114, 11, 117, 23, 84],⟨areaIndex (4,5,7),true,(120793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[77, 90, 40, 119, 16, 50],⟨areaIndex (2,5,8),false,(24901/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[78, 91, 41, 120, 4, 103, 24],⟨areaIndex (2,8,9),true,(25791/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[79, 92, 42, 121, 29, 7],⟨areaIndex (3,8,9),true,(49941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[79, 13, 117, 14, 131, 29, 114],⟨areaIndex (1,2,7),true,(23597/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[78, 97, 29, 69, 129, 32, 122],⟨areaIndex (0,5,8),true,(17619/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(17619/100000)⟩, ⟨areaIndex (1,2,7),true,(23597/200000)⟩, ⟨areaIndex (3,8,9),true,(49941/500000)⟩,
   ⟨areaIndex (2,8,9),true,(25791/200000)⟩, ⟨areaIndex (2,5,8),false,(24901/40000)⟩, ⟨areaIndex (4,5,7),true,(120793/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(69889/100000)⟩, ⟨areaIndex (2,4,5),false,(616597/1000000)⟩, ⟨areaIndex (0,2,9),true,(119633/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(117481/1000000)⟩, ⟨areaIndex (3,5,9),true,(167511/500000)⟩, ⟨areaIndex (3,4,9),true,(280747/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[49, 36, 110, 20, 25, 34, 24],⟨areaIndex (2,3,7),true,(7951/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[50, 37, 111, 21, 117, 29, 4],⟨areaIndex (2,7,9),true,(15991/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[78, 89, 21, 22, 32, 92, 91],⟨areaIndex (4,7,8),true,(112897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[58, 29, 107, 2, 58],⟨areaIndex (3,5,7),false,(24609/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 9, 108, 109, 111, 15, 14],⟨areaIndex (3,7,9),true,(157821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[78, 94, 7, 103, 4, 110, 3],⟨areaIndex (2,7,8),true,(22371/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[79, 95, 8, 104, 32, 11, 93],⟨areaIndex (5,7,8),true,(62831/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 100, 102, 114, 35, 5],⟨areaIndex (2,8,9),true,(16357/125000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 101],⟨areaIndex (2,3,5),true,(142341/200000)⟩⟩, .regular ⟨.polynomial 19,[133, 9, 104],⟨areaIndex (0,3,5),true,(36219/100000)⟩⟩,
   .regular ⟨.polynomial 20,[135, 129, 5],⟨areaIndex (0,3,9),true,(343821/1000000)⟩⟩, .regular ⟨.polynomial 21,[12, 123, 116],⟨areaIndex (1,2,4),true,(60797/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(60797/200000)⟩, ⟨areaIndex (0,3,9),true,(343821/1000000)⟩, ⟨areaIndex (0,3,5),true,(36219/100000)⟩,
   ⟨areaIndex (2,3,5),true,(142341/200000)⟩, ⟨areaIndex (2,8,9),true,(16357/125000)⟩, ⟨areaIndex (5,7,8),true,(62831/500000)⟩,
   ⟨areaIndex (2,7,8),true,(22371/200000)⟩, ⟨areaIndex (3,7,9),true,(157821/1000000)⟩, ⟨areaIndex (3,5,7),false,(24609/40000)⟩,
   ⟨areaIndex (4,7,8),true,(112897/1000000)⟩, ⟨areaIndex (2,7,9),true,(15991/125000)⟩, ⟨areaIndex (2,3,7),true,(7951/40000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[124, 122, 9],⟨areaIndex (1,4,8),true,(298897/1000000)⟩⟩, .regular ⟨.polynomial 23,[118, 117, 18],⟨areaIndex (2,4,5),true,(306793/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[118, 12, 101],⟨areaIndex (2,5,9),true,(39241/125000)⟩⟩, .regular ⟨.polynomial 25,[113, 108, 12],⟨areaIndex (3,4,7),true,(298897/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[114, 18, 105],⟨areaIndex (3,4,9),true,(142941/500000)⟩⟩, .regular ⟨.polynomial 26,[112, 110, 10],⟨areaIndex (3,5,7),true,(155831/500000)⟩⟩,
   .regular ⟨.polynomial 37,[113, 20, 31],⟨areaIndex (3,5,9),true,(340157/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 41, 135, 134, 96],⟨areaIndex (1,2,3),true,(29209/250000)⟩⟩,
   .regular ⟨.polynomial 2,[149, 115, 144, 11, 102],⟨areaIndex (2,3,8),true,(163727/1000000)⟩⟩, .regular ⟨.polynomial 27,[145, 2, 10, 116, 103],⟨areaIndex (3,8,9),true,(20313/200000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 5, 137, 129, 28],⟨areaIndex (1,3,9),true,(140141/1000000)⟩⟩, .regular ⟨.polynomial 28,[153, 14, 13, 32, 101],⟨areaIndex (0,2,5),true,(54909/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(54909/500000)⟩, ⟨areaIndex (1,3,9),true,(140141/1000000)⟩, ⟨areaIndex (3,8,9),true,(20313/200000)⟩,
   ⟨areaIndex (2,3,8),true,(163727/1000000)⟩, ⟨areaIndex (1,2,3),true,(29209/250000)⟩, ⟨areaIndex (3,5,9),true,(340157/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(155831/500000)⟩, ⟨areaIndex (3,4,9),true,(142941/500000)⟩, ⟨areaIndex (3,4,7),true,(298897/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(39241/125000)⟩, ⟨areaIndex (2,4,5),true,(306793/1000000)⟩, ⟨areaIndex (1,4,8),true,(298897/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 5,[33, 6, 138, 128, 79],⟨areaIndex (1,5,7),true,(13941/125000)⟩⟩, .regular ⟨.polynomial 29,[6, 26, 10, 43, 132, 0, 80],⟨areaIndex (1,7,9),true,(21161/200000)⟩⟩,
   .regular ⟨.polynomial 30,[119, 35, 136, 17, 96, 130, 30],⟨areaIndex (1,3,7),true,(36957/250000)⟩⟩, .regular ⟨.polynomial 31,[159, 131, 17, 28, 157, 26, 105],⟨areaIndex (0,2,7),true,(19469/200000)⟩⟩,
   .regular ⟨.polynomial 32,[160, 33, 18, 140, 158, 12, 106],⟨areaIndex (0,4,7),true,(4329/40000)⟩⟩, .regular ⟨.polynomial 7,[10, 134, 14, 13, 136, 34, 84],⟨areaIndex (4,7,9),true,(150717/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[21, 119, 15, 128, 137, 120, 102],⟨areaIndex (2,4,8),true,(127787/1000000)⟩⟩, .regular ⟨.polynomial 10,[131, 23, 17, 9, 22, 120, 37],⟨areaIndex (5,8,9),true,(78351/500000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 1, 130],⟨areaIndex (2,3,4),true,(192257/500000)⟩⟩, .regular ⟨.polynomial 33,[131, 11, 122],⟨areaIndex (3,4,9),true,(57513/200000)⟩⟩,
   .regular ⟨.polynomial 14,[129, 12, 2],⟨areaIndex (3,5,9),true,(351267/1000000)⟩⟩, .support 34 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [23, 42] ⟨areaIndex (1,2,5),true,(60381/500000)⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(60381/500000)⟩, ⟨areaIndex (3,5,9),true,(351267/1000000)⟩, ⟨areaIndex (3,4,9),true,(57513/200000)⟩,
   ⟨areaIndex (2,3,4),true,(192257/500000)⟩, ⟨areaIndex (5,8,9),true,(78351/500000)⟩, ⟨areaIndex (2,4,8),true,(127787/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(150717/1000000)⟩, ⟨areaIndex (0,4,7),true,(4329/40000)⟩, ⟨areaIndex (0,2,7),true,(19469/200000)⟩,
   ⟨areaIndex (1,3,7),true,(36957/250000)⟩, ⟨areaIndex (1,7,9),true,(21161/200000)⟩, ⟨areaIndex (1,5,7),true,(13941/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,5),false,(307743/500000)⟩⟩, .regular ⟨.polynomial 17,[23],⟨areaIndex (2,3,4),false,(693207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[89, 32, 158, 10, 161, 24, 128],⟨areaIndex (4,5,7),true,(7597/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[121, 134, 39, 163, 15, 94],⟨areaIndex (2,5,8),false,(38833/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[122, 135, 40, 164, 29, 5],⟨areaIndex (3,8,9),true,(20643/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[122, 11, 160, 12, 174, 29, 157],⟨areaIndex (1,2,7),true,(59153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[121, 140, 29, 112, 172, 32, 165],⟨areaIndex (0,5,8),true,(182969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[92, 36, 153, 18, 23, 34, 22],⟨areaIndex (2,3,7),true,(12849/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[93, 37, 154, 19, 160, 29, 36],⟨areaIndex (2,7,9),true,(129301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[121, 132, 19, 20, 32, 135, 134],⟨areaIndex (4,7,8),true,(11307/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[101, 28, 150, 2, 101],⟨areaIndex (3,5,7),false,(19013/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 8, 151, 152, 154, 13, 12],⟨areaIndex (3,7,9),true,(80711/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(80711/500000)⟩, ⟨areaIndex (3,5,7),false,(19013/31250)⟩, ⟨areaIndex (4,7,8),true,(11307/100000)⟩,
   ⟨areaIndex (2,7,9),true,(129301/1000000)⟩, ⟨areaIndex (2,3,7),true,(12849/62500)⟩, ⟨areaIndex (0,5,8),true,(182969/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(59153/500000)⟩, ⟨areaIndex (3,8,9),true,(20643/200000)⟩, ⟨areaIndex (2,5,8),false,(38833/62500)⟩,
   ⟨areaIndex (4,5,7),true,(7597/62500)⟩, ⟨areaIndex (2,3,4),false,(693207/1000000)⟩, ⟨areaIndex (2,4,5),false,(307743/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[121, 137, 7, 146, 4, 153, 3],⟨areaIndex (2,7,8),true,(112951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[122, 138, 8, 147, 31, 10, 136],⟨areaIndex (5,7,8),true,(31637/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 143, 145, 157, 35, 5],⟨areaIndex (2,8,9),true,(66159/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 144],⟨areaIndex (2,3,5),true,(712801/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[24, 177, 8],⟨areaIndex (0,2,3),true,(395929/1000000)⟩⟩, .regular ⟨.polynomial 19,[177, 10, 148],⟨areaIndex (0,3,5),true,(368969/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[179, 173, 6],⟨areaIndex (0,3,9),true,(173711/500000)⟩⟩, .regular ⟨.polynomial 21,[13, 167, 160],⟨areaIndex (1,2,4),true,(152153/500000)⟩⟩,
   .regular ⟨.polynomial 22,[168, 166, 10],⟨areaIndex (1,4,8),true,(29907/100000)⟩⟩, .regular ⟨.polynomial 23,[162, 161, 18],⟨areaIndex (2,4,5),true,(9611/31250)⟩⟩,
   .regular ⟨.polynomial 24,[162, 13, 145],⟨areaIndex (2,5,9),true,(315301/1000000)⟩⟩, .regular ⟨.polynomial 25,[157, 152, 13],⟨areaIndex (3,4,7),true,(29907/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(29907/100000)⟩, ⟨areaIndex (2,5,9),true,(315301/1000000)⟩, ⟨areaIndex (2,4,5),true,(9611/31250)⟩,
   ⟨areaIndex (1,4,8),true,(29907/100000)⟩, ⟨areaIndex (1,2,4),true,(152153/500000)⟩, ⟨areaIndex (0,3,9),true,(173711/500000)⟩,
   ⟨areaIndex (0,3,5),true,(368969/1000000)⟩, ⟨areaIndex (0,2,3),true,(395929/1000000)⟩, ⟨areaIndex (2,3,5),true,(712801/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(66159/500000)⟩, ⟨areaIndex (5,7,8),true,(31637/250000)⟩, ⟨areaIndex (2,7,8),true,(112951/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 36,[158, 19, 149],⟨areaIndex (3,4,9),true,(57843/200000)⟩⟩, .regular ⟨.polynomial 26,[156, 154, 11],⟨areaIndex (3,5,7),true,(78137/250000)⟩⟩,
   .regular ⟨.polynomial 37,[157, 21, 30],⟨areaIndex (3,5,9),true,(352917/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 40, 179, 178, 140],⟨areaIndex (1,2,3),true,(23971/200000)⟩⟩,
   .regular ⟨.polynomial 2,[11, 159, 188, 12, 146],⟨areaIndex (2,3,8),true,(164637/1000000)⟩⟩, .regular ⟨.polynomial 27,[189, 2, 10, 160, 147],⟨areaIndex (3,8,9),true,(51997/500000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 5, 181, 173, 28],⟨areaIndex (1,3,9),true,(143111/1000000)⟩⟩, .regular ⟨.polynomial 5,[31, 5, 181, 171, 122],⟨areaIndex (1,5,7),true,(112773/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 26, 9, 41, 175, 0, 123],⟨areaIndex (1,7,9),true,(54493/500000)⟩⟩, .regular ⟨.polynomial 30,[162, 33, 179, 17, 139, 173, 29],⟨areaIndex (1,3,7),true,(4649/31250)⟩⟩,
   .regular ⟨.polynomial 31,[202, 174, 16, 28, 200, 26, 148],⟨areaIndex (0,2,7),true,(3091/31250)⟩⟩, .regular ⟨.polynomial 32,[203, 32, 17, 183, 201, 11, 149],⟨areaIndex (0,4,7),true,(6823/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(6823/62500)⟩, ⟨areaIndex (0,2,7),true,(3091/31250)⟩, ⟨areaIndex (1,3,7),true,(4649/31250)⟩,
   ⟨areaIndex (1,7,9),true,(54493/500000)⟩, ⟨areaIndex (1,5,7),true,(112773/1000000)⟩, ⟨areaIndex (1,3,9),true,(143111/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(51997/500000)⟩, ⟨areaIndex (2,3,8),true,(164637/1000000)⟩, ⟨areaIndex (1,2,3),true,(23971/200000)⟩,
   ⟨areaIndex (3,5,9),true,(352917/1000000)⟩, ⟨areaIndex (3,5,7),true,(78137/250000)⟩, ⟨areaIndex (3,4,9),true,(57843/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 7,[9, 177, 13, 12, 179, 33, 127],⟨areaIndex (4,7,9),true,(30523/200000)⟩⟩, .regular ⟨.polynomial 9,[21, 162, 14, 171, 180, 163, 145],⟨areaIndex (2,4,8),true,(128069/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[174, 23, 16, 8, 22, 163, 36],⟨areaIndex (5,8,9),true,(79759/500000)⟩⟩, .regular ⟨.polynomial 39,[4, 200, 31],⟨areaIndex (0,2,3),true,(49687/125000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 2, 174],⟨areaIndex (2,3,4),true,(192853/500000)⟩⟩, .regular ⟨.polynomial 33,[175, 11, 166],⟨areaIndex (3,4,9),true,(144997/500000)⟩⟩,
   .regular ⟨.polynomial 14,[173, 12, 3],⟨areaIndex (3,5,9),true,(11141/31250)⟩⟩, .support 34 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [23, 42] ⟨areaIndex (1,2,5),true,(6061/50000)⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,5),false,(307147/500000)⟩⟩, .regular ⟨.polynomial 17,[23],⟨areaIndex (2,3,4),false,(21639/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[133, 33, 202, 11, 205, 24, 172],⟨areaIndex (4,5,7),true,(121653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[165, 178, 40, 207, 7, 31],⟨areaIndex (2,3,8),true,(16487/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(16487/100000)⟩, ⟨areaIndex (4,5,7),true,(121653/1000000)⟩, ⟨areaIndex (2,3,4),false,(21639/31250)⟩,
   ⟨areaIndex (2,4,5),false,(307147/500000)⟩, ⟨areaIndex (1,2,5),true,(6061/50000)⟩, ⟨areaIndex (3,5,9),true,(11141/31250)⟩,
   ⟨areaIndex (3,4,9),true,(144997/500000)⟩, ⟨areaIndex (2,3,4),true,(192853/500000)⟩, ⟨areaIndex (0,2,3),true,(49687/125000)⟩,
   ⟨areaIndex (5,8,9),true,(79759/500000)⟩, ⟨areaIndex (2,4,8),true,(128069/1000000)⟩, ⟨areaIndex (4,7,9),true,(30523/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[166, 179, 41, 208, 29, 5],⟨areaIndex (3,8,9),true,(6533/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[166, 12, 204, 13, 218, 29, 201],⟨areaIndex (1,2,7),true,(14793/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[165, 184, 29, 156, 216, 32, 209],⟨areaIndex (0,5,8),true,(23161/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[136, 37, 197, 19, 23, 35, 3],⟨areaIndex (2,3,7),true,(52029/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[137, 38, 198, 20, 204, 29, 37],⟨areaIndex (2,7,9),true,(129799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[165, 176, 20, 21, 32, 179, 178],⟨areaIndex (4,7,8),true,(113087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[145, 28, 194, 2, 145],⟨areaIndex (3,5,7),false,(151471/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 8, 195, 196, 198, 13, 12],⟨areaIndex (3,7,9),true,(162717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[165, 181, 7, 190, 4, 197, 3],⟨areaIndex (2,7,8),true,(113357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[166, 182, 8, 191, 31, 10, 180],⟨areaIndex (5,7,8),true,(7921/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 187, 189, 201, 35, 5],⟨areaIndex (2,8,9),true,(13277/100000)⟩⟩, .regular ⟨.polynomial 18,[2, 188],⟨areaIndex (2,3,5),true,(713207/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(713207/1000000)⟩, ⟨areaIndex (2,8,9),true,(13277/100000)⟩, ⟨areaIndex (5,7,8),true,(7921/62500)⟩,
   ⟨areaIndex (2,7,8),true,(113357/1000000)⟩, ⟨areaIndex (3,7,9),true,(162717/1000000)⟩, ⟨areaIndex (3,5,7),false,(151471/250000)⟩,
   ⟨areaIndex (4,7,8),true,(113087/1000000)⟩, ⟨areaIndex (2,7,9),true,(129799/1000000)⟩, ⟨areaIndex (2,3,7),true,(52029/250000)⟩,
   ⟨areaIndex (0,5,8),true,(23161/125000)⟩, ⟨areaIndex (1,2,7),true,(14793/125000)⟩, ⟨areaIndex (3,8,9),true,(6533/62500)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 38,[25, 221, 8],⟨areaIndex (0,2,3),true,(100007/250000)⟩⟩, .regular ⟨.polynomial 19,[221, 10, 192],⟨areaIndex (0,3,5),true,(46411/125000)⟩⟩,
   .regular ⟨.polynomial 20,[223, 217, 6],⟨areaIndex (0,3,9),true,(348717/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 211, 204],⟨areaIndex (1,2,4),true,(38043/125000)⟩⟩,
   .regular ⟨.polynomial 22,[212, 210, 10],⟨areaIndex (1,4,8),true,(299087/1000000)⟩⟩, .regular ⟨.polynomial 23,[206, 205, 18],⟨areaIndex (2,4,5),true,(307653/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[206, 13, 189],⟨areaIndex (2,5,9),true,(315799/1000000)⟩⟩, .regular ⟨.polynomial 25,[201, 196, 13],⟨areaIndex (3,4,7),true,(299087/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[202, 19, 193],⟨areaIndex (3,4,9),true,(9079/31250)⟩⟩, .regular ⟨.polynomial 26,[200, 198, 11],⟨areaIndex (3,5,7),true,(9773/31250)⟩⟩,
   .regular ⟨.polynomial 37,[201, 21, 31],⟨areaIndex (3,5,9),true,(178523/500000)⟩⟩, .regular ⟨.polynomial 0,[7, 40, 223, 222, 184],⟨areaIndex (1,2,3),true,(15109/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(15109/125000)⟩, ⟨areaIndex (3,5,9),true,(178523/500000)⟩, ⟨areaIndex (3,5,7),true,(9773/31250)⟩,
   ⟨areaIndex (3,4,9),true,(9079/31250)⟩, ⟨areaIndex (3,4,7),true,(299087/1000000)⟩, ⟨areaIndex (2,5,9),true,(315799/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(307653/1000000)⟩, ⟨areaIndex (1,4,8),true,(299087/1000000)⟩, ⟨areaIndex (1,2,4),true,(38043/125000)⟩,
   ⟨areaIndex (0,3,9),true,(348717/1000000)⟩, ⟨areaIndex (0,3,5),true,(46411/125000)⟩, ⟨areaIndex (0,2,3),true,(100007/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 2,[11, 203, 232, 12, 190],⟨areaIndex (2,3,8),true,(82653/500000)⟩⟩, .regular ⟨.polynomial 27,[233, 2, 10, 204, 191],⟨areaIndex (3,8,9),true,(131/1250)⟩⟩,
   .regular ⟨.polynomial 3,[2, 5, 225, 217, 28],⟨areaIndex (1,3,9),true,(71961/500000)⟩⟩, .regular ⟨.polynomial 5,[31, 5, 225, 215, 166],⟨areaIndex (1,5,7),true,(28239/250000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 26, 9, 42, 219, 0, 167],⟨areaIndex (1,7,9),true,(54983/500000)⟩⟩, .regular ⟨.polynomial 31,[245, 217, 15, 27, 243, 25, 191],⟨areaIndex (0,2,7),true,(99441/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[246, 31, 16, 226, 244, 10, 192],⟨areaIndex (0,4,7),true,(54713/500000)⟩⟩, .regular ⟨.polynomial 7,[8, 220, 12, 11, 222, 32, 170],⟨areaIndex (4,7,9),true,(153219/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[20, 205, 13, 214, 223, 206, 188],⟨areaIndex (2,4,8),true,(128173/1000000)⟩⟩, .regular ⟨.polynomial 10,[217, 22, 15, 7, 21, 206, 35],⟨areaIndex (5,8,9),true,(80091/500000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 243, 30],⟨areaIndex (0,2,3),true,(400557/1000000)⟩⟩, .regular ⟨.polynomial 13,[10, 2, 217],⟨areaIndex (2,3,4),true,(386479/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(386479/1000000)⟩, ⟨areaIndex (0,2,3),true,(400557/1000000)⟩, ⟨areaIndex (5,8,9),true,(80091/500000)⟩,
   ⟨areaIndex (2,4,8),true,(128173/1000000)⟩, ⟨areaIndex (4,7,9),true,(153219/1000000)⟩, ⟨areaIndex (0,4,7),true,(54713/500000)⟩,
   ⟨areaIndex (0,2,7),true,(99441/1000000)⟩, ⟨areaIndex (1,7,9),true,(54983/500000)⟩, ⟨areaIndex (1,5,7),true,(28239/250000)⟩,
   ⟨areaIndex (1,3,9),true,(71961/500000)⟩, ⟨areaIndex (3,8,9),true,(131/1250)⟩, ⟨areaIndex (2,3,8),true,(82653/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[218, 10, 209],⟨areaIndex (3,4,9),true,(727/2500)⟩⟩, .regular ⟨.polynomial 14,[216, 11, 3],⟨areaIndex (3,5,9),true,(178991/500000)⟩⟩,
   .support 34 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [22, 41] ⟨areaIndex (1,2,5),true,(12159/100000)⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,5),false,(613521/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[22],⟨areaIndex (2,3,4),false,(692347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[176, 32, 245, 11, 248, 23, 215],⟨areaIndex (4,5,7),true,(121667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[208, 221, 39, 250, 7, 30],⟨areaIndex (2,3,8),true,(33077/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[209, 222, 40, 251, 28, 5],⟨areaIndex (3,8,9),true,(104939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[209, 12, 247, 13, 261, 28, 244],⟨areaIndex (1,2,7),true,(118349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[208, 227, 28, 199, 259, 31, 252],⟨areaIndex (0,5,8),true,(186069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[179, 36, 240, 18, 22, 34, 3],⟨areaIndex (2,3,7),true,(208979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[180, 37, 241, 19, 247, 28, 36],⟨areaIndex (2,7,9),true,(4061/31250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(4061/31250)⟩, ⟨areaIndex (2,3,7),true,(208979/1000000)⟩, ⟨areaIndex (0,5,8),true,(186069/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(118349/1000000)⟩, ⟨areaIndex (3,8,9),true,(104939/1000000)⟩, ⟨areaIndex (2,3,8),true,(33077/200000)⟩,
   ⟨areaIndex (4,5,7),true,(121667/1000000)⟩, ⟨areaIndex (2,3,4),false,(692347/1000000)⟩, ⟨areaIndex (2,4,5),false,(613521/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(12159/100000)⟩, ⟨areaIndex (3,5,9),true,(178991/500000)⟩, ⟨areaIndex (3,4,9),true,(727/2500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[208, 219, 19, 20, 31, 222, 221],⟨areaIndex (4,7,8),true,(1767/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[188, 27, 237, 2, 188],⟨areaIndex (3,5,7),false,(605021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 8, 238, 239, 241, 13, 12],⟨areaIndex (3,7,9),true,(3263/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[208, 224, 7, 233, 4, 240, 3],⟨areaIndex (2,7,8),true,(113493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[209, 225, 8, 234, 30, 10, 223],⟨areaIndex (5,7,8),true,(6339/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 230, 232, 244, 34, 5],⟨areaIndex (2,8,9),true,(132927/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 231],⟨areaIndex (2,3,5),true,(713343/1000000)⟩⟩, .regular ⟨.polynomial 38,[25, 264, 8],⟨areaIndex (0,2,3),true,(20071/50000)⟩⟩,
   .regular ⟨.polynomial 19,[264, 10, 235],⟨areaIndex (0,3,5),true,(372069/1000000)⟩⟩, .regular ⟨.polynomial 20,[266, 260, 6],⟨areaIndex (0,3,9),true,(6983/20000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 254, 247],⟨areaIndex (1,2,4),true,(304349/1000000)⟩⟩, .regular ⟨.polynomial 22,[255, 253, 10],⟨areaIndex (1,4,8),true,(18693/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(18693/62500)⟩, ⟨areaIndex (1,2,4),true,(304349/1000000)⟩, ⟨areaIndex (0,3,9),true,(6983/20000)⟩,
   ⟨areaIndex (0,3,5),true,(372069/1000000)⟩, ⟨areaIndex (0,2,3),true,(20071/50000)⟩, ⟨areaIndex (2,3,5),true,(713343/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(132927/1000000)⟩, ⟨areaIndex (5,7,8),true,(6339/50000)⟩, ⟨areaIndex (2,7,8),true,(113493/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(3263/20000)⟩, ⟨areaIndex (3,5,7),false,(605021/1000000)⟩, ⟨areaIndex (4,7,8),true,(1767/15625)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 23,[249, 248, 18],⟨areaIndex (2,4,5),true,(307667/1000000)⟩⟩, .regular ⟨.polynomial 24,[249, 13, 232],⟨areaIndex (2,5,9),true,(19747/62500)⟩⟩,
   .regular ⟨.polynomial 25,[244, 239, 13],⟨areaIndex (3,4,7),true,(18693/62500)⟩⟩, .regular ⟨.polynomial 36,[245, 19, 236],⟨areaIndex (3,4,9),true,(290939/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[243, 241, 11],⟨areaIndex (3,5,7),true,(15639/50000)⟩⟩, .regular ⟨.polynomial 37,[244, 21, 31],⟨areaIndex (3,5,9),true,(358121/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[7, 39, 266, 265, 227],⟨areaIndex (1,2,3),true,(121149/1000000)⟩⟩, .regular ⟨.polynomial 2,[11, 246, 275, 12, 233],⟨areaIndex (2,3,8),true,(165533/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[276, 2, 10, 247, 234],⟨areaIndex (3,8,9),true,(1641/15625)⟩⟩, .regular ⟨.polynomial 3,[2, 5, 268, 260, 28],⟨areaIndex (1,3,9),true,(144131/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[31, 5, 268, 258, 209],⟨areaIndex (1,5,7),true,(11309/100000)⟩⟩, .regular ⟨.polynomial 31,[287, 259, 14, 26, 285, 24, 233],⟨areaIndex (0,2,7),true,(49809/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(49809/500000)⟩, ⟨areaIndex (1,5,7),true,(11309/100000)⟩, ⟨areaIndex (1,3,9),true,(144131/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(1641/15625)⟩, ⟨areaIndex (2,3,8),true,(165533/1000000)⟩, ⟨areaIndex (1,2,3),true,(121149/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(358121/1000000)⟩, ⟨areaIndex (3,5,7),true,(15639/50000)⟩, ⟨areaIndex (3,4,9),true,(290939/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(18693/62500)⟩, ⟨areaIndex (2,5,9),true,(19747/62500)⟩, ⟨areaIndex (2,4,5),true,(307667/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 32,[288, 30, 15, 268, 286, 9, 234],⟨areaIndex (0,4,7),true,(21901/200000)⟩⟩, .regular ⟨.polynomial 7,[7, 262, 11, 10, 264, 31, 212],⟨areaIndex (4,7,9),true,(76691/500000)⟩⟩,
   .regular ⟨.polynomial 9,[19, 247, 12, 256, 265, 248, 230],⟨areaIndex (2,4,8),true,(64103/500000)⟩⟩, .regular ⟨.polynomial 10,[259, 21, 14, 6, 20, 248, 34],⟨areaIndex (5,8,9),true,(80173/500000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 285, 29],⟨areaIndex (0,2,3),true,(401597/1000000)⟩⟩, .regular ⟨.polynomial 13,[9, 2, 259],⟨areaIndex (2,3,4),true,(386739/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[260, 9, 251],⟨areaIndex (3,4,9),true,(18189/62500)⟩⟩, .regular ⟨.polynomial 14,[258, 10, 3],⟨areaIndex (3,5,9),true,(35837/100000)⟩⟩,
   .support 34 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [21, 40] ⟨areaIndex (1,2,5),true,(60911/500000)⟩, .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,5),false,(613261/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[21],⟨areaIndex (2,3,4),false,(692333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[218, 31, 287, 11, 290, 22, 257],⟨areaIndex (4,5,7),true,(121669/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(121669/1000000)⟩, ⟨areaIndex (2,3,4),false,(692333/1000000)⟩, ⟨areaIndex (2,4,5),false,(613261/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(60911/500000)⟩, ⟨areaIndex (3,5,9),true,(35837/100000)⟩, ⟨areaIndex (3,4,9),true,(18189/62500)⟩,
   ⟨areaIndex (2,3,4),true,(386739/1000000)⟩, ⟨areaIndex (0,2,3),true,(401597/1000000)⟩, ⟨areaIndex (5,8,9),true,(80173/500000)⟩,
   ⟨areaIndex (2,4,8),true,(64103/500000)⟩, ⟨areaIndex (4,7,9),true,(76691/500000)⟩, ⟨areaIndex (0,4,7),true,(21901/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[250, 263, 38, 292, 7, 29],⟨areaIndex (2,3,8),true,(4139/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[251, 264, 39, 293, 27, 5],⟨areaIndex (3,8,9),true,(105061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[251, 12, 289, 13, 303, 27, 286],⟨areaIndex (1,2,7),true,(2367/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[250, 269, 27, 241, 301, 30, 294],⟨areaIndex (0,5,8),true,(18633/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[221, 35, 282, 17, 21, 33, 3],⟨areaIndex (2,3,7),true,(52307/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[222, 36, 283, 18, 289, 27, 35],⟨areaIndex (2,7,9),true,(130007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[229, 25, 278, 1, 229],⟨areaIndex (3,5,7),false,(151193/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 7, 279, 280, 282, 12, 11],⟨areaIndex (3,7,9),true,(20409/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[249, 265, 6, 274, 3, 281, 2],⟨areaIndex (2,7,8),true,(56767/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[250, 266, 7, 275, 28, 9, 264],⟨areaIndex (5,7,8),true,(126791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 271, 273, 285, 32, 4],⟨areaIndex (2,8,9),true,(5319/40000)⟩⟩, .regular ⟨.polynomial 18,[2, 272],⟨areaIndex (2,3,5),true,(89173/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(89173/125000)⟩, ⟨areaIndex (2,8,9),true,(5319/40000)⟩, ⟨areaIndex (5,7,8),true,(126791/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(56767/500000)⟩, ⟨areaIndex (3,7,9),true,(20409/125000)⟩, ⟨areaIndex (3,5,7),false,(151193/250000)⟩,
   ⟨areaIndex (2,7,9),true,(130007/1000000)⟩, ⟨areaIndex (2,3,7),true,(52307/250000)⟩, ⟨areaIndex (0,5,8),true,(18633/100000)⟩,
   ⟨areaIndex (1,2,7),true,(2367/20000)⟩, ⟨areaIndex (3,8,9),true,(105061/1000000)⟩, ⟨areaIndex (2,3,8),true,(4139/25000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 38,[24, 305, 7],⟨areaIndex (0,2,3),true,(200923/500000)⟩⟩, .regular ⟨.polynomial 19,[305, 9, 276],⟨areaIndex (0,3,5),true,(37233/100000)⟩⟩,
   .regular ⟨.polynomial 20,[307, 301, 6],⟨areaIndex (0,3,9),true,(43659/125000)⟩⟩, .regular ⟨.polynomial 21,[12, 295, 288],⟨areaIndex (1,2,4),true,(6087/20000)⟩⟩,
   .regular ⟨.polynomial 23,[289, 288, 16],⟨areaIndex (2,4,5),true,(307669/1000000)⟩⟩, .regular ⟨.polynomial 24,[289, 11, 272],⟨areaIndex (2,5,9),true,(316007/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[284, 16, 275],⟨areaIndex (3,4,9),true,(291061/1000000)⟩⟩, .regular ⟨.polynomial 26,[282, 280, 9],⟨areaIndex (3,5,7),true,(312791/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[283, 18, 28],⟨areaIndex (3,5,9),true,(358407/1000000)⟩⟩, .regular ⟨.polynomial 0,[5, 35, 305, 304, 266],⟨areaIndex (1,2,3),true,(6061/50000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 285, 314, 10, 272],⟨areaIndex (2,3,8),true,(165603/1000000)⟩⟩, .regular ⟨.polynomial 27,[315, 2, 8, 286, 273],⟨areaIndex (3,8,9),true,(26271/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(26271/250000)⟩, ⟨areaIndex (2,3,8),true,(165603/1000000)⟩, ⟨areaIndex (1,2,3),true,(6061/50000)⟩,
   ⟨areaIndex (3,5,9),true,(358407/1000000)⟩, ⟨areaIndex (3,5,7),true,(312791/1000000)⟩, ⟨areaIndex (3,4,9),true,(291061/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(316007/1000000)⟩, ⟨areaIndex (2,4,5),true,(307669/1000000)⟩, ⟨areaIndex (1,2,4),true,(6087/20000)⟩,
   ⟨areaIndex (0,3,9),true,(43659/125000)⟩, ⟨areaIndex (0,3,5),true,(37233/100000)⟩, ⟨areaIndex (0,2,3),true,(200923/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 3,[2, 5, 307, 299, 25],⟨areaIndex (1,3,9),true,(28837/200000)⟩⟩, .regular ⟨.polynomial 5,[28, 5, 307, 297, 248],⟨areaIndex (1,5,7),true,(113171/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[326, 298, 12, 23, 324, 21, 272],⟨areaIndex (0,2,7),true,(99673/1000000)⟩⟩, .regular ⟨.polynomial 9,[15, 284, 9, 293, 302, 285, 267],⟨areaIndex (2,4,8),true,(128217/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[296, 17, 11, 4, 16, 285, 29],⟨areaIndex (5,8,9),true,(40097/250000)⟩⟩, .regular ⟨.polynomial 39,[2, 322, 24],⟨areaIndex (0,2,3),true,(401901/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 2, 296],⟨areaIndex (2,3,4),true,(19341/50000)⟩⟩, .regular ⟨.polynomial 33,[297, 7, 288],⟨areaIndex (3,4,9),true,(72771/250000)⟩⟩,
   .regular ⟨.polynomial 14,[295, 8, 3],⟨areaIndex (3,5,9),true,(44809/125000)⟩⟩, .support 34 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [17, 35] ⟨areaIndex (1,2,5),true,(1219/10000)⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,5),false,(30659/50000)⟩⟩, .regular ⟨.polynomial 17,[18],⟨areaIndex (2,3,4),false,(692331/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(692331/1000000)⟩, ⟨areaIndex (2,4,5),false,(30659/50000)⟩, ⟨areaIndex (1,2,5),true,(1219/10000)⟩,
   ⟨areaIndex (3,5,9),true,(44809/125000)⟩, ⟨areaIndex (3,4,9),true,(72771/250000)⟩, ⟨areaIndex (2,3,4),true,(19341/50000)⟩,
   ⟨areaIndex (0,2,3),true,(401901/1000000)⟩, ⟨areaIndex (5,8,9),true,(40097/250000)⟩, ⟨areaIndex (2,4,8),true,(128217/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(99673/1000000)⟩, ⟨areaIndex (1,5,7),true,(113171/1000000)⟩, ⟨areaIndex (1,3,9),true,(28837/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[286, 299, 32, 328, 6, 24],⟨areaIndex (2,3,8),true,(165611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[287, 300, 33, 329, 22, 4],⟨areaIndex (3,8,9),true,(52547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[285, 304, 62, 276, 336, 24, 329],⟨areaIndex (0,5,8),true,(93209/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[256, 29, 317, 13, 17, 27, 2],⟨areaIndex (2,3,7),true,(209297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[257, 30, 318, 14, 324, 22, 29],⟨areaIndex (2,7,9),true,(130027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[264, 21, 313, 1, 264],⟨areaIndex (3,5,7),false,(604703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 42, 314, 315, 317, 10, 9],⟨areaIndex (3,7,9),true,(81653/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[284, 300, 5, 309, 3, 316, 2],⟨areaIndex (2,7,8),true,(56773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[285, 301, 6, 310, 24, 44, 299],⟨areaIndex (5,7,8),true,(63397/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 306, 308, 320, 27, 4],⟨areaIndex (2,8,9),true,(132991/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 307],⟨areaIndex (2,3,5),true,(178349/250000)⟩⟩, .regular ⟨.polynomial 38,[20, 340, 7],⟨areaIndex (0,2,3),true,(40197/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(40197/100000)⟩, ⟨areaIndex (2,3,5),true,(178349/250000)⟩, ⟨areaIndex (2,8,9),true,(132991/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(63397/500000)⟩, ⟨areaIndex (2,7,8),true,(56773/500000)⟩, ⟨areaIndex (3,7,9),true,(81653/500000)⟩,
   ⟨areaIndex (3,5,7),false,(604703/1000000)⟩, ⟨areaIndex (2,7,9),true,(130027/1000000)⟩, ⟨areaIndex (2,3,7),true,(209297/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(93209/500000)⟩, ⟨areaIndex (3,8,9),true,(52547/500000)⟩, ⟨areaIndex (2,3,8),true,(165611/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 19,[340, 9, 311],⟨areaIndex (0,3,5),true,(186209/500000)⟩⟩, .regular ⟨.polynomial 20,[342, 336, 6],⟨areaIndex (0,3,9),true,(174653/500000)⟩⟩,
   .regular ⟨.polynomial 24,[322, 9, 305],⟨areaIndex (2,5,9),true,(316027/1000000)⟩⟩, .regular ⟨.polynomial 26,[314, 312, 6],⟨areaIndex (3,5,7),true,(156397/500000)⟩⟩,
   .regular ⟨.polynomial 37,[315, 14, 23],⟨areaIndex (3,5,9),true,(179241/500000)⟩⟩, .regular ⟨.polynomial 0,[37, 28, 337, 336, 298],⟨areaIndex (1,2,3),true,(121239/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 317, 346, 7, 304],⟨areaIndex (2,3,8),true,(165623/1000000)⟩⟩, .regular ⟨.polynomial 27,[347, 2, 5, 318, 305],⟨areaIndex (3,8,9),true,(105101/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[354, 9, 7, 22, 302],⟨areaIndex (0,2,5),true,(28213/250000)⟩⟩, .regular ⟨.polynomial 5,[23, 5, 339, 329, 280],⟨areaIndex (1,5,7),true,(113199/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[358, 330, 9, 55, 356, 18, 304],⟨areaIndex (0,2,7),true,(9969/100000)⟩⟩, .regular ⟨.polynomial 9,[12, 316, 8, 325, 334, 317, 299],⟨areaIndex (2,4,8),true,(6411/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(6411/50000)⟩, ⟨areaIndex (0,2,7),true,(9969/100000)⟩, ⟨areaIndex (1,5,7),true,(113199/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(28213/250000)⟩, ⟨areaIndex (3,8,9),true,(105101/1000000)⟩, ⟨areaIndex (2,3,8),true,(165623/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(121239/1000000)⟩, ⟨areaIndex (3,5,9),true,(179241/500000)⟩, ⟨areaIndex (3,5,7),true,(156397/500000)⟩,
   ⟨areaIndex (2,5,9),true,(316027/1000000)⟩, ⟨areaIndex (0,3,9),true,(174653/500000)⟩, ⟨areaIndex (0,3,5),true,(186209/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 10,[328, 14, 43, 4, 13, 317, 24],⟨areaIndex (5,8,9),true,(401/2500)⟩⟩, .regular ⟨.polynomial 39,[2, 354, 21],⟨areaIndex (0,2,3),true,(401987/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 2, 328],⟨areaIndex (2,3,4),true,(386843/1000000)⟩⟩, .regular ⟨.polynomial 33,[329, 7, 320],⟨areaIndex (3,4,9),true,(291101/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[327, 8, 3],⟨areaIndex (3,5,9),true,(358501/1000000)⟩⟩, .support 34 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [49, 30] ⟨areaIndex (1,2,5),true,(30481/250000)⟩,
   .regular ⟨.polynomial 17,[3],⟨areaIndex (2,4,5),false,(613157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[317, 330, 28, 359, 5, 20],⟨areaIndex (2,3,8),true,(53/320)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[318, 331, 29, 360, 11, 291],⟨areaIndex (2,5,8),false,(310439/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[319, 332, 30, 361, 19, 4],⟨areaIndex (3,8,9),true,(105103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[317, 336, 94, 308, 368, 21, 361],⟨areaIndex (0,5,8),true,(186447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[288, 26, 349, 13, 17, 24, 3],⟨areaIndex (2,3,7),true,(52329/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(52329/250000)⟩, ⟨areaIndex (0,5,8),true,(186447/1000000)⟩, ⟨areaIndex (3,8,9),true,(105103/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(310439/500000)⟩, ⟨areaIndex (2,3,8),true,(53/320)⟩, ⟨areaIndex (2,4,5),false,(613157/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(30481/250000)⟩, ⟨areaIndex (3,5,9),true,(358501/1000000)⟩, ⟨areaIndex (3,4,9),true,(291101/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(386843/1000000)⟩, ⟨areaIndex (0,2,3),true,(401987/1000000)⟩, ⟨areaIndex (5,8,9),true,(401/2500)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[289, 27, 350, 14, 356, 21, 26],⟨areaIndex (2,7,9),true,(65017/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[296, 21, 345, 1, 296],⟨areaIndex (3,5,7),false,(151171/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 74, 346, 347, 349, 10, 9],⟨areaIndex (3,7,9),true,(40829/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[316, 332, 5, 341, 3, 348, 2],⟨areaIndex (2,7,8),true,(113549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[317, 333, 6, 342, 24, 76, 331],⟨areaIndex (5,7,8),true,(25359/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 338, 340, 352, 26, 4],⟨areaIndex (2,8,9),true,(132997/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 339],⟨areaIndex (2,3,5),true,(713399/1000000)⟩⟩, .regular ⟨.polynomial 38,[20, 372, 7],⟨areaIndex (0,2,3),true,(201003/500000)⟩⟩,
   .regular ⟨.polynomial 19,[372, 9, 343],⟨areaIndex (0,3,5),true,(372447/1000000)⟩⟩, .regular ⟨.polynomial 20,[374, 368, 6],⟨areaIndex (0,3,9),true,(87329/250000)⟩⟩,
   .regular ⟨.polynomial 24,[354, 9, 337],⟨areaIndex (2,5,9),true,(158017/500000)⟩⟩, .regular ⟨.polynomial 37,[346, 13, 22],⟨areaIndex (3,5,9),true,(358503/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(358503/1000000)⟩, ⟨areaIndex (2,5,9),true,(158017/500000)⟩, ⟨areaIndex (0,3,9),true,(87329/250000)⟩,
   ⟨areaIndex (0,3,5),true,(372447/1000000)⟩, ⟨areaIndex (0,2,3),true,(201003/500000)⟩, ⟨areaIndex (2,3,5),true,(713399/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(132997/1000000)⟩, ⟨areaIndex (5,7,8),true,(25359/200000)⟩, ⟨areaIndex (2,7,8),true,(113549/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(40829/250000)⟩, ⟨areaIndex (3,5,7),false,(151171/250000)⟩, ⟨areaIndex (2,7,9),true,(65017/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 2,[4, 347, 376, 5, 334],⟨areaIndex (2,3,8),true,(165629/1000000)⟩⟩, .regular ⟨.polynomial 27,[377, 1, 3, 348, 335],⟨areaIndex (3,8,9),true,(21021/200000)⟩⟩,
   .regular ⟨.polynomial 30,[347, 20, 364, 7, 324, 358, 17],⟨areaIndex (1,3,7),true,(7457/50000)⟩⟩, .regular ⟨.polynomial 9,[8, 344, 4, 353, 362, 345, 327],⟨areaIndex (2,4,8),true,(128221/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[356, 10, 71, 2, 9, 345, 52],⟨areaIndex (5,8,9),true,(160403/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 1, 355],⟨areaIndex (2,3,4),true,(7737/20000)⟩⟩,
   .regular ⟨.polynomial 33,[356, 4, 347],⟨areaIndex (3,4,9),true,(58221/200000)⟩⟩, .regular ⟨.polynomial 14,[354, 5, 2],⟨areaIndex (3,5,9),true,(89627/250000)⟩⟩,
   .regular ⟨.polynomial 17,[2],⟨areaIndex (2,4,5),false,(12263/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[340, 114, 373, 6, 391, 12, 384],⟨areaIndex (0,5,7),true,(6103/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[341, 360, 118, 332, 392, 13, 385],⟨areaIndex (0,5,8),true,(186457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[2, 95, 367, 368, 370, 4, 3],⟨areaIndex (3,7,9),true,(81659/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(81659/500000)⟩, ⟨areaIndex (0,5,8),true,(186457/1000000)⟩, ⟨areaIndex (0,5,7),true,(6103/50000)⟩,
   ⟨areaIndex (2,4,5),false,(12263/20000)⟩, ⟨areaIndex (3,5,9),true,(89627/250000)⟩, ⟨areaIndex (3,4,9),true,(58221/200000)⟩,
   ⟨areaIndex (2,3,4),true,(7737/20000)⟩, ⟨areaIndex (5,8,9),true,(160403/1000000)⟩, ⟨areaIndex (2,4,8),true,(128221/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(7457/50000)⟩, ⟨areaIndex (3,8,9),true,(21021/200000)⟩, ⟨areaIndex (2,3,8),true,(165629/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 19,[388, 1, 359],⟨areaIndex (0,3,5),true,(372457/1000000)⟩⟩, .regular ⟨.polynomial 20,[390, 384, 1],⟨areaIndex (0,3,9),true,(174659/500000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 385, 353],⟨areaIndex (0,5,9),true,(15403/50000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(15403/50000)⟩, ⟨areaIndex (0,3,9),true,(174659/500000)⟩, ⟨areaIndex (0,3,5),true,(372457/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(372457/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(174659/500000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(15403/50000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(6087/20000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(18693/62500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmplhStage0
