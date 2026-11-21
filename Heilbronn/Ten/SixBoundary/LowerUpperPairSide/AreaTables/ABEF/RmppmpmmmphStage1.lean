module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmmmpH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmphStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(627547/1000000)), ((21139/200000),(28939/50000)), ((103121/200000),(881577/1000000)), ((211701/500000),(907/1000)), ((21139/200000),(28939/50000)), ((123079/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((924619/2000000),(724123/1000000)), ((212863/1000000),(628479/1000000)), ((487363/1000000),(907/1000)), ((411847/1000000),(215419/250000)), ((71/100),(1)), ((119863/1000000),(113047/200000))]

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
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,7),false,(134155081257/200000000000)⟩,
   ⟨areaIndex (2,3,8),false,(114898588737/250000000000)⟩, ⟨areaIndex (2,3,7),false,(454701991117/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(190409747/200000000)⟩,
   ⟨areaIndex (2,3,4),false,(85618337/100000000)⟩, ⟨areaIndex (1,5,9),false,(38161900533/40000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,8),false,(775587870433/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(845282843189/1000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(225037855843/2000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (114898588737/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true false
      [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3])] (454701991117/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (190409747/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (85618337/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (38161900533/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (775587870433/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (845282843189/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (225037855843/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 8 2 3 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 0 1 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 7 2 3 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 8 2 3 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 8 9 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,2,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,5,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,4,5,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,1,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,8,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,2,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,4,8) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (2,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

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

def relation36 : Relation := .six 2 5 1 3 7 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,3,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,3,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 1 7 2 3 5 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (0,1,3) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 2 7 0 1 3 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (0,3,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 44, 26],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[10, 45, 24],⟨areaIndex (1,5,8),false,(804171/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[52, 45, 49, 48, 10],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 3,[49, 42, 47, 44, 2],⟨areaIndex (1,3,7),true,(25833/250000)⟩⟩,
   .regular ⟨.polynomial 4,[67, 27, 61, 41, 17],⟨areaIndex (2,3,8),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 5,[2, 30, 51, 41, 11],⟨areaIndex (1,3,9),true,(21671/200000)⟩⟩,
   .regular ⟨.polynomial 6,[52, 27, 2, 32, 8],⟨areaIndex (1,3,8),true,(55273/500000)⟩⟩, .regular ⟨.polynomial 7,[56, 31, 52, 40, 12],⟨areaIndex (1,5,7),true,(47523/500000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 32, 41, 35, 12],⟨areaIndex (4,5,7),true,(114127/1000000)⟩⟩, .regular ⟨.polynomial 9,[69, 32, 66, 41, 12],⟨areaIndex (0,5,8),true,(7057/62500)⟩⟩,
   .regular ⟨.polynomial 10,[47, 49, 34, 58, 43, 3, 8],⟨areaIndex (2,3,7),true,(31327/250000)⟩⟩, .regular ⟨.polynomial 11,[77, 34, 51, 70, 75, 39, 20],⟨areaIndex (0,4,8),true,(22949/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(22949/200000)⟩, ⟨areaIndex (2,3,7),true,(31327/250000)⟩, ⟨areaIndex (0,5,8),true,(7057/62500)⟩,
   ⟨areaIndex (4,5,7),true,(114127/1000000)⟩, ⟨areaIndex (1,5,7),true,(47523/500000)⟩, ⟨areaIndex (1,3,8),true,(55273/500000)⟩,
   ⟨areaIndex (1,3,9),true,(21671/200000)⟩, ⟨areaIndex (2,3,8),true,(25703/250000)⟩, ⟨areaIndex (1,3,7),true,(25833/250000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,5,8),false,(804171/1000000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34, 46, 43, 39, 48, 3, 17],⟨areaIndex (4,7,9),true,(120163/1000000)⟩⟩, .regular ⟨.polynomial 13,[50, 31, 44, 39, 49, 32, 13],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩,
   .regular ⟨.polynomial 14,[42, 43, 49, 34, 51, 32, 20],⟨areaIndex (5,8,9),true,(11579/100000)⟩⟩, .regular ⟨.polynomial 15,[76, 73, 4],⟨areaIndex (0,2,3),true,(77827/250000)⟩⟩,
   .regular ⟨.polynomial 16,[73, 6, 39],⟨areaIndex (0,3,5),true,(9341/31250)⟩⟩, .regular ⟨.polynomial 17,[9, 56, 34],⟨areaIndex (1,5,8),true,(140523/500000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 4, 44],⟨areaIndex (2,3,4),true,(317587/1000000)⟩⟩, .regular ⟨.polynomial 19,[53, 52, 10],⟨areaIndex (2,4,5),true,(300127/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[43, 40, 5],⟨areaIndex (3,5,9),true,(30179/100000)⟩⟩, .regular ⟨.polynomial 21,[18],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 22,[60],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(30179/100000)⟩, ⟨areaIndex (2,4,5),true,(300127/1000000)⟩, ⟨areaIndex (2,3,4),true,(317587/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(140523/500000)⟩, ⟨areaIndex (0,3,5),true,(9341/31250)⟩, ⟨areaIndex (0,2,3),true,(77827/250000)⟩,
   ⟨areaIndex (5,8,9),true,(11579/100000)⟩, ⟨areaIndex (2,4,8),true,(4871/40000)⟩, ⟨areaIndex (4,7,9),true,(120163/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[5],⟨areaIndex (2,4,5),false,(682413/1000000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (2,3,4),false,(699873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[41, 60, 81, 87, 77, 55, 44],⟨areaIndex (7,8,9),true,(14183/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[41, 57, 80, 88, 83, 7, 46],⟨areaIndex (4,5,7),true,(29459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[41, 51, 18, 85, 94, 38, 70],⟨areaIndex (1,4,8),false,(27319/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[42, 52, 19, 86, 94, 38],⟨areaIndex (1,5,8),false,(771091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[43, 53, 20, 87, 14, 67],⟨areaIndex (2,3,8),true,(53113/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[44, 54, 21, 88, 93, 8],⟨areaIndex (2,5,8),false,(705497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[44, 19, 84, 87, 99, 82, 79],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[44, 49, 85, 87, 21, 52, 51],⟨areaIndex (4,7,8),true,(95297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[44, 60, 74, 27, 99, 17, 90],⟨areaIndex (0,5,8),true,(157239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[44, 58, 17, 28, 82, 71, 66],⟨areaIndex (2,8,9),true,(22753/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(22753/200000)⟩, ⟨areaIndex (0,5,8),true,(157239/1000000)⟩, ⟨areaIndex (4,7,8),true,(95297/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (2,5,8),false,(705497/1000000)⟩, ⟨areaIndex (2,3,8),true,(53113/500000)⟩,
   ⟨areaIndex (1,5,8),false,(771091/1000000)⟩, ⟨areaIndex (1,4,8),false,(27319/40000)⟩, ⟨areaIndex (4,5,7),true,(29459/250000)⟩,
   ⟨areaIndex (7,8,9),true,(14183/125000)⟩, ⟨areaIndex (2,3,4),false,(699873/1000000)⟩, ⟨areaIndex (2,4,5),false,(682413/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[7, 2, 75, 77, 82, 29],⟨areaIndex (1,3,7),true,(54777/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[7, 54, 76, 29, 34, 74, 6],⟨areaIndex (2,3,7),true,(173303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[8, 55, 77, 30, 85, 69, 2],⟨areaIndex (2,7,9),true,(14749/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[46, 55, 77, 31, 79, 58, 57],⟨areaIndex (4,7,8),true,(111131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[17, 64, 73, 2, 17],⟨areaIndex (3,5,7),false,(640697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 13, 74, 75, 15, 17],⟨areaIndex (3,4,7),false,(550817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 59, 72, 75, 109, 107, 106],⟨areaIndex (0,1,7),true,(58759/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 3, 64, 69, 89, 6],⟨areaIndex (1,3,8),true,(16959/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[45, 62, 64, 70, 6, 78, 5],⟨areaIndex (2,7,8),true,(10711/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[46, 63, 65, 71, 69, 17, 61],⟨areaIndex (5,7,8),true,(121253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 67, 69, 83, 8],⟨areaIndex (2,3,8),true,(31473/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 68, 70, 83, 78, 8],⟨areaIndex (2,8,9),true,(61813/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(61813/500000)⟩, ⟨areaIndex (2,3,8),true,(31473/250000)⟩, ⟨areaIndex (5,7,8),true,(121253/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(10711/100000)⟩, ⟨areaIndex (1,3,8),true,(16959/125000)⟩, ⟨areaIndex (0,1,7),true,(58759/500000)⟩,
   ⟨areaIndex (3,4,7),false,(550817/1000000)⟩, ⟨areaIndex (3,5,7),false,(640697/1000000)⟩, ⟨areaIndex (4,7,8),true,(111131/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(14749/125000)⟩, ⟨areaIndex (2,3,7),true,(173303/1000000)⟩, ⟨areaIndex (1,3,7),true,(54777/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 24,[3, 69],⟨areaIndex (2,3,5),true,(8837/12500)⟩⟩, .regular ⟨.polynomial 25,[6, 102, 88],⟨areaIndex (0,1,8),true,(151759/500000)⟩⟩,
   .regular ⟨.polynomial 26,[107, 15, 73],⟨areaIndex (0,3,5),true,(343239/1000000)⟩⟩, .regular ⟨.polynomial 27,[104, 103, 24],⟨areaIndex (0,8,9),true,(37433/125000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 93, 86],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 0,[63, 9, 79],⟨areaIndex (1,4,8),false,(665633/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[95, 93, 14],⟨areaIndex (1,4,8),true,(297131/1000000)⟩⟩, .regular ⟨.polynomial 30,[32, 8, 78],⟨areaIndex (2,5,8),false,(172027/250000)⟩⟩,
   .regular ⟨.polynomial 31,[90, 89, 28],⟨areaIndex (2,4,5),true,(75959/250000)⟩⟩, .regular ⟨.polynomial 32,[90, 18, 73],⟨areaIndex (2,5,9),true,(37999/125000)⟩⟩,
   .regular ⟨.polynomial 33,[84, 79, 18],⟨areaIndex (3,4,7),true,(297131/1000000)⟩⟩, .regular ⟨.polynomial 34,[82, 80, 13],⟨areaIndex (3,5,7),true,(307253/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(307253/1000000)⟩, ⟨areaIndex (3,4,7),true,(297131/1000000)⟩, ⟨areaIndex (2,5,9),true,(37999/125000)⟩,
   ⟨areaIndex (2,4,5),true,(75959/250000)⟩, ⟨areaIndex (2,5,8),false,(172027/250000)⟩, ⟨areaIndex (1,4,8),true,(297131/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(665633/1000000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,8,9),true,(37433/125000)⟩,
   ⟨areaIndex (0,3,5),true,(343239/1000000)⟩, ⟨areaIndex (0,1,8),true,(151759/500000)⟩, ⟨areaIndex (2,3,5),true,(8837/12500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[7, 54, 107, 106, 68],⟨areaIndex (1,2,3),true,(21671/200000)⟩⟩, .regular ⟨.polynomial 3,[107, 100, 17, 102, 7],⟨areaIndex (1,3,7),true,(57959/500000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 87, 108, 98, 36],⟨areaIndex (1,3,9),true,(67707/500000)⟩⟩, .regular ⟨.polynomial 6,[109, 84, 1, 89, 21],⟨areaIndex (1,3,8),true,(68373/500000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 85, 26, 87, 23],⟨areaIndex (2,3,8),true,(63887/500000)⟩⟩, .regular ⟨.polynomial 7,[43, 5, 110, 98, 42],⟨areaIndex (1,5,7),true,(26359/250000)⟩⟩,
   .regular ⟨.polynomial 8,[100, 6, 99, 7, 70],⟨areaIndex (4,5,7),true,(61807/500000)⟩⟩, .regular ⟨.polynomial 36,[88, 45, 106, 18, 3, 100, 11],⟨areaIndex (1,3,7),true,(15963/125000)⟩⟩,
   .regular ⟨.polynomial 12,[47, 102, 10, 9, 104, 1, 45],⟨areaIndex (4,7,9),true,(71603/500000)⟩⟩, .regular ⟨.polynomial 13,[20, 87, 11, 95, 105, 88, 69],⟨areaIndex (2,4,8),true,(12611/100000)⟩⟩,
   .regular ⟨.polynomial 14,[98, 22, 13, 90, 21, 88, 44],⟨areaIndex (5,8,9),true,(150743/1000000)⟩⟩, .regular ⟨.polynomial 37,[80, 7, 94],⟨areaIndex (1,5,8),false,(30417/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(30417/40000)⟩, ⟨areaIndex (5,8,9),true,(150743/1000000)⟩, ⟨areaIndex (2,4,8),true,(12611/100000)⟩,
   ⟨areaIndex (4,7,9),true,(71603/500000)⟩, ⟨areaIndex (1,3,7),true,(15963/125000)⟩, ⟨areaIndex (4,5,7),true,(61807/500000)⟩,
   ⟨areaIndex (1,5,7),true,(26359/250000)⟩, ⟨areaIndex (2,3,8),true,(63887/500000)⟩, ⟨areaIndex (1,3,8),true,(68373/500000)⟩,
   ⟨areaIndex (1,3,9),true,(67707/500000)⟩, ⟨areaIndex (1,3,7),true,(57959/500000)⟩, ⟨areaIndex (1,2,3),true,(21671/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[7, 2, 98],⟨areaIndex (2,3,4),true,(86721/250000)⟩⟩, .regular ⟨.polynomial 38,[50, 8, 96],⟨areaIndex (2,5,8),false,(343113/500000)⟩⟩,
   .regular ⟨.polynomial 19,[108, 107, 7],⟨areaIndex (2,4,5),true,(154807/500000)⟩⟩, .regular ⟨.polynomial 20,[98, 95, 4],⟨areaIndex (3,5,9),true,(336743/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[15],⟨areaIndex (1,2,5),true,(21671/200000)⟩⟩, .regular ⟨.polynomial 22,[28],⟨areaIndex (3,4,5),false,(3663/12500)⟩⟩,
   .regular ⟨.polynomial 23,[5],⟨areaIndex (2,4,5),false,(163279/250000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,4),false,(345193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[95, 114, 135, 141, 28, 32, 98],⟨areaIndex (7,8,9),true,(7487/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[93, 12, 133, 136, 148, 28, 128],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[92, 108, 27, 18, 147, 31, 138],⟨areaIndex (0,5,8),true,(176141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 37, 122, 17, 22, 34, 18],⟨areaIndex (2,3,7),true,(2879/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(2879/15625)⟩, ⟨areaIndex (0,5,8),true,(176141/1000000)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩,
   ⟨areaIndex (7,8,9),true,(7487/62500)⟩, ⟨areaIndex (2,3,4),false,(345193/500000)⟩, ⟨areaIndex (2,4,5),false,(163279/250000)⟩,
   ⟨areaIndex (3,4,5),false,(3663/12500)⟩, ⟨areaIndex (1,2,5),true,(21671/200000)⟩, ⟨areaIndex (3,5,9),true,(336743/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(154807/500000)⟩, ⟨areaIndex (2,5,8),false,(343113/500000)⟩, ⟨areaIndex (2,3,4),true,(86721/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[12, 38, 123, 18, 131, 26, 36],⟨areaIndex (2,7,9),true,(2461/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[92, 101, 123, 19, 30, 104, 103],⟨areaIndex (4,7,8),true,(56449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[63, 26, 119, 2, 63],⟨areaIndex (3,5,7),false,(39359/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 20, 120, 121, 7, 9],⟨areaIndex (3,4,7),false,(1071/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[14, 42, 43, 121, 155, 153, 38],⟨areaIndex (0,1,7),true,(12153/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 3, 110, 115, 135, 21],⟨areaIndex (1,3,8),true,(8919/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[91, 108, 110, 116, 6, 124, 5],⟨areaIndex (2,7,8),true,(21851/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[92, 109, 111, 117, 31, 24, 107],⟨areaIndex (5,7,8),true,(125813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 113, 115, 43, 8],⟨areaIndex (2,3,8),true,(131613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 114, 116, 129, 35, 8],⟨areaIndex (2,8,9),true,(32149/250000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 115],⟨areaIndex (2,3,5),true,(141821/200000)⟩⟩, .regular ⟨.polynomial 25,[6, 148, 134],⟨areaIndex (0,1,8),true,(30753/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(30753/100000)⟩, ⟨areaIndex (2,3,5),true,(141821/200000)⟩, ⟨areaIndex (2,8,9),true,(32149/250000)⟩,
   ⟨areaIndex (2,3,8),true,(131613/1000000)⟩, ⟨areaIndex (5,7,8),true,(125813/1000000)⟩, ⟨areaIndex (2,7,8),true,(21851/200000)⟩,
   ⟨areaIndex (1,3,8),true,(8919/62500)⟩, ⟨areaIndex (0,1,7),true,(12153/100000)⟩, ⟨areaIndex (3,4,7),false,(1071/2000)⟩,
   ⟨areaIndex (3,5,7),false,(39359/62500)⟩, ⟨areaIndex (4,7,8),true,(56449/500000)⟩, ⟨areaIndex (2,7,9),true,(2461/20000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[153, 13, 119],⟨areaIndex (0,3,5),true,(362141/1000000)⟩⟩, .regular ⟨.polynomial 27,[150, 149, 16],⟨areaIndex (0,8,9),true,(4778/15625)⟩⟩,
   .regular ⟨.polynomial 28,[16, 139, 132],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 1,[108, 9, 122],⟨areaIndex (1,5,8),false,(754467/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[141, 139, 14],⟨areaIndex (1,4,8),true,(149449/500000)⟩⟩, .regular ⟨.polynomial 30,[78, 8, 124],⟨areaIndex (2,5,8),false,(682387/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[135, 17, 118],⟨areaIndex (2,5,9),true,(6181/20000)⟩⟩, .regular ⟨.polynomial 33,[129, 124, 17],⟨areaIndex (3,4,7),true,(149449/500000)⟩⟩,
   .regular ⟨.polynomial 34,[127, 125, 12],⟨areaIndex (3,5,7),true,(311813/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 42, 152, 151, 113],⟨areaIndex (1,2,3),true,(23541/200000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 131, 152, 142, 26],⟨areaIndex (1,3,9),true,(141053/1000000)⟩⟩, .regular ⟨.polynomial 35,[12, 128, 23, 130, 20],⟨areaIndex (2,3,8),true,(13193/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(13193/100000)⟩, ⟨areaIndex (1,3,9),true,(141053/1000000)⟩, ⟨areaIndex (1,2,3),true,(23541/200000)⟩,
   ⟨areaIndex (3,5,7),true,(311813/1000000)⟩, ⟨areaIndex (3,4,7),true,(149449/500000)⟩, ⟨areaIndex (2,5,9),true,(6181/20000)⟩,
   ⟨areaIndex (2,5,8),false,(682387/1000000)⟩, ⟨areaIndex (1,4,8),true,(149449/500000)⟩, ⟨areaIndex (1,5,8),false,(754467/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(30073/100000)⟩, ⟨areaIndex (0,8,9),true,(4778/15625)⟩, ⟨areaIndex (0,3,5),true,(362141/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 7,[31, 3, 153, 141, 85],⟨areaIndex (1,5,7),true,(10841/100000)⟩⟩, .regular ⟨.polynomial 8,[143, 4, 142, 5, 113],⟨areaIndex (4,5,7),true,(31227/250000)⟩⟩,
   .regular ⟨.polynomial 39,[34, 28, 7, 42, 146, 1, 87],⟨areaIndex (1,7,9),true,(3889/40000)⟩⟩, .regular ⟨.polynomial 36,[132, 34, 150, 16, 21, 144, 9],⟨areaIndex (1,3,7),true,(130857/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[36, 146, 9, 8, 148, 2, 89],⟨areaIndex (4,7,9),true,(149181/1000000)⟩⟩, .regular ⟨.polynomial 13,[18, 131, 10, 139, 149, 132, 113],⟨areaIndex (2,4,8),true,(126933/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[142, 20, 39, 134, 19, 132, 34],⟨areaIndex (5,8,9),true,(154551/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 154, 23],⟨areaIndex (1,5,8),true,(327223/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 2, 142],⟨areaIndex (2,3,4),true,(351863/1000000)⟩⟩, .regular ⟨.polynomial 19,[151, 150, 7],⟨areaIndex (2,4,5),true,(77727/250000)⟩⟩,
   .regular ⟨.polynomial 20,[141, 138, 3],⟨areaIndex (3,5,9),true,(340551/1000000)⟩⟩, .regular ⟨.polynomial 21,[13],⟨areaIndex (1,2,5),true,(23541/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(23541/200000)⟩, ⟨areaIndex (3,5,9),true,(340551/1000000)⟩, ⟨areaIndex (2,4,5),true,(77727/250000)⟩,
   ⟨areaIndex (2,3,4),true,(351863/1000000)⟩, ⟨areaIndex (1,5,8),true,(327223/1000000)⟩, ⟨areaIndex (5,8,9),true,(154551/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(126933/1000000)⟩, ⟨areaIndex (4,7,9),true,(149181/1000000)⟩, ⟨areaIndex (1,3,7),true,(130857/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(3889/40000)⟩, ⟨areaIndex (4,5,7),true,(31227/250000)⟩, ⟨areaIndex (1,5,7),true,(10841/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 22,[25],⟨areaIndex (3,4,5),false,(58179/200000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(648137/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,4),false,(172273/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[138, 157, 178, 184, 25, 29, 141],⟨areaIndex (7,8,9),true,(2423/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[136, 11, 176, 179, 191, 25, 171],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[135, 151, 24, 35, 190, 28, 181],⟨areaIndex (0,5,8),true,(182953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[135, 149, 10, 36, 6, 103],⟨areaIndex (2,5,8),false,(680039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[27, 35, 166, 18, 21, 32, 19],⟨areaIndex (2,3,7),true,(24081/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[28, 36, 167, 19, 175, 25, 34],⟨areaIndex (2,7,9),true,(62373/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[136, 145, 18, 20, 28, 148, 147],⟨areaIndex (4,7,8),true,(11307/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[107, 25, 163, 2, 107],⟨areaIndex (3,5,7),false,(77669/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 21, 164, 165, 8, 10],⟨areaIndex (3,4,7),false,(533079/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(533079/1000000)⟩, ⟨areaIndex (3,5,7),false,(77669/125000)⟩, ⟨areaIndex (4,7,8),true,(11307/100000)⟩,
   ⟨areaIndex (2,7,9),true,(62373/500000)⟩, ⟨areaIndex (2,3,7),true,(24081/125000)⟩, ⟨areaIndex (2,5,8),false,(680039/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(182953/1000000)⟩, ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (7,8,9),true,(2423/20000)⟩,
   ⟨areaIndex (2,3,4),false,(172273/250000)⟩, ⟨areaIndex (2,4,5),false,(648137/1000000)⟩, ⟨areaIndex (3,4,5),false,(58179/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 40, 41, 165, 199, 197, 36],⟨areaIndex (0,1,7),true,(61169/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 3, 154, 159, 179, 21],⟨areaIndex (1,3,8),true,(143903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[135, 152, 154, 160, 6, 168, 5],⟨areaIndex (2,7,8),true,(110607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[136, 153, 155, 161, 30, 25, 151],⟨areaIndex (5,7,8),true,(63299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 157, 159, 41, 8],⟨areaIndex (2,3,8),true,(16871/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 158, 160, 173, 34, 8],⟨areaIndex (2,8,9),true,(16261/125000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 159],⟨areaIndex (2,3,5),true,(710457/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 197, 27],⟨areaIndex (0,1,3),true,(69239/200000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 193, 179],⟨areaIndex (0,1,8),true,(154169/500000)⟩⟩, .regular ⟨.polynomial 26,[198, 15, 164],⟨areaIndex (0,3,5),true,(368953/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[195, 194, 18],⟨areaIndex (0,8,9),true,(6143/20000)⟩⟩, .regular ⟨.polynomial 28,[18, 184, 177],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,8,9),true,(6143/20000)⟩, ⟨areaIndex (0,3,5),true,(368953/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(154169/500000)⟩, ⟨areaIndex (0,1,3),true,(69239/200000)⟩, ⟨areaIndex (2,3,5),true,(710457/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(16261/125000)⟩, ⟨areaIndex (2,3,8),true,(16871/125000)⟩, ⟨areaIndex (5,7,8),true,(63299/500000)⟩,
   ⟨areaIndex (2,7,8),true,(110607/1000000)⟩, ⟨areaIndex (1,3,8),true,(143903/1000000)⟩, ⟨areaIndex (0,1,7),true,(61169/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 1,[153, 10, 167],⟨areaIndex (1,5,8),false,(188317/250000)⟩⟩, .regular ⟨.polynomial 29,[186, 184, 15],⟨areaIndex (1,4,8),true,(29907/100000)⟩⟩,
   .regular ⟨.polynomial 30,[123, 9, 169],⟨areaIndex (2,5,8),false,(84879/125000)⟩⟩, .regular ⟨.polynomial 32,[180, 18, 163],⟨areaIndex (2,5,9),true,(155373/500000)⟩⟩,
   .regular ⟨.polynomial 33,[174, 169, 18],⟨areaIndex (3,4,7),true,(29907/100000)⟩⟩, .regular ⟨.polynomial 34,[172, 170, 13],⟨areaIndex (3,5,7),true,(156299/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 43, 197, 196, 158],⟨areaIndex (1,2,3),true,(29909/250000)⟩⟩, .regular ⟨.polynomial 5,[0, 176, 197, 187, 28],⟨areaIndex (1,3,9),true,(1421/10000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 173, 24, 175, 21],⟨areaIndex (2,3,8),true,(13517/100000)⟩⟩, .regular ⟨.polynomial 7,[33, 3, 198, 186, 130],⟨areaIndex (1,5,7),true,(55863/500000)⟩⟩,
   .regular ⟨.polynomial 8,[188, 4, 187, 5, 158],⟨areaIndex (4,5,7),true,(7819/62500)⟩⟩, .regular ⟨.polynomial 39,[36, 30, 7, 43, 191, 1, 132],⟨areaIndex (1,7,9),true,(12431/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(12431/125000)⟩, ⟨areaIndex (4,5,7),true,(7819/62500)⟩, ⟨areaIndex (1,5,7),true,(55863/500000)⟩,
   ⟨areaIndex (2,3,8),true,(13517/100000)⟩, ⟨areaIndex (1,3,9),true,(1421/10000)⟩, ⟨areaIndex (1,2,3),true,(29909/250000)⟩,
   ⟨areaIndex (3,5,7),true,(156299/500000)⟩, ⟨areaIndex (3,4,7),true,(29907/100000)⟩, ⟨areaIndex (2,5,9),true,(155373/500000)⟩,
   ⟨areaIndex (2,5,8),false,(84879/125000)⟩, ⟨areaIndex (1,4,8),true,(29907/100000)⟩, ⟨areaIndex (1,5,8),false,(188317/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 36,[177, 36, 195, 17, 22, 189, 9],⟨areaIndex (1,3,7),true,(133133/1000000)⟩⟩, .regular ⟨.polynomial 41,[17, 190, 15, 32, 222, 29, 166],⟨areaIndex (0,2,7),true,(93441/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[39, 192, 10, 9, 194, 3, 135],⟨areaIndex (4,7,9),true,(15021/100000)⟩⟩, .regular ⟨.polynomial 13,[20, 177, 11, 185, 195, 178, 159],⟨areaIndex (2,4,8),true,(127281/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[188, 22, 42, 180, 21, 178, 37],⟨areaIndex (5,8,9),true,(777/5000)⟩⟩, .regular ⟨.polynomial 17,[7, 200, 25],⟨areaIndex (1,5,8),true,(82831/250000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 2, 188],⟨areaIndex (2,3,4),true,(355451/1000000)⟩⟩, .regular ⟨.polynomial 19,[197, 196, 8],⟨areaIndex (2,4,5),true,(4861/15625)⟩⟩,
   .regular ⟨.polynomial 20,[187, 184, 3],⟨areaIndex (3,5,9),true,(1707/5000)⟩⟩, .regular ⟨.polynomial 21,[14],⟨areaIndex (1,2,5),true,(29909/250000)⟩⟩,
   .regular ⟨.polynomial 22,[27],⟨areaIndex (3,4,5),false,(289543/1000000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(644549/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(644549/1000000)⟩, ⟨areaIndex (3,4,5),false,(289543/1000000)⟩, ⟨areaIndex (1,2,5),true,(29909/250000)⟩,
   ⟨areaIndex (3,5,9),true,(1707/5000)⟩, ⟨areaIndex (2,4,5),true,(4861/15625)⟩, ⟨areaIndex (2,3,4),true,(355451/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(82831/250000)⟩, ⟨areaIndex (5,8,9),true,(777/5000)⟩, ⟨areaIndex (2,4,8),true,(127281/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(15021/100000)⟩, ⟨areaIndex (0,2,7),true,(93441/1000000)⟩, ⟨areaIndex (1,3,7),true,(133133/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (2,3,4),false,(10764/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[184, 203, 224, 11, 26, 31, 187],⟨areaIndex (7,8,9),true,(60749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[182, 11, 222, 225, 237, 26, 217],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[181, 197, 25, 37, 236, 29, 227],⟨areaIndex (0,5,8),true,(185283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[181, 195, 10, 38, 6, 149],⟨areaIndex (2,5,8),false,(16969/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[28, 37, 212, 19, 22, 34, 20],⟨areaIndex (2,3,7),true,(194883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[29, 38, 213, 20, 221, 26, 36],⟨areaIndex (2,7,9),true,(15673/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[182, 191, 19, 21, 29, 194, 193],⟨areaIndex (4,7,8),true,(113087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[153, 26, 209, 2, 153],⟨areaIndex (3,5,7),false,(619117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 22, 210, 211, 8, 10],⟨areaIndex (3,4,7),false,(132969/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 42, 43, 211, 245, 243, 37],⟨areaIndex (0,1,7),true,(15313/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 3, 200, 205, 225, 22],⟨areaIndex (1,3,8),true,(72313/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(72313/500000)⟩, ⟨areaIndex (0,1,7),true,(15313/125000)⟩, ⟨areaIndex (3,4,7),false,(132969/250000)⟩,
   ⟨areaIndex (3,5,7),false,(619117/1000000)⟩, ⟨areaIndex (4,7,8),true,(113087/1000000)⟩, ⟨areaIndex (2,7,9),true,(15673/125000)⟩,
   ⟨areaIndex (2,3,7),true,(194883/1000000)⟩, ⟨areaIndex (2,5,8),false,(16969/25000)⟩, ⟨areaIndex (0,5,8),true,(185283/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (7,8,9),true,(60749/500000)⟩, ⟨areaIndex (2,3,4),false,(10764/15625)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[181, 198, 200, 206, 6, 214, 5],⟨areaIndex (2,7,8),true,(6937/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[182, 199, 201, 207, 31, 26, 197],⟨areaIndex (5,7,8),true,(126729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 203, 205, 43, 8],⟨areaIndex (2,3,8),true,(67997/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 204, 206, 219, 35, 8],⟨areaIndex (2,8,9),true,(130573/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 205],⟨areaIndex (2,3,5),true,(355421/500000)⟩⟩, .regular ⟨.polynomial 40,[6, 243, 28],⟨areaIndex (0,1,3),true,(348637/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 239, 225],⟨areaIndex (0,1,8),true,(38563/125000)⟩⟩, .regular ⟨.polynomial 26,[244, 15, 210],⟨areaIndex (0,3,5),true,(371283/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[241, 240, 18],⟨areaIndex (0,8,9),true,(153749/500000)⟩⟩, .regular ⟨.polynomial 28,[18, 230, 223],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[199, 10, 213],⟨areaIndex (1,5,8),false,(150509/200000)⟩⟩, .regular ⟨.polynomial 29,[232, 230, 15],⟨areaIndex (1,4,8),true,(299087/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(299087/1000000)⟩, ⟨areaIndex (1,5,8),false,(150509/200000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(153749/500000)⟩, ⟨areaIndex (0,3,5),true,(371283/1000000)⟩, ⟨areaIndex (0,1,8),true,(38563/125000)⟩,
   ⟨areaIndex (0,1,3),true,(348637/1000000)⟩, ⟨areaIndex (2,3,5),true,(355421/500000)⟩, ⟨areaIndex (2,8,9),true,(130573/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(67997/500000)⟩, ⟨areaIndex (5,7,8),true,(126729/1000000)⟩, ⟨areaIndex (2,7,8),true,(6937/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 30,[169, 9, 215],⟨areaIndex (2,5,8),false,(339003/500000)⟩⟩, .regular ⟨.polynomial 32,[226, 18, 209],⟨areaIndex (2,5,9),true,(38923/125000)⟩⟩,
   .regular ⟨.polynomial 33,[220, 215, 18],⟨areaIndex (3,4,7),true,(299087/1000000)⟩⟩, .regular ⟨.polynomial 34,[218, 216, 13],⟨areaIndex (3,5,7),true,(312729/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 44, 243, 242, 204],⟨areaIndex (1,2,3),true,(14999/125000)⟩⟩, .regular ⟨.polynomial 5,[0, 222, 243, 233, 28],⟨areaIndex (1,3,9),true,(28457/200000)⟩⟩,
   .regular ⟨.polynomial 35,[13, 219, 24, 221, 21],⟨areaIndex (2,3,8),true,(34013/250000)⟩⟩, .regular ⟨.polynomial 7,[33, 3, 244, 232, 176],⟨areaIndex (1,5,7),true,(112409/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[234, 4, 233, 5, 204],⟨areaIndex (4,5,7),true,(62567/500000)⟩⟩, .regular ⟨.polynomial 39,[36, 30, 7, 44, 237, 1, 178],⟨areaIndex (1,7,9),true,(25127/250000)⟩⟩,
   .regular ⟨.polynomial 36,[223, 36, 241, 17, 22, 235, 9],⟨areaIndex (1,3,7),true,(16719/125000)⟩⟩, .regular ⟨.polynomial 41,[17, 236, 15, 32, 268, 29, 212],⟨areaIndex (0,2,7),true,(1177/12500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(1177/12500)⟩, ⟨areaIndex (1,3,7),true,(16719/125000)⟩, ⟨areaIndex (1,7,9),true,(25127/250000)⟩,
   ⟨areaIndex (4,5,7),true,(62567/500000)⟩, ⟨areaIndex (1,5,7),true,(112409/1000000)⟩, ⟨areaIndex (2,3,8),true,(34013/250000)⟩,
   ⟨areaIndex (1,3,9),true,(28457/200000)⟩, ⟨areaIndex (1,2,3),true,(14999/125000)⟩, ⟨areaIndex (3,5,7),true,(312729/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(299087/1000000)⟩, ⟨areaIndex (2,5,9),true,(38923/125000)⟩, ⟨areaIndex (2,5,8),false,(339003/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 12,[39, 238, 10, 9, 240, 3, 181],⟨areaIndex (4,7,9),true,(37629/250000)⟩⟩, .regular ⟨.polynomial 13,[20, 223, 11, 231, 241, 224, 205],⟨areaIndex (2,4,8),true,(63699/500000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 0, 232],⟨areaIndex (2,3,4),true,(7129/20000)⟩⟩, .regular ⟨.polynomial 38,[184, 8, 230],⟨areaIndex (2,5,8),false,(169487/250000)⟩⟩,
   .regular ⟨.polynomial 19,[242, 241, 7],⟨areaIndex (2,4,5),true,(155567/500000)⟩⟩, .regular ⟨.polynomial 21,[12],⟨areaIndex (1,2,5),true,(14999/125000)⟩⟩,
   .regular ⟨.polynomial 22,[25],⟨areaIndex (3,4,5),false,(144579/500000)⟩⟩, .regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(12871/20000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (2,3,4),false,(344433/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[228, 247, 268, 9, 24, 29, 231],⟨areaIndex (7,8,9),true,(121601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[226, 9, 266, 269, 281, 24, 261],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[225, 241, 23, 35, 280, 27, 271],⟨areaIndex (0,5,8),true,(186067/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(186067/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (7,8,9),true,(121601/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(344433/500000)⟩, ⟨areaIndex (2,4,5),false,(12871/20000)⟩, ⟨areaIndex (3,4,5),false,(144579/500000)⟩,
   ⟨areaIndex (1,2,5),true,(14999/125000)⟩, ⟨areaIndex (2,4,5),true,(155567/500000)⟩, ⟨areaIndex (2,5,8),false,(169487/250000)⟩,
   ⟨areaIndex (2,3,4),true,(7129/20000)⟩, ⟨areaIndex (2,4,8),true,(63699/500000)⟩, ⟨areaIndex (4,7,9),true,(37629/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[25, 34, 255, 16, 19, 31, 17],⟨areaIndex (2,3,7),true,(12213/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[26, 35, 256, 17, 264, 23, 33],⟨areaIndex (2,7,9),true,(157/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[225, 234, 16, 18, 26, 237, 236],⟨areaIndex (4,7,8),true,(113089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[196, 23, 252, 2, 196],⟨areaIndex (3,5,7),false,(19331/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 19, 253, 254, 7, 9],⟨areaIndex (3,4,7),false,(132889/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[13, 39, 40, 254, 288, 286, 34],⟨areaIndex (0,1,7),true,(61281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 3, 243, 248, 268, 19],⟨areaIndex (1,3,8),true,(144821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[224, 241, 243, 249, 6, 257, 5],⟨areaIndex (2,7,8),true,(111091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[225, 242, 244, 250, 28, 23, 240],⟨areaIndex (5,7,8),true,(126751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 246, 248, 40, 8],⟨areaIndex (2,3,8),true,(68123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 247, 249, 262, 32, 8],⟨areaIndex (2,8,9),true,(130733/1000000)⟩⟩, .regular ⟨.polynomial 24,[3, 248],⟨areaIndex (2,3,5),true,(710941/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(710941/1000000)⟩, ⟨areaIndex (2,8,9),true,(130733/1000000)⟩, ⟨areaIndex (2,3,8),true,(68123/500000)⟩,
   ⟨areaIndex (5,7,8),true,(126751/1000000)⟩, ⟨areaIndex (2,7,8),true,(111091/1000000)⟩, ⟨areaIndex (1,3,8),true,(144821/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(61281/500000)⟩, ⟨areaIndex (3,4,7),false,(132889/250000)⟩, ⟨areaIndex (3,5,7),false,(19331/31250)⟩,
   ⟨areaIndex (4,7,8),true,(113089/1000000)⟩, ⟨areaIndex (2,7,9),true,(157/1250)⟩, ⟨areaIndex (2,3,7),true,(12213/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 40,[6, 286, 25],⟨areaIndex (0,1,3),true,(174657/500000)⟩⟩, .regular ⟨.polynomial 25,[7, 282, 268],⟨areaIndex (0,1,8),true,(154281/500000)⟩⟩,
   .regular ⟨.polynomial 26,[287, 14, 253],⟨areaIndex (0,3,5),true,(372067/1000000)⟩⟩, .regular ⟨.polynomial 27,[284, 283, 17],⟨areaIndex (0,8,9),true,(307601/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 273, 266],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 1,[242, 10, 256],⟨areaIndex (1,5,8),false,(15047/20000)⟩⟩,
   .regular ⟨.polynomial 29,[275, 273, 15],⟨areaIndex (1,4,8),true,(299089/1000000)⟩⟩, .regular ⟨.polynomial 30,[212, 9, 258],⟨areaIndex (2,5,8),false,(338877/500000)⟩⟩,
   .regular ⟨.polynomial 32,[269, 18, 252],⟨areaIndex (2,5,9),true,(779/2500)⟩⟩, .regular ⟨.polynomial 33,[263, 258, 18],⟨areaIndex (3,4,7),true,(299089/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[261, 259, 13],⟨areaIndex (3,5,7),true,(312751/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 41, 286, 285, 247],⟨areaIndex (1,2,3),true,(24011/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(24011/200000)⟩, ⟨areaIndex (3,5,7),true,(312751/1000000)⟩, ⟨areaIndex (3,4,7),true,(299089/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(779/2500)⟩, ⟨areaIndex (2,5,8),false,(338877/500000)⟩, ⟨areaIndex (1,4,8),true,(299089/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(15047/20000)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(307601/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(372067/1000000)⟩, ⟨areaIndex (0,1,8),true,(154281/500000)⟩, ⟨areaIndex (0,1,3),true,(174657/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 5,[0, 265, 286, 276, 27],⟨areaIndex (1,3,9),true,(142317/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 262, 24, 264, 21],⟨areaIndex (2,3,8),true,(136261/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[32, 3, 287, 275, 219],⟨areaIndex (1,5,7),true,(22507/200000)⟩⟩, .regular ⟨.polynomial 8,[277, 4, 276, 5, 247],⟨areaIndex (4,5,7),true,(125139/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[265, 34, 283, 16, 21, 277, 8],⟨areaIndex (1,3,7),true,(13389/100000)⟩⟩, .regular ⟨.polynomial 41,[16, 278, 14, 30, 310, 28, 254],⟨areaIndex (0,2,7),true,(18873/200000)⟩⟩,
   .regular ⟨.polynomial 13,[18, 264, 9, 272, 282, 265, 246],⟨areaIndex (2,4,8),true,(63717/500000)⟩⟩, .regular ⟨.polynomial 18,[5, 0, 273],⟨areaIndex (2,3,4),true,(71339/200000)⟩⟩,
   .regular ⟨.polynomial 38,[225, 6, 271],⟨areaIndex (2,5,8),false,(677739/1000000)⟩⟩, .regular ⟨.polynomial 19,[283, 282, 5],⟨areaIndex (2,4,5),true,(311139/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[10],⟨areaIndex (1,2,5),true,(24011/200000)⟩⟩, .regular ⟨.polynomial 22,[23],⟨areaIndex (3,4,5),false,(289059/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(289059/1000000)⟩, ⟨areaIndex (1,2,5),true,(24011/200000)⟩, ⟨areaIndex (2,4,5),true,(311139/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(677739/1000000)⟩, ⟨areaIndex (2,3,4),true,(71339/200000)⟩, ⟨areaIndex (2,4,8),true,(63717/500000)⟩,
   ⟨areaIndex (0,2,7),true,(18873/200000)⟩, ⟨areaIndex (1,3,7),true,(13389/100000)⟩, ⟨areaIndex (4,5,7),true,(125139/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(22507/200000)⟩, ⟨areaIndex (2,3,8),true,(136261/1000000)⟩, ⟨areaIndex (1,3,9),true,(142317/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 23,[4],⟨areaIndex (2,4,5),false,(128661/200000)⟩⟩, .regular ⟨.polynomial 23,[3],⟨areaIndex (2,3,4),false,(688861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[269, 288, 309, 8, 22, 27, 272],⟨areaIndex (7,8,9),true,(121633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[265, 281, 20, 32, 320, 24, 311],⟨areaIndex (0,5,8),true,(18633/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[22, 31, 295, 13, 16, 28, 14],⟨areaIndex (2,3,7),true,(611/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[23, 32, 296, 14, 304, 20, 30],⟨areaIndex (2,7,9),true,(25133/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[235, 19, 291, 1, 7, 303],⟨areaIndex (1,5,7),true,(112557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[236, 20, 292, 2, 236],⟨areaIndex (3,5,7),false,(7731/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 16, 293, 294, 6, 8],⟨areaIndex (3,4,7),false,(265739/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[12, 36, 37, 294, 328, 326, 31],⟨areaIndex (0,1,7),true,(122579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 43, 283, 288, 308, 17],⟨areaIndex (1,3,8),true,(144867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[264, 281, 283, 289, 6, 297, 5],⟨areaIndex (2,7,8),true,(22223/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(22223/200000)⟩, ⟨areaIndex (1,3,8),true,(144867/1000000)⟩, ⟨areaIndex (0,1,7),true,(122579/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(265739/500000)⟩, ⟨areaIndex (3,5,7),false,(7731/12500)⟩, ⟨areaIndex (1,5,7),true,(112557/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(25133/200000)⟩, ⟨areaIndex (2,3,7),true,(611/3125)⟩, ⟨areaIndex (0,5,8),true,(18633/100000)⟩,
   ⟨areaIndex (7,8,9),true,(121633/1000000)⟩, ⟨areaIndex (2,3,4),false,(688861/1000000)⟩, ⟨areaIndex (2,4,5),false,(128661/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[265, 282, 284, 290, 25, 20, 280],⟨areaIndex (5,7,8),true,(63377/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 286, 288, 37, 8],⟨areaIndex (2,3,8),true,(136303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 287, 289, 302, 29, 8],⟨areaIndex (2,8,9),true,(65391/500000)⟩⟩, .regular ⟨.polynomial 24,[3, 288],⟨areaIndex (2,3,5),true,(142193/200000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 326, 23],⟨areaIndex (0,1,3),true,(349469/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 322, 308],⟨areaIndex (0,1,8),true,(308579/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[327, 14, 293],⟨areaIndex (0,3,5),true,(37233/100000)⟩⟩, .regular ⟨.polynomial 27,[324, 323, 16],⟨areaIndex (0,8,9),true,(307633/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[281, 9, 295],⟨areaIndex (1,5,8),false,(47019/62500)⟩⟩, .regular ⟨.polynomial 30,[250, 7, 296],⟨areaIndex (2,5,8),false,(677697/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[307, 16, 290],⟨areaIndex (2,5,9),true,(62333/200000)⟩⟩, .regular ⟨.polynomial 34,[298, 296, 10],⟨areaIndex (3,5,7),true,(156377/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(156377/500000)⟩, ⟨areaIndex (2,5,9),true,(62333/200000)⟩, ⟨areaIndex (2,5,8),false,(677697/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(47019/62500)⟩, ⟨areaIndex (0,8,9),true,(307633/1000000)⟩, ⟨areaIndex (0,3,5),true,(37233/100000)⟩,
   ⟨areaIndex (0,1,8),true,(308579/1000000)⟩, ⟨areaIndex (0,1,3),true,(349469/1000000)⟩, ⟨areaIndex (2,3,5),true,(142193/200000)⟩,
   ⟨areaIndex (2,8,9),true,(65391/500000)⟩, ⟨areaIndex (2,3,8),true,(136303/1000000)⟩, ⟨areaIndex (5,7,8),true,(63377/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 2,[43, 35, 323, 322, 284],⟨areaIndex (1,2,3),true,(60033/500000)⟩⟩, .regular ⟨.polynomial 5,[0, 302, 323, 313, 23],⟨areaIndex (1,3,9),true,(71161/500000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 299, 21, 301, 18],⟨areaIndex (2,3,8),true,(68153/500000)⟩⟩, .regular ⟨.polynomial 36,[300, 28, 318, 11, 16, 312, 5],⟨areaIndex (1,3,7),true,(837/6250)⟩⟩,
   .regular ⟨.polynomial 41,[11, 313, 9, 65, 345, 23, 289],⟨areaIndex (0,2,7),true,(4721/50000)⟩⟩, .regular ⟨.polynomial 13,[13, 299, 6, 307, 317, 300, 281],⟨areaIndex (2,4,8),true,(31861/250000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 0, 308],⟨areaIndex (2,3,4),true,(1427/4000)⟩⟩, .regular ⟨.polynomial 38,[260, 4, 306],⟨areaIndex (2,5,8),false,(338847/500000)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (1,2,5),true,(60033/500000)⟩⟩, .regular ⟨.polynomial 22,[17],⟨areaIndex (3,4,5),false,(57807/200000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(2573/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[302, 321, 342, 6, 15, 20, 305],⟨areaIndex (7,8,9),true,(121643/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(121643/1000000)⟩, ⟨areaIndex (2,4,5),false,(2573/4000)⟩, ⟨areaIndex (3,4,5),false,(57807/200000)⟩,
   ⟨areaIndex (1,2,5),true,(60033/500000)⟩, ⟨areaIndex (2,5,8),false,(338847/500000)⟩, ⟨areaIndex (2,3,4),true,(1427/4000)⟩,
   ⟨areaIndex (2,4,8),true,(31861/250000)⟩, ⟨areaIndex (0,2,7),true,(4721/50000)⟩, ⟨areaIndex (1,3,7),true,(837/6250)⟩,
   ⟨areaIndex (2,3,8),true,(68153/500000)⟩, ⟨areaIndex (1,3,9),true,(71161/500000)⟩, ⟨areaIndex (1,2,3),true,(60033/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[298, 314, 53, 25, 353, 17, 344],⟨areaIndex (0,5,8),true,(93209/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[16, 24, 328, 30, 12, 21, 10],⟨areaIndex (2,3,7),true,(97771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[17, 25, 329, 31, 337, 15, 23],⟨areaIndex (2,7,9),true,(31421/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[268, 15, 324, 1, 6, 336],⟨areaIndex (1,5,7),true,(112561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[269, 16, 325, 2, 269],⟨areaIndex (3,5,7),false,(309229/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 49, 326, 327, 39, 7],⟨areaIndex (3,4,7),false,(531461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 29, 30, 327, 361, 359, 24],⟨areaIndex (0,1,7),true,(122583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 76, 316, 321, 341, 15],⟨areaIndex (1,3,8),true,(144877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[297, 314, 316, 322, 6, 330, 5],⟨areaIndex (2,7,8),true,(111121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[298, 315, 317, 323, 21, 53, 313],⟨areaIndex (5,7,8),true,(25351/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 319, 321, 30, 8],⟨areaIndex (2,3,8),true,(27263/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 320, 322, 335, 24, 8],⟨areaIndex (2,8,9),true,(32699/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(32699/250000)⟩, ⟨areaIndex (2,3,8),true,(27263/200000)⟩, ⟨areaIndex (5,7,8),true,(25351/200000)⟩,
   ⟨areaIndex (2,7,8),true,(111121/1000000)⟩, ⟨areaIndex (1,3,8),true,(144877/1000000)⟩, ⟨areaIndex (0,1,7),true,(122583/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(531461/1000000)⟩, ⟨areaIndex (3,5,7),false,(309229/500000)⟩, ⟨areaIndex (1,5,7),true,(112561/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(31421/250000)⟩, ⟨areaIndex (2,3,7),true,(97771/500000)⟩, ⟨areaIndex (0,5,8),true,(93209/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 24,[3, 321],⟨areaIndex (2,3,5),true,(710971/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 359, 21],⟨areaIndex (0,1,3),true,(349503/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 355, 341],⟨areaIndex (0,1,8),true,(308583/1000000)⟩⟩, .regular ⟨.polynomial 26,[360, 14, 326],⟨areaIndex (0,3,5),true,(186209/500000)⟩⟩,
   .regular ⟨.polynomial 27,[357, 356, 16],⟨areaIndex (0,8,9),true,(307643/1000000)⟩⟩, .regular ⟨.polynomial 1,[314, 9, 328],⟨areaIndex (1,5,8),false,(376147/500000)⟩⟩,
   .regular ⟨.polynomial 30,[283, 7, 329],⟨areaIndex (2,5,8),false,(135537/200000)⟩⟩, .regular ⟨.polynomial 32,[340, 16, 323],⟨areaIndex (2,5,9),true,(77921/250000)⟩⟩,
   .regular ⟨.polynomial 34,[331, 329, 10],⟨areaIndex (3,5,7),true,(62551/200000)⟩⟩, .regular ⟨.polynomial 2,[76, 31, 356, 355, 317],⟨areaIndex (1,2,3),true,(120067/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[344, 1, 343, 72, 314],⟨areaIndex (4,5,7),true,(6257/50000)⟩⟩, .regular ⟨.polynomial 36,[332, 26, 350, 10, 15, 344, 4],⟨areaIndex (1,3,7),true,(66963/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(66963/500000)⟩, ⟨areaIndex (4,5,7),true,(6257/50000)⟩, ⟨areaIndex (1,2,3),true,(120067/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(62551/200000)⟩, ⟨areaIndex (2,5,9),true,(77921/250000)⟩, ⟨areaIndex (2,5,8),false,(135537/200000)⟩,
   ⟨areaIndex (1,5,8),false,(376147/500000)⟩, ⟨areaIndex (0,8,9),true,(307643/1000000)⟩, ⟨areaIndex (0,3,5),true,(186209/500000)⟩,
   ⟨areaIndex (0,1,8),true,(308583/1000000)⟩, ⟨areaIndex (0,1,3),true,(349503/1000000)⟩, ⟨areaIndex (2,3,5),true,(710971/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 41,[10, 345, 8, 97, 377, 22, 321],⟨areaIndex (0,2,7),true,(23609/250000)⟩⟩, .regular ⟨.polynomial 19,[347, 346, 2],⟨areaIndex (2,4,5),true,(15557/50000)⟩⟩,
   .regular ⟨.polynomial 23,[0],⟨areaIndex (2,3,4),false,(34443/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[330, 349, 370, 2, 10, 15, 333],⟨areaIndex (7,8,9),true,(60823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[326, 342, 81, 20, 381, 12, 372],⟨areaIndex (0,5,8),true,(186447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[11, 19, 356, 25, 7, 16, 18],⟨areaIndex (2,3,7),true,(97773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[12, 20, 357, 26, 365, 10, 18],⟨areaIndex (2,7,9),true,(125689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[296, 10, 352, 1, 296],⟨areaIndex (3,5,7),false,(309227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[13, 22, 23, 353, 387, 385, 17],⟨areaIndex (0,1,7),true,(15323/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[322, 339, 341, 347, 3, 355, 2],⟨areaIndex (2,7,8),true,(55561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 24, 343, 345, 21, 4],⟨areaIndex (2,3,8),true,(136317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 25, 344, 346, 359, 15, 4],⟨areaIndex (2,8,9),true,(327/2500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(327/2500)⟩, ⟨areaIndex (2,3,8),true,(136317/1000000)⟩, ⟨areaIndex (2,7,8),true,(55561/500000)⟩,
   ⟨areaIndex (0,1,7),true,(15323/125000)⟩, ⟨areaIndex (3,5,7),false,(309227/500000)⟩, ⟨areaIndex (2,7,9),true,(125689/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(97773/500000)⟩, ⟨areaIndex (0,5,8),true,(186447/1000000)⟩, ⟨areaIndex (7,8,9),true,(60823/500000)⟩,
   ⟨areaIndex (2,3,4),false,(34443/50000)⟩, ⟨areaIndex (2,4,5),true,(15557/50000)⟩, ⟨areaIndex (0,2,7),true,(23609/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 24,[2, 345],⟨areaIndex (2,3,5),true,(177743/250000)⟩⟩, .regular ⟨.polynomial 40,[4, 383, 13],⟨areaIndex (0,1,3),true,(34951/100000)⟩⟩,
   .regular ⟨.polynomial 26,[383, 9, 349],⟨areaIndex (0,3,5),true,(372447/1000000)⟩⟩, .regular ⟨.polynomial 27,[380, 379, 11],⟨areaIndex (0,8,9),true,(153823/500000)⟩⟩,
   .regular ⟨.polynomial 32,[361, 9, 344],⟨areaIndex (2,5,9),true,(311689/1000000)⟩⟩, .regular ⟨.polynomial 41,[3, 362, 2, 114, 394, 11, 338],⟨areaIndex (0,2,7),true,(2361/25000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 348, 1, 356, 366, 349, 330],⟨areaIndex (2,4,8),true,(15931/125000)⟩⟩, .regular ⟨.polynomial 14,[359, 7, 17, 351, 6, 349, 16],⟨areaIndex (5,8,9),true,(155649/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 1, 358],⟨areaIndex (2,3,4),true,(71353/200000)⟩⟩, .regular ⟨.polynomial 20,[356, 353, 1],⟨areaIndex (3,5,9),true,(341649/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[1],⟨areaIndex (2,4,5),false,(128647/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[350, 369, 390, 5, 7, 11, 353],⟨areaIndex (7,8,9),true,(121647/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(121647/1000000)⟩, ⟨areaIndex (2,4,5),false,(128647/200000)⟩, ⟨areaIndex (3,5,9),true,(341649/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(71353/200000)⟩, ⟨areaIndex (5,8,9),true,(155649/1000000)⟩, ⟨areaIndex (2,4,8),true,(15931/125000)⟩,
   ⟨areaIndex (0,2,7),true,(2361/25000)⟩, ⟨areaIndex (2,5,9),true,(311689/1000000)⟩, ⟨areaIndex (0,8,9),true,(153823/500000)⟩,
   ⟨areaIndex (0,3,5),true,(372447/1000000)⟩, ⟨areaIndex (0,1,3),true,(34951/100000)⟩, ⟨areaIndex (2,3,5),true,(177743/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[1, 25, 369, 370, 372, 361, 2],⟨areaIndex (3,7,9),true,(77921/500000)⟩⟩, .regular ⟨.polynomial 42,[395, 389, 0],⟨areaIndex (0,3,9),true,(170921/500000)⟩⟩,
   .regular ⟨.polynomial 27,[391, 390, 2],⟨areaIndex (0,8,9),true,(307647/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(307647/1000000)⟩, ⟨areaIndex (0,3,9),true,(170921/500000)⟩, ⟨areaIndex (3,7,9),true,(77921/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(170921/500000)⟩, ⟨areaIndex (0,8,9),true,(307647/1000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(177743/250000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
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
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmphStage1
