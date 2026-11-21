module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(12343/20000)), ((21139/200000),(563429/1000000)), ((76939/200000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(563429/1000000)), ((502713/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(144133/200000)), ((119863/1000000),(513899/1000000)), ((461551/1000000),(907/1000)), ((349481/1000000),(864091/1000000)), ((71/100),(1)), ((119863/1000000),(565549/1000000))]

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
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (0,2,8) true,
   Bracket.fact (1,5,8) false, Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(166573774511/200000000000)⟩,
   ⟨areaIndex (2,4,5),false,(180409966119/250000000000)⟩, ⟨areaIndex (2,3,5),false,(192844673/200000000)⟩, ⟨areaIndex (2,3,4),false,(434179/500000)⟩,
   ⟨areaIndex (1,5,9),false,(190816140311/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(119459870661/200000000000)⟩, ⟨areaIndex (0,2,3),false,(17453501869/20000000000)⟩, ⟨areaIndex (0,1,9),false,(122339206461/200000000000)⟩,
   ⟨areaIndex (0,1,5),false,(495894709773/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(563429/1000000)⟩, ⟨areaIndex (0,1,3),false,(15609197913/20000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(55455493539/200000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (166573774511/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (180409966119/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (192844673/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (434179/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190816140311/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (119459870661/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (17453501869/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (122339206461/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (495894709773/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (563429/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (15609197913/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (55455493539/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 2 1 3 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 7 2 3 5 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 8 1 3 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 9 1 4 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 9 2 4 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 4 0 3 5 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 5 1 3 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 3 5 0 1 4 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 4 8 2 3 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 9 0 1 3 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 8 9 2 3 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,1,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,5,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,4,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,5,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def terms32 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,1,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,2,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,4,8) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,4,5) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,5,8) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,5,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 4 8 0 1 3 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 7 9 0 2 3 5

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,3,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,3,5,8)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 1 7 2 3 5 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 4 7 0 1 3 5

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,5,7,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,3,4) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 0 7 1 3 4 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 1 7 2 4 8 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (1,3,5) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (3,4,9) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (3,5,9) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨3,4,7,8,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 0 7 1 3 5 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 2 7 0 1 3 5

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (3,4,8,9)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .fan (1,5,8) 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .fan (2,3,5) 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 1 8 2 3 5 7

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (2,3,5,7)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (1,2,3,7)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (0,1,7,9)

def clause80 : Clause := [(relation80.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 43, 27],⟨areaIndex (1,3,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 1,[5, 39, 25],⟨areaIndex (2,5,8),false,(48639/62500)⟩⟩,
   .regular ⟨.polynomial 2,[69, 59, 66, 61, 19],⟨areaIndex (0,5,9),true,(110819/1000000)⟩⟩, .regular ⟨.polynomial 3,[73, 50, 70, 55, 20],⟨areaIndex (1,2,5),true,(93779/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 50, 53, 52, 11],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 5,[45, 39, 44, 40, 8],⟨areaIndex (2,3,7),true,(125393/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[75, 33, 64, 54, 17],⟨areaIndex (1,3,8),true,(106603/1000000)⟩⟩, .regular ⟨.polynomial 7,[70, 31, 65, 46, 17],⟨areaIndex (2,3,8),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 34, 56, 45, 13],⟨areaIndex (1,3,9),true,(26709/250000)⟩⟩, .regular ⟨.polynomial 9,[5, 34, 56, 43, 13],⟨areaIndex (1,5,7),true,(94071/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 33, 42, 38, 14],⟨areaIndex (4,5,9),true,(53819/500000)⟩⟩, .regular ⟨.polynomial 11,[76, 38, 69, 54, 10],⟨areaIndex (0,4,8),true,(19871/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(19871/200000)⟩, ⟨areaIndex (4,5,9),true,(53819/500000)⟩, ⟨areaIndex (1,5,7),true,(94071/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(26709/250000)⟩, ⟨areaIndex (2,3,8),true,(25703/250000)⟩, ⟨areaIndex (1,3,8),true,(106603/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(125393/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,2,5),true,(93779/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(110819/1000000)⟩, ⟨areaIndex (2,5,8),false,(48639/62500)⟩, ⟨areaIndex (1,3,8),false,(104461/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 72, 38, 82, 3, 74, 25],⟨areaIndex (1,4,9),true,(57153/200000)⟩⟩, .regular ⟨.polynomial 13,[52, 66, 36, 74, 50, 67, 15],⟨areaIndex (0,3,7),true,(119031/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[40, 79, 1, 72, 5, 2, 23],⟨areaIndex (0,8,9),true,(128627/1000000)⟩⟩, .regular ⟨.polynomial 15,[59, 0, 57, 70, 58, 68, 29],⟨areaIndex (4,7,8),true,(10413/100000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 69, 50, 71, 51, 13, 28],⟨areaIndex (4,5,7),true,(103867/1000000)⟩⟩, .regular ⟨.polynomial 17,[76, 60, 41, 85, 75, 62, 26],⟨areaIndex (0,5,8),true,(109023/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[40, 14, 60, 57, 11, 52, 16],⟨areaIndex (1,3,7),true,(106881/1000000)⟩⟩, .regular ⟨.polynomial 19,[87, 43, 62, 78, 84, 47, 27],⟨areaIndex (0,4,8),true,(22949/200000)⟩⟩,
   .regular ⟨.polynomial 20,[59, 38, 52, 47, 57, 39, 20],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 21,[68, 74, 80, 62, 88, 42, 38],⟨areaIndex (5,7,9),true,(5081/40000)⟩⟩,
   .regular ⟨.polynomial 22,[50, 51, 58, 42, 61, 40, 27],⟨areaIndex (5,8,9),true,(114167/1000000)⟩⟩, .regular ⟨.polynomial 23,[89, 9, 4],⟨areaIndex (0,1,3),true,(4983/15625)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(4983/15625)⟩, ⟨areaIndex (5,8,9),true,(114167/1000000)⟩, ⟨areaIndex (5,7,9),true,(5081/40000)⟩,
   ⟨areaIndex (2,4,8),true,(4871/40000)⟩, ⟨areaIndex (0,4,8),true,(22949/200000)⟩, ⟨areaIndex (1,3,7),true,(106881/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(109023/1000000)⟩, ⟨areaIndex (4,5,7),true,(103867/1000000)⟩, ⟨areaIndex (4,7,8),true,(10413/100000)⟩,
   ⟨areaIndex (0,8,9),true,(128627/1000000)⟩, ⟨areaIndex (0,3,7),true,(119031/1000000)⟩, ⟨areaIndex (1,4,9),true,(57153/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[85, 10, 18],⟨areaIndex (0,2,3),true,(21089/62500)⟩⟩, .regular ⟨.polynomial 25,[83, 5, 52],⟨areaIndex (0,3,4),true,(60149/200000)⟩⟩,
   .regular ⟨.polynomial 26,[84, 8, 50],⟨areaIndex (0,3,5),true,(295023/1000000)⟩⟩, .regular ⟨.polynomial 27,[71, 69, 11],⟨areaIndex (1,4,8),true,(29013/100000)⟩⟩,
   .regular ⟨.polynomial 28,[20, 7, 55],⟨areaIndex (2,3,4),true,(317587/1000000)⟩⟩, .regular ⟨.polynomial 29,[64, 63, 12],⟨areaIndex (2,4,5),true,(289867/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[64, 60, 8],⟨areaIndex (2,5,9),true,(12521/40000)⟩⟩, .regular ⟨.polynomial 31,[55, 51, 8],⟨areaIndex (3,5,9),true,(300167/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[27],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 33,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 33,[73],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (2,4,5),false,(682413/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(682413/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (3,5,9),true,(300167/1000000)⟩, ⟨areaIndex (2,5,9),true,(12521/40000)⟩,
   ⟨areaIndex (2,4,5),true,(289867/1000000)⟩, ⟨areaIndex (2,3,4),true,(317587/1000000)⟩, ⟨areaIndex (1,4,8),true,(29013/100000)⟩,
   ⟨areaIndex (0,3,5),true,(295023/1000000)⟩, ⟨areaIndex (0,3,4),true,(60149/200000)⟩, ⟨areaIndex (0,2,3),true,(21089/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,4),false,(710133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[54, 18, 23, 103, 97, 86, 74],⟨areaIndex (2,7,9),true,(118471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[52, 79, 91, 104, 12, 86, 64],⟨areaIndex (3,4,7),true,(345401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[53, 80, 92, 105, 97, 32, 59],⟨areaIndex (3,7,8),true,(23767/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[54, 81, 93, 106, 20, 12, 58],⟨areaIndex (4,7,8),true,(31569/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[53, 3, 94, 102, 14, 80, 9],⟨areaIndex (3,5,7),true,(44743/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[54, 4, 95, 103, 98, 12, 31],⟨areaIndex (4,5,7),true,(125931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[55, 5, 96, 104, 25, 76, 20],⟨areaIndex (5,7,8),true,(136289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[55, 71, 24, 102, 20, 92],⟨areaIndex (1,3,8),true,(4439/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[55, 69, 27, 103, 62, 60],⟨areaIndex (0,1,8),false,(166981/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[56, 70, 28, 104, 114, 55, 91],⟨areaIndex (1,4,8),false,(27319/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[57, 71, 29, 105, 114, 55],⟨areaIndex (1,5,8),false,(771091/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(771091/1000000)⟩, ⟨areaIndex (1,4,8),false,(27319/40000)⟩, ⟨areaIndex (0,1,8),false,(166981/250000)⟩,
   ⟨areaIndex (1,3,8),true,(4439/40000)⟩, ⟨areaIndex (5,7,8),true,(136289/1000000)⟩, ⟨areaIndex (4,5,7),true,(125931/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(44743/125000)⟩, ⟨areaIndex (4,7,8),true,(31569/250000)⟩, ⟨areaIndex (3,7,8),true,(23767/250000)⟩,
   ⟨areaIndex (3,4,7),true,(345401/1000000)⟩, ⟨areaIndex (2,7,9),true,(118471/1000000)⟩, ⟨areaIndex (2,3,4),false,(710133/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[58, 72, 30, 106, 23, 87],⟨areaIndex (2,3,8),true,(21797/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[59, 73, 31, 107, 109, 86, 18],⟨areaIndex (2,8,9),true,(67951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[59, 11, 94, 31, 117, 23, 106],⟨areaIndex (0,5,7),true,(14251/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[60, 78, 23, 6, 118, 24, 107],⟨areaIndex (0,5,8),true,(7927/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 11, 94, 96, 100, 7],⟨areaIndex (1,3,7),true,(27403/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[5, 9, 95, 43, 48, 92, 4],⟨areaIndex (2,3,7),true,(173633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[6, 10, 96, 44, 103, 23, 4],⟨areaIndex (2,7,9),true,(12477/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[21, 13, 89, 1, 21],⟨areaIndex (2,3,7),false,(57007/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[22, 14, 90, 2, 22],⟨areaIndex (3,5,7),false,(640367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[23, 81, 90, 8, 23],⟨areaIndex (2,5,8),false,(141003/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[22, 15, 92, 93, 21, 23],⟨areaIndex (3,4,7),false,(13957/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[23, 16, 93, 94, 96, 85, 27],⟨areaIndex (3,7,9),true,(146581/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(146581/1000000)⟩, ⟨areaIndex (3,4,7),false,(13957/25000)⟩, ⟨areaIndex (2,5,8),false,(141003/200000)⟩,
   ⟨areaIndex (3,5,7),false,(640367/1000000)⟩, ⟨areaIndex (2,3,7),false,(57007/125000)⟩, ⟨areaIndex (2,7,9),true,(12477/100000)⟩,
   ⟨areaIndex (2,3,7),true,(173633/1000000)⟩, ⟨areaIndex (1,3,7),true,(27403/250000)⟩, ⟨areaIndex (0,5,8),true,(7927/50000)⟩,
   ⟨areaIndex (0,5,7),true,(14251/125000)⟩, ⟨areaIndex (2,8,9),true,(67951/500000)⟩, ⟨areaIndex (2,3,8),true,(21797/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[2, 16, 91, 94, 130, 127, 125],⟨areaIndex (0,1,7),true,(23507/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 20, 21, 88, 109, 8],⟨areaIndex (1,3,8),true,(68219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[63, 80, 82, 89, 8, 97, 7],⟨areaIndex (2,7,8),true,(54031/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[64, 81, 83, 90, 21, 20, 41],⟨areaIndex (5,7,8),true,(9823/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[7, 0, 24, 88, 103, 10],⟨areaIndex (2,3,8),true,(64123/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[65, 42, 85, 89, 51, 14, 118],⟨areaIndex (0,7,8),true,(1981/20000)⟩⟩,
   .regular ⟨.polynomial 35,[108, 26],⟨areaIndex (1,3,4),true,(347459/500000)⟩⟩, .regular ⟨.polynomial 36,[109, 27],⟨areaIndex (1,3,5),true,(347459/500000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 28],⟨areaIndex (2,3,5),true,(35499/50000)⟩⟩, .regular ⟨.polynomial 38,[8, 55, 16],⟨areaIndex (0,1,3),true,(173089/500000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 4, 112],⟨areaIndex (0,1,8),true,(61917/200000)⟩⟩, .regular ⟨.polynomial 40,[132, 124, 16],⟨areaIndex (0,2,9),true,(31077/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(31077/100000)⟩, ⟨areaIndex (0,1,8),true,(61917/200000)⟩, ⟨areaIndex (0,1,3),true,(173089/500000)⟩,
   ⟨areaIndex (2,3,5),true,(35499/50000)⟩, ⟨areaIndex (1,3,5),true,(347459/500000)⟩, ⟨areaIndex (1,3,4),true,(347459/500000)⟩,
   ⟨areaIndex (0,7,8),true,(1981/20000)⟩, ⟨areaIndex (2,3,8),true,(64123/500000)⟩, ⟨areaIndex (5,7,8),true,(9823/62500)⟩,
   ⟨areaIndex (2,7,8),true,(54031/500000)⟩, ⟨areaIndex (1,3,8),true,(68219/500000)⟩, ⟨areaIndex (0,1,7),true,(23507/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 41,[130, 20, 96],⟨areaIndex (0,3,5),true,(17227/50000)⟩⟩, .regular ⟨.polynomial 0,[82, 11, 100],⟨areaIndex (1,4,8),false,(664867/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[118, 116, 33],⟨areaIndex (1,4,8),true,(78069/250000)⟩⟩, .regular ⟨.polynomial 1,[41, 10, 99],⟨areaIndex (2,5,8),false,(342877/500000)⟩⟩,
   .regular ⟨.polynomial 43,[111, 110, 33],⟨areaIndex (2,4,5),true,(311931/1000000)⟩⟩, .regular ⟨.polynomial 44,[111, 14, 13],⟨areaIndex (2,5,8),true,(35823/100000)⟩⟩,
   .regular ⟨.polynomial 45,[112, 23, 56],⟨areaIndex (2,5,9),true,(68959/200000)⟩⟩, .regular ⟨.polynomial 4,[130, 70, 128, 12, 86],⟨areaIndex (1,2,3),true,(21119/200000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 122, 18, 124, 6],⟨areaIndex (1,3,7),true,(1817/15625)⟩⟩, .regular ⟨.polynomial 8,[1, 107, 14, 118, 44],⟨areaIndex (1,3,9),true,(66247/500000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 42, 1, 109, 23],⟨areaIndex (1,3,8),true,(137707/1000000)⟩⟩, .regular ⟨.polynomial 48,[14, 43, 29, 107, 26],⟨areaIndex (2,3,8),true,(130619/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(130619/1000000)⟩, ⟨areaIndex (1,3,8),true,(137707/1000000)⟩, ⟨areaIndex (1,3,9),true,(66247/500000)⟩,
   ⟨areaIndex (1,3,7),true,(1817/15625)⟩, ⟨areaIndex (1,2,3),true,(21119/200000)⟩, ⟨areaIndex (2,5,9),true,(68959/200000)⟩,
   ⟨areaIndex (2,5,8),true,(35823/100000)⟩, ⟨areaIndex (2,4,5),true,(311931/1000000)⟩, ⟨areaIndex (2,5,8),false,(342877/500000)⟩,
   ⟨areaIndex (1,4,8),true,(78069/250000)⟩, ⟨areaIndex (1,4,8),false,(664867/1000000)⟩, ⟨areaIndex (0,3,5),true,(17227/50000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 49,[151, 15, 11, 51, 92],⟨areaIndex (0,2,5),true,(101891/1000000)⟩⟩, .regular ⟨.polynomial 9,[52, 43, 17, 119, 51],⟨areaIndex (1,5,7),true,(22237/200000)⟩⟩,
   .regular ⟨.polynomial 50,[121, 44, 120, 47, 30],⟨areaIndex (4,5,7),true,(143427/1000000)⟩⟩, .regular ⟨.polynomial 13,[18, 140, 55, 148, 124, 36, 89],⟨areaIndex (0,3,7),true,(5021/40000)⟩⟩,
   .regular ⟨.polynomial 18,[48, 55, 130, 19, 5, 122, 12],⟨areaIndex (1,3,7),true,(32247/250000)⟩⟩, .regular ⟨.polynomial 51,[19, 108, 16, 14, 156, 116, 97],⟨areaIndex (0,4,8),true,(37477/250000)⟩⟩,
   .regular ⟨.polynomial 20,[21, 108, 11, 117, 127, 109, 90],⟨areaIndex (2,4,8),true,(32779/250000)⟩⟩, .regular ⟨.polynomial 52,[22, 144, 18, 36, 6, 31, 104],⟨areaIndex (5,7,9),true,(35509/250000)⟩⟩,
   .regular ⟨.polynomial 22,[120, 42, 15, 112, 23, 110, 55],⟨areaIndex (5,8,9),true,(37907/250000)⟩⟩, .regular ⟨.polynomial 25,[151, 3, 120],⟨areaIndex (0,3,4),true,(83977/250000)⟩⟩,
   .regular ⟨.polynomial 53,[102, 11, 118],⟨areaIndex (1,5,8),false,(94933/125000)⟩⟩, .regular ⟨.polynomial 28,[11, 4, 122],⟨areaIndex (2,3,4),true,(70947/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(70947/200000)⟩, ⟨areaIndex (1,5,8),false,(94933/125000)⟩, ⟨areaIndex (0,3,4),true,(83977/250000)⟩,
   ⟨areaIndex (5,8,9),true,(37907/250000)⟩, ⟨areaIndex (5,7,9),true,(35509/250000)⟩, ⟨areaIndex (2,4,8),true,(32779/250000)⟩,
   ⟨areaIndex (0,4,8),true,(37477/250000)⟩, ⟨areaIndex (1,3,7),true,(32247/250000)⟩, ⟨areaIndex (0,3,7),true,(5021/40000)⟩,
   ⟨areaIndex (4,5,7),true,(143427/1000000)⟩, ⟨areaIndex (1,5,7),true,(22237/200000)⟩, ⟨areaIndex (0,2,5),true,(101891/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 54,[62, 12, 120],⟨areaIndex (2,5,8),false,(683381/1000000)⟩⟩, .regular ⟨.polynomial 29,[132, 131, 10],⟨areaIndex (2,4,5),true,(329427/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[132, 43, 6],⟨areaIndex (2,5,9),true,(179903/500000)⟩⟩, .regular ⟨.polynomial 31,[123, 119, 6],⟨areaIndex (3,5,9),true,(84407/250000)⟩⟩,
   .regular ⟨.polynomial 32,[20],⟨areaIndex (1,2,5),true,(21119/200000)⟩⟩, .regular ⟨.polynomial 33,[32],⟨areaIndex (3,4,5),false,(14501/50000)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (2,4,5),false,(129053/200000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (2,3,4),false,(670573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[58, 146, 38, 43, 32, 153, 54],⟨areaIndex (2,7,9),true,(130871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[119, 146, 158, 44, 11, 38, 131],⟨areaIndex (3,4,7),true,(175443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[120, 147, 159, 45, 164, 23, 126],⟨areaIndex (3,7,8),true,(99797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[121, 148, 160, 46, 17, 32, 125],⟨areaIndex (4,7,8),true,(134989/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(134989/1000000)⟩, ⟨areaIndex (3,7,8),true,(99797/1000000)⟩, ⟨areaIndex (3,4,7),true,(175443/500000)⟩,
   ⟨areaIndex (2,7,9),true,(130871/1000000)⟩, ⟨areaIndex (2,3,4),false,(670573/1000000)⟩, ⟨areaIndex (2,4,5),false,(129053/200000)⟩,
   ⟨areaIndex (3,4,5),false,(14501/50000)⟩, ⟨areaIndex (1,2,5),true,(21119/200000)⟩, ⟨areaIndex (3,5,9),true,(84407/250000)⟩,
   ⟨areaIndex (2,5,9),true,(179903/500000)⟩, ⟨areaIndex (2,4,5),true,(329427/1000000)⟩, ⟨areaIndex (2,5,8),false,(683381/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[120, 3, 161, 169, 35, 39, 8],⟨areaIndex (3,5,7),true,(397117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[121, 4, 162, 170, 57, 31, 16],⟨areaIndex (5,7,8),true,(18531/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[120, 134, 58, 168, 38, 147, 11],⟨areaIndex (2,8,9),true,(72101/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[120, 5, 155, 22, 178, 38, 167],⟨areaIndex (0,5,7),true,(119157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[121, 139, 37, 29, 129, 128],⟨areaIndex (0,1,8),false,(16647/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[122, 140, 38, 30, 180, 40, 169],⟨areaIndex (0,5,8),true,(180833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[19, 4, 156, 28, 34, 45, 30],⟨areaIndex (2,3,7),true,(45817/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[20, 5, 157, 29, 164, 16, 4],⟨areaIndex (2,7,9),true,(133167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[82, 7, 150, 1, 82],⟨areaIndex (2,3,7),false,(416883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[83, 8, 151, 2, 83],⟨areaIndex (3,5,7),false,(157683/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[84, 9, 152, 3, 20, 146],⟨areaIndex (4,5,7),true,(15377/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[16, 0, 153, 154, 15, 17],⟨areaIndex (3,4,7),false,(259539/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(259539/500000)⟩, ⟨areaIndex (4,5,7),true,(15377/100000)⟩, ⟨areaIndex (3,5,7),false,(157683/250000)⟩,
   ⟨areaIndex (2,3,7),false,(416883/1000000)⟩, ⟨areaIndex (2,7,9),true,(133167/1000000)⟩, ⟨areaIndex (2,3,7),true,(45817/250000)⟩,
   ⟨areaIndex (0,5,8),true,(180833/1000000)⟩, ⟨areaIndex (0,1,8),false,(16647/25000)⟩, ⟨areaIndex (0,5,7),true,(119157/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(72101/500000)⟩, ⟨areaIndex (5,7,8),true,(18531/100000)⟩, ⟨areaIndex (3,5,7),true,(397117/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 1, 154, 155, 157, 146, 20],⟨areaIndex (3,7,9),true,(31013/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[24, 11, 58, 155, 191, 188, 50],⟨areaIndex (0,1,7),true,(61237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[123, 140, 142, 149, 7, 157, 6],⟨areaIndex (2,7,8),true,(110479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 13, 16, 147, 54, 8],⟨areaIndex (2,3,8),true,(69679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[124, 31, 144, 148, 36, 12, 177],⟨areaIndex (0,7,8),true,(20409/200000)⟩⟩, .regular ⟨.polynomial 35,[167, 18],⟨areaIndex (1,3,4),true,(699647/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[168, 19],⟨areaIndex (1,3,5),true,(699647/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 20],⟨areaIndex (2,3,5),true,(358563/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 40, 39],⟨areaIndex (0,1,3),true,(376987/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 4, 171],⟨areaIndex (0,1,8),true,(317519/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[191, 183, 14],⟨areaIndex (0,2,9),true,(319167/1000000)⟩⟩, .regular ⟨.polynomial 41,[189, 17, 155],⟨areaIndex (0,3,5),true,(366833/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(366833/1000000)⟩, ⟨areaIndex (0,2,9),true,(319167/1000000)⟩, ⟨areaIndex (0,1,8),true,(317519/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(376987/1000000)⟩, ⟨areaIndex (2,3,5),true,(358563/500000)⟩, ⟨areaIndex (1,3,5),true,(699647/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(699647/1000000)⟩, ⟨areaIndex (0,7,8),true,(20409/200000)⟩, ⟨areaIndex (2,3,8),true,(69679/500000)⟩,
   ⟨areaIndex (2,7,8),true,(110479/1000000)⟩, ⟨areaIndex (0,1,7),true,(61237/500000)⟩, ⟨areaIndex (3,7,9),true,(31013/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[176, 174, 24],⟨areaIndex (1,4,8),true,(320989/1000000)⟩⟩, .regular ⟨.polynomial 1,[99, 9, 157],⟨areaIndex (2,5,8),false,(337321/500000)⟩⟩,
   .regular ⟨.polynomial 43,[169, 168, 15],⟨areaIndex (2,4,5),true,(33977/100000)⟩⟩, .regular ⟨.polynomial 44,[169, 12, 25],⟨areaIndex (2,5,8),true,(388789/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[170, 20, 44],⟨areaIndex (2,5,9),true,(368203/1000000)⟩⟩, .regular ⟨.polynomial 4,[188, 55, 186, 11, 144],⟨areaIndex (1,2,3),true,(114091/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 164, 12, 175, 34],⟨areaIndex (1,3,9),true,(144501/1000000)⟩⟩, .regular ⟨.polynomial 47,[13, 32, 50, 166, 19],⟨areaIndex (1,3,8),true,(78811/500000)⟩⟩,
   .regular ⟨.polynomial 48,[12, 33, 25, 164, 22],⟨areaIndex (2,3,8),true,(140489/1000000)⟩⟩, .regular ⟨.polynomial 49,[208, 13, 9, 40, 149],⟨areaIndex (0,2,5),true,(4259/40000)⟩⟩,
   .regular ⟨.polynomial 9,[41, 33, 15, 176, 108],⟨areaIndex (1,5,7),true,(29493/250000)⟩⟩, .regular ⟨.polynomial 50,[178, 34, 177, 37, 26],⟨areaIndex (4,5,7),true,(166867/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(166867/1000000)⟩, ⟨areaIndex (1,5,7),true,(29493/250000)⟩, ⟨areaIndex (0,2,5),true,(4259/40000)⟩,
   ⟨areaIndex (2,3,8),true,(140489/1000000)⟩, ⟨areaIndex (1,3,8),true,(78811/500000)⟩, ⟨areaIndex (1,3,9),true,(144501/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(114091/1000000)⟩, ⟨areaIndex (2,5,9),true,(368203/1000000)⟩, ⟨areaIndex (2,5,8),true,(388789/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(33977/100000)⟩, ⟨areaIndex (2,5,8),false,(337321/500000)⟩, ⟨areaIndex (1,4,8),true,(320989/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 13,[16, 197, 44, 205, 181, 32, 146],⟨areaIndex (0,3,7),true,(131081/1000000)⟩⟩, .regular ⟨.polynomial 55,[45, 195, 8, 56, 182, 2, 111],⟨areaIndex (1,7,9),true,(49539/500000)⟩⟩,
   .regular ⟨.polynomial 18,[39, 45, 188, 18, 6, 180, 12],⟨areaIndex (1,3,7),true,(27241/200000)⟩⟩, .regular ⟨.polynomial 56,[18, 3, 15, 191, 214, 41, 155],⟨areaIndex (0,4,7),true,(130941/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[19, 167, 16, 15, 215, 175, 156],⟨areaIndex (0,4,8),true,(8153/50000)⟩⟩, .regular ⟨.polynomial 20,[21, 167, 12, 176, 186, 168, 149],⟨areaIndex (2,4,8),true,(134607/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[22, 203, 18, 34, 8, 29, 163],⟨areaIndex (5,7,9),true,(3783/25000)⟩⟩, .regular ⟨.polynomial 22,[179, 40, 16, 171, 23, 169, 47],⟨areaIndex (5,8,9),true,(166577/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[210, 3, 179],⟨areaIndex (0,3,4),true,(17453/50000)⟩⟩, .regular ⟨.polynomial 53,[161, 13, 177],⟨areaIndex (1,5,8),false,(739549/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 196, 44],⟨areaIndex (1,5,8),true,(198141/500000)⟩⟩, .regular ⟨.polynomial 28,[14, 5, 182],⟨areaIndex (2,3,4),true,(11503/31250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(11503/31250)⟩, ⟨areaIndex (1,5,8),true,(198141/500000)⟩, ⟨areaIndex (1,5,8),false,(739549/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(17453/50000)⟩, ⟨areaIndex (5,8,9),true,(166577/1000000)⟩, ⟨areaIndex (5,7,9),true,(3783/25000)⟩,
   ⟨areaIndex (2,4,8),true,(134607/1000000)⟩, ⟨areaIndex (0,4,8),true,(8153/50000)⟩, ⟨areaIndex (0,4,7),true,(130941/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(27241/200000)⟩, ⟨areaIndex (1,7,9),true,(49539/500000)⟩, ⟨areaIndex (0,3,7),true,(131081/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 29,[191, 190, 12],⟨areaIndex (2,4,5),true,(352867/1000000)⟩⟩, .regular ⟨.polynomial 30,[191, 41, 6],⟨areaIndex (2,5,9),true,(377487/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[182, 178, 6],⟨areaIndex (3,5,9),true,(352577/1000000)⟩⟩, .regular ⟨.polynomial 32,[21],⟨areaIndex (1,2,5),true,(114091/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[32],⟨areaIndex (3,4,5),false,(141437/500000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (2,4,5),false,(19747/31250)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (2,3,4),false,(647133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[50, 205, 38, 41, 32, 212, 52],⟨areaIndex (2,7,9),true,(26801/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[178, 18, 217, 42, 11, 38, 190],⟨areaIndex (3,4,7),true,(354301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[179, 19, 218, 43, 223, 25, 185],⟨areaIndex (3,7,8),true,(12853/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[180, 20, 219, 44, 17, 33, 184],⟨areaIndex (4,7,8),true,(13901/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[179, 3, 220, 228, 35, 39, 8],⟨areaIndex (3,5,7),true,(82507/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(82507/200000)⟩, ⟨areaIndex (4,7,8),true,(13901/100000)⟩, ⟨areaIndex (3,7,8),true,(12853/125000)⟩,
   ⟨areaIndex (3,4,7),true,(354301/1000000)⟩, ⟨areaIndex (2,7,9),true,(26801/200000)⟩, ⟨areaIndex (2,3,4),false,(647133/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(19747/31250)⟩, ⟨areaIndex (3,4,5),false,(141437/500000)⟩, ⟨areaIndex (1,2,5),true,(114091/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(352577/1000000)⟩, ⟨areaIndex (2,5,9),true,(377487/1000000)⟩, ⟨areaIndex (2,4,5),true,(352867/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[180, 4, 221, 229, 54, 32, 16],⟨areaIndex (5,7,8),true,(204373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[179, 193, 55, 227, 38, 206, 11],⟨areaIndex (2,8,9),true,(73479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[179, 5, 214, 23, 237, 38, 226],⟨areaIndex (0,5,7),true,(30369/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[180, 198, 38, 31, 238, 39, 227],⟨areaIndex (0,5,8),true,(38257/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[180, 196, 17, 32, 12, 138],⟨areaIndex (2,5,8),false,(333357/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[19, 4, 215, 30, 35, 45, 32],⟨areaIndex (2,3,7),true,(38827/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[20, 5, 216, 31, 223, 16, 4],⟨areaIndex (2,7,9),true,(68691/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[141, 7, 209, 1, 141],⟨areaIndex (2,3,7),false,(80293/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[142, 8, 210, 2, 142],⟨areaIndex (2,5,7),false,(30033/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[143, 9, 211, 3, 143],⟨areaIndex (3,5,7),false,(123973/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[144, 10, 212, 4, 21, 206],⟨areaIndex (4,5,7),true,(170031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 0, 213, 214, 16, 18],⟨areaIndex (3,4,7),false,(498283/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(498283/1000000)⟩, ⟨areaIndex (4,5,7),true,(170031/1000000)⟩, ⟨areaIndex (3,5,7),false,(123973/200000)⟩,
   ⟨areaIndex (2,5,7),false,(30033/100000)⟩, ⟨areaIndex (2,3,7),false,(80293/200000)⟩, ⟨areaIndex (2,7,9),true,(68691/500000)⟩,
   ⟨areaIndex (2,3,7),true,(38827/200000)⟩, ⟨areaIndex (2,5,8),false,(333357/500000)⟩, ⟨areaIndex (0,5,8),true,(38257/200000)⟩,
   ⟨areaIndex (0,5,7),true,(30369/250000)⟩, ⟨areaIndex (2,8,9),true,(73479/500000)⟩, ⟨areaIndex (5,7,8),true,(204373/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[18, 1, 214, 215, 217, 206, 21],⟨areaIndex (3,7,9),true,(158577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 12, 58, 215, 251, 248, 51],⟨areaIndex (0,1,7),true,(62159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[183, 200, 202, 209, 8, 217, 7],⟨areaIndex (2,7,8),true,(9/80)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 14, 17, 207, 55, 9],⟨areaIndex (2,3,8),true,(37021/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[6, 15, 18, 208, 21, 27, 219],⟨areaIndex (2,4,8),false,(11569/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[7, 16, 19, 209, 151, 8],⟨areaIndex (2,5,8),false,(332763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[186, 34, 206, 210, 41, 15, 239],⟨areaIndex (0,7,8),true,(26011/250000)⟩⟩, .regular ⟨.polynomial 35,[229, 21],⟨areaIndex (1,3,4),true,(351337/500000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 22],⟨areaIndex (2,3,5),true,(361087/500000)⟩⟩, .regular ⟨.polynomial 38,[7, 44, 42],⟨areaIndex (0,1,3),true,(97901/250000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 3, 232],⟨areaIndex (0,1,8),true,(160681/500000)⟩⟩, .regular ⟨.polynomial 40,[252, 244, 16],⟨areaIndex (0,2,9),true,(161691/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(161691/500000)⟩, ⟨areaIndex (0,1,8),true,(160681/500000)⟩, ⟨areaIndex (0,1,3),true,(97901/250000)⟩,
   ⟨areaIndex (2,3,5),true,(361087/500000)⟩, ⟨areaIndex (1,3,4),true,(351337/500000)⟩, ⟨areaIndex (0,7,8),true,(26011/250000)⟩,
   ⟨areaIndex (2,5,8),false,(332763/500000)⟩, ⟨areaIndex (2,4,8),false,(11569/31250)⟩, ⟨areaIndex (2,3,8),true,(37021/250000)⟩,
   ⟨areaIndex (2,7,8),true,(9/80)⟩, ⟨areaIndex (0,1,7),true,(62159/500000)⟩, ⟨areaIndex (3,7,9),true,(158577/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 41,[250, 20, 216],⟨areaIndex (0,3,5),true,(75457/200000)⟩⟩, .regular ⟨.polynomial 42,[237, 235, 26],⟨areaIndex (1,4,8),true,(32501/100000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 44, 221],⟨areaIndex (2,3,4),true,(375691/1000000)⟩⟩, .regular ⟨.polynomial 43,[230, 229, 16],⟨areaIndex (2,4,5),true,(356031/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[230, 21, 45],⟨areaIndex (2,5,9),true,(190851/500000)⟩⟩, .regular ⟨.polynomial 4,[248, 58, 246, 9, 204],⟨areaIndex (1,2,3),true,(14769/125000)⟩⟩,
   .regular ⟨.polynomial 59,[3, 1, 235, 2, 164],⟨areaIndex (2,4,9),true,(194611/1000000)⟩⟩, .regular ⟨.polynomial 8,[1, 225, 11, 236, 36],⟨areaIndex (1,3,9),true,(1899/12500)⟩⟩,
   .regular ⟨.polynomial 47,[12, 34, 53, 227, 20],⟨areaIndex (1,3,8),true,(85211/500000)⟩⟩, .regular ⟨.polynomial 48,[12, 35, 27, 225, 23],⟨areaIndex (2,3,8),true,(148921/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[269, 13, 9, 42, 210],⟨areaIndex (0,2,5),true,(111301/1000000)⟩⟩, .regular ⟨.polynomial 60,[253, 35, 56, 237, 27],⟨areaIndex (1,5,7),true,(31779/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(31779/250000)⟩, ⟨areaIndex (0,2,5),true,(111301/1000000)⟩, ⟨areaIndex (2,3,8),true,(148921/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(85211/500000)⟩, ⟨areaIndex (1,3,9),true,(1899/12500)⟩, ⟨areaIndex (2,4,9),true,(194611/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(14769/125000)⟩, ⟨areaIndex (2,5,9),true,(190851/500000)⟩, ⟨areaIndex (2,4,5),true,(356031/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(375691/1000000)⟩, ⟨areaIndex (1,4,8),true,(32501/100000)⟩, ⟨areaIndex (0,3,5),true,(75457/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 50,[239, 36, 238, 39, 28],⟨areaIndex (4,5,7),true,(88819/500000)⟩⟩, .regular ⟨.polynomial 61,[17, 258, 231, 23, 5, 57, 212],⟨areaIndex (0,3,7),true,(134099/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[224, 256, 36, 250, 7, 248, 21],⟨areaIndex (1,7,9),true,(6823/62500)⟩⟩, .regular ⟨.polynomial 18,[41, 47, 249, 18, 6, 241, 21],⟨areaIndex (1,3,7),true,(142357/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[18, 3, 15, 252, 275, 43, 216],⟨areaIndex (0,4,7),true,(138967/1000000)⟩⟩, .regular ⟨.polynomial 51,[19, 228, 16, 15, 276, 236, 217],⟨areaIndex (0,4,8),true,(84677/500000)⟩⟩,
   .regular ⟨.polynomial 20,[21, 228, 13, 237, 247, 229, 210],⟨areaIndex (2,4,8),true,(5469/40000)⟩⟩, .regular ⟨.polynomial 52,[22, 264, 18, 36, 8, 30, 224],⟨areaIndex (5,7,9),true,(7829/50000)⟩⟩,
   .regular ⟨.polynomial 22,[240, 42, 16, 232, 23, 230, 49],⟨areaIndex (5,8,9),true,(176069/1000000)⟩⟩, .regular ⟨.polynomial 25,[271, 3, 240],⟨areaIndex (0,3,4),true,(177677/500000)⟩⟩,
   .regular ⟨.polynomial 53,[222, 13, 238],⟨areaIndex (1,5,8),false,(726749/1000000)⟩⟩, .regular ⟨.polynomial 57,[11, 257, 46],⟨areaIndex (1,5,8),true,(424489/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(424489/1000000)⟩, ⟨areaIndex (1,5,8),false,(726749/1000000)⟩, ⟨areaIndex (0,3,4),true,(177677/500000)⟩,
   ⟨areaIndex (5,8,9),true,(176069/1000000)⟩, ⟨areaIndex (5,7,9),true,(7829/50000)⟩, ⟨areaIndex (2,4,8),true,(5469/40000)⟩,
   ⟨areaIndex (0,4,8),true,(84677/500000)⟩, ⟨areaIndex (0,4,7),true,(138967/1000000)⟩, ⟨areaIndex (1,3,7),true,(142357/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(6823/62500)⟩, ⟨areaIndex (0,3,7),true,(134099/1000000)⟩, ⟨areaIndex (4,5,7),true,(88819/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 28,[14, 5, 243],⟨areaIndex (2,3,4),true,(189323/500000)⟩⟩, .regular ⟨.polynomial 29,[252, 251, 12],⟨areaIndex (2,4,5),true,(181819/500000)⟩⟩,
   .regular ⟨.polynomial 30,[252, 43, 6],⟨areaIndex (2,5,9),true,(193481/500000)⟩⟩, .regular ⟨.polynomial 31,[243, 239, 6],⟨areaIndex (3,5,9),true,(362069/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[22],⟨areaIndex (1,2,5),true,(14769/125000)⟩⟩, .regular ⟨.polynomial 33,[32],⟨areaIndex (3,4,5),false,(138913/500000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (2,4,5),false,(310677/500000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (2,3,4),false,(318181/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[238, 17, 277, 42, 10, 36, 250],⟨areaIndex (3,4,7),true,(4463/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[239, 18, 278, 43, 283, 24, 245],⟨areaIndex (3,7,8),true,(10477/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[240, 19, 279, 44, 16, 32, 244],⟨areaIndex (4,7,8),true,(1419/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[241, 20, 280, 45, 55, 11, 14],⟨areaIndex (5,7,8),true,(216553/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(216553/1000000)⟩, ⟨areaIndex (4,7,8),true,(1419/10000)⟩, ⟨areaIndex (3,7,8),true,(10477/100000)⟩,
   ⟨areaIndex (3,4,7),true,(4463/12500)⟩, ⟨areaIndex (2,3,4),false,(318181/500000)⟩, ⟨areaIndex (2,4,5),false,(310677/500000)⟩,
   ⟨areaIndex (3,4,5),false,(138913/500000)⟩, ⟨areaIndex (1,2,5),true,(14769/125000)⟩, ⟨areaIndex (3,5,9),true,(362069/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(193481/500000)⟩, ⟨areaIndex (2,4,5),true,(181819/500000)⟩, ⟨areaIndex (2,3,4),true,(189323/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[240, 53, 281, 289, 35, 39, 8],⟨areaIndex (3,5,7),true,(421637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[239, 253, 57, 287, 37, 266, 10],⟨areaIndex (2,8,9),true,(29681/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[239, 5, 274, 22, 297, 37, 286],⟨areaIndex (0,5,7),true,(122563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[240, 258, 37, 30, 298, 38, 287],⟨areaIndex (0,5,8),true,(39263/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[240, 256, 16, 31, 11, 198],⟨areaIndex (2,5,8),false,(40913/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[18, 5, 275, 29, 35, 44, 31],⟨areaIndex (2,3,7),true,(50207/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[19, 6, 276, 30, 283, 15, 4],⟨areaIndex (2,7,9),true,(35077/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[201, 6, 269, 1, 201],⟨areaIndex (2,3,7),false,(392363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[202, 7, 270, 2, 202],⟨areaIndex (3,5,7),false,(153293/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[203, 8, 271, 3, 19, 265],⟨areaIndex (4,5,7),true,(8929/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 0, 272, 273, 14, 16],⟨areaIndex (3,4,7),false,(487453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 1, 273, 274, 276, 265, 19],⟨areaIndex (3,7,9),true,(161111/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(161111/1000000)⟩, ⟨areaIndex (3,4,7),false,(487453/1000000)⟩, ⟨areaIndex (4,5,7),true,(8929/50000)⟩,
   ⟨areaIndex (3,5,7),false,(153293/250000)⟩, ⟨areaIndex (2,3,7),false,(392363/1000000)⟩, ⟨areaIndex (2,7,9),true,(35077/250000)⟩,
   ⟨areaIndex (2,3,7),true,(50207/250000)⟩, ⟨areaIndex (2,5,8),false,(40913/62500)⟩, ⟨areaIndex (0,5,8),true,(39263/200000)⟩,
   ⟨areaIndex (0,5,7),true,(122563/1000000)⟩, ⟨areaIndex (2,8,9),true,(29681/200000)⟩, ⟨areaIndex (3,5,7),true,(421637/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 12, 57, 274, 310, 307, 49],⟨areaIndex (0,1,7),true,(125443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[2, 14, 15, 268, 2],⟨areaIndex (4,7,8),false,(289683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[243, 260, 262, 269, 8, 277, 7],⟨areaIndex (2,7,8),true,(113789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 15, 17, 267, 54, 9],⟨areaIndex (2,3,8),true,(76927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[7, 16, 18, 268, 20, 26, 279],⟨areaIndex (2,4,8),false,(177437/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[8, 17, 19, 269, 282, 26, 10],⟨areaIndex (2,8,9),true,(150403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[246, 33, 266, 270, 40, 15, 299],⟨areaIndex (0,7,8),true,(21053/200000)⟩⟩, .regular ⟨.polynomial 35,[289, 21],⟨areaIndex (1,3,4),true,(35231/50000)⟩⟩,
   .regular ⟨.polynomial 36,[290, 22],⟨areaIndex (1,3,5),true,(35231/50000)⟩⟩, .regular ⟨.polynomial 37,[6, 23],⟨areaIndex (2,3,5),true,(725409/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 44, 42],⟨areaIndex (0,1,3),true,(401899/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 4, 293],⟨areaIndex (0,1,8),true,(80927/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(80927/250000)⟩, ⟨areaIndex (0,1,3),true,(401899/1000000)⟩, ⟨areaIndex (2,3,5),true,(725409/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(35231/50000)⟩, ⟨areaIndex (1,3,4),true,(35231/50000)⟩, ⟨areaIndex (0,7,8),true,(21053/200000)⟩,
   ⟨areaIndex (2,8,9),true,(150403/1000000)⟩, ⟨areaIndex (2,4,8),false,(177437/500000)⟩, ⟨areaIndex (2,3,8),true,(76927/500000)⟩,
   ⟨areaIndex (2,7,8),true,(113789/1000000)⟩, ⟨areaIndex (4,7,8),false,(289683/1000000)⟩, ⟨areaIndex (0,1,7),true,(125443/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 41,[310, 20, 276],⟨areaIndex (0,3,5),true,(76463/200000)⟩⟩, .regular ⟨.polynomial 42,[297, 295, 26],⟨areaIndex (1,4,8),true,(3279/10000)⟩⟩,
   .regular ⟨.polynomial 58,[10, 43, 281],⟨areaIndex (2,3,4),true,(383579/1000000)⟩⟩, .regular ⟨.polynomial 43,[290, 289, 17],⟨areaIndex (2,4,5),true,(18229/50000)⟩⟩,
   .regular ⟨.polynomial 45,[290, 21, 44],⟨areaIndex (2,5,9),true,(6092/15625)⟩⟩, .regular ⟨.polynomial 4,[308, 57, 306, 9, 264],⟨areaIndex (1,2,3),true,(120669/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[3, 1, 295, 2, 224],⟨areaIndex (2,4,9),true,(202269/1000000)⟩⟩, .regular ⟨.polynomial 8,[1, 285, 11, 296, 35],⟨areaIndex (1,3,9),true,(3897/25000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 34, 52, 287, 21],⟨areaIndex (1,3,8),true,(89303/500000)⟩⟩, .regular ⟨.polynomial 48,[11, 35, 27, 285, 24],⟨areaIndex (2,3,8),true,(154407/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[312, 33, 54, 296, 26],⟨areaIndex (1,5,7),true,(1671/12500)⟩⟩, .regular ⟨.polynomial 63,[307, 37, 305, 38, 21],⟨areaIndex (1,3,7),true,(148259/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(148259/1000000)⟩, ⟨areaIndex (1,5,7),true,(1671/12500)⟩, ⟨areaIndex (2,3,8),true,(154407/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(89303/500000)⟩, ⟨areaIndex (1,3,9),true,(3897/25000)⟩, ⟨areaIndex (2,4,9),true,(202269/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(120669/1000000)⟩, ⟨areaIndex (2,5,9),true,(6092/15625)⟩, ⟨areaIndex (2,4,5),true,(18229/50000)⟩,
   ⟨areaIndex (2,3,4),true,(383579/1000000)⟩, ⟨areaIndex (1,4,8),true,(3279/10000)⟩, ⟨areaIndex (0,3,5),true,(76463/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 50,[299, 35, 298, 39, 28],⟨areaIndex (4,5,7),true,(92283/500000)⟩⟩, .regular ⟨.polynomial 61,[17, 318, 291, 24, 5, 56, 272],⟨areaIndex (0,3,7),true,(136631/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[284, 316, 20, 310, 7, 308, 21],⟨areaIndex (1,7,9),true,(58397/500000)⟩⟩, .regular ⟨.polynomial 51,[16, 286, 14, 13, 334, 294, 275],⟨areaIndex (0,4,8),true,(5409/31250)⟩⟩,
   .regular ⟨.polynomial 20,[18, 286, 11, 295, 305, 287, 268],⟨areaIndex (2,4,8),true,(13803/100000)⟩⟩, .regular ⟨.polynomial 21,[20, 322, 16, 2, 336, 29, 286],⟨areaIndex (5,7,9),true,(160373/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[298, 24, 14, 290, 20, 288, 46],⟨areaIndex (5,8,9),true,(90637/500000)⟩⟩, .regular ⟨.polynomial 25,[329, 3, 298],⟨areaIndex (0,3,4),true,(22443/62500)⟩⟩,
   .regular ⟨.polynomial 53,[280, 11, 296],⟨areaIndex (1,5,8),false,(143713/200000)⟩⟩, .regular ⟨.polynomial 57,[10, 315, 45],⟨areaIndex (1,5,8),true,(443233/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 5, 301],⟨areaIndex (2,3,4),true,(385437/1000000)⟩⟩, .regular ⟨.polynomial 29,[310, 309, 10],⟨areaIndex (2,4,5),true,(185283/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(185283/500000)⟩, ⟨areaIndex (2,3,4),true,(385437/1000000)⟩, ⟨areaIndex (1,5,8),true,(443233/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(143713/200000)⟩, ⟨areaIndex (0,3,4),true,(22443/62500)⟩, ⟨areaIndex (5,8,9),true,(90637/500000)⟩,
   ⟨areaIndex (5,7,9),true,(160373/1000000)⟩, ⟨areaIndex (2,4,8),true,(13803/100000)⟩, ⟨areaIndex (0,4,8),true,(5409/31250)⟩,
   ⟨areaIndex (1,7,9),true,(58397/500000)⟩, ⟨areaIndex (0,3,7),true,(136631/1000000)⟩, ⟨areaIndex (4,5,7),true,(92283/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 30,[310, 41, 6],⟨areaIndex (2,5,9),true,(393681/1000000)⟩⟩, .regular ⟨.polynomial 31,[301, 297, 6],⟨areaIndex (3,5,9),true,(183637/500000)⟩⟩,
   .regular ⟨.polynomial 32,[20],⟨areaIndex (1,2,5),true,(120669/1000000)⟩⟩, .regular ⟨.polynomial 33,[29],⟨areaIndex (3,4,5),false,(274591/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (2,4,5),false,(614563/1000000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (2,3,4),false,(314717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[296, 15, 335, 41, 10, 34, 308],⟨areaIndex (3,4,7),true,(359001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[297, 16, 336, 42, 341, 22, 303],⟨areaIndex (3,7,8),true,(21203/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[298, 17, 337, 43, 16, 30, 302],⟨areaIndex (4,7,8),true,(36001/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[299, 18, 338, 44, 53, 11, 14],⟨areaIndex (5,7,8),true,(223973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[298, 51, 339, 347, 33, 36, 8],⟨areaIndex (3,5,7),true,(426569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[296, 4, 331, 23, 354, 34, 343],⟨areaIndex (0,5,7),true,(61543/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(61543/500000)⟩, ⟨areaIndex (3,5,7),true,(426569/1000000)⟩, ⟨areaIndex (5,7,8),true,(223973/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(36001/250000)⟩, ⟨areaIndex (3,7,8),true,(21203/200000)⟩, ⟨areaIndex (3,4,7),true,(359001/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(314717/500000)⟩, ⟨areaIndex (2,4,5),false,(614563/1000000)⟩, ⟨areaIndex (3,4,5),false,(274591/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(120669/1000000)⟩, ⟨areaIndex (3,5,9),true,(183637/500000)⟩, ⟨areaIndex (2,5,9),true,(393681/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[297, 315, 34, 27, 355, 35, 344],⟨areaIndex (0,5,8),true,(99539/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[297, 313, 15, 28, 10, 255],⟨areaIndex (2,5,8),false,(207/320)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[17, 4, 332, 27, 32, 40, 28],⟨areaIndex (2,3,7),true,(205213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[18, 5, 333, 28, 340, 14, 45],⟨areaIndex (2,7,9),true,(71297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[258, 5, 326, 1, 258],⟨areaIndex (2,3,7),false,(387431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[259, 6, 327, 2, 259],⟨areaIndex (3,5,7),false,(608787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 29, 328, 329, 12, 14],⟨areaIndex (3,4,7),false,(480487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 30, 329, 330, 332, 321, 17],⟨areaIndex (3,7,9),true,(162651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 10, 53, 330, 366, 363, 44],⟨areaIndex (0,1,7),true,(15771/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 12, 13, 324, 49, 33],⟨areaIndex (1,3,8),true,(184163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[3, 13, 14, 325, 324, 2],⟨areaIndex (3,8,9),true,(1163/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[4, 14, 15, 326, 4],⟨areaIndex (4,7,8),false,(4398/15625)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(4398/15625)⟩, ⟨areaIndex (3,8,9),true,(1163/12500)⟩, ⟨areaIndex (1,3,8),true,(184163/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(15771/125000)⟩, ⟨areaIndex (3,7,9),true,(162651/1000000)⟩, ⟨areaIndex (3,4,7),false,(480487/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(608787/1000000)⟩, ⟨areaIndex (2,3,7),false,(387431/1000000)⟩, ⟨areaIndex (2,7,9),true,(71297/500000)⟩,
   ⟨areaIndex (2,3,7),true,(205213/1000000)⟩, ⟨areaIndex (2,5,8),false,(207/320)⟩, ⟨areaIndex (0,5,8),true,(99539/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[301, 318, 1, 327, 9, 335, 8],⟨areaIndex (2,7,8),true,(114683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[7, 15, 17, 325, 51, 10],⟨areaIndex (2,3,8),true,(19709/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[8, 16, 18, 326, 20, 26, 337],⟨areaIndex (2,4,8),false,(86233/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[9, 17, 19, 327, 340, 26, 11],⟨areaIndex (2,8,9),true,(152937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[304, 33, 5, 328, 38, 16, 357],⟨areaIndex (0,7,8),true,(106153/1000000)⟩⟩, .regular ⟨.polynomial 35,[347, 21],⟨areaIndex (1,3,4),true,(141173/200000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 22],⟨areaIndex (2,3,5),true,(181887/250000)⟩⟩, .regular ⟨.polynomial 38,[10, 41, 43],⟨areaIndex (0,1,3),true,(205529/500000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 3, 350],⟨areaIndex (0,1,8),true,(325321/1000000)⟩⟩, .regular ⟨.polynomial 41,[367, 20, 333],⟨areaIndex (0,3,5),true,(192539/500000)⟩⟩,
   .regular ⟨.polynomial 64,[12, 36, 334],⟨areaIndex (1,3,5),true,(180099/250000)⟩⟩, .regular ⟨.polynomial 42,[355, 353, 26],⟨areaIndex (1,4,8),true,(82501/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(82501/250000)⟩, ⟨areaIndex (1,3,5),true,(180099/250000)⟩, ⟨areaIndex (0,3,5),true,(192539/500000)⟩,
   ⟨areaIndex (0,1,8),true,(325321/1000000)⟩, ⟨areaIndex (0,1,3),true,(205529/500000)⟩, ⟨areaIndex (2,3,5),true,(181887/250000)⟩,
   ⟨areaIndex (1,3,4),true,(141173/200000)⟩, ⟨areaIndex (0,7,8),true,(106153/1000000)⟩, ⟨areaIndex (2,8,9),true,(152937/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(86233/250000)⟩, ⟨areaIndex (2,3,8),true,(19709/125000)⟩, ⟨areaIndex (2,7,8),true,(114683/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 58,[10, 43, 339],⟨areaIndex (2,3,4),true,(194351/500000)⟩⟩, .regular ⟨.polynomial 45,[347, 21, 43],⟨areaIndex (2,5,9),true,(395967/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[341, 15, 332],⟨areaIndex (3,4,9),true,(872/3125)⟩⟩, .regular ⟨.polynomial 66,[339, 16, 44],⟨areaIndex (3,5,9),true,(183657/500000)⟩⟩,
   .regular ⟨.polynomial 4,[367, 56, 365, 10, 323],⟨areaIndex (1,2,3),true,(61017/500000)⟩⟩, .regular ⟨.polynomial 59,[4, 3, 354, 41, 283],⟨areaIndex (2,4,9),true,(207691/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 3, 12, 355, 36],⟨areaIndex (1,3,9),true,(19799/125000)⟩⟩, .regular ⟨.polynomial 47,[13, 35, 55, 346, 24],⟨areaIndex (1,3,8),true,(92219/500000)⟩⟩,
   .regular ⟨.polynomial 48,[13, 36, 29, 344, 26],⟨areaIndex (2,3,8),true,(31609/200000)⟩⟩, .regular ⟨.polynomial 67,[348, 25, 6, 37, 26],⟨areaIndex (3,8,9),true,(93049/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[58, 57, 366, 35, 27],⟨areaIndex (1,5,7),true,(139513/1000000)⟩⟩, .regular ⟨.polynomial 63,[367, 39, 365, 40, 23],⟨areaIndex (1,3,7),true,(38411/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(38411/250000)⟩, ⟨areaIndex (1,5,7),true,(139513/1000000)⟩, ⟨areaIndex (3,8,9),true,(93049/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(31609/200000)⟩, ⟨areaIndex (1,3,8),true,(92219/500000)⟩, ⟨areaIndex (1,3,9),true,(19799/125000)⟩,
   ⟨areaIndex (2,4,9),true,(207691/1000000)⟩, ⟨areaIndex (1,2,3),true,(61017/500000)⟩, ⟨areaIndex (3,5,9),true,(183657/500000)⟩,
   ⟨areaIndex (3,4,9),true,(872/3125)⟩, ⟨areaIndex (2,5,9),true,(395967/1000000)⟩, ⟨areaIndex (2,3,4),true,(194351/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 50,[359, 37, 358, 41, 31],⟨areaIndex (4,5,7),true,(18857/100000)⟩⟩, .regular ⟨.polynomial 69,[14, 378, 9, 28, 6, 37, 331],⟨areaIndex (0,3,7),true,(139229/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[344, 376, 22, 370, 8, 368, 23],⟨areaIndex (1,7,9),true,(61153/500000)⟩⟩, .regular ⟨.polynomial 70,[19, 361, 17, 377, 394, 36, 335],⟨areaIndex (0,2,7),true,(94049/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[20, 347, 18, 16, 395, 355, 336],⟨areaIndex (0,4,8),true,(175681/1000000)⟩⟩, .regular ⟨.polynomial 20,[22, 347, 15, 356, 366, 348, 329],⟨areaIndex (2,4,8),true,(138969/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[19, 383, 20, 3, 397, 34, 347],⟨areaIndex (5,7,9),true,(165569/1000000)⟩⟩, .regular ⟨.polynomial 22,[359, 27, 55, 9, 24, 349, 49],⟨areaIndex (5,8,9),true,(184873/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[390, 3, 359],⟨areaIndex (0,3,4),true,(361681/1000000)⟩⟩, .regular ⟨.polynomial 53,[341, 13, 357],⟨areaIndex (1,5,8),false,(712733/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 376, 48],⟨areaIndex (1,5,8),true,(228243/500000)⟩⟩, .regular ⟨.polynomial 28,[14, 5, 362],⟨areaIndex (2,3,4),true,(195007/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(195007/500000)⟩, ⟨areaIndex (1,5,8),true,(228243/500000)⟩, ⟨areaIndex (1,5,8),false,(712733/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(361681/1000000)⟩, ⟨areaIndex (5,8,9),true,(184873/1000000)⟩, ⟨areaIndex (5,7,9),true,(165569/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(138969/1000000)⟩, ⟨areaIndex (0,4,8),true,(175681/1000000)⟩, ⟨areaIndex (0,2,7),true,(94049/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(61153/500000)⟩, ⟨areaIndex (0,3,7),true,(139229/1000000)⟩, ⟨areaIndex (4,5,7),true,(18857/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 29,[371, 370, 11],⟨areaIndex (2,4,5),true,(37457/100000)⟩⟩, .regular ⟨.polynomial 30,[371, 45, 6],⟨areaIndex (2,5,9),true,(401163/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[365, 16, 356],⟨areaIndex (3,4,9),true,(279049/1000000)⟩⟩, .regular ⟨.polynomial 31,[363, 17, 7],⟨areaIndex (3,5,9),true,(185461/500000)⟩⟩,
   .regular ⟨.polynomial 32,[23],⟨areaIndex (1,2,5),true,(61017/500000)⟩⟩, .regular ⟨.polynomial 33,[34],⟨areaIndex (3,4,5),false,(68113/250000)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (2,4,5),false,(304993/500000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,4),false,(62543/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[358, 17, 397, 47, 11, 38, 5],⟨areaIndex (3,4,7),true,(180231/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[359, 18, 398, 48, 403, 25, 23],⟨areaIndex (3,7,8),true,(3341/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[360, 19, 399, 49, 17, 34, 364],⟨areaIndex (4,7,8),true,(36391/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[361, 20, 400, 50, 58, 12, 15],⟨areaIndex (5,7,8),true,(14313/62500)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(14313/62500)⟩, ⟨areaIndex (4,7,8),true,(36391/250000)⟩, ⟨areaIndex (3,7,8),true,(3341/31250)⟩,
   ⟨areaIndex (3,4,7),true,(180231/500000)⟩, ⟨areaIndex (2,3,4),false,(62543/100000)⟩, ⟨areaIndex (2,4,5),false,(304993/500000)⟩,
   ⟨areaIndex (3,4,5),false,(68113/250000)⟩, ⟨areaIndex (1,2,5),true,(61017/500000)⟩, ⟨areaIndex (3,5,9),true,(185461/500000)⟩,
   ⟨areaIndex (3,4,9),true,(279049/1000000)⟩, ⟨areaIndex (2,5,9),true,(401163/1000000)⟩, ⟨areaIndex (2,4,5),true,(37457/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[360, 56, 401, 20, 38, 41, 8],⟨areaIndex (3,5,7),true,(107457/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[358, 4, 393, 25, 416, 39, 405],⟨areaIndex (0,5,7),true,(123373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[359, 377, 38, 30, 417, 40, 406],⟨areaIndex (0,5,8),true,(100389/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[359, 375, 16, 31, 10, 317],⟨areaIndex (2,5,8),false,(160351/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[18, 4, 394, 29, 35, 45, 31],⟨areaIndex (2,3,7),true,(52023/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[19, 5, 395, 30, 402, 15, 49],⟨areaIndex (2,7,9),true,(72471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[320, 5, 388, 1, 320],⟨areaIndex (2,3,7),false,(96043/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[321, 6, 389, 2, 321],⟨areaIndex (3,5,7),false,(151477/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 31, 390, 391, 12, 14],⟨areaIndex (3,4,7),false,(23813/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 32, 391, 392, 394, 18, 17],⟨areaIndex (3,7,9),true,(81869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 10, 57, 392, 428, 425, 49],⟨areaIndex (0,1,7),true,(25337/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 12, 13, 386, 53, 35],⟨areaIndex (1,3,8),true,(23557/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(23557/125000)⟩, ⟨areaIndex (0,1,7),true,(25337/200000)⟩, ⟨areaIndex (3,7,9),true,(81869/500000)⟩,
   ⟨areaIndex (3,4,7),false,(23813/50000)⟩, ⟨areaIndex (3,5,7),false,(151477/250000)⟩, ⟨areaIndex (2,3,7),false,(96043/250000)⟩,
   ⟨areaIndex (2,7,9),true,(72471/500000)⟩, ⟨areaIndex (2,3,7),true,(52023/250000)⟩, ⟨areaIndex (2,5,8),false,(160351/250000)⟩,
   ⟨areaIndex (0,5,8),true,(100389/500000)⟩, ⟨areaIndex (0,5,7),true,(123373/1000000)⟩, ⟨areaIndex (3,5,7),true,(107457/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[3, 13, 14, 387, 21, 2],⟨areaIndex (3,8,9),true,(47307/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[4, 14, 15, 388, 4],⟨areaIndex (4,7,8),false,(69087/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 14, 16, 386, 55, 9],⟨areaIndex (2,3,8),true,(32063/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[7, 15, 17, 387, 19, 26, 398],⟨areaIndex (2,4,8),false,(33871/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[8, 16, 18, 388, 401, 26, 10],⟨areaIndex (2,8,9),true,(155347/1000000)⟩⟩, .regular ⟨.polynomial 35,[407, 19],⟨areaIndex (1,3,4),true,(353381/500000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 40, 42],⟨areaIndex (0,1,3),true,(209779/500000)⟩⟩, .regular ⟨.polynomial 41,[425, 16, 391],⟨areaIndex (0,3,5),true,(193389/500000)⟩⟩,
   .regular ⟨.polynomial 64,[8, 33, 392],⟨areaIndex (1,3,5),true,(368971/500000)⟩⟩, .regular ⟨.polynomial 42,[413, 411, 22],⟨areaIndex (1,4,8),true,(82891/250000)⟩⟩,
   .regular ⟨.polynomial 72,[47, 412, 22],⟨areaIndex (1,5,8),true,(461521/1000000)⟩⟩, .regular ⟨.polynomial 58,[8, 41, 398],⟨areaIndex (2,3,4),true,(98071/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(98071/250000)⟩, ⟨areaIndex (1,5,8),true,(461521/1000000)⟩, ⟨areaIndex (1,4,8),true,(82891/250000)⟩,
   ⟨areaIndex (1,3,5),true,(368971/500000)⟩, ⟨areaIndex (0,3,5),true,(193389/500000)⟩, ⟨areaIndex (0,1,3),true,(209779/500000)⟩,
   ⟨areaIndex (1,3,4),true,(353381/500000)⟩, ⟨areaIndex (2,8,9),true,(155347/1000000)⟩, ⟨areaIndex (2,4,8),false,(33871/100000)⟩,
   ⟨areaIndex (2,3,8),true,(32063/200000)⟩, ⟨areaIndex (4,7,8),false,(69087/250000)⟩, ⟨areaIndex (3,8,9),true,(47307/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 73,[19, 406, 23],⟨areaIndex (2,3,5),true,(18273/25000)⟩⟩, .regular ⟨.polynomial 45,[407, 19, 42],⟨areaIndex (2,5,9),true,(403511/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[401, 13, 392],⟨areaIndex (3,4,9),true,(140307/500000)⟩⟩, .regular ⟨.polynomial 66,[399, 14, 43],⟨areaIndex (3,5,9),true,(372487/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[427, 57, 425, 10, 383],⟨areaIndex (1,2,3),true,(122911/1000000)⟩⟩, .regular ⟨.polynomial 59,[5, 3, 414, 40, 343],⟨areaIndex (2,4,9),true,(3327/15625)⟩⟩,
   .regular ⟨.polynomial 8,[1, 3, 12, 415, 34],⟨areaIndex (1,3,9),true,(2003/12500)⟩⟩, .regular ⟨.polynomial 47,[13, 33, 55, 406, 22],⟨areaIndex (1,3,8),true,(188657/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 34, 27, 404, 24],⟨areaIndex (2,3,8),true,(16091/100000)⟩⟩, .regular ⟨.polynomial 67,[408, 23, 6, 35, 24],⟨areaIndex (3,8,9),true,(47483/500000)⟩⟩,
   .regular ⟨.polynomial 68,[58, 57, 426, 33, 25],⟨areaIndex (1,5,7),true,(72383/500000)⟩⟩, .regular ⟨.polynomial 63,[427, 37, 425, 38, 21],⟨areaIndex (1,3,7),true,(78643/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(78643/500000)⟩, ⟨areaIndex (1,5,7),true,(72383/500000)⟩, ⟨areaIndex (3,8,9),true,(47483/500000)⟩,
   ⟨areaIndex (2,3,8),true,(16091/100000)⟩, ⟨areaIndex (1,3,8),true,(188657/1000000)⟩, ⟨areaIndex (1,3,9),true,(2003/12500)⟩,
   ⟨areaIndex (2,4,9),true,(3327/15625)⟩, ⟨areaIndex (1,2,3),true,(122911/1000000)⟩, ⟨areaIndex (3,5,9),true,(372487/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(140307/500000)⟩, ⟨areaIndex (2,5,9),true,(403511/1000000)⟩, ⟨areaIndex (2,3,5),true,(18273/25000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 50,[419, 35, 418, 39, 29],⟨areaIndex (4,5,7),true,(11957/62500)⟩⟩, .regular ⟨.polynomial 69,[16, 438, 9, 26, 6, 35, 391],⟨areaIndex (0,3,7),true,(4441/31250)⟩⟩,
   .regular ⟨.polynomial 62,[404, 436, 21, 430, 8, 428, 22],⟨areaIndex (1,7,9),true,(31663/250000)⟩⟩, .regular ⟨.polynomial 51,[20, 406, 19, 17, 454, 414, 395],⟨areaIndex (0,4,8),true,(35531/200000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 406, 14, 415, 425, 407, 388],⟨areaIndex (2,4,8),true,(17527/125000)⟩⟩, .regular ⟨.polynomial 21,[20, 442, 21, 2, 456, 31, 406],⟨areaIndex (5,7,9),true,(17021/100000)⟩⟩,
   .regular ⟨.polynomial 22,[418, 25, 53, 8, 17, 408, 46],⟨areaIndex (5,8,9),true,(9433/50000)⟩⟩, .regular ⟨.polynomial 23,[32, 5, 7],⟨areaIndex (0,1,3),true,(426083/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[450, 4, 419],⟨areaIndex (0,3,4),true,(72731/200000)⟩⟩, .regular ⟨.polynomial 53,[13, 22, 417],⟨areaIndex (1,3,5),true,(371589/500000)⟩⟩,
   .regular ⟨.polynomial 53,[402, 14, 418],⟨areaIndex (1,5,8),false,(354257/500000)⟩⟩, .regular ⟨.polynomial 57,[12, 437, 47],⟨areaIndex (1,5,8),true,(233387/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(233387/500000)⟩, ⟨areaIndex (1,5,8),false,(354257/500000)⟩, ⟨areaIndex (1,3,5),true,(371589/500000)⟩,
   ⟨areaIndex (0,3,4),true,(72731/200000)⟩, ⟨areaIndex (0,1,3),true,(426083/1000000)⟩, ⟨areaIndex (5,8,9),true,(9433/50000)⟩,
   ⟨areaIndex (5,7,9),true,(17021/100000)⟩, ⟨areaIndex (2,4,8),true,(17527/125000)⟩, ⟨areaIndex (0,4,8),true,(35531/200000)⟩,
   ⟨areaIndex (1,7,9),true,(31663/250000)⟩, ⟨areaIndex (0,3,7),true,(4441/31250)⟩, ⟨areaIndex (4,5,7),true,(11957/62500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 28,[15, 7, 423],⟨areaIndex (2,3,4),true,(197063/500000)⟩⟩, .regular ⟨.polynomial 29,[432, 431, 12],⟨areaIndex (2,4,5),true,(11791/31250)⟩⟩,
   .regular ⟨.polynomial 30,[432, 44, 8],⟨areaIndex (2,5,9),true,(51019/125000)⟩⟩, .regular ⟨.polynomial 71,[426, 17, 417],⟨areaIndex (3,4,9),true,(140483/500000)⟩⟩,
   .regular ⟨.polynomial 31,[424, 18, 9],⟨areaIndex (3,5,9),true,(188313/500000)⟩⟩, .regular ⟨.polynomial 33,[28],⟨areaIndex (3,4,5),false,(6727/25000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (2,4,5),false,(302937/500000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (2,3,4),false,(19459/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[418, 17, 457, 45, 11, 38, 4],⟨areaIndex (3,4,7),true,(362823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[419, 18, 458, 46, 37, 11, 4],⟨areaIndex (3,5,7),true,(434457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[420, 19, 459, 47, 464, 26, 24],⟨areaIndex (3,7,8),true,(2159/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[421, 20, 460, 48, 19, 37, 425],⟨areaIndex (4,7,8),true,(73399/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(73399/500000)⟩, ⟨areaIndex (3,7,8),true,(2159/20000)⟩, ⟨areaIndex (3,5,7),true,(434457/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(362823/1000000)⟩, ⟨areaIndex (2,3,4),false,(19459/31250)⟩, ⟨areaIndex (2,4,5),false,(302937/500000)⟩,
   ⟨areaIndex (3,4,5),false,(6727/25000)⟩, ⟨areaIndex (3,5,9),true,(188313/500000)⟩, ⟨areaIndex (3,4,9),true,(140483/500000)⟩,
   ⟨areaIndex (2,5,9),true,(51019/125000)⟩, ⟨areaIndex (2,4,5),true,(11791/31250)⟩, ⟨areaIndex (2,3,4),true,(197063/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[422, 21, 461, 49, 57, 12, 17],⟨areaIndex (5,7,8),true,(58363/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[418, 4, 453, 25, 476, 41, 465],⟨areaIndex (0,5,7),true,(2471/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[419, 437, 40, 30, 477, 42, 466],⟨areaIndex (0,5,8),true,(100959/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[16, 2, 453, 28, 34, 38, 30],⟨areaIndex (2,3,7),true,(105241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[17, 3, 454, 29, 461, 13, 47],⟨areaIndex (2,7,9),true,(73553/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[379, 7, 447, 1, 483, 21, 480],⟨areaIndex (0,1,7),true,(7947/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[380, 8, 448, 2, 380],⟨areaIndex (2,3,7),false,(379543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[381, 9, 449, 3, 381],⟨areaIndex (3,5,7),false,(301759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 31, 450, 451, 12, 14],⟨areaIndex (3,4,7),false,(47283/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 32, 451, 452, 454, 17, 16],⟨areaIndex (3,7,9),true,(41347/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[1, 10, 11, 445, 41, 469, 468],⟨areaIndex (1,2,8),true,(144751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 11, 12, 446, 53, 35],⟨areaIndex (1,3,8),true,(96147/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(96147/500000)⟩, ⟨areaIndex (1,2,8),true,(144751/1000000)⟩, ⟨areaIndex (3,7,9),true,(41347/250000)⟩,
   ⟨areaIndex (3,4,7),false,(47283/100000)⟩, ⟨areaIndex (3,5,7),false,(301759/500000)⟩, ⟨areaIndex (2,3,7),false,(379543/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(7947/62500)⟩, ⟨areaIndex (2,7,9),true,(73553/500000)⟩, ⟨areaIndex (2,3,7),true,(105241/500000)⟩,
   ⟨areaIndex (0,5,8),true,(100959/500000)⟩, ⟨areaIndex (0,5,7),true,(2471/20000)⟩, ⟨areaIndex (5,7,8),true,(58363/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[3, 12, 13, 447, 20, 2],⟨areaIndex (3,8,9),true,(24169/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[4, 13, 14, 448, 4],⟨areaIndex (4,7,8),false,(6797/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 13, 15, 446, 49, 10],⟨areaIndex (2,3,8),true,(40793/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[7, 14, 16, 447, 19, 25, 458],⟨areaIndex (2,4,8),false,(10423/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[8, 15, 17, 448, 461, 25, 11],⟨areaIndex (2,8,9),true,(39427/250000)⟩⟩, .regular ⟨.polynomial 35,[467, 18],⟨areaIndex (1,3,4),true,(3539/5000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 40, 42],⟨areaIndex (0,1,3),true,(8531/20000)⟩⟩, .regular ⟨.polynomial 41,[485, 16, 451],⟨areaIndex (0,3,5),true,(193959/500000)⟩⟩,
   .regular ⟨.polynomial 64,[8, 32, 452],⟨areaIndex (1,3,5),true,(188017/250000)⟩⟩, .regular ⟨.polynomial 64,[437, 9, 453],⟨areaIndex (1,5,8),false,(704877/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[474, 472, 22],⟨areaIndex (1,4,8),true,(166399/500000)⟩⟩, .regular ⟨.polynomial 72,[48, 473, 22],⟨areaIndex (1,5,8),true,(235609/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(235609/500000)⟩, ⟨areaIndex (1,4,8),true,(166399/500000)⟩, ⟨areaIndex (1,5,8),false,(704877/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(188017/250000)⟩, ⟨areaIndex (0,3,5),true,(193959/500000)⟩, ⟨areaIndex (0,1,3),true,(8531/20000)⟩,
   ⟨areaIndex (1,3,4),true,(3539/5000)⟩, ⟨areaIndex (2,8,9),true,(39427/250000)⟩, ⟨areaIndex (2,4,8),false,(10423/31250)⟩,
   ⟨areaIndex (2,3,8),true,(40793/250000)⟩, ⟨areaIndex (4,7,8),false,(6797/25000)⟩, ⟨areaIndex (3,8,9),true,(24169/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 58,[9, 43, 459],⟨areaIndex (2,3,4),true,(99097/250000)⟩⟩, .regular ⟨.polynomial 73,[21, 467, 27],⟨areaIndex (2,3,5),true,(737939/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[468, 21, 44],⟨areaIndex (2,5,9),true,(102579/250000)⟩⟩, .regular ⟨.polynomial 65,[462, 14, 453],⟨areaIndex (3,4,9),true,(70669/250000)⟩⟩,
   .regular ⟨.polynomial 66,[460, 15, 45],⟨areaIndex (3,5,9),true,(11823/31250)⟩⟩, .regular ⟨.polynomial 4,[488, 58, 486, 11, 444],⟨areaIndex (1,2,3),true,(24719/200000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 3, 475, 40, 404],⟨areaIndex (2,4,9),true,(218009/1000000)⟩⟩, .regular ⟨.polynomial 8,[1, 3, 13, 476, 35],⟨areaIndex (1,3,9),true,(80909/500000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 33, 56, 467, 23],⟨areaIndex (1,3,8),true,(192531/1000000)⟩⟩, .regular ⟨.polynomial 74,[37, 441, 478, 469, 7],⟨areaIndex (3,4,9),false,(16881/25000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 35, 30, 466, 26],⟨areaIndex (2,3,8),true,(41107/250000)⟩⟩, .regular ⟨.polynomial 67,[470, 25, 7, 36, 26],⟨areaIndex (3,8,9),true,(48533/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(48533/500000)⟩, ⟨areaIndex (2,3,8),true,(41107/250000)⟩, ⟨areaIndex (3,4,9),false,(16881/25000)⟩,
   ⟨areaIndex (1,3,8),true,(192531/1000000)⟩, ⟨areaIndex (1,3,9),true,(80909/500000)⟩, ⟨areaIndex (2,4,9),true,(218009/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(24719/200000)⟩, ⟨areaIndex (3,5,9),true,(11823/31250)⟩, ⟨areaIndex (3,4,9),true,(70669/250000)⟩,
   ⟨areaIndex (2,5,9),true,(102579/250000)⟩, ⟨areaIndex (2,3,5),true,(737939/1000000)⟩, ⟨areaIndex (2,3,4),true,(99097/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 68,[60, 59, 488, 38, 27],⟨areaIndex (1,5,7),true,(37273/250000)⟩⟩, .regular ⟨.polynomial 63,[489, 38, 487, 40, 23],⟨areaIndex (1,3,7),true,(161033/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[481, 40, 480, 41, 31],⟨areaIndex (4,5,7),true,(97679/500000)⟩⟩, .regular ⟨.polynomial 69,[18, 500, 10, 33, 7, 37, 453],⟨areaIndex (0,3,7),true,(36171/250000)⟩⟩,
   .regular ⟨.polynomial 62,[466, 498, 23, 492, 9, 490, 24],⟨areaIndex (1,7,9),true,(32673/250000)⟩⟩, .regular ⟨.polynomial 75,[15, 491, 43, 30, 483, 8, 19],⟨areaIndex (2,3,7),true,(105991/500000)⟩⟩,
   .regular ⟨.polynomial 51,[23, 469, 22, 19, 517, 477, 458],⟨areaIndex (0,4,8),true,(179177/1000000)⟩⟩, .regular ⟨.polynomial 20,[17, 469, 16, 478, 488, 470, 451],⟨areaIndex (2,4,8),true,(28359/200000)⟩⟩,
   .regular ⟨.polynomial 21,[23, 505, 24, 3, 519, 34, 469],⟨areaIndex (5,7,9),true,(174283/1000000)⟩⟩, .regular ⟨.polynomial 22,[481, 28, 55, 9, 19, 471, 49],⟨areaIndex (5,8,9),true,(192583/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[40, 6, 8],⟨areaIndex (0,1,3),true,(432869/1000000)⟩⟩, .regular ⟨.polynomial 25,[513, 4, 482],⟨areaIndex (0,3,4),true,(365177/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(365177/1000000)⟩, ⟨areaIndex (0,1,3),true,(432869/1000000)⟩, ⟨areaIndex (5,8,9),true,(192583/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(174283/1000000)⟩, ⟨areaIndex (2,4,8),true,(28359/200000)⟩, ⟨areaIndex (0,4,8),true,(179177/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(105991/500000)⟩, ⟨areaIndex (1,7,9),true,(32673/250000)⟩, ⟨areaIndex (0,3,7),true,(36171/250000)⟩,
   ⟨areaIndex (4,5,7),true,(97679/500000)⟩, ⟨areaIndex (1,3,7),true,(161033/1000000)⟩, ⟨areaIndex (1,5,7),true,(37273/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 53,[15, 24, 480],⟨areaIndex (1,3,5),true,(756749/1000000)⟩⟩, .regular ⟨.polynomial 53,[465, 16, 481],⟨areaIndex (1,5,8),false,(2202/3125)⟩⟩,
   .regular ⟨.polynomial 57,[13, 500, 49],⟨areaIndex (1,5,8),true,(59443/125000)⟩⟩, .regular ⟨.polynomial 28,[16, 7, 486],⟨areaIndex (2,3,4),true,(399223/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[10, 494, 54],⟨areaIndex (2,3,5),true,(739439/1000000)⟩⟩, .regular ⟨.polynomial 29,[496, 495, 14],⟨areaIndex (2,4,5),true,(190679/500000)⟩⟩,
   .regular ⟨.polynomial 30,[496, 49, 9],⟨areaIndex (2,5,9),true,(414389/1000000)⟩⟩, .regular ⟨.polynomial 71,[490, 19, 481],⟨areaIndex (3,4,9),true,(141533/500000)⟩⟩,
   .regular ⟨.polynomial 31,[488, 20, 10],⟨areaIndex (3,5,9),true,(382649/1000000)⟩⟩, .regular ⟨.polynomial 32,[27],⟨areaIndex (1,2,5),true,(24719/200000)⟩⟩,
   .regular ⟨.polynomial 33,[5],⟨areaIndex (3,4,5),false,(260561/1000000)⟩⟩, .regular ⟨.polynomial 34,[7],⟨areaIndex (2,4,5),false,(600777/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(600777/1000000)⟩, ⟨areaIndex (3,4,5),false,(260561/1000000)⟩, ⟨areaIndex (1,2,5),true,(24719/200000)⟩,
   ⟨areaIndex (3,5,9),true,(382649/1000000)⟩, ⟨areaIndex (3,4,9),true,(141533/500000)⟩, ⟨areaIndex (2,5,9),true,(414389/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(190679/500000)⟩, ⟨areaIndex (2,3,5),true,(739439/1000000)⟩, ⟨areaIndex (2,3,4),true,(399223/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(59443/125000)⟩, ⟨areaIndex (1,5,8),false,(2202/3125)⟩, ⟨areaIndex (1,3,5),true,(756749/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,4),false,(309321/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[483, 20, 522, 55, 13, 43, 5],⟨areaIndex (3,4,7),true,(5706/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[484, 21, 523, 56, 42, 13, 5],⟨areaIndex (3,5,7),true,(440651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[485, 22, 524, 57, 529, 30, 27],⟨areaIndex (3,7,8),true,(108977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[486, 23, 525, 58, 21, 41, 490],⟨areaIndex (4,7,8),true,(14787/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[487, 24, 526, 59, 62, 14, 19],⟨areaIndex (5,7,8),true,(237597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[483, 4, 518, 28, 541, 46, 530],⟨areaIndex (0,5,7),true,(30917/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[484, 502, 44, 34, 542, 47, 531],⟨areaIndex (0,5,8),true,(202747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[18, 2, 518, 31, 38, 15, 33],⟨areaIndex (2,3,7),true,(42703/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[19, 3, 519, 32, 526, 14, 52],⟨areaIndex (2,7,9),true,(37277/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[444, 7, 512, 1, 548, 23, 545],⟨areaIndex (0,1,7),true,(15981/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[445, 8, 513, 2, 445],⟨areaIndex (2,3,7),false,(373349/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(373349/1000000)⟩, ⟨areaIndex (0,1,7),true,(15981/125000)⟩, ⟨areaIndex (2,7,9),true,(37277/250000)⟩,
   ⟨areaIndex (2,3,7),true,(42703/200000)⟩, ⟨areaIndex (0,5,8),true,(202747/1000000)⟩, ⟨areaIndex (0,5,7),true,(30917/250000)⟩,
   ⟨areaIndex (5,7,8),true,(237597/1000000)⟩, ⟨areaIndex (4,7,8),true,(14787/100000)⟩, ⟨areaIndex (3,7,8),true,(108977/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(440651/1000000)⟩, ⟨areaIndex (3,4,7),true,(5706/15625)⟩, ⟨areaIndex (2,3,4),false,(309321/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[446, 9, 514, 3, 446],⟨areaIndex (3,5,7),false,(120097/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 34, 515, 516, 12, 14],⟨areaIndex (3,4,7),false,(233723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 35, 516, 517, 519, 18, 17],⟨areaIndex (3,7,9),true,(167259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[1, 10, 11, 510, 45, 534, 533],⟨areaIndex (1,2,8),true,(146041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 11, 12, 511, 58, 38],⟨areaIndex (1,3,8),true,(197049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[3, 12, 13, 512, 21, 2],⟨areaIndex (3,8,9),true,(24817/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[4, 13, 14, 513, 4],⟨areaIndex (4,7,8),false,(265469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[45, 505, 1, 514, 10, 522, 9],⟨areaIndex (2,7,8),true,(58663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[7, 14, 16, 512, 27, 11],⟨areaIndex (2,3,8),true,(83631/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[8, 15, 17, 513, 20, 27, 524],⟨areaIndex (2,4,8),false,(65389/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[9, 16, 18, 514, 527, 27, 12],⟨areaIndex (2,8,9),true,(32003/200000)⟩⟩, .regular ⟨.polynomial 35,[533, 19],⟨areaIndex (1,3,4),true,(708827/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(708827/1000000)⟩, ⟨areaIndex (2,8,9),true,(32003/200000)⟩, ⟨areaIndex (2,4,8),false,(65389/200000)⟩,
   ⟨areaIndex (2,3,8),true,(83631/500000)⟩, ⟨areaIndex (2,7,8),true,(58663/500000)⟩, ⟨areaIndex (4,7,8),false,(265469/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(24817/250000)⟩, ⟨areaIndex (1,3,8),true,(197049/1000000)⟩, ⟨areaIndex (1,2,8),true,(146041/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(167259/1000000)⟩, ⟨areaIndex (3,4,7),false,(233723/500000)⟩, ⟨areaIndex (3,5,7),false,(120097/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 38,[13, 44, 46],⟨areaIndex (0,1,3),true,(86713/200000)⟩⟩, .regular ⟨.polynomial 41,[551, 17, 517],⟨areaIndex (0,3,5),true,(388747/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 35, 518],⟨areaIndex (1,3,5),true,(765593/1000000)⟩⟩, .regular ⟨.polynomial 64,[503, 10, 519],⟨areaIndex (1,5,8),false,(350061/500000)⟩⟩,
   .regular ⟨.polynomial 42,[540, 538, 23],⟨areaIndex (1,4,8),true,(33387/100000)⟩⟩, .regular ⟨.polynomial 72,[52, 539, 23],⟨areaIndex (1,5,8),true,(479689/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[2, 540, 24],⟨areaIndex (1,5,7),false,(14781/40000)⟩⟩, .regular ⟨.polynomial 58,[10, 47, 526],⟨areaIndex (2,3,4),true,(402057/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[23, 534, 29],⟨areaIndex (2,3,5),true,(373583/500000)⟩⟩, .regular ⟨.polynomial 44,[535, 13, 27],⟨areaIndex (2,5,8),true,(447923/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[536, 24, 49],⟨areaIndex (2,5,9),true,(416391/1000000)⟩⟩, .regular ⟨.polynomial 65,[530, 17, 521],⟨areaIndex (3,4,9),true,(71317/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(71317/250000)⟩, ⟨areaIndex (2,5,9),true,(416391/1000000)⟩, ⟨areaIndex (2,5,8),true,(447923/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(373583/500000)⟩, ⟨areaIndex (2,3,4),true,(402057/1000000)⟩, ⟨areaIndex (1,5,7),false,(14781/40000)⟩,
   ⟨areaIndex (1,5,8),true,(479689/1000000)⟩, ⟨areaIndex (1,4,8),true,(33387/100000)⟩, ⟨areaIndex (1,5,8),false,(350061/500000)⟩,
   ⟨areaIndex (1,3,5),true,(765593/1000000)⟩, ⟨areaIndex (0,3,5),true,(388747/1000000)⟩, ⟨areaIndex (0,1,3),true,(86713/200000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 66,[528, 18, 50],⟨areaIndex (3,5,9),true,(384851/1000000)⟩⟩, .regular ⟨.polynomial 4,[556, 65, 554, 13, 512],⟨areaIndex (1,2,3),true,(62097/500000)⟩⟩,
   .regular ⟨.polynomial 59,[6, 3, 543, 44, 472],⟨areaIndex (2,4,9),true,(223681/1000000)⟩⟩, .regular ⟨.polynomial 8,[1, 3, 15, 544, 38],⟨areaIndex (1,3,9),true,(6553/40000)⟩⟩,
   .regular ⟨.polynomial 47,[16, 36, 62, 535, 26],⟨areaIndex (1,3,8),true,(24661/125000)⟩⟩, .regular ⟨.polynomial 74,[40, 509, 546, 537, 8],⟨areaIndex (3,4,9),false,(662493/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 38, 33, 534, 29],⟨areaIndex (2,3,8),true,(33733/200000)⟩⟩, .regular ⟨.polynomial 67,[538, 28, 7, 39, 29],⟨areaIndex (3,8,9),true,(49891/500000)⟩⟩,
   .regular ⟨.polynomial 49,[579, 11, 18, 46, 520],⟨areaIndex (0,2,5),true,(1187/10000)⟩⟩, .regular ⟨.polynomial 77,[0, 537, 19, 11, 479],⟨areaIndex (0,5,8),true,(102077/500000)⟩⟩,
   .regular ⟨.polynomial 60,[15, 34, 68, 548, 43],⟨areaIndex (1,2,7),false,(279101/1000000)⟩⟩, .regular ⟨.polynomial 68,[69, 68, 559, 44, 33],⟨areaIndex (1,5,7),true,(19371/125000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(19371/125000)⟩, ⟨areaIndex (1,2,7),false,(279101/1000000)⟩, ⟨areaIndex (0,5,8),true,(102077/500000)⟩,
   ⟨areaIndex (0,2,5),true,(1187/10000)⟩, ⟨areaIndex (3,8,9),true,(49891/500000)⟩, ⟨areaIndex (2,3,8),true,(33733/200000)⟩,
   ⟨areaIndex (3,4,9),false,(662493/1000000)⟩, ⟨areaIndex (1,3,8),true,(24661/125000)⟩, ⟨areaIndex (1,3,9),true,(6553/40000)⟩,
   ⟨areaIndex (2,4,9),true,(223681/1000000)⟩, ⟨areaIndex (1,2,3),true,(62097/500000)⟩, ⟨areaIndex (3,5,9),true,(384851/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 63,[560, 44, 558, 46, 29],⟨areaIndex (1,3,7),true,(166109/1000000)⟩⟩, .regular ⟨.polynomial 50,[552, 46, 551, 47, 37],⟨areaIndex (4,5,7),true,(20073/100000)⟩⟩,
   .regular ⟨.polynomial 69,[23, 571, 13, 39, 10, 43, 524],⟨areaIndex (0,3,7),true,(18429/125000)⟩⟩, .regular ⟨.polynomial 62,[537, 569, 28, 563, 12, 561, 29],⟨areaIndex (1,7,9),true,(33899/250000)⟩⟩,
   .regular ⟨.polynomial 75,[19, 562, 49, 36, 554, 11, 24],⟨areaIndex (2,3,7),true,(54343/250000)⟩⟩, .regular ⟨.polynomial 51,[28, 540, 27, 24, 588, 548, 529],⟨areaIndex (0,4,8),true,(22567/125000)⟩⟩,
   .regular ⟨.polynomial 20,[21, 540, 19, 549, 559, 541, 522],⟨areaIndex (2,4,8),true,(143543/1000000)⟩⟩, .regular ⟨.polynomial 21,[28, 576, 29, 3, 590, 40, 540],⟨areaIndex (5,7,9),true,(178699/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[552, 33, 62, 12, 23, 542, 55],⟨areaIndex (5,8,9),true,(39577/200000)⟩⟩, .regular ⟨.polynomial 23,[46, 6, 8],⟨areaIndex (0,1,3),true,(441389/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[584, 4, 553],⟨areaIndex (0,3,4),true,(45817/125000)⟩⟩, .regular ⟨.polynomial 26,[585, 13, 551],⟨areaIndex (0,3,5),true,(195077/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(195077/500000)⟩, ⟨areaIndex (0,3,4),true,(45817/125000)⟩, ⟨areaIndex (0,1,3),true,(441389/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(39577/200000)⟩, ⟨areaIndex (5,7,9),true,(178699/1000000)⟩, ⟨areaIndex (2,4,8),true,(143543/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(22567/125000)⟩, ⟨areaIndex (2,3,7),true,(54343/250000)⟩, ⟨areaIndex (1,7,9),true,(33899/250000)⟩,
   ⟨areaIndex (0,3,7),true,(18429/125000)⟩, ⟨areaIndex (4,5,7),true,(20073/100000)⟩, ⟨areaIndex (1,3,7),true,(166109/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 78,[13, 11, 48],⟨areaIndex (1,2,3),false,(486341/1000000)⟩⟩, .regular ⟨.polynomial 53,[20, 31, 553],⟨areaIndex (1,3,5),true,(769977/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[538, 21, 554],⟨areaIndex (1,5,8),false,(699883/1000000)⟩⟩, .regular ⟨.polynomial 57,[15, 573, 57],⟨areaIndex (1,5,8),true,(97113/200000)⟩⟩,
   .regular ⟨.polynomial 28,[21, 9, 559],⟨areaIndex (2,3,4),true,(50651/125000)⟩⟩, .regular ⟨.polynomial 76,[12, 567, 62],⟨areaIndex (2,3,5),true,(751023/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[500, 13, 568],⟨areaIndex (3,5,7),false,(149157/250000)⟩⟩, .regular ⟨.polynomial 29,[570, 569, 17],⟨areaIndex (2,4,5),true,(38673/100000)⟩⟩,
   .regular ⟨.polynomial 30,[570, 58, 12],⟨areaIndex (2,5,9),true,(420807/1000000)⟩⟩, .regular ⟨.polynomial 71,[564, 25, 555],⟨areaIndex (3,4,9),true,(142891/500000)⟩⟩,
   .regular ⟨.polynomial 31,[562, 26, 13],⟨areaIndex (3,5,9),true,(390667/1000000)⟩⟩, .regular ⟨.polynomial 32,[33],⟨areaIndex (1,2,5),true,(62097/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(62097/500000)⟩, ⟨areaIndex (3,5,9),true,(390667/1000000)⟩, ⟨areaIndex (3,4,9),true,(142891/500000)⟩,
   ⟨areaIndex (2,5,9),true,(420807/1000000)⟩, ⟨areaIndex (2,4,5),true,(38673/100000)⟩, ⟨areaIndex (3,5,7),false,(149157/250000)⟩,
   ⟨areaIndex (2,3,5),true,(751023/1000000)⟩, ⟨areaIndex (2,3,4),true,(50651/125000)⟩, ⟨areaIndex (1,5,8),true,(97113/200000)⟩,
   ⟨areaIndex (1,5,8),false,(699883/1000000)⟩, ⟨areaIndex (1,3,5),true,(769977/1000000)⟩, ⟨areaIndex (1,2,3),false,(486341/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 33,[6],⟨areaIndex (3,4,5),false,(248977/1000000)⟩⟩, .regular ⟨.polynomial 34,[8],⟨areaIndex (2,4,5),false,(74349/125000)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,4),false,(61327/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[557, 23, 596, 64, 16, 51, 5],⟨areaIndex (3,4,7),true,(368001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[558, 24, 597, 65, 16, 14, 5],⟨areaIndex (3,5,7),true,(56001/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[559, 25, 598, 66, 603, 36, 33],⟨areaIndex (3,7,8),true,(110273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[560, 26, 599, 67, 24, 49, 564],⟨areaIndex (4,7,8),true,(5961/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[561, 27, 600, 68, 33, 15, 22],⟨areaIndex (5,7,8),true,(60753/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[17, 0, 590, 32, 597, 11, 57],⟨areaIndex (2,7,9),true,(151397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[515, 4, 583, 28, 619, 23, 616],⟨areaIndex (0,1,7),true,(64361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[516, 5, 584, 29, 516],⟨areaIndex (2,3,7),false,(45749/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[517, 575, 49, 40, 38, 23],⟨areaIndex (0,5,8),true,(204849/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(204849/1000000)⟩, ⟨areaIndex (2,3,7),false,(45749/125000)⟩, ⟨areaIndex (0,1,7),true,(64361/500000)⟩,
   ⟨areaIndex (2,7,9),true,(151397/1000000)⟩, ⟨areaIndex (5,7,8),true,(60753/250000)⟩, ⟨areaIndex (4,7,8),true,(5961/40000)⟩,
   ⟨areaIndex (3,7,8),true,(110273/1000000)⟩, ⟨areaIndex (3,5,7),true,(56001/125000)⟩, ⟨areaIndex (3,4,7),true,(368001/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(61327/100000)⟩, ⟨areaIndex (2,4,5),false,(74349/125000)⟩, ⟨areaIndex (3,4,5),false,(248977/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 34, 586, 587, 9, 11],⟨areaIndex (3,4,7),false,(230211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 35, 587, 588, 590, 15, 14],⟨areaIndex (3,7,9),true,(33937/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[1, 7, 8, 581, 48, 605, 604],⟨areaIndex (1,2,8),true,(36911/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 8, 9, 582, 63, 38],⟨areaIndex (1,3,8),true,(203319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,9, true⟩,[3, 9, 10, 583, 18, 2],⟨areaIndex (3,8,9),true,(321/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[4, 10, 11, 584, 4],⟨areaIndex (4,7,8),false,(257149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[48, 576, 1, 585, 37, 593, 9],⟨areaIndex (2,7,8),true,(1854/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[24, 11, 13, 583, 25, 38],⟨areaIndex (2,3,8),true,(43173/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[25, 12, 14, 584, 17, 24, 595],⟨areaIndex (2,4,8),false,(318353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[26, 13, 15, 585, 598, 24, 12],⟨areaIndex (2,8,9),true,(16269/100000)⟩⟩,
   .regular ⟨.polynomial 35,[604, 16],⟨areaIndex (1,3,4),true,(710123/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 44, 46],⟨areaIndex (0,1,3),true,(442263/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(442263/1000000)⟩, ⟨areaIndex (1,3,4),true,(710123/1000000)⟩, ⟨areaIndex (2,8,9),true,(16269/100000)⟩,
   ⟨areaIndex (2,4,8),false,(318353/1000000)⟩, ⟨areaIndex (2,3,8),true,(43173/250000)⟩, ⟨areaIndex (2,7,8),true,(1854/15625)⟩,
   ⟨areaIndex (4,7,8),false,(257149/1000000)⟩, ⟨areaIndex (3,8,9),true,(321/3125)⟩, ⟨areaIndex (1,3,8),true,(203319/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(36911/250000)⟩, ⟨areaIndex (3,7,9),true,(33937/200000)⟩, ⟨areaIndex (3,4,7),false,(230211/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 41,[622, 12, 588],⟨areaIndex (0,3,5),true,(390849/1000000)⟩⟩, .regular ⟨.polynomial 64,[573, 9, 589],⟨areaIndex (1,5,8),false,(173463/250000)⟩⟩,
   .regular ⟨.polynomial 42,[610, 608, 19],⟨areaIndex (1,4,8),true,(13401/40000)⟩⟩, .regular ⟨.polynomial 72,[51, 609, 19],⟨areaIndex (1,5,8),true,(24549/50000)⟩⟩,
   .regular ⟨.polynomial 58,[8, 45, 595],⟨areaIndex (2,3,4),true,(81847/200000)⟩⟩, .regular ⟨.polynomial 73,[48, 603, 24],⟨areaIndex (2,3,5),true,(37919/50000)⟩⟩,
   .regular ⟨.polynomial 44,[604, 11, 22],⟨areaIndex (2,5,8),true,(113667/250000)⟩⟩, .regular ⟨.polynomial 45,[605, 22, 47],⟨areaIndex (2,5,9),true,(52887/125000)⟩⟩,
   .regular ⟨.polynomial 65,[599, 15, 590],⟨areaIndex (3,4,9),true,(3609/12500)⟩⟩, .regular ⟨.polynomial 59,[4, 1, 610, 37, 539],⟨areaIndex (2,4,9),true,(230553/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[11, 4, 45, 33, 582],⟨areaIndex (2,3,4),true,(421599/1000000)⟩⟩, .regular ⟨.polynomial 47,[12, 29, 58, 602, 22],⟨areaIndex (1,3,8),true,(203629/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(203629/1000000)⟩, ⟨areaIndex (2,3,4),true,(421599/1000000)⟩, ⟨areaIndex (2,4,9),true,(230553/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(3609/12500)⟩, ⟨areaIndex (2,5,9),true,(52887/125000)⟩, ⟨areaIndex (2,5,8),true,(113667/250000)⟩,
   ⟨areaIndex (2,3,5),true,(37919/50000)⟩, ⟨areaIndex (2,3,4),true,(81847/200000)⟩, ⟨areaIndex (1,5,8),true,(24549/50000)⟩,
   ⟨areaIndex (1,4,8),true,(13401/40000)⟩, ⟨areaIndex (1,5,8),false,(173463/250000)⟩, ⟨areaIndex (0,3,5),true,(390849/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 67,[603, 22, 3, 30, 23],⟨areaIndex (3,8,9),true,(1616/15625)⟩⟩, .regular ⟨.polynomial 49,[644, 7, 12, 37, 585],⟨areaIndex (0,2,5),true,(30063/250000)⟩⟩,
   .regular ⟨.polynomial 77,[0, 602, 13, 7, 544],⟨areaIndex (0,5,8),true,(208257/1000000)⟩⟩, .regular ⟨.polynomial 68,[62, 61, 623, 34, 26],⟨areaIndex (1,5,7),true,(16291/100000)⟩⟩,
   .regular ⟨.polynomial 63,[624, 34, 622, 36, 22],⟨areaIndex (1,3,7),true,(172971/1000000)⟩⟩, .regular ⟨.polynomial 50,[616, 36, 615, 37, 30],⟨areaIndex (4,5,7),true,(207351/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[600, 632, 20, 626, 8, 624, 21],⟨areaIndex (1,7,9),true,(28409/200000)⟩⟩, .regular ⟨.polynomial 75,[13, 625, 38, 28, 617, 7, 17],⟨areaIndex (2,3,7),true,(224273/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[20, 603, 19, 17, 651, 611, 592],⟨areaIndex (0,4,8),true,(182517/1000000)⟩⟩, .regular ⟨.polynomial 22,[613, 23, 49, 8, 15, 603, 42],⟨areaIndex (5,8,9),true,(6403/31250)⟩⟩,
   .regular ⟨.polynomial 80,[36, 639, 3],⟨areaIndex (0,1,9),true,(363767/1000000)⟩⟩, .regular ⟨.polynomial 26,[645, 8, 611],⟨areaIndex (0,3,5),true,(394257/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(394257/1000000)⟩, ⟨areaIndex (0,1,9),true,(363767/1000000)⟩, ⟨areaIndex (5,8,9),true,(6403/31250)⟩,
   ⟨areaIndex (0,4,8),true,(182517/1000000)⟩, ⟨areaIndex (2,3,7),true,(224273/1000000)⟩, ⟨areaIndex (1,7,9),true,(28409/200000)⟩,
   ⟨areaIndex (4,5,7),true,(207351/1000000)⟩, ⟨areaIndex (1,3,7),true,(172971/1000000)⟩, ⟨areaIndex (1,5,7),true,(16291/100000)⟩,
   ⟨areaIndex (0,5,8),true,(208257/1000000)⟩, ⟨areaIndex (0,2,5),true,(30063/250000)⟩, ⟨areaIndex (3,8,9),true,(1616/15625)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 53,[12, 20, 612],⟨areaIndex (1,3,5),true,(787609/1000000)⟩⟩, .regular ⟨.polynomial 57,[9, 631, 41],⟨areaIndex (1,5,8),true,(249461/500000)⟩⟩,
   .regular ⟨.polynomial 76,[6, 624, 45],⟨areaIndex (2,3,5),true,(765281/1000000)⟩⟩, .regular ⟨.polynomial 29,[626, 625, 9],⟨areaIndex (2,4,5),true,(393351/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[616, 15, 6],⟨areaIndex (3,5,9),true,(10033/25000)⟩⟩, .regular ⟨.polynomial 33,[2],⟨areaIndex (3,4,5),false,(234719/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[19],⟨areaIndex (2,4,5),false,(578401/1000000)⟩⟩, .regular ⟨.polynomial 34,[3],⟨areaIndex (2,3,4),false,(606649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[610, 13, 649, 46, 654, 20, 19],⟨areaIndex (3,7,8),true,(112013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[611, 14, 650, 47, 12, 30, 615],⟨areaIndex (4,7,8),true,(150583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[3, 16, 632, 633, 2, 4],⟨areaIndex (3,4,7),false,(224653/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[0, 1, 2, 626, 36, 18],⟨areaIndex (1,3,8),true,(212837/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(212837/1000000)⟩, ⟨areaIndex (3,4,7),false,(224653/500000)⟩, ⟨areaIndex (4,7,8),true,(150583/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(112013/1000000)⟩, ⟨areaIndex (2,3,4),false,(606649/1000000)⟩, ⟨areaIndex (2,4,5),false,(578401/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(234719/1000000)⟩, ⟨areaIndex (3,5,9),true,(10033/25000)⟩, ⟨areaIndex (2,4,5),true,(393351/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(765281/1000000)⟩, ⟨areaIndex (1,5,8),true,(249461/500000)⟩, ⟨areaIndex (1,3,5),true,(787609/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(363767/1000000)⟩, ⟨areaIndex (0,3,5),true,(394257/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(710123/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(787609/1000000)⟩, ⟨areaIndex (1,3,8),true,(212837/1000000)⟩, ⟨areaIndex (1,5,8),true,(249461/500000)⟩,
   ⟨areaIndex (2,3,7),true,(224273/1000000)⟩, ⟨areaIndex (2,4,5),true,(393351/1000000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(10033/25000)⟩]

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
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hsub : exported.all (state49.contains) = true := by decide +kernel
  intro e he
  exact hb50 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmppmmStage1
