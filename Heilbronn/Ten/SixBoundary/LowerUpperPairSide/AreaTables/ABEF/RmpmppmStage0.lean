module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((189609/1000000),(610309/1000000)), ((114759/1000000),(285257/1000000)), ((93/250),(22041/25000)), ((6566/15625),(907/1000)), ((114759/1000000),(285257/1000000)), ((25069/40000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((151851/500000),(347999/500000)), ((6819/31250),(627027/1000000)), ((461031/1000000),(907/1000)), ((194459/500000),(858571/1000000)), ((584209/1000000),(1)), ((60633/500000),(119149/157000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (4,8,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(824402563/1000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(35729857/39250000)⟩,
   ⟨areaIndex (2,4,9),false,(129246007909/157000000000)⟩, ⟨areaIndex (2,3,9),false,(61680119/125000000)⟩, ⟨areaIndex (2,3,4),false,(861317587/1000000000)⟩,
   ⟨areaIndex (1,4,9),false,(885241/1000000)⟩, ⟨areaIndex (1,4,5),false,(285257/1000000)⟩, ⟨areaIndex (1,3,5),false,(989327413/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(885241/1000000)⟩, ⟨areaIndex (0,3,9),false,(392867/500000)⟩, ⟨areaIndex (0,3,5),false,(810391/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(156785170643/200000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,9),false,(102473697730159/157000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(231169705487/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(285257/1000000)⟩, ⟨areaIndex (0,1,3),false,(694942184587/1000000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(114759/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(114759/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(714743/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(108841158087/1000000000000)⟩, ⟨areaIndex (0,4,7),true,(28395252389/250000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(305057815413/1000000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(215003502531/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(114759/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (824402563/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (129246007909/157000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (61680119/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (861317587/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (885241/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (285257/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989327413/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (885241/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (392867/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (810391/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (156785170643/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (102473697730159/157000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (231169705487/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (285257/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (694942184587/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (114759/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (114759/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (714743/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (108841158087/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (28395252389/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (305057815413/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (215003502531/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (114759/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 3 1 4 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 7 2 3 4 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 8 2 3 4 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 3 4 5 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 1 3 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 7 1 3 4 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 8 1 2 3 4

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 9 0 1 3 4

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 9 0 1 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,1,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,5,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,1,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,1,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,2,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,2,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,5,8) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,3,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,4,8) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,5,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 0 3 1 5 7 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 1 3 4 5 8 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 1 7 2 5 8 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 4 0 3 7 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 7 0 1 3 4

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 3 5 0 2 4 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 3 5 0 2 4 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 3 5 1 2 4 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 8 9 2 3 4 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,2,7,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,5,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def terms54 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation55 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 7 1 3 4 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 4 8 0 2 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,1,3,4)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (2,5,7,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (0,1,3,5)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (1,3,5) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,3,5,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,4,7,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (0,2,9) 7

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (2,4,9) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 0 8 1 3 4 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 3 5 0 2 4 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,1,7,9)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (0,2,4,7)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (2,4,7,8)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (2,5,7,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 51, 24],⟨areaIndex (0,5,8),false,(624391/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 41, 27],⟨areaIndex (1,4,8),false,(699241/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 35, 28],⟨areaIndex (2,4,8),false,(337659/500000)⟩⟩, .regular ⟨.polynomial 3,[64, 51, 62, 53, 19],⟨areaIndex (0,5,8),true,(31611/250000)⟩⟩,
   .regular ⟨.polynomial 4,[68, 46, 66, 50, 21],⟨areaIndex (1,2,4),true,(111007/1000000)⟩⟩, .regular ⟨.polynomial 5,[69, 46, 66, 51, 22],⟨areaIndex (1,2,5),true,(105319/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 32, 57, 48, 18],⟨areaIndex (1,3,8),true,(117891/1000000)⟩⟩, .regular ⟨.polynomial 7,[65, 33, 58, 42, 19],⟨areaIndex (2,3,8),true,(11543/100000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 33, 50, 40, 13],⟨areaIndex (1,3,9),true,(53649/500000)⟩⟩, .regular ⟨.polynomial 9,[71, 29, 59, 47, 16],⟨areaIndex (0,4,8),true,(64187/500000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 37, 52, 40, 15],⟨areaIndex (1,4,7),true,(113131/1000000)⟩⟩, .regular ⟨.polynomial 11,[0, 62, 48, 65, 49, 63, 28],⟨areaIndex (4,7,8),true,(933/10000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(933/10000)⟩, ⟨areaIndex (1,4,7),true,(113131/1000000)⟩, ⟨areaIndex (0,4,8),true,(64187/500000)⟩,
   ⟨areaIndex (1,3,9),true,(53649/500000)⟩, ⟨areaIndex (2,3,8),true,(11543/100000)⟩, ⟨areaIndex (1,3,8),true,(117891/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(105319/1000000)⟩, ⟨areaIndex (1,2,4),true,(111007/1000000)⟩, ⟨areaIndex (0,5,8),true,(31611/250000)⟩,
   ⟨areaIndex (2,4,8),false,(337659/500000)⟩, ⟨areaIndex (1,4,8),false,(699241/1000000)⟩, ⟨areaIndex (0,5,8),false,(624391/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 59, 37, 68, 44, 61, 15],⟨areaIndex (0,3,7),true,(122751/1000000)⟩⟩, .regular ⟨.polynomial 13,[48, 50, 40, 57, 43, 6, 11],⟨areaIndex (2,3,7),true,(145089/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[34, 46, 32, 48, 33, 6, 19],⟨areaIndex (5,8,9),true,(97439/1000000)⟩⟩, .regular ⟨.polynomial 15,[38, 10, 52, 50, 8, 45, 12],⟨areaIndex (1,3,7),true,(63547/500000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 61, 55, 2, 57, 46, 25],⟨areaIndex (2,5,7),true,(101487/1000000)⟩⟩, .regular ⟨.polynomial 17,[63, 5, 52, 54, 12, 40, 26],⟨areaIndex (2,7,8),true,(23593/250000)⟩⟩,
   .regular ⟨.polynomial 18,[60, 65, 72, 54, 80, 40, 35],⟨areaIndex (4,7,9),true,(151831/1000000)⟩⟩, .regular ⟨.polynomial 19,[60, 66, 72, 55, 80, 41, 36],⟨areaIndex (5,7,9),true,(2229/15625)⟩⟩,
   .regular ⟨.polynomial 20,[80, 7, 4],⟨areaIndex (0,1,3),true,(68569/200000)⟩⟩, .regular ⟨.polynomial 21,[77, 8, 7],⟨areaIndex (0,2,3),true,(9021/25000)⟩⟩,
   .regular ⟨.polynomial 22,[73, 12, 48],⟨areaIndex (0,3,4),true,(157187/500000)⟩⟩, .regular ⟨.polynomial 23,[74, 19, 47],⟨areaIndex (0,3,5),true,(78111/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(78111/250000)⟩, ⟨areaIndex (0,3,4),true,(157187/500000)⟩, ⟨areaIndex (0,2,3),true,(9021/25000)⟩,
   ⟨areaIndex (0,1,3),true,(68569/200000)⟩, ⟨areaIndex (5,7,9),true,(2229/15625)⟩, ⟨areaIndex (4,7,9),true,(151831/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(23593/250000)⟩, ⟨areaIndex (2,5,7),true,(101487/1000000)⟩, ⟨areaIndex (1,3,7),true,(63547/500000)⟩,
   ⟨areaIndex (5,8,9),true,(97439/1000000)⟩, ⟨areaIndex (2,3,7),true,(145089/1000000)⟩, ⟨areaIndex (0,3,7),true,(122751/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[13, 61, 12],⟨areaIndex (1,4,8),true,(299431/1000000)⟩⟩, .regular ⟨.polynomial 25,[55, 54, 6],⟨areaIndex (2,4,9),true,(337831/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[50, 47, 11],⟨areaIndex (3,5,9),true,(283439/1000000)⟩⟩, .regular ⟨.polynomial 27,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[45, 12, 15, 88, 78, 67, 56],⟨areaIndex (4,5,7),true,(96843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[43, 65, 76, 89, 6, 71, 54],⟨areaIndex (3,4,7),true,(346127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[44, 66, 77, 90, 6, 71, 3],⟨areaIndex (3,5,7),true,(34607/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[45, 67, 78, 91, 82, 24, 52],⟨areaIndex (3,7,8),true,(48273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[46, 68, 79, 92, 22, 7, 50],⟨areaIndex (4,7,8),true,(127453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[45, 59, 23, 84, 12, 75],⟨areaIndex (1,3,8),true,(25093/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[46, 60, 24, 85, 12, 69],⟨areaIndex (2,3,8),true,(125139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[47, 61, 25, 86, 90, 67, 9],⟨areaIndex (2,8,9),true,(144111/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(144111/1000000)⟩, ⟨areaIndex (2,3,8),true,(125139/1000000)⟩, ⟨areaIndex (1,3,8),true,(25093/200000)⟩,
   ⟨areaIndex (4,7,8),true,(127453/1000000)⟩, ⟨areaIndex (3,7,8),true,(48273/500000)⟩, ⟨areaIndex (3,5,7),true,(34607/100000)⟩,
   ⟨areaIndex (3,4,7),true,(346127/1000000)⟩, ⟨areaIndex (4,5,7),true,(96843/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (3,5,9),true,(283439/1000000)⟩, ⟨areaIndex (2,4,9),true,(337831/1000000)⟩, ⟨areaIndex (1,4,8),true,(299431/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[47, 60, 32, 87, 53, 51],⟨areaIndex (0,1,8),false,(561969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[48, 61, 33, 88, 49, 87],⟨areaIndex (0,4,8),false,(37083/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[49, 62, 34, 89, 100, 47, 77],⟨areaIndex (1,4,8),false,(655723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[50, 63, 35, 90, 100, 47],⟨areaIndex (1,5,8),false,(375793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[49, 10, 29, 24, 49],⟨areaIndex (1,4,7),false,(20601/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[50, 67, 16, 7, 102, 17, 91],⟨areaIndex (0,5,8),true,(83613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[3, 9, 79, 31, 58, 4],⟨areaIndex (0,4,7),false,(224649/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[4, 10, 80, 32, 89, 78, 8],⟨areaIndex (2,3,7),true,(183783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[5, 11, 81, 33, 87, 18, 8],⟨areaIndex (2,7,9),true,(68271/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[6, 12, 82, 34, 36, 70, 66],⟨areaIndex (3,7,9),true,(122159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[51, 16, 76, 2, 110, 25, 108],⟨areaIndex (0,1,7),true,(124619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,4, true⟩,[52, 17, 77, 3, 104, 24],⟨areaIndex (0,4,7),true,(24069/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(24069/200000)⟩, ⟨areaIndex (0,1,7),true,(124619/1000000)⟩, ⟨areaIndex (3,7,9),true,(122159/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(68271/500000)⟩, ⟨areaIndex (2,3,7),true,(183783/1000000)⟩, ⟨areaIndex (0,4,7),false,(224649/500000)⟩,
   ⟨areaIndex (0,5,8),true,(83613/500000)⟩, ⟨areaIndex (1,4,7),false,(20601/50000)⟩, ⟨areaIndex (1,5,8),false,(375793/500000)⟩,
   ⟨areaIndex (1,4,8),false,(655723/1000000)⟩, ⟨areaIndex (0,4,8),false,(37083/62500)⟩, ⟨areaIndex (0,1,8),false,(561969/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,4, true⟩,[53, 18, 78, 4, 43, 90],⟨areaIndex (1,4,7),true,(60891/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[54, 19, 79, 5, 43, 90, 88],⟨areaIndex (1,5,7),true,(34179/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[55, 20, 80, 6, 55],⟨areaIndex (2,4,7),false,(20713/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[56, 21, 81, 7, 56],⟨areaIndex (3,4,7),false,(116907/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[57, 22, 82, 8, 24, 80],⟨areaIndex (3,5,7),false,(297847/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 20, 21, 79, 95, 37],⟨areaIndex (1,3,8),true,(4321/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[2, 21, 22, 80, 89, 10],⟨areaIndex (2,3,8),true,(71933/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[56, 73, 76, 81, 42, 7, 102],⟨areaIndex (0,7,8),true,(100651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[57, 74, 77, 82, 25, 27, 36],⟨areaIndex (5,7,8),true,(6819/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[4, 0, 25, 81, 69, 107, 14],⟨areaIndex (0,4,8),false,(294779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[5, 1, 26, 82, 67, 97, 17],⟨areaIndex (1,4,8),false,(649289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[6, 2, 27, 83, 64, 90, 8],⟨areaIndex (2,4,8),false,(620393/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(620393/1000000)⟩, ⟨areaIndex (1,4,8),false,(649289/1000000)⟩, ⟨areaIndex (0,4,8),false,(294779/500000)⟩,
   ⟨areaIndex (5,7,8),true,(6819/50000)⟩, ⟨areaIndex (0,7,8),true,(100651/1000000)⟩, ⟨areaIndex (2,3,8),true,(71933/500000)⟩,
   ⟨areaIndex (1,3,8),true,(4321/31250)⟩, ⟨areaIndex (3,5,7),false,(297847/500000)⟩, ⟨areaIndex (3,4,7),false,(116907/200000)⟩,
   ⟨areaIndex (2,4,7),false,(20713/62500)⟩, ⟨areaIndex (1,5,7),true,(34179/200000)⟩, ⟨areaIndex (1,4,7),true,(60891/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 28,[97, 28],⟨areaIndex (1,3,5),true,(174099/250000)⟩⟩, .regular ⟨.polynomial 29,[43, 29],⟨areaIndex (2,3,4),true,(87221/125000)⟩⟩,
   .regular ⟨.polynomial 30,[44, 30],⟨areaIndex (2,3,5),true,(87221/125000)⟩⟩, .regular ⟨.polynomial 31,[16, 50, 47],⟨areaIndex (0,1,3),true,(5851/15625)⟩⟩,
   .regular ⟨.polynomial 32,[17, 8, 101],⟨areaIndex (0,1,8),true,(31827/100000)⟩⟩, .regular ⟨.polynomial 33,[121, 52, 21],⟨areaIndex (0,2,3),true,(199767/500000)⟩⟩,
   .regular ⟨.polynomial 34,[122, 10, 48],⟨areaIndex (0,2,8),true,(288023/1000000)⟩⟩, .regular ⟨.polynomial 0,[118, 25, 91],⟨areaIndex (0,3,5),true,(176613/500000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 105, 11],⟨areaIndex (1,5,8),true,(16011/40000)⟩⟩, .regular ⟨.polynomial 36,[41, 14, 93],⟨areaIndex (2,5,8),false,(335067/500000)⟩⟩,
   .regular ⟨.polynomial 37,[100, 52, 37],⟨areaIndex (2,4,8),true,(12593/40000)⟩⟩, .regular ⟨.polynomial 38,[54, 26, 51],⟨areaIndex (2,5,9),true,(76137/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(76137/200000)⟩, ⟨areaIndex (2,4,8),true,(12593/40000)⟩, ⟨areaIndex (2,5,8),false,(335067/500000)⟩,
   ⟨areaIndex (1,5,8),true,(16011/40000)⟩, ⟨areaIndex (0,3,5),true,(176613/500000)⟩, ⟨areaIndex (0,2,8),true,(288023/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(199767/500000)⟩, ⟨areaIndex (0,1,8),true,(31827/100000)⟩, ⟨areaIndex (0,1,3),true,(5851/15625)⟩,
   ⟨areaIndex (2,3,5),true,(87221/125000)⟩, ⟨areaIndex (2,3,4),true,(87221/125000)⟩, ⟨areaIndex (1,3,5),true,(174099/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 5,[136, 11, 133, 118, 89],⟨areaIndex (1,2,5),true,(2641/25000)⟩⟩, .regular ⟨.polynomial 39,[115, 110, 19, 24, 14],⟨areaIndex (1,3,7),true,(128309/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 99, 51, 106, 79],⟨areaIndex (0,3,9),true,(81681/500000)⟩⟩, .regular ⟨.polynomial 41,[117, 43, 1, 101, 23],⟨areaIndex (1,3,8),true,(69233/500000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 44, 32, 102, 24],⟨areaIndex (2,3,8),true,(18061/125000)⟩⟩, .regular ⟨.polynomial 43,[27, 128, 114, 9, 8, 64, 94],⟨areaIndex (5,7,8),true,(70421/500000)⟩⟩,
   .regular ⟨.polynomial 44,[98, 69, 96, 17, 97, 2, 87],⟨areaIndex (5,8,9),true,(98979/1000000)⟩⟩, .regular ⟨.polynomial 45,[0, 124, 43, 29, 7, 116, 9],⟨areaIndex (1,7,9),true,(103317/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[34, 137, 127, 18, 5, 110, 83],⟨areaIndex (0,3,7),true,(64593/500000)⟩⟩, .regular ⟨.polynomial 15,[49, 76, 118, 19, 5, 111, 21],⟨areaIndex (1,3,7),true,(14263/100000)⟩⟩,
   .regular ⟨.polynomial 47,[18, 112, 59, 127, 144, 38, 91],⟨areaIndex (0,2,7),true,(96191/1000000)⟩⟩, .regular ⟨.polynomial 16,[111, 128, 122, 39, 22, 113, 92],⟨areaIndex (2,5,7),true,(21351/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(21351/200000)⟩, ⟨areaIndex (0,2,7),true,(96191/1000000)⟩, ⟨areaIndex (1,3,7),true,(14263/100000)⟩,
   ⟨areaIndex (0,3,7),true,(64593/500000)⟩, ⟨areaIndex (1,7,9),true,(103317/1000000)⟩, ⟨areaIndex (5,8,9),true,(98979/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(70421/500000)⟩, ⟨areaIndex (2,3,8),true,(18061/125000)⟩, ⟨areaIndex (1,3,8),true,(69233/500000)⟩,
   ⟨areaIndex (0,3,9),true,(81681/500000)⟩, ⟨areaIndex (1,3,7),true,(128309/1000000)⟩, ⟨areaIndex (1,2,5),true,(2641/25000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 48,[141, 53, 114, 16, 1, 112, 56],⟨areaIndex (0,4,7),true,(32029/250000)⟩⟩, .regular ⟨.polynomial 49,[142, 109, 14, 17, 18, 113, 57],⟨areaIndex (0,4,8),true,(34837/200000)⟩⟩,
   .regular ⟨.polynomial 50,[81, 55, 116, 25, 131, 114, 58],⟨areaIndex (1,4,7),true,(3853/31250)⟩⟩, .regular ⟨.polynomial 17,[133, 54, 25, 124, 82, 55, 96],⟨areaIndex (2,7,8),true,(98801/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[130, 135, 65, 8, 150, 42, 105],⟨areaIndex (4,7,9),true,(508/3125)⟩⟩, .regular ⟨.polynomial 19,[28, 136, 21, 9, 150, 43, 106],⟨areaIndex (5,7,9),true,(20257/125000)⟩⟩,
   .regular ⟨.polynomial 51,[118, 54, 121, 111, 27, 108, 95],⟨areaIndex (5,8,9),true,(25823/250000)⟩⟩, .regular ⟨.polynomial 20,[44, 10, 9],⟨areaIndex (0,1,3),true,(79287/200000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 139, 47],⟨areaIndex (0,2,9),true,(325733/1000000)⟩⟩, .regular ⟨.polynomial 22,[144, 7, 119],⟨areaIndex (0,3,4),true,(72037/200000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 131, 61],⟨areaIndex (1,4,8),true,(343749/1000000)⟩⟩, .regular ⟨.polynomial 53,[45, 132, 17],⟨areaIndex (1,5,8),true,(404737/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(404737/1000000)⟩, ⟨areaIndex (1,4,8),true,(343749/1000000)⟩, ⟨areaIndex (0,3,4),true,(72037/200000)⟩,
   ⟨areaIndex (0,2,9),true,(325733/1000000)⟩, ⟨areaIndex (0,1,3),true,(79287/200000)⟩, ⟨areaIndex (5,8,9),true,(25823/250000)⟩,
   ⟨areaIndex (5,7,9),true,(20257/125000)⟩, ⟨areaIndex (4,7,9),true,(508/3125)⟩, ⟨areaIndex (2,7,8),true,(98801/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(3853/31250)⟩, ⟨areaIndex (0,4,8),true,(34837/200000)⟩, ⟨areaIndex (0,4,7),true,(32029/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[126, 51, 7],⟨areaIndex (2,4,9),true,(196051/500000)⟩⟩, .regular ⟨.polynomial 26,[121, 118, 6],⟨areaIndex (3,5,9),true,(72323/250000)⟩⟩,
   .support 54 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [33, 39] ⟨areaIndex (0,1,4),true,(58133/500000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,4, false⟩,[62, 136, 43, 52, 115, 41],⟨areaIndex (0,4,7),false,(437491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[63, 137, 44, 53, 115, 99],⟨areaIndex (0,5,7),false,(225317/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[64, 138, 45, 54, 162, 61],⟨areaIndex (1,5,7),false,(119301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[65, 139, 46, 55, 9, 145, 66],⟨areaIndex (2,7,9),true,(2232/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[117, 23, 150, 56, 9, 145, 128],⟨areaIndex (3,4,7),true,(353937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[118, 24, 151, 57, 36, 43, 6],⟨areaIndex (3,5,7),true,(178709/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[119, 25, 152, 58, 19, 10, 123],⟨areaIndex (4,7,8),true,(70789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[120, 26, 153, 59, 64, 10, 15],⟨areaIndex (5,7,8),true,(156363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[120, 4, 154, 24, 158, 30, 128],⟨areaIndex (3,7,8),true,(99899/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(99899/1000000)⟩, ⟨areaIndex (5,7,8),true,(156363/1000000)⟩, ⟨areaIndex (4,7,8),true,(70789/500000)⟩,
   ⟨areaIndex (3,5,7),true,(178709/500000)⟩, ⟨areaIndex (3,4,7),true,(353937/1000000)⟩, ⟨areaIndex (2,7,9),true,(2232/15625)⟩,
   ⟨areaIndex (1,5,7),false,(119301/250000)⟩, ⟨areaIndex (0,5,7),false,(225317/500000)⟩, ⟨areaIndex (0,4,7),false,(437491/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(58133/500000)⟩, ⟨areaIndex (3,5,9),true,(72323/250000)⟩, ⟨areaIndex (2,4,9),true,(196051/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[120, 134, 22, 159, 15, 140, 11],⟨areaIndex (2,8,9),true,(156093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[118, 5, 22, 27, 118],⟨areaIndex (1,4,7),false,(194337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[119, 136, 15, 34, 127, 126],⟨areaIndex (0,1,8),false,(557853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[120, 137, 16, 35, 172, 43, 161],⟨areaIndex (0,5,8),true,(3032/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[53, 6, 149, 25, 158, 50, 35],⟨areaIndex (2,3,7),true,(947/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[54, 7, 150, 26, 156, 16, 4],⟨areaIndex (2,7,9),true,(73911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[55, 8, 151, 27, 105, 139, 135],⟨areaIndex (3,7,9),true,(122759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[120, 11, 145, 2, 179, 23, 16],⟨areaIndex (0,1,7),true,(130879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[121, 12, 146, 3, 43, 55, 155],⟨areaIndex (1,5,7),true,(171431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[122, 13, 147, 4, 122],⟨areaIndex (2,4,7),false,(317981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[123, 14, 148, 5, 123],⟨areaIndex (3,4,7),false,(289459/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[124, 15, 149, 6, 91, 147],⟨areaIndex (3,5,7),false,(147293/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(147293/250000)⟩, ⟨areaIndex (3,4,7),false,(289459/500000)⟩, ⟨areaIndex (2,4,7),false,(317981/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(171431/1000000)⟩, ⟨areaIndex (0,1,7),true,(130879/1000000)⟩, ⟨areaIndex (3,7,9),true,(122759/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(73911/500000)⟩, ⟨areaIndex (2,3,7),true,(947/5000)⟩, ⟨areaIndex (0,5,8),true,(3032/15625)⟩,
   ⟨areaIndex (0,1,8),false,(557853/1000000)⟩, ⟨areaIndex (1,4,7),false,(194337/500000)⟩, ⟨areaIndex (2,8,9),true,(156093/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[1, 14, 12, 146, 162, 38],⟨areaIndex (1,3,8),true,(146249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[2, 15, 13, 147, 59, 8],⟨areaIndex (2,3,8),true,(75417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[123, 140, 143, 148, 41, 37, 169],⟨areaIndex (0,7,8),true,(51277/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[3, 16, 15, 147, 135, 173, 23],⟨areaIndex (0,4,8),false,(72569/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[4, 17, 16, 148, 135, 23],⟨areaIndex (0,5,8),false,(154049/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[5, 18, 17, 149, 134, 164, 15],⟨areaIndex (1,4,8),false,(637301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[6, 19, 18, 150, 134, 24],⟨areaIndex (1,5,8),false,(740741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[7, 20, 19, 151, 132, 158, 9],⟨areaIndex (2,4,8),false,(610051/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[165, 20],⟨areaIndex (1,3,5),true,(699749/1000000)⟩⟩, .regular ⟨.polynomial 29,[41, 21],⟨areaIndex (2,3,4),true,(14111/20000)⟩⟩,
   .regular ⟨.polynomial 30,[42, 22],⟨areaIndex (2,3,5),true,(14111/20000)⟩⟩, .regular ⟨.polynomial 31,[15, 50, 49],⟨areaIndex (0,1,3),true,(80539/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(80539/200000)⟩, ⟨areaIndex (2,3,5),true,(14111/20000)⟩, ⟨areaIndex (2,3,4),true,(14111/20000)⟩,
   ⟨areaIndex (1,3,5),true,(699749/1000000)⟩, ⟨areaIndex (2,4,8),false,(610051/1000000)⟩, ⟨areaIndex (1,5,8),false,(740741/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(637301/1000000)⟩, ⟨areaIndex (0,5,8),false,(154049/250000)⟩, ⟨areaIndex (0,4,8),false,(72569/125000)⟩,
   ⟨areaIndex (0,7,8),true,(51277/500000)⟩, ⟨areaIndex (2,3,8),true,(75417/500000)⟩, ⟨areaIndex (1,3,8),true,(146249/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 32,[16, 9, 169],⟨areaIndex (0,1,8),true,(326433/1000000)⟩⟩, .regular ⟨.polynomial 33,[50, 52, 20],⟨areaIndex (0,2,3),true,(414777/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[185, 22, 158],⟨areaIndex (0,3,5),true,(23753/62500)⟩⟩, .regular ⟨.polynomial 35,[18, 172, 28],⟨areaIndex (1,5,8),true,(210397/500000)⟩⟩,
   .regular ⟨.polynomial 36,[108, 14, 160],⟨areaIndex (2,5,8),false,(331583/500000)⟩⟩, .regular ⟨.polynomial 37,[167, 49, 31],⟨areaIndex (2,4,8),true,(333379/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[54, 24, 48],⟨areaIndex (2,5,9),true,(416633/1000000)⟩⟩, .regular ⟨.polynomial 4,[203, 181, 40, 185, 156],⟨areaIndex (1,2,4),true,(111209/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[204, 11, 201, 186, 157],⟨areaIndex (1,2,5),true,(13261/125000)⟩⟩, .regular ⟨.polynomial 42,[11, 33, 28, 167, 22],⟨areaIndex (2,3,8),true,(9511/62500)⟩⟩,
   .regular ⟨.polynomial 55,[203, 11, 7, 1, 150],⟨areaIndex (0,2,5),true,(107077/1000000)⟩⟩, .regular ⟨.polynomial 56,[185, 190, 168, 27, 134, 58, 149],⟨areaIndex (0,3,7),true,(26373/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(26373/200000)⟩, ⟨areaIndex (0,2,5),true,(107077/1000000)⟩, ⟨areaIndex (2,3,8),true,(9511/62500)⟩,
   ⟨areaIndex (1,2,5),true,(13261/125000)⟩, ⟨areaIndex (1,2,4),true,(111209/1000000)⟩, ⟨areaIndex (2,5,9),true,(416633/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(333379/1000000)⟩, ⟨areaIndex (2,5,8),false,(331583/500000)⟩, ⟨areaIndex (1,5,8),true,(210397/500000)⟩,
   ⟨areaIndex (0,3,5),true,(23753/62500)⟩, ⟨areaIndex (0,2,3),true,(414777/1000000)⟩, ⟨areaIndex (0,1,8),true,(326433/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 45,[53, 189, 35, 27, 5, 181, 7],⟨areaIndex (1,7,9),true,(113263/1000000)⟩⟩, .regular ⟨.polynomial 15,[37, 5, 182, 15, 24, 175, 17],⟨areaIndex (1,3,7),true,(4627/31250)⟩⟩,
   .regular ⟨.polynomial 47,[14, 176, 52, 191, 47, 33, 155],⟨areaIndex (0,2,7),true,(5251/50000)⟩⟩, .regular ⟨.polynomial 16,[175, 192, 186, 34, 18, 177, 156],⟨areaIndex (2,5,7),true,(26959/250000)⟩⟩,
   .regular ⟨.polynomial 48,[205, 43, 178, 13, 1, 176, 120],⟨areaIndex (0,4,7),true,(67231/500000)⟩⟩, .regular ⟨.polynomial 50,[9, 44, 179, 20, 194, 177, 121],⟨areaIndex (1,4,7),true,(31277/250000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 170, 15, 12, 7, 176, 122],⟨areaIndex (0,4,8),true,(483/2500)⟩⟩, .regular ⟨.polynomial 17,[197, 45, 21, 188, 11, 43, 160],⟨areaIndex (2,7,8),true,(20309/200000)⟩⟩,
   .regular ⟨.polynomial 18,[194, 199, 58, 7, 53, 37, 169],⟨areaIndex (4,7,9),true,(174891/1000000)⟩⟩, .regular ⟨.polynomial 19,[24, 200, 18, 8, 214, 38, 170],⟨areaIndex (5,7,9),true,(43003/250000)⟩⟩,
   .regular ⟨.polynomial 51,[182, 45, 185, 175, 23, 172, 159],⟨areaIndex (5,8,9),true,(52713/500000)⟩⟩, .regular ⟨.polynomial 58,[23, 171, 164],⟨areaIndex (0,3,4),false,(767803/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(767803/1000000)⟩, ⟨areaIndex (5,8,9),true,(52713/500000)⟩, ⟨areaIndex (5,7,9),true,(43003/250000)⟩,
   ⟨areaIndex (4,7,9),true,(174891/1000000)⟩, ⟨areaIndex (2,7,8),true,(20309/200000)⟩, ⟨areaIndex (0,4,8),true,(483/2500)⟩,
   ⟨areaIndex (1,4,7),true,(31277/250000)⟩, ⟨areaIndex (0,4,7),true,(67231/500000)⟩, ⟨areaIndex (2,5,7),true,(26959/250000)⟩,
   ⟨areaIndex (0,2,7),true,(5251/50000)⟩, ⟨areaIndex (1,3,7),true,(4627/31250)⟩, ⟨areaIndex (1,7,9),true,(113263/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 20,[40, 12, 10],⟨areaIndex (0,1,3),true,(51351/125000)⟩⟩, .regular ⟨.polynomial 52,[10, 204, 43],⟨areaIndex (0,2,9),true,(172921/500000)⟩⟩,
   .regular ⟨.polynomial 22,[209, 7, 184],⟨areaIndex (0,3,4),true,(237/625)⟩⟩, .regular ⟨.polynomial 24,[9, 196, 53],⟨areaIndex (1,4,8),true,(179843/500000)⟩⟩,
   .regular ⟨.polynomial 25,[190, 46, 7],⟨areaIndex (2,4,9),true,(415713/1000000)⟩⟩, .regular ⟨.polynomial 59,[13, 9, 54],⟨areaIndex (2,5,8),true,(22859/62500)⟩⟩,
   .regular ⟨.polynomial 26,[186, 183, 7],⟨areaIndex (3,5,9),true,(145713/500000)⟩⟩, .support 54 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [30, 37] ⟨areaIndex (0,1,4),true,(61537/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[53, 201, 41, 48, 179, 39],⟨areaIndex (0,5,7),false,(6917/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[54, 202, 42, 49, 226, 38],⟨areaIndex (1,5,7),false,(116393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[55, 203, 43, 50, 8, 209, 57],⟨areaIndex (2,7,9),true,(149953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[181, 22, 214, 51, 8, 209, 192],⟨areaIndex (3,4,7),true,(179237/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(179237/500000)⟩, ⟨areaIndex (2,7,9),true,(149953/1000000)⟩, ⟨areaIndex (1,5,7),false,(116393/250000)⟩,
   ⟨areaIndex (0,5,7),false,(6917/15625)⟩, ⟨areaIndex (0,1,4),true,(61537/500000)⟩, ⟨areaIndex (3,5,9),true,(145713/500000)⟩,
   ⟨areaIndex (2,5,8),true,(22859/62500)⟩, ⟨areaIndex (2,4,9),true,(415713/1000000)⟩, ⟨areaIndex (1,4,8),true,(179843/500000)⟩,
   ⟨areaIndex (0,3,4),true,(237/625)⟩, ⟨areaIndex (0,2,9),true,(172921/500000)⟩, ⟨areaIndex (0,1,3),true,(51351/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[182, 23, 215, 52, 17, 8, 186],⟨areaIndex (4,7,8),true,(74193/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[183, 24, 216, 53, 57, 33, 14],⟨areaIndex (5,7,8),true,(165739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[183, 3, 217, 23, 35, 39, 7],⟨areaIndex (3,5,7),true,(366069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[184, 4, 218, 24, 222, 29, 192],⟨areaIndex (3,7,8),true,(100929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[16, 198, 21, 223, 14, 204, 11],⟨areaIndex (2,8,9),true,(162713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[182, 5, 23, 27, 182],⟨areaIndex (1,4,7),false,(378703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[183, 200, 14, 53, 191, 190],⟨areaIndex (0,1,8),false,(554251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[184, 201, 15, 54, 236, 40, 225],⟨areaIndex (0,5,8),true,(209631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[50, 7, 213, 26, 192, 52],⟨areaIndex (0,4,7),false,(427079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[51, 8, 214, 27, 223, 47, 35],⟨areaIndex (2,3,7),true,(48501/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[52, 9, 215, 28, 221, 17, 5],⟨areaIndex (2,7,9),true,(76889/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[184, 11, 209, 1, 243, 22, 15],⟨areaIndex (0,1,7),true,(16761/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(16761/125000)⟩, ⟨areaIndex (2,7,9),true,(76889/500000)⟩, ⟨areaIndex (2,3,7),true,(48501/250000)⟩,
   ⟨areaIndex (0,4,7),false,(427079/1000000)⟩, ⟨areaIndex (0,5,8),true,(209631/1000000)⟩, ⟨areaIndex (0,1,8),false,(554251/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(378703/1000000)⟩, ⟨areaIndex (2,8,9),true,(162713/1000000)⟩, ⟨areaIndex (3,7,8),true,(100929/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(366069/1000000)⟩, ⟨areaIndex (5,7,8),true,(165739/1000000)⟩, ⟨areaIndex (4,7,8),true,(74193/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[185, 12, 210, 2, 39, 51, 219],⟨areaIndex (1,5,7),true,(172141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[186, 13, 211, 3, 186],⟨areaIndex (3,4,7),false,(287157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[187, 14, 212, 4, 154, 210],⟨areaIndex (3,5,7),false,(583827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[155, 12, 35, 5, 188, 214],⟨areaIndex (2,4,7),false,(304907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[156, 208, 22, 42, 189, 215],⟨areaIndex (2,4,8),false,(609237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[0, 16, 33, 215, 217, 210, 206],⟨areaIndex (3,7,9),true,(124001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[4, 17, 14, 212, 228, 40],⟨areaIndex (1,3,8),true,(9349/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[5, 18, 15, 213, 57, 9],⟨areaIndex (2,3,8),true,(155407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[189, 206, 209, 214, 44, 39, 235],⟨areaIndex (0,7,8),true,(25941/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[6, 19, 17, 213, 33, 239, 12],⟨areaIndex (0,4,8),false,(564717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[7, 20, 18, 214, 201, 25],⟨areaIndex (0,5,8),false,(305861/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[8, 21, 19, 215, 200, 230, 17],⟨areaIndex (1,4,8),false,(315839/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(315839/500000)⟩, ⟨areaIndex (0,5,8),false,(305861/500000)⟩, ⟨areaIndex (0,4,8),false,(564717/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(25941/250000)⟩, ⟨areaIndex (2,3,8),true,(155407/1000000)⟩, ⟨areaIndex (1,3,8),true,(9349/62500)⟩,
   ⟨areaIndex (3,7,9),true,(124001/1000000)⟩, ⟨areaIndex (2,4,8),false,(609237/1000000)⟩, ⟨areaIndex (2,4,7),false,(304907/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(583827/1000000)⟩, ⟨areaIndex (3,4,7),false,(287157/500000)⟩, ⟨areaIndex (1,5,7),true,(172141/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[9, 22, 20, 216, 200, 26],⟨areaIndex (1,5,8),false,(734867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[10, 23, 21, 217, 198, 224, 9],⟨areaIndex (2,4,8),false,(301973/500000)⟩⟩,
   .regular ⟨.polynomial 28,[231, 22],⟨areaIndex (1,3,5),true,(700779/1000000)⟩⟩, .regular ⟨.polynomial 29,[43, 23],⟨areaIndex (2,3,4),true,(177331/250000)⟩⟩,
   .regular ⟨.polynomial 30,[44, 24],⟨areaIndex (2,3,5),true,(177331/250000)⟩⟩, .regular ⟨.polynomial 31,[17, 53, 51],⟨areaIndex (0,1,3),true,(414017/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 9, 235],⟨areaIndex (0,1,8),true,(82713/250000)⟩⟩, .regular ⟨.polynomial 33,[52, 55, 21],⟨areaIndex (0,2,3),true,(430889/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[251, 24, 224],⟨areaIndex (0,3,5),true,(395631/1000000)⟩⟩, .regular ⟨.polynomial 35,[20, 238, 31],⟨areaIndex (1,5,8),true,(2693/6250)⟩⟩,
   .regular ⟨.polynomial 36,[174, 14, 226],⟨areaIndex (2,5,8),false,(658593/1000000)⟩⟩, .regular ⟨.polynomial 37,[233, 51, 34],⟨areaIndex (2,4,8),true,(342931/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(342931/1000000)⟩, ⟨areaIndex (2,5,8),false,(658593/1000000)⟩, ⟨areaIndex (1,5,8),true,(2693/6250)⟩,
   ⟨areaIndex (0,3,5),true,(395631/1000000)⟩, ⟨areaIndex (0,2,3),true,(430889/1000000)⟩, ⟨areaIndex (0,1,8),true,(82713/250000)⟩,
   ⟨areaIndex (0,1,3),true,(414017/1000000)⟩, ⟨areaIndex (2,3,5),true,(177331/250000)⟩, ⟨areaIndex (2,3,4),true,(177331/250000)⟩,
   ⟨areaIndex (1,3,5),true,(700779/1000000)⟩, ⟨areaIndex (2,4,8),false,(301973/500000)⟩, ⟨areaIndex (1,5,8),false,(734867/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 38,[56, 25, 50],⟨areaIndex (2,5,9),true,(216813/500000)⟩⟩, .regular ⟨.polynomial 60,[269, 4, 266, 5, 222],⟨areaIndex (0,2,5),true,(6913/62500)⟩⟩,
   .regular ⟨.polynomial 4,[270, 248, 42, 252, 223],⟨areaIndex (1,2,4),true,(2803/25000)⟩⟩, .regular ⟨.polynomial 5,[271, 12, 268, 253, 224],⟨areaIndex (1,2,5),true,(53113/500000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 36, 30, 234, 26],⟨areaIndex (2,3,8),true,(15607/100000)⟩⟩, .regular ⟨.polynomial 56,[251, 256, 234, 29, 200, 60, 215],⟨areaIndex (0,3,7),true,(66823/500000)⟩⟩,
   .regular ⟨.polynomial 45,[55, 255, 37, 29, 5, 247, 7],⟨areaIndex (1,7,9),true,(118649/1000000)⟩⟩, .regular ⟨.polynomial 15,[39, 4, 248, 15, 24, 241, 17],⟨areaIndex (1,3,7),true,(150997/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 242, 53, 257, 48, 34, 221],⟨areaIndex (0,2,7),true,(3447/31250)⟩⟩, .regular ⟨.polynomial 16,[241, 258, 252, 35, 18, 243, 222],⟨areaIndex (2,5,7),true,(108541/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[271, 43, 244, 13, 1, 242, 186],⟨areaIndex (0,4,7),true,(34663/250000)⟩⟩, .regular ⟨.polynomial 50,[8, 44, 245, 20, 260, 243, 187],⟨areaIndex (1,4,7),true,(63321/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(63321/500000)⟩, ⟨areaIndex (0,4,7),true,(34663/250000)⟩, ⟨areaIndex (2,5,7),true,(108541/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(3447/31250)⟩, ⟨areaIndex (1,3,7),true,(150997/1000000)⟩, ⟨areaIndex (1,7,9),true,(118649/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(66823/500000)⟩, ⟨areaIndex (2,3,8),true,(15607/100000)⟩, ⟨areaIndex (1,2,5),true,(53113/500000)⟩,
   ⟨areaIndex (1,2,4),true,(2803/25000)⟩, ⟨areaIndex (0,2,5),true,(6913/62500)⟩, ⟨areaIndex (2,5,9),true,(216813/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 57,[16, 236, 15, 12, 10, 242, 188],⟨areaIndex (0,4,8),true,(51277/250000)⟩⟩, .regular ⟨.polynomial 17,[263, 48, 21, 254, 10, 45, 226],⟨areaIndex (2,7,8),true,(10289/100000)⟩⟩,
   .regular ⟨.polynomial 18,[260, 265, 59, 7, 54, 32, 235],⟨areaIndex (4,7,9),true,(11397/62500)⟩⟩, .regular ⟨.polynomial 19,[24, 266, 18, 8, 280, 33, 236],⟨areaIndex (5,7,9),true,(88961/500000)⟩⟩,
   .regular ⟨.polynomial 51,[248, 47, 251, 241, 23, 238, 225],⟨areaIndex (5,8,9),true,(26637/250000)⟩⟩, .regular ⟨.polynomial 58,[23, 237, 230],⟨areaIndex (0,3,4),false,(756481/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[24, 237, 230],⟨areaIndex (0,3,5),false,(806481/1000000)⟩⟩, .regular ⟨.polynomial 20,[43, 13, 11],⟨areaIndex (0,1,3),true,(418731/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 271, 45],⟨areaIndex (0,2,9),true,(178541/500000)⟩⟩, .regular ⟨.polynomial 22,[276, 8, 251],⟨areaIndex (0,3,4),true,(97777/250000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 263, 57],⟨areaIndex (1,4,8),true,(92007/250000)⟩⟩, .regular ⟨.polynomial 25,[257, 48, 8],⟨areaIndex (2,4,9),true,(42913/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(42913/100000)⟩, ⟨areaIndex (1,4,8),true,(92007/250000)⟩, ⟨areaIndex (0,3,4),true,(97777/250000)⟩,
   ⟨areaIndex (0,2,9),true,(178541/500000)⟩, ⟨areaIndex (0,1,3),true,(418731/1000000)⟩, ⟨areaIndex (0,3,5),false,(806481/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(756481/1000000)⟩, ⟨areaIndex (5,8,9),true,(26637/250000)⟩, ⟨areaIndex (5,7,9),true,(88961/500000)⟩,
   ⟨areaIndex (4,7,9),true,(11397/62500)⟩, ⟨areaIndex (2,7,8),true,(10289/100000)⟩, ⟨areaIndex (0,4,8),true,(51277/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 26,[252, 249, 7],⟨areaIndex (3,5,9),true,(73137/250000)⟩⟩, .support 54 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [30, 37] ⟨areaIndex (0,1,4),true,(63279/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[55, 267, 41, 50, 245, 39],⟨areaIndex (0,5,7),false,(218917/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[56, 268, 42, 51, 292, 38],⟨areaIndex (1,5,7),false,(229189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[57, 269, 43, 52, 7, 275, 59],⟨areaIndex (2,7,9),true,(2409/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[247, 22, 280, 53, 16, 6, 251],⟨areaIndex (4,7,8),true,(76283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[248, 23, 281, 54, 58, 32, 13],⟨areaIndex (5,7,8),true,(171499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[248, 2, 282, 22, 9, 39, 260],⟨areaIndex (3,4,7),true,(361571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[249, 3, 283, 23, 35, 39, 7],⟨areaIndex (3,5,7),true,(185649/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[250, 4, 284, 24, 288, 28, 258],⟨areaIndex (3,7,8),true,(101451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[16, 264, 21, 289, 13, 270, 10],⟨areaIndex (2,8,9),true,(41697/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[248, 3, 23, 27, 248],⟨areaIndex (1,4,7),false,(372673/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(372673/1000000)⟩, ⟨areaIndex (2,8,9),true,(41697/250000)⟩, ⟨areaIndex (3,7,8),true,(101451/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(185649/500000)⟩, ⟨areaIndex (3,4,7),true,(361571/1000000)⟩, ⟨areaIndex (5,7,8),true,(171499/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(76283/500000)⟩, ⟨areaIndex (2,7,9),true,(2409/15625)⟩, ⟨areaIndex (1,5,7),false,(229189/500000)⟩,
   ⟨areaIndex (0,5,7),false,(218917/500000)⟩, ⟨areaIndex (0,1,4),true,(63279/500000)⟩, ⟨areaIndex (3,5,9),true,(73137/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[249, 266, 13, 53, 257, 256],⟨areaIndex (0,1,8),false,(138177/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[250, 267, 14, 54, 302, 40, 291],⟨areaIndex (0,5,8),true,(43763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[50, 8, 279, 26, 258, 52],⟨areaIndex (0,4,7),false,(414079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[51, 9, 280, 27, 289, 47, 34],⟨areaIndex (2,3,7),true,(6137/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[52, 10, 281, 28, 287, 16, 5],⟨areaIndex (2,7,9),true,(983/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[250, 9, 275, 1, 309, 21, 15],⟨areaIndex (0,1,7),true,(135821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[251, 10, 276, 2, 38, 51, 285],⟨areaIndex (1,5,7),true,(172367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[252, 11, 277, 3, 252],⟨areaIndex (3,4,7),false,(285967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[253, 12, 278, 4, 220, 276],⟨areaIndex (3,5,7),false,(72633/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[221, 12, 35, 5, 254, 280],⟨areaIndex (2,4,7),false,(297381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[56, 16, 32, 280, 282, 275, 271],⟨areaIndex (3,7,9),true,(124687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 17, 13, 277, 293, 39],⟨areaIndex (1,3,8),true,(30267/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(30267/200000)⟩, ⟨areaIndex (3,7,9),true,(124687/1000000)⟩, ⟨areaIndex (2,4,7),false,(297381/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(72633/125000)⟩, ⟨areaIndex (3,4,7),false,(285967/500000)⟩, ⟨areaIndex (1,5,7),true,(172367/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(135821/1000000)⟩, ⟨areaIndex (2,7,9),true,(983/6250)⟩, ⟨areaIndex (2,3,7),true,(6137/31250)⟩,
   ⟨areaIndex (0,4,7),false,(414079/1000000)⟩, ⟨areaIndex (0,5,8),true,(43763/200000)⟩, ⟨areaIndex (0,1,8),false,(138177/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[4, 18, 14, 278, 56, 8],⟨areaIndex (2,3,8),true,(78877/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[254, 271, 274, 279, 43, 38, 300],⟨areaIndex (0,7,8),true,(26141/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[5, 19, 16, 278, 32, 304, 11],⟨areaIndex (0,4,8),false,(138341/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[6, 20, 17, 279, 32, 24],⟨areaIndex (0,5,8),false,(606671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[7, 21, 18, 280, 265, 295, 16],⟨areaIndex (1,4,8),false,(628609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[8, 22, 19, 281, 265, 25],⟨areaIndex (1,5,8),false,(731617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[9, 23, 20, 282, 263, 289, 8],⟨areaIndex (2,4,8),false,(600641/1000000)⟩⟩, .regular ⟨.polynomial 28,[296, 21],⟨areaIndex (1,3,5),true,(701301/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[42, 22],⟨areaIndex (2,3,4),true,(711191/1000000)⟩⟩, .regular ⟨.polynomial 30,[43, 23],⟨areaIndex (2,3,5),true,(711191/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 52, 50],⟨areaIndex (0,1,3),true,(26279/62500)⟩⟩, .regular ⟨.polynomial 32,[17, 9, 300],⟨areaIndex (0,1,8),true,(66677/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(66677/200000)⟩, ⟨areaIndex (0,1,3),true,(26279/62500)⟩, ⟨areaIndex (2,3,5),true,(711191/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(711191/1000000)⟩, ⟨areaIndex (1,3,5),true,(701301/1000000)⟩, ⟨areaIndex (2,4,8),false,(600641/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(731617/1000000)⟩, ⟨areaIndex (1,4,8),false,(628609/1000000)⟩, ⟨areaIndex (0,5,8),false,(606671/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(138341/250000)⟩, ⟨areaIndex (0,7,8),true,(26141/250000)⟩, ⟨areaIndex (2,3,8),true,(78877/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 33,[51, 54, 20],⟨areaIndex (0,2,3),true,(220167/500000)⟩⟩, .regular ⟨.polynomial 0,[316, 23, 289],⟨areaIndex (0,3,5),true,(80963/200000)⟩⟩,
   .regular ⟨.polynomial 35,[19, 303, 31],⟨areaIndex (1,5,8),true,(218433/500000)⟩⟩, .regular ⟨.polynomial 36,[239, 14, 291],⟨areaIndex (2,5,8),false,(328123/500000)⟩⟩,
   .regular ⟨.polynomial 37,[298, 50, 34],⟨areaIndex (2,4,8),true,(43557/125000)⟩⟩, .regular ⟨.polynomial 38,[55, 24, 49],⟨areaIndex (2,5,9),true,(443743/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[334, 4, 331, 5, 287],⟨areaIndex (0,2,5),true,(113101/1000000)⟩⟩, .regular ⟨.polynomial 4,[335, 313, 41, 317, 288],⟨areaIndex (1,2,4),true,(56293/500000)⟩⟩,
   .regular ⟨.polynomial 5,[336, 12, 333, 318, 289],⟨areaIndex (1,2,5),true,(13287/125000)⟩⟩, .regular ⟨.polynomial 62,[1, 305, 316, 12, 276],⟨areaIndex (1,2,3),true,(46531/500000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 299, 316, 306, 279],⟨areaIndex (1,3,9),true,(53659/500000)⟩⟩, .regular ⟨.polynomial 42,[14, 37, 31, 301, 27],⟨areaIndex (2,3,8),true,(31617/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(31617/200000)⟩, ⟨areaIndex (1,3,9),true,(53659/500000)⟩, ⟨areaIndex (1,2,3),true,(46531/500000)⟩,
   ⟨areaIndex (1,2,5),true,(13287/125000)⟩, ⟨areaIndex (1,2,4),true,(56293/500000)⟩, ⟨areaIndex (0,2,5),true,(113101/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(443743/1000000)⟩, ⟨areaIndex (2,4,8),true,(43557/125000)⟩, ⟨areaIndex (2,5,8),false,(328123/500000)⟩,
   ⟨areaIndex (1,5,8),true,(218433/500000)⟩, ⟨areaIndex (0,3,5),true,(80963/200000)⟩, ⟨areaIndex (0,2,3),true,(220167/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 56,[318, 323, 301, 30, 1, 61, 282],⟨areaIndex (0,3,7),true,(134703/1000000)⟩⟩, .regular ⟨.polynomial 45,[56, 322, 38, 30, 7, 314, 9],⟨areaIndex (1,7,9),true,(1903/15625)⟩⟩,
   .regular ⟨.polynomial 15,[40, 6, 315, 17, 26, 308, 19],⟨areaIndex (1,3,7),true,(30513/200000)⟩⟩, .regular ⟨.polynomial 47,[16, 309, 53, 324, 49, 35, 288],⟨areaIndex (0,2,7),true,(14167/125000)⟩⟩,
   .regular ⟨.polynomial 16,[308, 325, 319, 36, 20, 310, 289],⟨areaIndex (2,5,7),true,(13613/125000)⟩⟩, .regular ⟨.polynomial 48,[338, 44, 311, 15, 1, 309, 253],⟨areaIndex (0,4,7),true,(17643/125000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 45, 312, 22, 327, 310, 254],⟨areaIndex (1,4,7),true,(127533/1000000)⟩⟩, .regular ⟨.polynomial 57,[18, 303, 17, 14, 12, 309, 255],⟨areaIndex (0,4,8),true,(21227/100000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 50, 23, 321, 12, 46, 293],⟨areaIndex (2,7,8),true,(12957/125000)⟩⟩, .regular ⟨.polynomial 18,[327, 332, 59, 7, 55, 34, 302],⟨areaIndex (4,7,9),true,(1869/10000)⟩⟩,
   .regular ⟨.polynomial 19,[26, 333, 20, 8, 347, 35, 303],⟨areaIndex (5,7,9),true,(90741/500000)⟩⟩, .regular ⟨.polynomial 51,[315, 48, 318, 308, 25, 305, 292],⟨areaIndex (5,8,9),true,(10719/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(10719/100000)⟩, ⟨areaIndex (5,7,9),true,(90741/500000)⟩, ⟨areaIndex (4,7,9),true,(1869/10000)⟩,
   ⟨areaIndex (2,7,8),true,(12957/125000)⟩, ⟨areaIndex (0,4,8),true,(21227/100000)⟩, ⟨areaIndex (1,4,7),true,(127533/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(17643/125000)⟩, ⟨areaIndex (2,5,7),true,(13613/125000)⟩, ⟨areaIndex (0,2,7),true,(14167/125000)⟩,
   ⟨areaIndex (1,3,7),true,(30513/200000)⟩, ⟨areaIndex (1,7,9),true,(1903/15625)⟩, ⟨areaIndex (0,3,7),true,(134703/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 58,[25, 304, 297],⟨areaIndex (0,3,4),false,(375017/500000)⟩⟩, .regular ⟨.polynomial 61,[26, 304, 297],⟨areaIndex (0,3,5),false,(400017/500000)⟩⟩,
   .regular ⟨.polynomial 20,[44, 13, 11],⟨areaIndex (0,1,3),true,(423089/1000000)⟩⟩, .regular ⟨.polynomial 52,[11, 338, 46],⟨areaIndex (0,2,9),true,(11363/31250)⟩⟩,
   .regular ⟨.polynomial 22,[343, 8, 318],⟨areaIndex (0,3,4),true,(39827/100000)⟩⟩, .regular ⟨.polynomial 24,[10, 330, 59],⟨areaIndex (1,4,8),true,(373099/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[324, 49, 8],⟨areaIndex (2,4,9),true,(21859/50000)⟩⟩, .regular ⟨.polynomial 26,[319, 316, 7],⟨areaIndex (3,5,9),true,(29319/100000)⟩⟩,
   .support 54 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [32, 39] ⟨areaIndex (0,1,4),true,(128527/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[56, 334, 43, 51, 312, 41],⟨areaIndex (0,5,7),false,(27097/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[57, 335, 44, 52, 359, 40],⟨areaIndex (1,5,7),false,(90891/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[313, 21, 346, 53, 15, 5, 317],⟨areaIndex (4,7,8),true,(31033/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(31033/200000)⟩, ⟨areaIndex (1,5,7),false,(90891/200000)⟩, ⟨areaIndex (0,5,7),false,(27097/62500)⟩,
   ⟨areaIndex (0,1,4),true,(128527/1000000)⟩, ⟨areaIndex (3,5,9),true,(29319/100000)⟩, ⟨areaIndex (2,4,9),true,(21859/50000)⟩,
   ⟨areaIndex (1,4,8),true,(373099/1000000)⟩, ⟨areaIndex (0,3,4),true,(39827/100000)⟩, ⟨areaIndex (0,2,9),true,(11363/31250)⟩,
   ⟨areaIndex (0,1,3),true,(423089/1000000)⟩, ⟨areaIndex (0,3,5),false,(400017/500000)⟩, ⟨areaIndex (0,3,4),false,(375017/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[314, 22, 347, 54, 58, 33, 12],⟨areaIndex (5,7,8),true,(10937/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[314, 56, 348, 21, 8, 40, 326],⟨areaIndex (3,4,7),true,(181973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[315, 57, 349, 22, 36, 40, 6],⟨areaIndex (3,5,7),true,(374501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[316, 58, 350, 23, 354, 27, 324],⟨areaIndex (3,7,8),true,(101721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[15, 330, 20, 355, 12, 336, 9],⟨areaIndex (2,8,9),true,(169231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[314, 3, 22, 26, 314],⟨areaIndex (1,4,7),false,(36873/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[315, 332, 12, 54, 323, 322],⟨areaIndex (0,1,8),false,(275949/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[316, 333, 13, 55, 368, 41, 357],⟨areaIndex (0,5,8),true,(224419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[51, 8, 345, 25, 324, 53],⟨areaIndex (0,4,7),false,(202659/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[52, 9, 346, 26, 35, 48, 33],⟨areaIndex (2,3,7),true,(197703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[53, 10, 347, 27, 353, 15, 5],⟨areaIndex (2,7,9),true,(31877/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[316, 9, 341, 1, 375, 20, 14],⟨areaIndex (0,1,7),true,(27359/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(27359/200000)⟩, ⟨areaIndex (2,7,9),true,(31877/200000)⟩, ⟨areaIndex (2,3,7),true,(197703/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(202659/500000)⟩, ⟨areaIndex (0,5,8),true,(224419/1000000)⟩, ⟨areaIndex (0,1,8),false,(275949/500000)⟩,
   ⟨areaIndex (1,4,7),false,(36873/100000)⟩, ⟨areaIndex (2,8,9),true,(169231/1000000)⟩, ⟨areaIndex (3,7,8),true,(101721/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(374501/1000000)⟩, ⟨areaIndex (3,4,7),true,(181973/500000)⟩, ⟨areaIndex (5,7,8),true,(10937/62500)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[317, 10, 342, 2, 39, 52, 351],⟨areaIndex (1,5,7),true,(172483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[318, 11, 343, 3, 318],⟨areaIndex (3,4,7),false,(114123/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[319, 12, 344, 4, 286, 342],⟨areaIndex (3,5,7),false,(144883/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[287, 12, 34, 5, 320, 346],⟨areaIndex (2,4,7),false,(292919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[57, 16, 31, 346, 348, 341, 337],⟨areaIndex (3,7,9),true,(125099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 17, 13, 343, 359, 38],⟨areaIndex (1,3,8),true,(152279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[4, 18, 14, 344, 57, 8],⟨areaIndex (2,3,8),true,(79501/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[320, 337, 340, 345, 42, 37, 366],⟨areaIndex (0,7,8),true,(1313/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[5, 19, 16, 344, 31, 370, 11],⟨areaIndex (0,4,8),false,(109349/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[6, 20, 17, 345, 31, 23],⟨areaIndex (0,5,8),false,(600799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[7, 21, 18, 346, 331, 361, 16],⟨areaIndex (1,4,8),false,(39177/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[8, 22, 19, 347, 331, 24],⟨areaIndex (1,5,8),false,(145969/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(145969/200000)⟩, ⟨areaIndex (1,4,8),false,(39177/62500)⟩, ⟨areaIndex (0,5,8),false,(600799/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(109349/200000)⟩, ⟨areaIndex (0,7,8),true,(1313/12500)⟩, ⟨areaIndex (2,3,8),true,(79501/500000)⟩,
   ⟨areaIndex (1,3,8),true,(152279/1000000)⟩, ⟨areaIndex (3,7,9),true,(125099/1000000)⟩, ⟨areaIndex (2,4,7),false,(292919/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(144883/250000)⟩, ⟨areaIndex (3,4,7),false,(114123/200000)⟩, ⟨areaIndex (1,5,7),true,(172483/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[9, 23, 20, 348, 329, 355, 8],⟨areaIndex (2,4,8),false,(598781/1000000)⟩⟩, .regular ⟨.polynomial 28,[362, 21],⟨areaIndex (1,3,5),true,(701571/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[41, 22],⟨areaIndex (2,3,4),true,(712227/1000000)⟩⟩, .regular ⟨.polynomial 30,[42, 23],⟨areaIndex (2,3,5),true,(712227/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 51, 49],⟨areaIndex (0,1,3),true,(424063/1000000)⟩⟩, .regular ⟨.polynomial 32,[17, 9, 366],⟨areaIndex (0,1,8),true,(66967/200000)⟩⟩,
   .regular ⟨.polynomial 33,[50, 53, 20],⟨areaIndex (0,2,3),true,(222871/500000)⟩⟩, .regular ⟨.polynomial 0,[382, 23, 355],⟨areaIndex (0,3,5),true,(410419/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[19, 369, 31],⟨areaIndex (1,5,8),true,(17619/40000)⟩⟩, .regular ⟨.polynomial 36,[305, 14, 357],⟨areaIndex (2,5,8),false,(327499/500000)⟩⟩,
   .regular ⟨.polynomial 37,[364, 49, 34],⟨areaIndex (2,4,8),true,(351821/1000000)⟩⟩, .regular ⟨.polynomial 38,[54, 24, 48],⟨areaIndex (2,5,9),true,(449771/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(449771/1000000)⟩, ⟨areaIndex (2,4,8),true,(351821/1000000)⟩, ⟨areaIndex (2,5,8),false,(327499/500000)⟩,
   ⟨areaIndex (1,5,8),true,(17619/40000)⟩, ⟨areaIndex (0,3,5),true,(410419/1000000)⟩, ⟨areaIndex (0,2,3),true,(222871/500000)⟩,
   ⟨areaIndex (0,1,8),true,(66967/200000)⟩, ⟨areaIndex (0,1,3),true,(424063/1000000)⟩, ⟨areaIndex (2,3,5),true,(712227/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(712227/1000000)⟩, ⟨areaIndex (1,3,5),true,(701571/1000000)⟩, ⟨areaIndex (2,4,8),false,(598781/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 60,[400, 4, 397, 5, 353],⟨areaIndex (0,2,5),true,(57287/500000)⟩⟩, .regular ⟨.polynomial 4,[401, 379, 40, 63, 354],⟨areaIndex (1,2,4),true,(112861/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[402, 12, 399, 64, 355],⟨areaIndex (1,2,5),true,(106341/1000000)⟩⟩, .regular ⟨.polynomial 62,[1, 371, 382, 12, 342],⟨areaIndex (1,2,3),true,(9321/100000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 365, 382, 372, 345],⟨areaIndex (1,3,9),true,(53683/500000)⟩⟩, .regular ⟨.polynomial 42,[14, 37, 31, 367, 27],⟨areaIndex (2,3,8),true,(159187/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[399, 370, 392, 15, 53],⟨areaIndex (2,4,5),true,(114971/1000000)⟩⟩, .regular ⟨.polynomial 56,[385, 390, 368, 31, 2, 61, 349],⟨areaIndex (0,3,7),true,(3383/25000)⟩⟩,
   .regular ⟨.polynomial 45,[56, 389, 39, 31, 8, 381, 10],⟨areaIndex (1,7,9),true,(30911/250000)⟩⟩, .regular ⟨.polynomial 15,[41, 7, 382, 18, 27, 375, 20],⟨areaIndex (1,3,7),true,(38361/250000)⟩⟩,
   .regular ⟨.polynomial 47,[17, 376, 53, 391, 49, 36, 355],⟨areaIndex (0,2,7),true,(23019/200000)⟩⟩, .regular ⟨.polynomial 16,[375, 392, 386, 37, 21, 377, 356],⟨areaIndex (2,5,7),true,(109103/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(109103/1000000)⟩, ⟨areaIndex (0,2,7),true,(23019/200000)⟩, ⟨areaIndex (1,3,7),true,(38361/250000)⟩,
   ⟨areaIndex (1,7,9),true,(30911/250000)⟩, ⟨areaIndex (0,3,7),true,(3383/25000)⟩, ⟨areaIndex (2,4,5),true,(114971/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(159187/1000000)⟩, ⟨areaIndex (1,3,9),true,(53683/500000)⟩, ⟨areaIndex (1,2,3),true,(9321/100000)⟩,
   ⟨areaIndex (1,2,5),true,(106341/1000000)⟩, ⟨areaIndex (1,2,4),true,(112861/1000000)⟩, ⟨areaIndex (0,2,5),true,(57287/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 48,[405, 45, 378, 16, 1, 376, 320],⟨areaIndex (0,4,7),true,(142659/1000000)⟩⟩, .regular ⟨.polynomial 50,[11, 46, 379, 23, 394, 377, 321],⟨areaIndex (1,4,7),true,(16009/125000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 370, 18, 15, 13, 376, 322],⟨areaIndex (0,4,8),true,(54163/250000)⟩⟩, .regular ⟨.polynomial 17,[11, 51, 24, 388, 13, 47, 360],⟨areaIndex (2,7,8),true,(10413/100000)⟩⟩,
   .regular ⟨.polynomial 18,[394, 399, 59, 7, 55, 35, 369],⟨areaIndex (4,7,9),true,(94823/500000)⟩⟩, .regular ⟨.polynomial 19,[27, 400, 21, 8, 414, 36, 370],⟨areaIndex (5,7,9),true,(3673/20000)⟩⟩,
   .regular ⟨.polynomial 51,[382, 49, 11, 375, 26, 372, 359],⟨areaIndex (5,8,9),true,(26897/250000)⟩⟩, .regular ⟨.polynomial 58,[26, 371, 364],⟨areaIndex (0,3,4),false,(149287/200000)⟩⟩,
   .regular ⟨.polynomial 61,[27, 371, 364],⟨areaIndex (0,3,5),false,(159287/200000)⟩⟩, .regular ⟨.polynomial 20,[45, 13, 11],⟨areaIndex (0,1,3),true,(425559/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 405, 47],⟨areaIndex (0,2,9),true,(9187/25000)⟩⟩, .regular ⟨.polynomial 22,[410, 8, 385],⟨areaIndex (0,3,4),true,(100663/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(100663/250000)⟩, ⟨areaIndex (0,2,9),true,(9187/25000)⟩, ⟨areaIndex (0,1,3),true,(425559/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(159287/200000)⟩, ⟨areaIndex (0,3,4),false,(149287/200000)⟩, ⟨areaIndex (5,8,9),true,(26897/250000)⟩,
   ⟨areaIndex (5,7,9),true,(3673/20000)⟩, ⟨areaIndex (4,7,9),true,(94823/500000)⟩, ⟨areaIndex (2,7,8),true,(10413/100000)⟩,
   ⟨areaIndex (0,4,8),true,(54163/250000)⟩, ⟨areaIndex (1,4,7),true,(16009/125000)⟩, ⟨areaIndex (0,4,7),true,(142659/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 24,[10, 397, 60],⟨areaIndex (1,4,8),true,(376237/1000000)⟩⟩, .regular ⟨.polynomial 25,[391, 50, 8],⟨areaIndex (2,4,9),true,(442031/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[386, 383, 7],⟨areaIndex (3,5,9),true,(73397/250000)⟩⟩, .support 54 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [33, 40] ⟨areaIndex (0,1,4),true,(32417/250000)⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[57, 401, 44, 52, 379, 42],⟨areaIndex (0,5,7),false,(42921/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[58, 402, 45, 53, 426, 41],⟨areaIndex (1,5,7),false,(452281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[380, 21, 413, 54, 15, 5, 384],⟨areaIndex (4,7,8),true,(156781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[381, 22, 414, 55, 59, 34, 12],⟨areaIndex (5,7,8),true,(177151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[381, 57, 415, 21, 8, 41, 393],⟨areaIndex (3,4,7),true,(365453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[382, 58, 416, 22, 37, 41, 6],⟨areaIndex (3,5,7),true,(376519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[383, 59, 417, 23, 421, 28, 391],⟨areaIndex (3,7,8),true,(101869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[15, 397, 20, 422, 12, 403, 9],⟨areaIndex (2,8,9),true,(42671/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(42671/250000)⟩, ⟨areaIndex (3,7,8),true,(101869/1000000)⟩, ⟨areaIndex (3,5,7),true,(376519/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(365453/1000000)⟩, ⟨areaIndex (5,7,8),true,(177151/1000000)⟩, ⟨areaIndex (4,7,8),true,(156781/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(452281/1000000)⟩, ⟨areaIndex (0,5,7),false,(42921/100000)⟩, ⟨areaIndex (0,1,4),true,(32417/250000)⟩,
   ⟨areaIndex (3,5,9),true,(73397/250000)⟩, ⟨areaIndex (2,4,9),true,(442031/1000000)⟩, ⟨areaIndex (1,4,8),true,(376237/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[381, 3, 22, 26, 381],⟨areaIndex (1,4,7),false,(45793/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[382, 399, 12, 55, 390, 389],⟨areaIndex (0,1,8),false,(551461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[383, 400, 13, 56, 435, 42, 424],⟨areaIndex (0,5,8),true,(113953/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[52, 8, 412, 25, 391, 54],⟨areaIndex (0,4,7),false,(16009/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[53, 9, 413, 26, 36, 49, 34],⟨areaIndex (2,3,7),true,(19853/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[54, 10, 414, 27, 420, 15, 5],⟨areaIndex (2,7,9),true,(10041/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[383, 9, 408, 1, 442, 20, 14],⟨areaIndex (0,1,7),true,(137359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[384, 10, 409, 2, 40, 53, 418],⟨areaIndex (1,5,7),true,(3451/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[385, 11, 410, 3, 385],⟨areaIndex (3,4,7),false,(142447/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[386, 12, 411, 4, 353, 409],⟨areaIndex (3,5,7),false,(144643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[354, 12, 34, 5, 387, 39],⟨areaIndex (2,4,7),false,(290067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[58, 16, 31, 413, 415, 408, 404],⟨areaIndex (3,7,9),true,(62673/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(62673/500000)⟩, ⟨areaIndex (2,4,7),false,(290067/1000000)⟩, ⟨areaIndex (3,5,7),false,(144643/250000)⟩,
   ⟨areaIndex (3,4,7),false,(142447/250000)⟩, ⟨areaIndex (1,5,7),true,(3451/20000)⟩, ⟨areaIndex (0,1,7),true,(137359/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(10041/62500)⟩, ⟨areaIndex (2,3,7),true,(19853/100000)⟩, ⟨areaIndex (0,4,7),false,(16009/40000)⟩,
   ⟨areaIndex (0,5,8),true,(113953/500000)⟩, ⟨areaIndex (0,1,8),false,(551461/1000000)⟩, ⟨areaIndex (1,4,7),false,(45793/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 17, 13, 410, 426, 38],⟨areaIndex (1,3,8),true,(152829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[4, 18, 14, 411, 58, 8],⟨areaIndex (2,3,8),true,(79869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[387, 404, 407, 412, 42, 37, 433],⟨areaIndex (0,7,8),true,(4213/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[5, 19, 16, 411, 31, 437, 11],⟨areaIndex (0,4,8),false,(271493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[6, 20, 17, 412, 31, 23],⟨areaIndex (0,5,8),false,(597179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[7, 21, 18, 413, 398, 428, 16],⟨areaIndex (1,4,8),false,(156441/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[8, 22, 19, 414, 398, 24],⟨areaIndex (1,5,8),false,(182203/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[9, 23, 20, 415, 396, 48, 8],⟨areaIndex (2,4,8),false,(747/1250)⟩⟩,
   .regular ⟨.polynomial 29,[40, 21],⟨areaIndex (2,3,4),true,(712849/1000000)⟩⟩, .regular ⟨.polynomial 30,[41, 22],⟨areaIndex (2,3,5),true,(712849/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 50, 48],⟨areaIndex (0,1,3),true,(426123/1000000)⟩⟩, .regular ⟨.polynomial 32,[16, 8, 432],⟨areaIndex (0,1,8),true,(83921/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(83921/250000)⟩, ⟨areaIndex (0,1,3),true,(426123/1000000)⟩, ⟨areaIndex (2,3,5),true,(712849/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(712849/1000000)⟩, ⟨areaIndex (2,4,8),false,(747/1250)⟩, ⟨areaIndex (1,5,8),false,(182203/250000)⟩,
   ⟨areaIndex (1,4,8),false,(156441/250000)⟩, ⟨areaIndex (0,5,8),false,(597179/1000000)⟩, ⟨areaIndex (0,4,8),false,(271493/500000)⟩,
   ⟨areaIndex (0,7,8),true,(4213/40000)⟩, ⟨areaIndex (2,3,8),true,(79869/500000)⟩, ⟨areaIndex (1,3,8),true,(152829/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 33,[49, 52, 19],⟨areaIndex (0,2,3),true,(89789/200000)⟩⟩, .regular ⟨.polynomial 0,[448, 22, 421],⟨areaIndex (0,3,5),true,(206953/500000)⟩⟩,
   .regular ⟨.polynomial 64,[52, 18, 28],⟨areaIndex (1,3,5),true,(702513/1000000)⟩⟩, .regular ⟨.polynomial 35,[19, 436, 31],⟨areaIndex (1,5,8),true,(442701/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[372, 14, 424],⟨areaIndex (2,5,8),false,(327131/500000)⟩⟩, .regular ⟨.polynomial 37,[431, 49, 34],⟨areaIndex (2,4,8),true,(353911/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[54, 24, 48],⟨areaIndex (2,5,9),true,(453409/1000000)⟩⟩, .regular ⟨.polynomial 60,[467, 5, 464, 6, 420],⟨areaIndex (0,2,5),true,(11547/100000)⟩⟩,
   .regular ⟨.polynomial 4,[468, 446, 40, 64, 421],⟨areaIndex (1,2,4),true,(113041/1000000)⟩⟩, .regular ⟨.polynomial 5,[469, 6, 466, 65, 422],⟨areaIndex (1,2,5),true,(53243/500000)⟩⟩,
   .regular ⟨.polynomial 62,[1, 438, 449, 13, 409],⟨areaIndex (1,2,3),true,(93301/1000000)⟩⟩, .regular ⟨.polynomial 8,[0, 432, 449, 439, 412],⟨areaIndex (1,3,9),true,(26849/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(26849/250000)⟩, ⟨areaIndex (1,2,3),true,(93301/1000000)⟩, ⟨areaIndex (1,2,5),true,(53243/500000)⟩,
   ⟨areaIndex (1,2,4),true,(113041/1000000)⟩, ⟨areaIndex (0,2,5),true,(11547/100000)⟩, ⟨areaIndex (2,5,9),true,(453409/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(353911/1000000)⟩, ⟨areaIndex (2,5,8),false,(327131/500000)⟩, ⟨areaIndex (1,5,8),true,(442701/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(702513/1000000)⟩, ⟨areaIndex (0,3,5),true,(206953/500000)⟩, ⟨areaIndex (0,2,3),true,(89789/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 42,[15, 37, 31, 434, 27],⟨areaIndex (2,3,8),true,(159849/1000000)⟩⟩, .regular ⟨.polynomial 63,[466, 437, 459, 16, 53],⟨areaIndex (2,4,5),true,(115603/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[452, 457, 435, 31, 2, 61, 416],⟨areaIndex (0,3,7),true,(67843/500000)⟩⟩, .regular ⟨.polynomial 45,[56, 456, 39, 31, 8, 448, 10],⟨areaIndex (1,7,9),true,(124757/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[41, 7, 449, 19, 27, 442, 20],⟨areaIndex (1,3,7),true,(38497/250000)⟩⟩, .regular ⟨.polynomial 47,[18, 443, 53, 458, 49, 36, 422],⟨areaIndex (0,2,7),true,(29037/250000)⟩⟩,
   .regular ⟨.polynomial 16,[442, 459, 453, 37, 15, 444, 423],⟨areaIndex (2,5,7),true,(10931/100000)⟩⟩, .regular ⟨.polynomial 48,[472, 45, 445, 17, 1, 443, 387],⟨areaIndex (0,4,7),true,(143603/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 46, 446, 17, 461, 444, 388],⟨areaIndex (1,4,7),true,(64247/500000)⟩⟩, .regular ⟨.polynomial 57,[20, 437, 19, 15, 13, 443, 389],⟨areaIndex (0,4,8),true,(109689/500000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 51, 25, 455, 13, 47, 427],⟨areaIndex (2,7,8),true,(104421/1000000)⟩⟩, .regular ⟨.polynomial 18,[461, 466, 59, 7, 55, 35, 436],⟨areaIndex (4,7,9),true,(95661/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(95661/500000)⟩, ⟨areaIndex (2,7,8),true,(104421/1000000)⟩, ⟨areaIndex (0,4,8),true,(109689/500000)⟩,
   ⟨areaIndex (1,4,7),true,(64247/500000)⟩, ⟨areaIndex (0,4,7),true,(143603/1000000)⟩, ⟨areaIndex (2,5,7),true,(10931/100000)⟩,
   ⟨areaIndex (0,2,7),true,(29037/250000)⟩, ⟨areaIndex (1,3,7),true,(38497/250000)⟩, ⟨areaIndex (1,7,9),true,(124757/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(67843/500000)⟩, ⟨areaIndex (2,4,5),true,(115603/1000000)⟩, ⟨areaIndex (2,3,8),true,(159849/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 19,[21, 467, 22, 8, 481, 36, 437],⟨areaIndex (5,7,9),true,(46273/250000)⟩⟩, .regular ⟨.polynomial 51,[449, 49, 11, 442, 27, 439, 426],⟨areaIndex (5,8,9),true,(2697/25000)⟩⟩,
   .regular ⟨.polynomial 58,[27, 438, 431],⟨areaIndex (0,3,4),false,(1191/1600)⟩⟩, .regular ⟨.polynomial 61,[28, 438, 431],⟨areaIndex (0,3,5),false,(1271/1600)⟩⟩,
   .regular ⟨.polynomial 20,[45, 13, 11],⟨areaIndex (0,1,3),true,(427033/1000000)⟩⟩, .regular ⟨.polynomial 52,[11, 472, 47],⟨areaIndex (0,2,9),true,(92451/250000)⟩⟩,
   .regular ⟨.polynomial 22,[477, 8, 452],⟨areaIndex (0,3,4),true,(202689/500000)⟩⟩, .regular ⟨.polynomial 65,[14, 47, 57],⟨areaIndex (1,3,5),true,(703057/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 465, 61],⟨areaIndex (1,4,8),true,(15131/40000)⟩⟩, .regular ⟨.polynomial 25,[459, 51, 9],⟨areaIndex (2,4,9),true,(222489/500000)⟩⟩,
   .regular ⟨.polynomial 26,[454, 451, 8],⟨areaIndex (3,5,9),true,(7347/25000)⟩⟩, .support 54 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 41] ⟨areaIndex (0,1,4),true,(130347/1000000)⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(130347/1000000)⟩, ⟨areaIndex (3,5,9),true,(7347/25000)⟩, ⟨areaIndex (2,4,9),true,(222489/500000)⟩,
   ⟨areaIndex (1,4,8),true,(15131/40000)⟩, ⟨areaIndex (1,3,5),true,(703057/1000000)⟩, ⟨areaIndex (0,3,4),true,(202689/500000)⟩,
   ⟨areaIndex (0,2,9),true,(92451/250000)⟩, ⟨areaIndex (0,1,3),true,(427033/1000000)⟩, ⟨areaIndex (0,3,5),false,(1271/1600)⟩,
   ⟨areaIndex (0,3,4),false,(1191/1600)⟩, ⟨areaIndex (5,8,9),true,(2697/25000)⟩, ⟨areaIndex (5,7,9),true,(46273/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[58, 469, 45, 53, 447, 43],⟨areaIndex (0,5,7),false,(106641/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[59, 470, 46, 54, 494, 42],⟨areaIndex (1,5,7),false,(225511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[448, 22, 481, 55, 16, 5, 452],⟨areaIndex (4,7,8),true,(157803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[449, 23, 482, 56, 60, 35, 13],⟨areaIndex (5,7,8),true,(5579/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[449, 58, 483, 22, 9, 43, 461],⟨areaIndex (3,4,7),true,(366393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[450, 59, 484, 23, 39, 43, 6],⟨areaIndex (3,5,7),true,(377809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[451, 60, 485, 24, 489, 29, 459],⟨areaIndex (3,7,8),true,(50979/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[16, 465, 21, 490, 13, 471, 9],⟨areaIndex (2,8,9),true,(85779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[449, 3, 23, 27, 449],⟨areaIndex (1,4,7),false,(18243/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[450, 467, 12, 56, 458, 457],⟨areaIndex (0,1,8),false,(275603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[451, 468, 13, 57, 503, 44, 492],⟨areaIndex (0,5,8),true,(230127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[53, 8, 480, 26, 459, 55],⟨areaIndex (0,4,7),false,(24831/62500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(24831/62500)⟩, ⟨areaIndex (0,5,8),true,(230127/1000000)⟩, ⟨areaIndex (0,1,8),false,(275603/500000)⟩,
   ⟨areaIndex (1,4,7),false,(18243/50000)⟩, ⟨areaIndex (2,8,9),true,(85779/500000)⟩, ⟨areaIndex (3,7,8),true,(50979/500000)⟩,
   ⟨areaIndex (3,5,7),true,(377809/1000000)⟩, ⟨areaIndex (3,4,7),true,(366393/1000000)⟩, ⟨areaIndex (5,7,8),true,(5579/31250)⟩,
   ⟨areaIndex (4,7,8),true,(157803/1000000)⟩, ⟨areaIndex (1,5,7),false,(225511/500000)⟩, ⟨areaIndex (0,5,7),false,(106641/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[54, 9, 481, 27, 37, 51, 35],⟨areaIndex (2,3,7),true,(99521/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[55, 10, 482, 28, 488, 15, 5],⟨areaIndex (2,7,9),true,(161441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[451, 9, 476, 1, 510, 21, 14],⟨areaIndex (0,1,7),true,(137697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[452, 10, 477, 2, 41, 19, 486],⟨areaIndex (1,5,7),true,(43203/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[453, 11, 478, 3, 453],⟨areaIndex (3,4,7),false,(142319/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[454, 12, 479, 4, 421, 477],⟨areaIndex (3,5,7),false,(288989/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[422, 12, 35, 5, 455, 40],⟨areaIndex (2,4,7),false,(36019/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[59, 16, 32, 481, 483, 476, 472],⟨areaIndex (3,7,9),true,(251/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 17, 13, 478, 494, 39],⟨areaIndex (1,3,8),true,(153167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[4, 18, 14, 479, 60, 8],⟨areaIndex (2,3,8),true,(40047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[455, 472, 475, 480, 43, 38, 501],⟨areaIndex (0,7,8),true,(105501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[5, 19, 16, 479, 32, 505, 11],⟨areaIndex (0,4,8),false,(135203/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(135203/250000)⟩, ⟨areaIndex (0,7,8),true,(105501/1000000)⟩, ⟨areaIndex (2,3,8),true,(40047/250000)⟩,
   ⟨areaIndex (1,3,8),true,(153167/1000000)⟩, ⟨areaIndex (3,7,9),true,(251/2000)⟩, ⟨areaIndex (2,4,7),false,(36019/125000)⟩,
   ⟨areaIndex (3,5,7),false,(288989/500000)⟩, ⟨areaIndex (3,4,7),false,(142319/250000)⟩, ⟨areaIndex (1,5,7),true,(43203/250000)⟩,
   ⟨areaIndex (0,1,7),true,(137697/1000000)⟩, ⟨areaIndex (2,7,9),true,(161441/1000000)⟩, ⟨areaIndex (2,3,7),true,(99521/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[6, 20, 17, 480, 32, 23],⟨areaIndex (0,5,8),false,(595061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[7, 21, 18, 481, 466, 496, 16],⟨areaIndex (1,4,8),false,(125021/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[8, 22, 19, 482, 466, 24],⟨areaIndex (1,5,8),false,(72819/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[9, 23, 20, 483, 464, 49, 8],⟨areaIndex (2,4,8),false,(596759/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[41, 21],⟨areaIndex (2,3,4),true,(713229/1000000)⟩⟩, .regular ⟨.polynomial 30,[42, 22],⟨areaIndex (2,3,5),true,(713229/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 51, 49],⟨areaIndex (0,1,3),true,(427371/1000000)⟩⟩, .regular ⟨.polynomial 32,[16, 8, 500],⟨areaIndex (0,1,8),true,(168099/500000)⟩⟩,
   .regular ⟨.polynomial 33,[50, 53, 19],⟨areaIndex (0,2,3),true,(112719/250000)⟩⟩, .regular ⟨.polynomial 0,[516, 22, 489],⟨areaIndex (0,3,5),true,(416127/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[53, 18, 28],⟨areaIndex (1,3,5),true,(704609/1000000)⟩⟩, .regular ⟨.polynomial 35,[19, 504, 31],⟨areaIndex (1,5,8),true,(22217/50000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(22217/50000)⟩, ⟨areaIndex (1,3,5),true,(704609/1000000)⟩, ⟨areaIndex (0,3,5),true,(416127/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(112719/250000)⟩, ⟨areaIndex (0,1,8),true,(168099/500000)⟩, ⟨areaIndex (0,1,3),true,(427371/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(713229/1000000)⟩, ⟨areaIndex (2,3,4),true,(713229/1000000)⟩, ⟨areaIndex (2,4,8),false,(596759/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(72819/100000)⟩, ⟨areaIndex (1,4,8),false,(125021/200000)⟩, ⟨areaIndex (0,5,8),false,(595061/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 36,[440, 14, 492],⟨areaIndex (2,5,8),false,(163453/250000)⟩⟩, .regular ⟨.polynomial 37,[499, 50, 34],⟨areaIndex (2,4,8),true,(44403/125000)⟩⟩,
   .regular ⟨.polynomial 38,[55, 24, 49],⟨areaIndex (2,5,9),true,(455843/1000000)⟩⟩, .regular ⟨.polynomial 60,[535, 5, 532, 6, 488],⟨areaIndex (0,2,5),true,(4641/40000)⟩⟩,
   .regular ⟨.polynomial 4,[536, 514, 40, 65, 489],⟨areaIndex (1,2,4),true,(113149/1000000)⟩⟩, .regular ⟨.polynomial 5,[537, 6, 534, 66, 490],⟨areaIndex (1,2,5),true,(106779/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[1, 506, 517, 13, 477],⟨areaIndex (1,2,3),true,(23339/250000)⟩⟩, .regular ⟨.polynomial 42,[14, 36, 30, 501, 26],⟨areaIndex (2,3,8),true,(2504/15625)⟩⟩,
   .regular ⟨.polynomial 63,[533, 504, 526, 15, 53],⟨areaIndex (2,4,5),true,(11597/100000)⟩⟩, .regular ⟨.polynomial 12,[16, 524, 502, 63, 509, 61, 480],⟨areaIndex (0,3,7),true,(851/6250)⟩⟩,
   .regular ⟨.polynomial 45,[56, 523, 38, 30, 7, 515, 9],⟨areaIndex (1,7,9),true,(12553/100000)⟩⟩, .regular ⟨.polynomial 15,[40, 6, 516, 18, 26, 509, 19],⟨areaIndex (1,3,7),true,(9647/62500)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(9647/62500)⟩, ⟨areaIndex (1,7,9),true,(12553/100000)⟩, ⟨areaIndex (0,3,7),true,(851/6250)⟩,
   ⟨areaIndex (2,4,5),true,(11597/100000)⟩, ⟨areaIndex (2,3,8),true,(2504/15625)⟩, ⟨areaIndex (1,2,3),true,(23339/250000)⟩,
   ⟨areaIndex (1,2,5),true,(106779/1000000)⟩, ⟨areaIndex (1,2,4),true,(113149/1000000)⟩, ⟨areaIndex (0,2,5),true,(4641/40000)⟩,
   ⟨areaIndex (2,5,9),true,(455843/1000000)⟩, ⟨areaIndex (2,4,8),true,(44403/125000)⟩, ⟨areaIndex (2,5,8),false,(163453/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 47,[17, 510, 53, 525, 48, 35, 489],⟨areaIndex (0,2,7),true,(116793/1000000)⟩⟩, .regular ⟨.polynomial 16,[509, 526, 520, 36, 14, 511, 490],⟨areaIndex (2,5,7),true,(27399/250000)⟩⟩,
   .regular ⟨.polynomial 48,[539, 44, 512, 16, 1, 510, 454],⟨areaIndex (0,4,7),true,(72101/500000)⟩⟩, .regular ⟨.polynomial 50,[10, 45, 513, 16, 528, 511, 455],⟨areaIndex (1,4,7),true,(25783/200000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 504, 18, 14, 12, 510, 456],⟨areaIndex (0,4,8),true,(110551/500000)⟩⟩, .regular ⟨.polynomial 17,[10, 50, 24, 522, 12, 46, 494],⟨areaIndex (2,7,8),true,(52301/500000)⟩⟩,
   .regular ⟨.polynomial 18,[528, 533, 59, 7, 54, 34, 503],⟨areaIndex (4,7,9),true,(96207/500000)⟩⟩, .regular ⟨.polynomial 19,[20, 534, 21, 8, 548, 35, 504],⟨areaIndex (5,7,9),true,(37251/200000)⟩⟩,
   .regular ⟨.polynomial 51,[516, 48, 11, 509, 26, 506, 493],⟨areaIndex (5,8,9),true,(21611/200000)⟩⟩, .regular ⟨.polynomial 58,[26, 505, 498],⟨areaIndex (0,3,4),false,(743127/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[27, 505, 498],⟨areaIndex (0,3,5),false,(793127/1000000)⟩⟩, .regular ⟨.polynomial 20,[44, 13, 11],⟨areaIndex (0,1,3),true,(428209/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(428209/1000000)⟩, ⟨areaIndex (0,3,5),false,(793127/1000000)⟩, ⟨areaIndex (0,3,4),false,(743127/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(21611/200000)⟩, ⟨areaIndex (5,7,9),true,(37251/200000)⟩, ⟨areaIndex (4,7,9),true,(96207/500000)⟩,
   ⟨areaIndex (2,7,8),true,(52301/500000)⟩, ⟨areaIndex (0,4,8),true,(110551/500000)⟩, ⟨areaIndex (1,4,7),true,(25783/200000)⟩,
   ⟨areaIndex (0,4,7),true,(72101/500000)⟩, ⟨areaIndex (2,5,7),true,(27399/250000)⟩, ⟨areaIndex (0,2,7),true,(116793/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 52,[11, 539, 46],⟨areaIndex (0,2,9),true,(185617/500000)⟩⟩, .regular ⟨.polynomial 22,[544, 8, 519],⟨areaIndex (0,3,4),true,(203551/500000)⟩⟩,
   .regular ⟨.polynomial 65,[14, 46, 56],⟨areaIndex (1,3,5),true,(704973/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 532, 60],⟨areaIndex (1,4,8),true,(189859/500000)⟩⟩,
   .regular ⟨.polynomial 25,[526, 50, 9],⟨areaIndex (2,4,9),true,(89371/200000)⟩⟩, .regular ⟨.polynomial 26,[521, 518, 8],⟨areaIndex (3,5,9),true,(58811/200000)⟩⟩,
   .support 54 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [34, 40] ⟨areaIndex (0,1,4),true,(130763/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[57, 536, 44, 52, 514, 42],⟨areaIndex (0,5,7),false,(425013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[58, 537, 45, 53, 561, 41],⟨areaIndex (1,5,7),false,(450263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[515, 22, 548, 54, 16, 5, 519],⟨areaIndex (4,7,8),true,(15849/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[516, 23, 549, 55, 59, 34, 13],⟨areaIndex (5,7,8),true,(22431/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[516, 57, 550, 22, 9, 42, 528],⟨areaIndex (3,4,7),true,(91747/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(91747/250000)⟩, ⟨areaIndex (5,7,8),true,(22431/125000)⟩, ⟨areaIndex (4,7,8),true,(15849/100000)⟩,
   ⟨areaIndex (1,5,7),false,(450263/1000000)⟩, ⟨areaIndex (0,5,7),false,(425013/1000000)⟩, ⟨areaIndex (0,1,4),true,(130763/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(58811/200000)⟩, ⟨areaIndex (2,4,9),true,(89371/200000)⟩, ⟨areaIndex (1,4,8),true,(189859/500000)⟩,
   ⟨areaIndex (1,3,5),true,(704973/1000000)⟩, ⟨areaIndex (0,3,4),true,(203551/500000)⟩, ⟨areaIndex (0,2,9),true,(185617/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[517, 58, 551, 23, 38, 42, 6],⟨areaIndex (3,5,7),true,(378623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[518, 59, 552, 24, 556, 29, 526],⟨areaIndex (3,7,8),true,(25503/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[16, 532, 21, 557, 13, 538, 9],⟨areaIndex (2,8,9),true,(172103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[516, 3, 23, 27, 516],⟨areaIndex (1,4,7),false,(363901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[517, 534, 12, 55, 525, 524],⟨areaIndex (0,1,8),false,(11021/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[518, 535, 13, 56, 570, 43, 559],⟨areaIndex (0,5,8),true,(231603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[52, 8, 547, 26, 526, 54],⟨areaIndex (0,4,7),false,(395559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[53, 9, 548, 27, 36, 50, 35],⟨areaIndex (2,3,7),true,(99687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[54, 10, 549, 28, 555, 15, 5],⟨areaIndex (2,7,9),true,(80979/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[518, 9, 543, 1, 577, 21, 14],⟨areaIndex (0,1,7),true,(27587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[519, 10, 544, 2, 40, 19, 553],⟨areaIndex (1,5,7),true,(34643/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[520, 11, 545, 3, 520],⟨areaIndex (3,4,7),false,(35559/62500)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(35559/62500)⟩, ⟨areaIndex (1,5,7),true,(34643/200000)⟩, ⟨areaIndex (0,1,7),true,(27587/200000)⟩,
   ⟨areaIndex (2,7,9),true,(80979/500000)⟩, ⟨areaIndex (2,3,7),true,(99687/500000)⟩, ⟨areaIndex (0,4,7),false,(395559/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(231603/1000000)⟩, ⟨areaIndex (0,1,8),false,(11021/20000)⟩, ⟨areaIndex (1,4,7),false,(363901/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(172103/1000000)⟩, ⟨areaIndex (3,7,8),true,(25503/250000)⟩, ⟨areaIndex (3,5,7),true,(378623/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[521, 12, 546, 4, 488, 544],⟨areaIndex (3,5,7),false,(72199/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[489, 12, 35, 5, 522, 40],⟨areaIndex (2,4,7),false,(286941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[58, 16, 32, 548, 550, 543, 539],⟨areaIndex (3,7,9),true,(62801/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 17, 13, 545, 561, 39],⟨areaIndex (1,3,8),true,(19173/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[4, 18, 14, 546, 59, 8],⟨areaIndex (2,3,8),true,(20059/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[522, 539, 542, 547, 43, 38, 568],⟨areaIndex (0,7,8),true,(21129/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[5, 19, 16, 546, 32, 572, 11],⟨areaIndex (0,4,8),false,(539491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[6, 20, 17, 547, 32, 23],⟨areaIndex (0,5,8),false,(593777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[7, 21, 18, 548, 533, 563, 16],⟨areaIndex (1,4,8),false,(624683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[8, 22, 19, 549, 533, 24],⟨areaIndex (1,5,8),false,(3639/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[9, 23, 20, 550, 531, 49, 8],⟨areaIndex (2,4,8),false,(596231/1000000)⟩⟩, .regular ⟨.polynomial 29,[41, 21],⟨areaIndex (2,3,4),true,(89183/125000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(89183/125000)⟩, ⟨areaIndex (2,4,8),false,(596231/1000000)⟩, ⟨areaIndex (1,5,8),false,(3639/5000)⟩,
   ⟨areaIndex (1,4,8),false,(624683/1000000)⟩, ⟨areaIndex (0,5,8),false,(593777/1000000)⟩, ⟨areaIndex (0,4,8),false,(539491/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(21129/200000)⟩, ⟨areaIndex (2,3,8),true,(20059/125000)⟩, ⟨areaIndex (1,3,8),true,(19173/125000)⟩,
   ⟨areaIndex (3,7,9),true,(62801/500000)⟩, ⟨areaIndex (2,4,7),false,(286941/1000000)⟩, ⟨areaIndex (3,5,7),false,(72199/125000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 30,[42, 22],⟨areaIndex (2,3,5),true,(89183/125000)⟩⟩, .regular ⟨.polynomial 31,[15, 51, 49],⟨areaIndex (0,1,3),true,(428447/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 8, 567],⟨areaIndex (0,1,8),true,(16829/50000)⟩⟩, .regular ⟨.polynomial 33,[50, 53, 19],⟨areaIndex (0,2,3),true,(452327/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[583, 22, 556],⟨areaIndex (0,3,5),true,(417603/1000000)⟩⟩, .regular ⟨.polynomial 64,[53, 18, 28],⟨areaIndex (1,3,5),true,(70619/100000)⟩⟩,
   .regular ⟨.polynomial 35,[19, 571, 31],⟨areaIndex (1,5,8),true,(445663/1000000)⟩⟩, .regular ⟨.polynomial 36,[507, 14, 559],⟨areaIndex (2,5,8),false,(81691/125000)⟩⟩,
   .regular ⟨.polynomial 37,[566, 50, 34],⟨areaIndex (2,4,8),true,(89023/250000)⟩⟩, .regular ⟨.polynomial 38,[55, 24, 49],⟨areaIndex (2,5,9),true,(457809/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[602, 5, 599, 6, 555],⟨areaIndex (0,2,5),true,(116417/1000000)⟩⟩, .regular ⟨.polynomial 4,[603, 581, 40, 64, 556],⟨areaIndex (1,2,4),true,(1769/15625)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(1769/15625)⟩, ⟨areaIndex (0,2,5),true,(116417/1000000)⟩, ⟨areaIndex (2,5,9),true,(457809/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(89023/250000)⟩, ⟨areaIndex (2,5,8),false,(81691/125000)⟩, ⟨areaIndex (1,5,8),true,(445663/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(70619/100000)⟩, ⟨areaIndex (0,3,5),true,(417603/1000000)⟩, ⟨areaIndex (0,2,3),true,(452327/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(16829/50000)⟩, ⟨areaIndex (0,1,3),true,(428447/1000000)⟩, ⟨areaIndex (2,3,5),true,(89183/125000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 5,[604, 6, 601, 65, 557],⟨areaIndex (1,2,5),true,(53499/500000)⟩⟩, .regular ⟨.polynomial 62,[1, 573, 584, 13, 544],⟨areaIndex (1,2,3),true,(9339/100000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 36, 30, 568, 26],⟨areaIndex (2,3,8),true,(80257/500000)⟩⟩, .regular ⟨.polynomial 63,[600, 571, 593, 15, 53],⟨areaIndex (2,4,5),true,(58097/500000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 591, 569, 63, 576, 61, 547],⟨areaIndex (0,3,7),true,(136473/1000000)⟩⟩, .regular ⟨.polynomial 45,[56, 590, 38, 30, 7, 582, 9],⟨areaIndex (1,7,9),true,(6307/50000)⟩⟩,
   .regular ⟨.polynomial 15,[40, 6, 583, 18, 26, 576, 19],⟨areaIndex (1,3,7),true,(154581/1000000)⟩⟩, .regular ⟨.polynomial 47,[17, 577, 53, 592, 48, 35, 556],⟨areaIndex (0,2,7),true,(117229/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[576, 593, 587, 36, 14, 578, 557],⟨areaIndex (2,5,7),true,(21961/200000)⟩⟩, .regular ⟨.polynomial 48,[606, 44, 579, 16, 1, 577, 521],⟨areaIndex (0,4,7),true,(144591/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 45, 580, 16, 595, 578, 522],⟨areaIndex (1,4,7),true,(129207/1000000)⟩⟩, .regular ⟨.polynomial 57,[19, 571, 18, 14, 12, 577, 523],⟨areaIndex (0,4,8),true,(222269/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(222269/1000000)⟩, ⟨areaIndex (1,4,7),true,(129207/1000000)⟩, ⟨areaIndex (0,4,7),true,(144591/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(21961/200000)⟩, ⟨areaIndex (0,2,7),true,(117229/1000000)⟩, ⟨areaIndex (1,3,7),true,(154581/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(6307/50000)⟩, ⟨areaIndex (0,3,7),true,(136473/1000000)⟩, ⟨areaIndex (2,4,5),true,(58097/500000)⟩,
   ⟨areaIndex (2,3,8),true,(80257/500000)⟩, ⟨areaIndex (1,2,3),true,(9339/100000)⟩, ⟨areaIndex (1,2,5),true,(53499/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 17,[10, 50, 24, 589, 12, 46, 561],⟨areaIndex (2,7,8),true,(1309/12500)⟩⟩, .regular ⟨.polynomial 18,[595, 600, 59, 7, 54, 34, 570],⟨areaIndex (4,7,9),true,(193177/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 601, 21, 8, 615, 35, 571],⟨areaIndex (5,7,9),true,(187113/1000000)⟩⟩, .regular ⟨.polynomial 51,[583, 48, 11, 576, 26, 573, 560],⟨areaIndex (5,8,9),true,(27041/250000)⟩⟩,
   .regular ⟨.polynomial 58,[26, 572, 565],⟨areaIndex (0,3,4),false,(742051/1000000)⟩⟩, .regular ⟨.polynomial 61,[27, 572, 565],⟨areaIndex (0,3,5),false,(792051/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[44, 13, 11],⟨areaIndex (0,1,3),true,(428989/1000000)⟩⟩, .regular ⟨.polynomial 52,[11, 606, 46],⟨areaIndex (0,2,9),true,(372187/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[611, 8, 586],⟨areaIndex (0,3,4),true,(408269/1000000)⟩⟩, .regular ⟨.polynomial 65,[14, 46, 56],⟨areaIndex (1,3,5),true,(706419/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 599, 60],⟨areaIndex (1,4,8),true,(380697/1000000)⟩⟩, .regular ⟨.polynomial 66,[12, 17, 9],⟨areaIndex (1,4,9),true,(112131/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(112131/250000)⟩, ⟨areaIndex (1,4,8),true,(380697/1000000)⟩, ⟨areaIndex (1,3,5),true,(706419/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(408269/1000000)⟩, ⟨areaIndex (0,2,9),true,(372187/1000000)⟩, ⟨areaIndex (0,1,3),true,(428989/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(792051/1000000)⟩, ⟨areaIndex (0,3,4),false,(742051/1000000)⟩, ⟨areaIndex (5,8,9),true,(27041/250000)⟩,
   ⟨areaIndex (5,7,9),true,(187113/1000000)⟩, ⟨areaIndex (4,7,9),true,(193177/1000000)⟩, ⟨areaIndex (2,7,8),true,(1309/12500)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 25,[594, 51, 10],⟨areaIndex (2,4,9),true,(89627/200000)⟩⟩, .regular ⟨.polynomial 26,[589, 586, 9],⟨areaIndex (3,5,9),true,(73541/250000)⟩⟩,
   .support 54 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [35, 41] ⟨areaIndex (0,1,4),true,(131051/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[58, 604, 45, 53, 582, 43],⟨areaIndex (0,5,7),false,(424049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[59, 605, 46, 54, 629, 42],⟨areaIndex (1,5,7),false,(28109/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[583, 23, 616, 55, 17, 6, 587],⟨areaIndex (4,7,8),true,(6359/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[584, 24, 617, 56, 60, 35, 14],⟨areaIndex (5,7,8),true,(45027/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[584, 58, 618, 23, 10, 43, 596],⟨areaIndex (3,4,7),true,(91847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[585, 59, 619, 24, 39, 43, 6],⟨areaIndex (3,5,7),true,(379159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[586, 60, 620, 25, 624, 30, 594],⟨areaIndex (3,7,8),true,(102047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[17, 600, 22, 625, 14, 606, 9],⟨areaIndex (2,8,9),true,(86249/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[584, 3, 24, 28, 584],⟨areaIndex (1,4,7),false,(45409/125000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(45409/125000)⟩, ⟨areaIndex (2,8,9),true,(86249/500000)⟩, ⟨areaIndex (3,7,8),true,(102047/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(379159/1000000)⟩, ⟨areaIndex (3,4,7),true,(91847/250000)⟩, ⟨areaIndex (5,7,8),true,(45027/250000)⟩,
   ⟨areaIndex (4,7,8),true,(6359/40000)⟩, ⟨areaIndex (1,5,7),false,(28109/62500)⟩, ⟨areaIndex (0,5,7),false,(424049/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(131051/1000000)⟩, ⟨areaIndex (3,5,9),true,(73541/250000)⟩, ⟨areaIndex (2,4,9),true,(89627/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[585, 602, 13, 56, 593, 592],⟨areaIndex (0,1,8),false,(550949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[586, 603, 14, 57, 638, 44, 627],⟨areaIndex (0,5,8),true,(46519/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[53, 8, 615, 27, 594, 55],⟨areaIndex (0,4,7),false,(15779/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[54, 9, 616, 28, 37, 51, 36],⟨areaIndex (2,3,7),true,(199587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[55, 10, 617, 29, 623, 15, 5],⟨areaIndex (2,7,9),true,(162313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[586, 9, 611, 1, 645, 22, 14],⟨areaIndex (0,1,7),true,(27619/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[587, 10, 612, 2, 41, 20, 621],⟨areaIndex (1,5,7),true,(86759/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[588, 11, 613, 3, 588],⟨areaIndex (3,4,7),false,(568731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[589, 12, 614, 4, 556, 612],⟨areaIndex (3,5,7),false,(115469/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[557, 12, 36, 5, 590, 41],⟨areaIndex (2,4,7),false,(286153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[59, 16, 33, 616, 618, 611, 607],⟨areaIndex (3,7,9),true,(31417/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[3, 17, 13, 613, 629, 40],⟨areaIndex (1,3,8),true,(153523/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(153523/1000000)⟩, ⟨areaIndex (3,7,9),true,(31417/250000)⟩, ⟨areaIndex (2,4,7),false,(286153/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(115469/200000)⟩, ⟨areaIndex (3,4,7),false,(568731/1000000)⟩, ⟨areaIndex (1,5,7),true,(86759/500000)⟩,
   ⟨areaIndex (0,1,7),true,(27619/200000)⟩, ⟨areaIndex (2,7,9),true,(162313/1000000)⟩, ⟨areaIndex (2,3,7),true,(199587/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(15779/40000)⟩, ⟨areaIndex (0,5,8),true,(46519/200000)⟩, ⟨areaIndex (0,1,8),false,(550949/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[4, 18, 14, 614, 60, 8],⟨areaIndex (2,3,8),true,(160653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[590, 607, 610, 615, 44, 39, 636],⟨areaIndex (0,7,8),true,(105739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[5, 19, 16, 614, 33, 640, 11],⟨areaIndex (0,4,8),false,(269233/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, false⟩,[6, 20, 17, 615, 33, 23],⟨areaIndex (0,5,8),false,(74097/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[7, 21, 18, 616, 601, 631, 16],⟨areaIndex (1,4,8),false,(624409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[8, 22, 19, 617, 601, 24],⟨areaIndex (1,5,8),false,(145509/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[9, 23, 20, 618, 599, 50, 8],⟨areaIndex (2,4,8),false,(148973/250000)⟩⟩, .regular ⟨.polynomial 29,[42, 21],⟨areaIndex (2,3,4),true,(713617/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[43, 22],⟨areaIndex (2,3,5),true,(713617/1000000)⟩⟩, .regular ⟨.polynomial 31,[15, 52, 50],⟨areaIndex (0,1,3),true,(429149/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 8, 635],⟨areaIndex (0,1,8),true,(168417/500000)⟩⟩, .regular ⟨.polynomial 33,[51, 54, 19],⟨areaIndex (0,2,3),true,(453289/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(453289/1000000)⟩, ⟨areaIndex (0,1,8),true,(168417/500000)⟩, ⟨areaIndex (0,1,3),true,(429149/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(713617/1000000)⟩, ⟨areaIndex (2,3,4),true,(713617/1000000)⟩, ⟨areaIndex (2,4,8),false,(148973/250000)⟩,
   ⟨areaIndex (1,5,8),false,(145509/200000)⟩, ⟨areaIndex (1,4,8),false,(624409/1000000)⟩, ⟨areaIndex (0,5,8),false,(74097/125000)⟩,
   ⟨areaIndex (0,4,8),false,(269233/500000)⟩, ⟨areaIndex (0,7,8),true,(105739/1000000)⟩, ⟨areaIndex (2,3,8),true,(160653/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 67,[52, 647, 19],⟨areaIndex (0,2,9),true,(186271/500000)⟩⟩, .regular ⟨.polynomial 67,[614, 648, 20],⟨areaIndex (0,2,7),false,(438687/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[653, 24, 626],⟨areaIndex (0,3,5),true,(83719/200000)⟩⟩, .regular ⟨.polynomial 64,[56, 20, 30],⟨areaIndex (1,3,5),true,(353629/500000)⟩⟩,
   .regular ⟨.polynomial 35,[21, 641, 33],⟨areaIndex (1,5,8),true,(223313/500000)⟩⟩, .regular ⟨.polynomial 36,[577, 16, 629],⟨areaIndex (2,5,8),false,(653347/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[636, 53, 36],⟨areaIndex (2,4,8),true,(71339/200000)⟩⟩, .regular ⟨.polynomial 68,[637, 26, 53],⟨areaIndex (2,4,9),true,(44849/100000)⟩⟩,
   .regular ⟨.polynomial 38,[59, 27, 53],⟨areaIndex (2,5,9),true,(459231/1000000)⟩⟩, .regular ⟨.polynomial 60,[673, 6, 670, 9, 626],⟨areaIndex (0,2,5),true,(116679/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[674, 652, 43, 68, 627],⟨areaIndex (1,2,4),true,(113261/1000000)⟩⟩, .regular ⟨.polynomial 62,[0, 643, 654, 15, 614],⟨areaIndex (1,2,3),true,(23353/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(23353/250000)⟩, ⟨areaIndex (1,2,4),true,(113261/1000000)⟩, ⟨areaIndex (0,2,5),true,(116679/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(459231/1000000)⟩, ⟨areaIndex (2,4,9),true,(44849/100000)⟩, ⟨areaIndex (2,4,8),true,(71339/200000)⟩,
   ⟨areaIndex (2,5,8),false,(653347/1000000)⟩, ⟨areaIndex (1,5,8),true,(223313/500000)⟩, ⟨areaIndex (1,3,5),true,(353629/500000)⟩,
   ⟨areaIndex (0,3,5),true,(83719/200000)⟩, ⟨areaIndex (0,2,7),false,(438687/1000000)⟩, ⟨areaIndex (0,2,9),true,(186271/500000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 40,[12, 637, 51, 644, 617],⟨areaIndex (0,3,9),true,(2983/15625)⟩⟩, .regular ⟨.polynomial 8,[1, 638, 655, 645, 618],⟨areaIndex (1,3,9),true,(107431/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 40, 34, 640, 30],⟨areaIndex (2,3,8),true,(4017/25000)⟩⟩, .regular ⟨.polynomial 63,[672, 643, 665, 19, 58],⟨areaIndex (2,4,5),true,(58191/500000)⟩⟩,
   .regular ⟨.polynomial 12,[20, 663, 641, 68, 648, 66, 619],⟨areaIndex (0,3,7),true,(68341/500000)⟩⟩, .regular ⟨.polynomial 69,[642, 18, 53, 668, 3, 65, 626],⟨areaIndex (0,8,9),true,(180253/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[62, 663, 43, 35, 9, 655, 12],⟨areaIndex (1,7,9),true,(126577/1000000)⟩⟩, .regular ⟨.polynomial 15,[45, 8, 656, 23, 31, 649, 24],⟨areaIndex (1,3,7),true,(154729/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[22, 650, 59, 665, 53, 40, 629],⟨areaIndex (0,2,7),true,(58761/500000)⟩⟩, .regular ⟨.polynomial 16,[649, 666, 660, 41, 17, 651, 630],⟨areaIndex (2,5,7),true,(21989/200000)⟩⟩,
   .regular ⟨.polynomial 48,[679, 49, 652, 19, 1, 650, 594],⟨areaIndex (0,4,7),true,(2897/20000)⟩⟩, .regular ⟨.polynomial 70,[680, 57, 15, 20, 22, 651, 595],⟨areaIndex (0,4,9),true,(62983/200000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(62983/200000)⟩, ⟨areaIndex (0,4,7),true,(2897/20000)⟩, ⟨areaIndex (2,5,7),true,(21989/200000)⟩,
   ⟨areaIndex (0,2,7),true,(58761/500000)⟩, ⟨areaIndex (1,3,7),true,(154729/1000000)⟩, ⟨areaIndex (1,7,9),true,(126577/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(180253/1000000)⟩, ⟨areaIndex (0,3,7),true,(68341/500000)⟩, ⟨areaIndex (2,4,5),true,(58191/500000)⟩,
   ⟨areaIndex (2,3,8),true,(4017/25000)⟩, ⟨areaIndex (1,3,9),true,(107431/1000000)⟩, ⟨areaIndex (0,3,9),true,(2983/15625)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 50,[13, 51, 654, 20, 669, 652, 596],⟨areaIndex (1,4,7),true,(64701/500000)⟩⟩, .regular ⟨.polynomial 57,[25, 645, 22, 18, 15, 651, 597],⟨areaIndex (0,4,8),true,(111531/500000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 56, 30, 663, 15, 52, 635],⟨areaIndex (2,7,8),true,(104801/1000000)⟩⟩, .regular ⟨.polynomial 18,[669, 674, 66, 8, 60, 40, 644],⟨areaIndex (4,7,9),true,(19371/100000)⟩⟩,
   .regular ⟨.polynomial 19,[24, 675, 25, 9, 689, 41, 645],⟨areaIndex (5,7,9),true,(46927/250000)⟩⟩, .regular ⟨.polynomial 51,[657, 54, 13, 650, 32, 647, 634],⟨areaIndex (5,8,9),true,(108243/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[32, 646, 639],⟨areaIndex (0,3,4),false,(741349/1000000)⟩⟩, .regular ⟨.polynomial 61,[33, 646, 639],⟨areaIndex (0,3,5),false,(791349/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[50, 15, 12],⟨areaIndex (0,1,3),true,(214753/500000)⟩⟩, .regular ⟨.polynomial 71,[51, 680, 14],⟨areaIndex (0,1,9),true,(44709/125000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 17, 54],⟨areaIndex (0,2,3),true,(453791/1000000)⟩⟩, .regular ⟨.polynomial 72,[33, 56, 665],⟨areaIndex (0,2,4),false,(370081/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,2,4),false,(370081/500000)⟩, ⟨areaIndex (0,2,3),true,(453791/1000000)⟩, ⟨areaIndex (0,1,9),true,(44709/125000)⟩,
   ⟨areaIndex (0,1,3),true,(214753/500000)⟩, ⟨areaIndex (0,3,5),false,(791349/1000000)⟩, ⟨areaIndex (0,3,4),false,(741349/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(108243/1000000)⟩, ⟨areaIndex (5,7,9),true,(46927/250000)⟩, ⟨areaIndex (4,7,9),true,(19371/100000)⟩,
   ⟨areaIndex (2,7,8),true,(104801/1000000)⟩, ⟨areaIndex (0,4,8),true,(111531/500000)⟩, ⟨areaIndex (1,4,7),true,(64701/500000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 52,[15, 683, 55],⟨areaIndex (0,2,9),true,(74567/200000)⟩⟩, .regular ⟨.polynomial 22,[688, 11, 663],⟨areaIndex (0,3,4),true,(204531/500000)⟩⟩,
   .regular ⟨.polynomial 65,[18, 55, 65],⟨areaIndex (1,3,5),true,(353703/500000)⟩⟩, .regular ⟨.polynomial 24,[14, 676, 69],⟨areaIndex (1,4,8),true,(381377/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[15, 21, 12],⟨areaIndex (1,4,9),true,(449689/1000000)⟩⟩, .regular ⟨.polynomial 73,[671, 14, 71],⟨areaIndex (2,4,8),true,(44597/125000)⟩⟩,
   .regular ⟨.polynomial 25,[672, 61, 14],⟨areaIndex (2,4,9),true,(449023/1000000)⟩⟩, .regular ⟨.polynomial 59,[21, 16, 72],⟨areaIndex (2,5,8),true,(197427/500000)⟩⟩,
   .regular ⟨.polynomial 74,[22, 63, 15],⟨areaIndex (2,5,9),true,(229983/500000)⟩⟩, .regular ⟨.polynomial 26,[669, 666, 15],⟨areaIndex (3,5,9),true,(294243/1000000)⟩⟩,
   .support 54 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [47, 53] ⟨areaIndex (0,1,4),true,(3281/25000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[664, 27, 30, 65, 697, 686, 675],⟨areaIndex (4,5,7),true,(97279/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(97279/1000000)⟩, ⟨areaIndex (0,1,4),true,(3281/25000)⟩, ⟨areaIndex (3,5,9),true,(294243/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(229983/500000)⟩, ⟨areaIndex (2,5,8),true,(197427/500000)⟩, ⟨areaIndex (2,4,9),true,(449023/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(44597/125000)⟩, ⟨areaIndex (1,4,9),true,(449689/1000000)⟩, ⟨areaIndex (1,4,8),true,(381377/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(353703/500000)⟩, ⟨areaIndex (0,3,4),true,(204531/500000)⟩, ⟨areaIndex (0,2,9),true,(74567/200000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[71, 685, 58, 66, 663, 56],⟨areaIndex (0,5,7),false,(105829/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,1,5, false⟩,[72, 686, 59, 67, 710, 55],⟨areaIndex (1,5,7),false,(224703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[664, 31, 697, 68, 24, 10, 668],⟨areaIndex (4,7,8),true,(9957/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[665, 32, 698, 69, 73, 46, 21],⟨areaIndex (5,7,8),true,(180573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[665, 71, 699, 31, 14, 56, 677],⟨areaIndex (3,4,7),true,(18383/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[666, 72, 700, 32, 50, 56, 7],⟨areaIndex (3,5,7),true,(15181/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[667, 73, 701, 33, 705, 39, 675],⟨areaIndex (3,7,8),true,(102069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[24, 681, 29, 706, 21, 41, 14],⟨areaIndex (1,8,9),true,(90879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[25, 682, 30, 707, 19, 688, 13],⟨areaIndex (2,8,9),true,(86383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,1, true⟩,[666, 4, 32, 37, 674, 673],⟨areaIndex (0,1,7),false,(33471/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[667, 5, 33, 38, 719, 55, 708],⟨areaIndex (0,5,7),true,(70297/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[668, 6, 34, 39, 668],⟨areaIndex (1,4,7),false,(90713/250000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(90713/250000)⟩, ⟨areaIndex (0,5,7),true,(70297/500000)⟩, ⟨areaIndex (0,1,7),false,(33471/100000)⟩,
   ⟨areaIndex (2,8,9),true,(86383/500000)⟩, ⟨areaIndex (1,8,9),true,(90879/500000)⟩, ⟨areaIndex (3,7,8),true,(102069/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(15181/40000)⟩, ⟨areaIndex (3,4,7),true,(18383/50000)⟩, ⟨areaIndex (5,7,8),true,(180573/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(9957/62500)⟩, ⟨areaIndex (1,5,7),false,(224703/500000)⟩, ⟨areaIndex (0,5,7),false,(105829/250000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,1, true⟩,[669, 686, 20, 72, 677, 676],⟨areaIndex (0,1,8),false,(110177/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[670, 687, 21, 73, 722, 58, 711],⟨areaIndex (0,5,8),true,(233271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[671, 688, 22, 74, 671],⟨areaIndex (1,3,8),false,(25679/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[70, 12, 700, 38, 679, 72],⟨areaIndex (0,4,7),false,(393663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[71, 13, 701, 39, 52, 68, 49],⟨areaIndex (2,3,7),true,(99863/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[72, 14, 702, 40, 708, 22, 8],⟨areaIndex (2,7,9),true,(162557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,3, false⟩,[72, 14, 703, 83, 683, 63, 717],⟨areaIndex (0,3,7),false,(9117/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,8, false⟩,[73, 15, 704, 84, 6, 5],⟨areaIndex (0,7,8),false,(9977/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[673, 15, 698, 3, 732, 35, 21],⟨areaIndex (0,1,7),true,(138201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[674, 16, 699, 4, 674],⟨areaIndex (2,3,7),false,(200329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,9, true⟩,[675, 17, 700, 5, 674, 673],⟨areaIndex (2,7,9),false,(436217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[676, 18, 701, 6, 676],⟨areaIndex (3,4,7),false,(35537/62500)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(35537/62500)⟩, ⟨areaIndex (2,7,9),false,(436217/1000000)⟩, ⟨areaIndex (2,3,7),false,(200329/500000)⟩,
   ⟨areaIndex (0,1,7),true,(138201/1000000)⟩, ⟨areaIndex (0,7,8),false,(9977/31250)⟩, ⟨areaIndex (0,3,7),false,(9117/25000)⟩,
   ⟨areaIndex (2,7,9),true,(162557/1000000)⟩, ⟨areaIndex (2,3,7),true,(99863/500000)⟩, ⟨areaIndex (0,4,7),false,(393663/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(25679/62500)⟩, ⟨areaIndex (0,5,8),true,(233271/1000000)⟩, ⟨areaIndex (0,1,8),false,(110177/200000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[677, 19, 702, 7, 644, 700],⟨areaIndex (3,5,7),false,(18037/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,9, false⟩,[678, 20, 703, 8, 677, 674],⟨areaIndex (3,7,9),false,(33341/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, false⟩,[646, 20, 52, 9, 679, 58],⟨areaIndex (2,4,7),false,(142807/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[647, 21, 53, 10, 647],⟨areaIndex (2,5,7),false,(327749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,7, false⟩,[648, 700, 32, 61, 11, 3],⟨areaIndex (3,7,8),false,(61563/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[82, 26, 50, 707, 709, 702, 698],⟨areaIndex (3,7,9),true,(7857/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[6, 27, 23, 704, 66, 67, 723],⟨areaIndex (1,2,8),true,(6047/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[7, 28, 24, 705, 721, 59],⟨areaIndex (1,3,8),true,(38403/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[681, 698, 701, 706, 63, 57, 727],⟨areaIndex (0,7,8),true,(105801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,4, false⟩,[8, 29, 26, 705, 50, 731, 17],⟨areaIndex (0,4,8),false,(268891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,4, false⟩,[9, 30, 27, 706, 691, 721, 22],⟨areaIndex (1,4,8),false,(624231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, false⟩,[10, 31, 28, 707, 691, 33],⟨areaIndex (1,5,8),false,(36369/50000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(36369/50000)⟩, ⟨areaIndex (1,4,8),false,(624231/1000000)⟩, ⟨areaIndex (0,4,8),false,(268891/500000)⟩,
   ⟨areaIndex (0,7,8),true,(105801/1000000)⟩, ⟨areaIndex (1,3,8),true,(38403/250000)⟩, ⟨areaIndex (1,2,8),true,(6047/62500)⟩,
   ⟨areaIndex (3,7,9),true,(7857/62500)⟩, ⟨areaIndex (3,7,8),false,(61563/250000)⟩, ⟨areaIndex (2,5,7),false,(327749/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(142807/500000)⟩, ⟨areaIndex (3,7,9),false,(33341/62500)⟩, ⟨areaIndex (3,5,7),false,(18037/31250)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[11, 32, 29, 708, 689, 68, 9],⟨areaIndex (2,4,8),false,(595661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,7, true⟩,[12, 33, 30, 709, 13, 37],⟨areaIndex (4,7,8),false,(14369/40000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(14369/40000)⟩, ⟨areaIndex (2,4,8),false,(595661/1000000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(214753/500000)⟩, ⟨areaIndex (0,1,3),false,(694942184587/1000000000000)⟩,
   ⟨areaIndex (0,1,4),true,(3281/25000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(138201/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(33471/100000)⟩, ⟨areaIndex (0,1,8),true,(168417/500000)⟩, ⟨areaIndex (0,1,8),false,(110177/200000)⟩,
   ⟨areaIndex (0,1,9),true,(44709/125000)⟩, ⟨areaIndex (0,1,9),false,(102473697730159/157000000000000)⟩, ⟨areaIndex (0,2,3),true,(453791/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(215003502531/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(370081/500000)⟩, ⟨areaIndex (0,2,5),true,(116679/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(58761/500000)⟩, ⟨areaIndex (0,2,7),false,(438687/1000000)⟩, ⟨areaIndex (0,3,4),true,(204531/500000)⟩,
   ⟨areaIndex (0,3,4),false,(741349/1000000)⟩, ⟨areaIndex (0,3,5),true,(83719/200000)⟩, ⟨areaIndex (0,3,5),false,(791349/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(68341/500000)⟩, ⟨areaIndex (0,3,7),false,(9117/25000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(2983/15625)⟩, ⟨areaIndex (0,3,9),false,(392867/500000)⟩, ⟨areaIndex (0,4,7),true,(2897/20000)⟩,
   ⟨areaIndex (0,4,8),true,(111531/500000)⟩, ⟨areaIndex (0,4,8),false,(268891/500000)⟩, ⟨areaIndex (0,4,9),true,(62983/200000)⟩,
   ⟨areaIndex (0,5,7),true,(70297/500000)⟩, ⟨areaIndex (0,5,7),false,(105829/250000)⟩, ⟨areaIndex (0,5,8),true,(233271/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(105801/1000000)⟩, ⟨areaIndex (0,7,8),false,(9977/31250)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(180253/1000000)⟩, ⟨areaIndex (1,2,4),true,(113261/1000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(6047/62500)⟩, ⟨areaIndex (1,3,4),false,(885241/1000000)⟩, ⟨areaIndex (1,3,5),true,(353703/500000)⟩,
   ⟨areaIndex (1,3,5),false,(989327413/1000000000)⟩, ⟨areaIndex (1,3,7),true,(154729/1000000)⟩, ⟨areaIndex (1,3,8),true,(38403/250000)⟩,
   ⟨areaIndex (1,3,8),false,(25679/62500)⟩, ⟨areaIndex (1,4,5),true,(114759/1000000)⟩, ⟨areaIndex (1,4,5),false,(285257/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(64701/500000)⟩, ⟨areaIndex (1,4,7),false,(90713/250000)⟩, ⟨areaIndex (1,4,8),true,(381377/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(624231/1000000)⟩, ⟨areaIndex (1,5,8),true,(223313/500000)⟩, ⟨areaIndex (1,5,8),false,(36369/50000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(90879/500000)⟩, ⟨areaIndex (2,3,4),true,(713617/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(861317587/1000000000)⟩, ⟨areaIndex (2,3,5),true,(713617/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(99863/500000)⟩, ⟨areaIndex (2,3,7),false,(200329/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(44597/125000)⟩, ⟨areaIndex (2,4,8),false,(595661/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(449023/1000000)⟩, ⟨areaIndex (2,4,9),false,(129246007909/157000000000)⟩, ⟨areaIndex (2,5,7),true,(21989/200000)⟩,
   ⟨areaIndex (2,5,7),false,(327749/1000000)⟩, ⟨areaIndex (2,5,9),true,(229983/500000)⟩, ⟨areaIndex (2,5,9),false,(35729857/39250000)⟩,
   ⟨areaIndex (2,7,9),true,(162557/1000000)⟩, ⟨areaIndex (2,7,9),false,(436217/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(18383/50000)⟩, ⟨areaIndex (3,4,7),false,(35537/62500)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(15181/40000)⟩, ⟨areaIndex (3,5,7),false,(18037/31250)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(294243/1000000)⟩, ⟨areaIndex (3,5,9),false,(824402563/1000000000)⟩, ⟨areaIndex (3,7,8),true,(102069/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(61563/250000)⟩, ⟨areaIndex (3,7,9),true,(7857/62500)⟩, ⟨areaIndex (3,7,9),false,(33341/62500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(9957/62500)⟩, ⟨areaIndex (4,7,8),false,(14369/40000)⟩,
   ⟨areaIndex (4,7,9),true,(19371/100000)⟩]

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
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hsub : exported.all (state57.contains) = true := by decide +kernel
  intro e he
  exact hb58 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpmppmStage0
