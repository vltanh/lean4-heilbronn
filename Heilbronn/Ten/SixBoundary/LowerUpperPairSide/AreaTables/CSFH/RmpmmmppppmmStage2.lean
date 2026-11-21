module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmmppppmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppmmStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((49509/250000),(721/1000)), ((23193/200000),(201211/500000)), ((105893/250000),(881577/1000000)), ((306551/500000),(907/1000)), ((163999/500000),(81027/100000)), ((306551/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((115569/250000),(26663/31250)), ((76391/500000),(568103/1000000)), ((23193/200000),(674943/1000000)), ((86269/250000),(448109/500000)), ((71/100),(1)), ((121467/1000000),(591411/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(812503/1000000)⟩, ⟨areaIndex (2,7,9),false,(80692304329/250000000000)⟩, ⟨areaIndex (2,4,9),false,(316475757457/500000000000)⟩,
   ⟨areaIndex (2,3,4),false,(331556809/500000000)⟩, ⟨areaIndex (1,5,9),false,(190523595323/200000000000)⟩, ⟨areaIndex (1,4,9),false,(858279987589/1000000000000)⟩,
   ⟨areaIndex (1,4,5),false,(81027/100000)⟩, ⟨areaIndex (1,3,5),false,(197843051/200000000)⟩, ⟨areaIndex (1,2,5),false,(191403/250000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(16245184257/25000000000)⟩, ⟨areaIndex (0,3,5),false,(200491/250000)⟩,
   ⟨areaIndex (0,3,4),false,(166455795533/250000000000)⟩, ⟨areaIndex (0,2,9),false,(166527432023/250000000000)⟩, ⟨areaIndex (0,2,5),false,(176748254307/250000000000)⟩,
   ⟨areaIndex (0,2,4),false,(216863911737/250000000000)⟩, ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩, ⟨areaIndex (0,1,9),false,(141194442323/200000000000)⟩,
   ⟨areaIndex (0,1,4),false,(87060051/125000000)⟩, ⟨areaIndex (0,1,3),false,(198962623/250000000)⟩, ⟨areaIndex (0,1,2),false,(138001563/250000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(163999/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(12272430639/125000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(306551/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(177331573/500000000)⟩,
   ⟨areaIndex (0,2,3),true,(46730791969/125000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(24616912869/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (812503/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (80692304329/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (316475757457/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (331556809/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190523595323/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (858279987589/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (81027/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197843051/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (191403/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (16245184257/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (200491/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (166455795533/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (166527432023/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (176748254307/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (216863911737/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (442486661/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (141194442323/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (87060051/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (198962623/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (138001563/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (163999/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (12272430639/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (306551/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (177331573/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (46730791969/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (24616912869/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 9 2 3 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 1 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,1,7,9)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,2,7,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (1,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((878533/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,1,9) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,4,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,3,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (3,5,9) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 7 0 1 3 4

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 4 8 1 2 3 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 4 8 1 3 5 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 5 9 0 1 4 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 7 9 0 1 3 4

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,1,4,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,2,4,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,4,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,4,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .fan (2,4,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 4 3 5 8 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (3,5,8,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 7 1 3 4 5

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,2,4) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (4,5,7) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 4 7 1 2 3 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (4,5,8,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 0 7 2 3 5 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 1 8 2 3 4 5

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 7 8 1 2 3 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,2,3,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (1,4,7,9)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,7,8,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def terms58 : SignedPoly := [((1),[(3,5,9),(0,3,5)]), ((-1156/625),[(3,5,9)]), ((-1156/625),[(0,3,9)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 5) (b := 0)
        (c := 1) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (1,3,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   clause58_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[18, 51, 41],⟨areaIndex (0,1,8),false,(510481/1000000)⟩⟩, .regular ⟨.polynomial 1,[41, 40, 23],⟨areaIndex (1,5,9),true,(284179/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[65, 46, 62, 49, 21],⟨areaIndex (1,2,5),true,(104247/1000000)⟩⟩, .regular ⟨.polynomial 3,[66, 41, 59, 50, 19],⟨areaIndex (1,2,4),true,(141131/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 37, 60, 40, 7],⟨areaIndex (0,2,7),true,(102171/1000000)⟩⟩, .regular ⟨.polynomial 5,[42, 38, 41, 39, 8],⟨areaIndex (2,5,7),true,(35833/250000)⟩⟩,
   .regular ⟨.polynomial 6,[68, 32, 60, 48, 13],⟨areaIndex (0,3,9),true,(148119/1000000)⟩⟩, .regular ⟨.polynomial 7,[67, 44, 61, 4, 14],⟨areaIndex (0,2,5),true,(94647/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[52, 29, 6, 35, 8],⟨areaIndex (1,5,8),true,(102703/1000000)⟩⟩, .regular ⟨.polynomial 9,[46, 30, 41, 36, 9],⟨areaIndex (2,5,8),true,(11137/100000)⟩⟩,
   .regular ⟨.polynomial 10,[48, 58, 43, 3, 46, 60, 23],⟨areaIndex (3,4,7),true,(19717/200000)⟩⟩, .regular ⟨.polynomial 11,[50, 67, 59, 7, 69, 44, 13],⟨areaIndex (0,1,7),true,(113841/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(113841/1000000)⟩, ⟨areaIndex (3,4,7),true,(19717/200000)⟩, ⟨areaIndex (2,5,8),true,(11137/100000)⟩,
   ⟨areaIndex (1,5,8),true,(102703/1000000)⟩, ⟨areaIndex (0,2,5),true,(94647/1000000)⟩, ⟨areaIndex (0,3,9),true,(148119/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(35833/250000)⟩, ⟨areaIndex (0,2,7),true,(102171/1000000)⟩, ⟨areaIndex (1,2,4),true,(141131/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(104247/1000000)⟩, ⟨areaIndex (1,5,9),true,(284179/1000000)⟩, ⟨areaIndex (0,1,8),false,(510481/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 60, 66, 51, 72, 37, 31],⟨areaIndex (5,7,9),true,(23023/200000)⟩⟩, .regular ⟨.polynomial 13,[51, 61, 68, 44, 69, 38, 29],⟨areaIndex (4,7,9),true,(95909/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 62, 53],⟨areaIndex (0,1,9),true,(299841/1000000)⟩⟩, .regular ⟨.polynomial 15,[10, 63, 46],⟨areaIndex (0,2,9),true,(288171/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[57, 7, 40],⟨areaIndex (1,4,5),true,(288703/1000000)⟩⟩, .regular ⟨.polynomial 17,[53, 50, 6],⟨areaIndex (2,3,4),true,(56917/200000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 49, 5],⟨areaIndex (2,5,9),true,(351447/1000000)⟩⟩, .regular ⟨.polynomial 19,[74],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 20,[81],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(648553/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[52],⟨areaIndex (3,5,9),false,(785533/1000000)⟩⟩, .regular ⟨.polynomial 23,[70],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(785533/1000000)⟩, ⟨areaIndex (4,5,9),false,(648553/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,5,9),true,(351447/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(56917/200000)⟩, ⟨areaIndex (1,4,5),true,(288703/1000000)⟩, ⟨areaIndex (0,2,9),true,(288171/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(299841/1000000)⟩, ⟨areaIndex (4,7,9),true,(95909/1000000)⟩, ⟨areaIndex (5,7,9),true,(23023/200000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[43, 66, 76, 84, 85, 31],⟨areaIndex (1,5,8),false,(72683/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,2, true⟩,[43, 65, 74, 14, 89, 39],⟨areaIndex (0,2,7),false,(478361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[40, 58, 75, 22, 82, 9, 55],⟨areaIndex (3,4,7),true,(145717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[41, 59, 76, 23, 82, 65, 54],⟨areaIndex (3,5,7),true,(16847/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[42, 60, 77, 24, 78, 19, 50],⟨areaIndex (5,7,8),true,(23891/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[36, 54, 21, 71, 77, 12, 67],⟨areaIndex (2,3,8),true,(16367/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[37, 55, 22, 72, 77, 64, 25],⟨areaIndex (2,7,8),true,(12347/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[38, 56, 23, 73, 75, 4, 3],⟨areaIndex (3,7,8),true,(399/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[39, 57, 24, 74, 75, 61, 59],⟨areaIndex (3,8,9),true,(8481/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[37, 6, 67, 70, 10, 78, 17],⟨areaIndex (1,5,7),true,(327217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[38, 7, 68, 71, 10, 65],⟨areaIndex (3,5,7),false,(639549/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(639549/1000000)⟩, ⟨areaIndex (1,5,7),true,(327217/1000000)⟩, ⟨areaIndex (3,8,9),true,(8481/62500)⟩,
   ⟨areaIndex (3,7,8),true,(399/3125)⟩, ⟨areaIndex (2,7,8),true,(12347/125000)⟩, ⟨areaIndex (2,3,8),true,(16367/50000)⟩,
   ⟨areaIndex (5,7,8),true,(23891/250000)⟩, ⟨areaIndex (3,5,7),true,(16847/50000)⟩, ⟨areaIndex (3,4,7),true,(145717/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(478361/1000000)⟩, ⟨areaIndex (1,5,8),false,(72683/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[38, 22, 67, 69, 99, 97, 21],⟨areaIndex (0,1,7),true,(471/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 7, 4, 64, 81, 2],⟨areaIndex (1,5,8),true,(69597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[16, 59, 61, 62, 99, 98, 23],⟨areaIndex (0,1,8),true,(149331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[17, 60, 62, 63, 95, 31, 23],⟨areaIndex (0,2,8),true,(79841/500000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 10],⟨areaIndex (2,3,5),true,(70119/100000)⟩⟩, .regular ⟨.polynomial 0,[2, 92, 82],⟨areaIndex (0,1,4),true,(335331/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 90, 81],⟨areaIndex (0,1,9),true,(4209/12500)⟩⟩, .regular ⟨.polynomial 27,[84, 5, 67],⟨areaIndex (1,4,5),true,(162597/500000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 83, 31],⟨areaIndex (1,5,9),true,(133833/250000)⟩⟩, .regular ⟨.polynomial 28,[81, 78, 17],⟨areaIndex (2,3,4),true,(331717/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[73, 12, 67],⟨areaIndex (3,5,9),true,(10053/31250)⟩⟩, .regular ⟨.polynomial 5,[6, 80, 83, 81, 50],⟨areaIndex (2,5,7),true,(144341/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(144341/1000000)⟩, ⟨areaIndex (3,5,9),true,(10053/31250)⟩, ⟨areaIndex (2,3,4),true,(331717/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(133833/250000)⟩, ⟨areaIndex (1,4,5),true,(162597/500000)⟩, ⟨areaIndex (0,1,9),true,(4209/12500)⟩,
   ⟨areaIndex (0,1,4),true,(335331/1000000)⟩, ⟨areaIndex (2,3,5),true,(70119/100000)⟩, ⟨areaIndex (0,2,8),true,(79841/500000)⟩,
   ⟨areaIndex (0,1,8),true,(149331/1000000)⟩, ⟨areaIndex (1,5,8),true,(69597/500000)⟩, ⟨areaIndex (0,1,7),true,(471/3125)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[95, 78, 92, 2, 23],⟨areaIndex (1,3,4),true,(252837/1000000)⟩⟩, .regular ⟨.polynomial 7,[109, 8, 103, 25, 56],⟨areaIndex (0,2,5),true,(144611/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[110, 3, 104, 5, 57],⟨areaIndex (0,5,9),true,(181229/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 21, 3, 78, 15],⟨areaIndex (2,5,8),true,(125763/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[114, 85, 107, 98, 10, 88, 31],⟨areaIndex (0,2,7),true,(110993/1000000)⟩⟩, .regular ⟨.polynomial 34,[100, 77, 12, 94, 29, 82, 60],⟨areaIndex (2,4,8),true,(118381/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 95, 9, 83, 96, 78, 61],⟨areaIndex (4,8,9),true,(53401/500000)⟩⟩, .regular ⟨.polynomial 36,[13, 76, 96, 4, 106, 10, 33],⟨areaIndex (0,1,8),true,(150837/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 104, 111, 95, 14, 81, 36],⟨areaIndex (4,7,9),true,(111853/1000000)⟩⟩, .regular ⟨.polynomial 12,[101, 105, 111, 96, 117, 82, 37],⟨areaIndex (5,7,9),true,(25413/200000)⟩⟩,
   .regular ⟨.polynomial 38,[2, 109, 99],⟨areaIndex (0,1,4),true,(336837/1000000)⟩⟩, .regular ⟨.polynomial 39,[19, 110, 5],⟨areaIndex (0,2,4),true,(371063/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(371063/1000000)⟩, ⟨areaIndex (0,1,4),true,(336837/1000000)⟩, ⟨areaIndex (5,7,9),true,(25413/200000)⟩,
   ⟨areaIndex (4,7,9),true,(111853/1000000)⟩, ⟨areaIndex (0,1,8),true,(150837/1000000)⟩, ⟨areaIndex (4,8,9),true,(53401/500000)⟩,
   ⟨areaIndex (2,4,8),true,(118381/1000000)⟩, ⟨areaIndex (0,2,7),true,(110993/1000000)⟩, ⟨areaIndex (2,5,8),true,(125763/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(181229/1000000)⟩, ⟨areaIndex (0,2,5),true,(144611/1000000)⟩, ⟨areaIndex (1,3,4),true,(252837/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[7, 108, 91],⟨areaIndex (0,2,9),true,(296993/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 9, 85],⟨areaIndex (2,4,5),true,(42143/125000)⟩⟩,
   .regular ⟨.polynomial 41,[95, 93, 5],⟨areaIndex (2,4,9),true,(297853/1000000)⟩⟩, .regular ⟨.polynomial 18,[15, 94, 5],⟨areaIndex (2,5,9),true,(182203/500000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (1,3,4),false,(663163/1000000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (4,5,9),false,(317797/500000)⟩⟩,
   .regular ⟨.polynomial 42,[20],⟨areaIndex (2,4,5),false,(668283/1000000)⟩⟩, .regular ⟨.polynomial 42,[5],⟨areaIndex (2,3,4),false,(82857/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[85, 107, 116, 31, 117, 30, 89],⟨areaIndex (5,7,8),true,(19817/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[82, 100, 117, 16, 124, 23, 97],⟨areaIndex (3,4,7),true,(152297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[83, 101, 118, 17, 123, 39, 36],⟨areaIndex (3,7,8),true,(4151/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[82, 98, 120, 124, 119, 96, 13],⟨areaIndex (7,8,9),true,(1939/20000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(1939/20000)⟩, ⟨areaIndex (3,7,8),true,(4151/31250)⟩, ⟨areaIndex (3,4,7),true,(152297/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(19817/200000)⟩, ⟨areaIndex (2,3,4),false,(82857/125000)⟩, ⟨areaIndex (2,4,5),false,(668283/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(317797/500000)⟩, ⟨areaIndex (1,3,4),false,(663163/1000000)⟩, ⟨areaIndex (2,5,9),true,(182203/500000)⟩,
   ⟨areaIndex (2,4,9),true,(297853/1000000)⟩, ⟨areaIndex (2,4,5),true,(42143/125000)⟩, ⟨areaIndex (0,2,9),true,(296993/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[78, 96, 34, 113, 119, 26, 31],⟨areaIndex (2,3,8),true,(336513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[79, 97, 35, 114, 119, 106, 25],⟨areaIndex (2,7,8),true,(24723/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[80, 98, 36, 115, 116, 102, 27],⟨areaIndex (3,8,9),true,(140597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 5, 108, 111, 51, 119, 31],⟨areaIndex (1,5,7),true,(83089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 6, 109, 112, 35, 14],⟨areaIndex (2,5,7),true,(1821/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 7, 110, 113, 52, 107],⟨areaIndex (3,5,7),false,(127889/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[80, 21, 109, 111, 141, 19, 35],⟨areaIndex (0,1,7),true,(164637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 10, 8, 106, 123, 3],⟨areaIndex (1,5,8),true,(7167/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 11, 9, 107, 39, 3],⟨areaIndex (2,5,8),true,(1623/12500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[15, 102, 26, 105, 22, 141, 38],⟨areaIndex (0,1,8),true,(164339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[16, 103, 27, 106, 22, 32, 21],⟨areaIndex (0,2,8),true,(200041/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 14],⟨areaIndex (2,3,5),true,(704827/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(704827/1000000)⟩, ⟨areaIndex (0,2,8),true,(200041/1000000)⟩, ⟨areaIndex (0,1,8),true,(164339/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(1623/12500)⟩, ⟨areaIndex (1,5,8),true,(7167/50000)⟩, ⟨areaIndex (0,1,7),true,(164637/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(127889/200000)⟩, ⟨areaIndex (2,5,7),true,(1821/12500)⟩, ⟨areaIndex (1,5,7),true,(83089/250000)⟩,
   ⟨areaIndex (3,8,9),true,(140597/1000000)⟩, ⟨areaIndex (2,7,8),true,(24723/250000)⟩, ⟨areaIndex (2,3,8),true,(336513/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 0,[2, 135, 125],⟨areaIndex (0,1,4),true,(350339/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 133, 124],⟨areaIndex (0,1,9),true,(350637/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[127, 6, 110],⟨areaIndex (1,4,5),true,(16467/50000)⟩⟩, .regular ⟨.polynomial 1,[11, 126, 29],⟨areaIndex (1,5,9),true,(552421/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[124, 121, 18],⟨areaIndex (2,3,4),true,(338297/1000000)⟩⟩, .regular ⟨.polynomial 43,[35, 8, 113],⟨areaIndex (2,4,5),true,(341221/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[117, 15, 111],⟨areaIndex (3,5,9),true,(326597/1000000)⟩⟩, .regular ⟨.polynomial 44,[151, 133, 5, 135, 95],⟨areaIndex (0,1,3),true,(126453/500000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 125, 128, 2, 24],⟨areaIndex (2,5,7),true,(73381/500000)⟩⟩, .regular ⟨.polynomial 30,[140, 123, 137, 4, 68],⟨areaIndex (1,3,4),true,(51457/200000)⟩⟩,
   .regular ⟨.polynomial 7,[154, 10, 148, 70, 101],⟨areaIndex (0,2,5),true,(144953/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 26, 2, 122, 17],⟨areaIndex (2,5,8),true,(130561/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(130561/1000000)⟩, ⟨areaIndex (0,2,5),true,(144953/1000000)⟩, ⟨areaIndex (1,3,4),true,(51457/200000)⟩,
   ⟨areaIndex (2,5,7),true,(73381/500000)⟩, ⟨areaIndex (0,1,3),true,(126453/500000)⟩, ⟨areaIndex (3,5,9),true,(326597/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(341221/1000000)⟩, ⟨areaIndex (2,3,4),true,(338297/1000000)⟩, ⟨areaIndex (1,5,9),true,(552421/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(16467/50000)⟩, ⟨areaIndex (0,1,9),true,(350637/1000000)⟩, ⟨areaIndex (0,1,4),true,(350339/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 45,[123, 33, 117, 7, 5, 42, 29],⟨areaIndex (3,8,9),true,(73191/500000)⟩⟩, .regular ⟨.polynomial 33,[5, 130, 152, 143, 12, 133, 32],⟨areaIndex (0,2,7),true,(123723/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[145, 122, 14, 139, 74, 127, 105],⟨areaIndex (2,4,8),true,(118723/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 140, 11, 128, 141, 123, 106],⟨areaIndex (4,8,9),true,(108869/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 148, 155, 139, 15, 125, 80],⟨areaIndex (4,7,9),true,(114363/1000000)⟩⟩, .regular ⟨.polynomial 39,[18, 152, 2],⟨areaIndex (0,2,4),true,(102941/250000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 150, 133],⟨areaIndex (0,2,9),true,(309723/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 7, 127],⟨areaIndex (2,4,5),true,(85571/250000)⟩⟩,
   .regular ⟨.polynomial 41,[137, 135, 3],⟨areaIndex (2,4,9),true,(300363/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 136, 47],⟨areaIndex (2,5,9),true,(366827/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[133, 9, 127],⟨areaIndex (3,5,9),true,(166191/500000)⟩⟩, .regular ⟨.polynomial 20,[22],⟨areaIndex (1,3,4),false,(649661/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(649661/1000000)⟩, ⟨areaIndex (3,5,9),true,(166191/500000)⟩, ⟨areaIndex (2,5,9),true,(366827/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(300363/1000000)⟩, ⟨areaIndex (2,4,5),true,(85571/250000)⟩, ⟨areaIndex (0,2,9),true,(309723/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(102941/250000)⟩, ⟨areaIndex (4,7,9),true,(114363/1000000)⟩, ⟨areaIndex (4,8,9),true,(108869/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(118723/1000000)⟩, ⟨areaIndex (0,2,7),true,(123723/1000000)⟩, ⟨areaIndex (3,8,9),true,(73191/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(633173/1000000)⟩⟩, .regular ⟨.polynomial 42,[20],⟨areaIndex (2,4,5),false,(661703/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[6],⟨areaIndex (2,3,4),false,(164429/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[128, 150, 159, 32, 160, 31, 132],⟨areaIndex (5,7,8),true,(99631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[125, 143, 160, 14, 167, 23, 140],⟨areaIndex (3,4,7),true,(2394/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[126, 144, 161, 15, 166, 40, 16],⟨areaIndex (3,7,8),true,(136913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[120, 138, 34, 155, 161, 25, 30],⟨areaIndex (2,3,8),true,(84591/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[121, 139, 35, 156, 161, 148, 22],⟨areaIndex (2,7,8),true,(9917/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 3, 149, 152, 92, 160, 29],⟨areaIndex (1,5,7),true,(333359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 150, 153, 33, 13],⟨areaIndex (2,5,7),true,(148059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 151, 154, 93, 148],⟨areaIndex (3,5,7),false,(318677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[121, 18, 150, 152, 182, 34, 33],⟨areaIndex (0,1,7),true,(33733/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(33733/200000)⟩, ⟨areaIndex (3,5,7),false,(318677/500000)⟩, ⟨areaIndex (2,5,7),true,(148059/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(333359/1000000)⟩, ⟨areaIndex (2,7,8),true,(9917/100000)⟩, ⟨areaIndex (2,3,8),true,(84591/250000)⟩,
   ⟨areaIndex (3,7,8),true,(136913/1000000)⟩, ⟨areaIndex (3,4,7),true,(2394/15625)⟩, ⟨areaIndex (5,7,8),true,(99631/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(164429/250000)⟩, ⟨areaIndex (2,4,5),false,(661703/1000000)⟩, ⟨areaIndex (4,5,9),false,(633173/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 8, 6, 147, 164, 3],⟨areaIndex (1,5,8),true,(72241/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 9, 7, 148, 37, 3],⟨areaIndex (2,5,8),true,(65891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[13, 143, 22, 146, 37, 182, 36],⟨areaIndex (0,1,8),true,(168639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[14, 144, 23, 147, 21, 28, 20],⟨areaIndex (0,2,8),true,(208343/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8, 12],⟨areaIndex (2,3,5),true,(705651/1000000)⟩⟩, .regular ⟨.polynomial 0,[2, 176, 166],⟨areaIndex (0,1,4),true,(354639/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 174, 165],⟨areaIndex (0,1,9),true,(70933/200000)⟩⟩, .regular ⟨.polynomial 27,[168, 6, 151],⟨areaIndex (1,4,5),true,(165241/500000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 167, 70],⟨areaIndex (1,5,9),true,(34589/62500)⟩⟩, .regular ⟨.polynomial 28,[165, 162, 16],⟨areaIndex (2,3,4),true,(21201/62500)⟩⟩,
   .regular ⟨.polynomial 43,[31, 8, 154],⟨areaIndex (2,4,5),true,(68701/200000)⟩⟩, .regular ⟨.polynomial 44,[191, 173, 4, 175, 135],⟨areaIndex (0,1,3),true,(127749/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(127749/500000)⟩, ⟨areaIndex (2,4,5),true,(68701/200000)⟩, ⟨areaIndex (2,3,4),true,(21201/62500)⟩,
   ⟨areaIndex (1,5,9),true,(34589/62500)⟩, ⟨areaIndex (1,4,5),true,(165241/500000)⟩, ⟨areaIndex (0,1,9),true,(70933/200000)⟩,
   ⟨areaIndex (0,1,4),true,(354639/1000000)⟩, ⟨areaIndex (2,3,5),true,(705651/1000000)⟩, ⟨areaIndex (0,2,8),true,(208343/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(168639/1000000)⟩, ⟨areaIndex (2,5,8),true,(65891/500000)⟩, ⟨areaIndex (1,5,8),true,(72241/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 5,[7, 165, 168, 1, 21],⟨areaIndex (2,5,7),true,(37087/250000)⟩⟩, .regular ⟨.polynomial 30,[180, 163, 177, 3, 108],⟨areaIndex (1,3,4),true,(128953/500000)⟩⟩,
   .regular ⟨.polynomial 7,[194, 9, 188, 110, 141],⟨areaIndex (0,2,5),true,(14503/100000)⟩⟩, .regular ⟨.polynomial 32,[10, 23, 2, 162, 16],⟨areaIndex (2,5,8),true,(131953/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[163, 31, 157, 6, 29, 37, 26],⟨areaIndex (3,8,9),true,(74763/500000)⟩⟩, .regular ⟨.polynomial 33,[5, 170, 192, 183, 11, 173, 29],⟨areaIndex (0,2,7),true,(127281/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[168, 184, 10, 174, 182, 171, 30],⟨areaIndex (2,5,7),true,(37097/250000)⟩⟩, .regular ⟨.polynomial 34,[186, 163, 14, 180, 115, 168, 146],⟨areaIndex (2,4,8),true,(297/2500)⟩⟩,
   .regular ⟨.polynomial 35,[33, 181, 11, 169, 182, 164, 147],⟨areaIndex (4,8,9),true,(109507/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 189, 196, 180, 15, 166, 121],⟨areaIndex (4,7,9),true,(57499/500000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 193, 2],⟨areaIndex (0,2,4),true,(420143/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 191, 174],⟨areaIndex (0,2,9),true,(313281/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(313281/1000000)⟩, ⟨areaIndex (0,2,4),true,(420143/1000000)⟩, ⟨areaIndex (4,7,9),true,(57499/500000)⟩,
   ⟨areaIndex (4,8,9),true,(109507/1000000)⟩, ⟨areaIndex (2,4,8),true,(297/2500)⟩, ⟨areaIndex (2,5,7),true,(37097/250000)⟩,
   ⟨areaIndex (0,2,7),true,(127281/1000000)⟩, ⟨areaIndex (3,8,9),true,(74763/500000)⟩, ⟨areaIndex (2,5,8),true,(131953/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(14503/100000)⟩, ⟨areaIndex (1,3,4),true,(128953/500000)⟩, ⟨areaIndex (2,5,7),true,(37087/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 40,[4, 8, 168],⟨areaIndex (2,4,5),true,(343753/1000000)⟩⟩, .regular ⟨.polynomial 41,[178, 176, 3],⟨areaIndex (2,4,9),true,(150499/500000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 177, 88],⟨areaIndex (2,5,9),true,(368453/1000000)⟩⟩, .regular ⟨.polynomial 46,[174, 10, 168],⟨areaIndex (3,5,9),true,(167763/500000)⟩⟩,
   .regular ⟨.polynomial 20,[22],⟨areaIndex (1,3,4),false,(645361/1000000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(631547/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[20],⟨areaIndex (2,4,5),false,(41299/62500)⟩⟩, .regular ⟨.polynomial 42,[6],⟨areaIndex (2,3,4),false,(656247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[169, 191, 200, 32, 201, 31, 173],⟨areaIndex (5,7,8),true,(99781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[166, 184, 201, 15, 208, 23, 181],⟨areaIndex (3,4,7),true,(2396/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[167, 185, 202, 16, 207, 39, 17],⟨areaIndex (3,7,8),true,(138057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[161, 179, 34, 196, 202, 25, 30],⟨areaIndex (2,3,8),true,(169353/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(169353/500000)⟩, ⟨areaIndex (3,7,8),true,(138057/1000000)⟩, ⟨areaIndex (3,4,7),true,(2396/15625)⟩,
   ⟨areaIndex (5,7,8),true,(99781/1000000)⟩, ⟨areaIndex (2,3,4),false,(656247/1000000)⟩, ⟨areaIndex (2,4,5),false,(41299/62500)⟩,
   ⟨areaIndex (4,5,9),false,(631547/1000000)⟩, ⟨areaIndex (1,3,4),false,(645361/1000000)⟩, ⟨areaIndex (3,5,9),true,(167763/500000)⟩,
   ⟨areaIndex (2,5,9),true,(368453/1000000)⟩, ⟨areaIndex (2,4,9),true,(150499/500000)⟩, ⟨areaIndex (2,4,5),true,(343753/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[162, 180, 35, 197, 202, 189, 17],⟨areaIndex (2,7,8),true,(99357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 3, 190, 193, 133, 201, 29],⟨areaIndex (1,5,7),true,(333643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 4, 191, 194, 33, 13],⟨areaIndex (2,5,7),true,(37179/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 192, 195, 134, 189],⟨areaIndex (3,5,7),false,(2547/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[162, 18, 191, 193, 223, 34, 33],⟨areaIndex (0,1,7),true,(169889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 8, 6, 188, 205, 3],⟨areaIndex (1,5,8),true,(28961/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 9, 7, 189, 37, 3],⟨areaIndex (2,5,8),true,(66149/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[13, 184, 22, 187, 37, 223, 36],⟨areaIndex (0,1,8),true,(8503/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[14, 185, 23, 188, 21, 29, 20],⟨areaIndex (0,2,8),true,(105159/500000)⟩⟩, .regular ⟨.polynomial 25,[8, 12],⟨areaIndex (2,3,5),true,(176497/250000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 217, 207],⟨areaIndex (0,1,4),true,(17803/50000)⟩⟩, .regular ⟨.polynomial 26,[6, 215, 206],⟨areaIndex (0,1,9),true,(355889/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(355889/1000000)⟩, ⟨areaIndex (0,1,4),true,(17803/50000)⟩, ⟨areaIndex (2,3,5),true,(176497/250000)⟩,
   ⟨areaIndex (0,2,8),true,(105159/500000)⟩, ⟨areaIndex (0,1,8),true,(8503/50000)⟩, ⟨areaIndex (2,5,8),true,(66149/500000)⟩,
   ⟨areaIndex (1,5,8),true,(28961/200000)⟩, ⟨areaIndex (0,1,7),true,(169889/1000000)⟩, ⟨areaIndex (3,5,7),false,(2547/4000)⟩,
   ⟨areaIndex (2,5,7),true,(37179/250000)⟩, ⟨areaIndex (1,5,7),true,(333643/1000000)⟩, ⟨areaIndex (2,7,8),true,(99357/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 27,[209, 6, 192],⟨areaIndex (1,4,5),true,(66161/200000)⟩⟩, .regular ⟨.polynomial 1,[11, 208, 111],⟨areaIndex (1,5,9),true,(138427/250000)⟩⟩,
   .regular ⟨.polynomial 28,[206, 203, 16],⟨areaIndex (2,3,4),true,(21209/62500)⟩⟩, .regular ⟨.polynomial 43,[31, 8, 195],⟨areaIndex (2,4,5),true,(172049/500000)⟩⟩,
   .regular ⟨.polynomial 44,[232, 214, 4, 216, 176],⟨areaIndex (0,1,3),true,(128143/500000)⟩⟩, .regular ⟨.polynomial 5,[7, 206, 209, 1, 21],⟨areaIndex (2,5,7),true,(37203/250000)⟩⟩,
   .regular ⟨.polynomial 30,[221, 204, 218, 3, 149],⟨areaIndex (1,3,4),true,(32249/125000)⟩⟩, .regular ⟨.polynomial 7,[235, 9, 229, 151, 182],⟨areaIndex (0,2,5),true,(72531/500000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 23, 2, 203, 16],⟨areaIndex (2,5,8),true,(26473/200000)⟩⟩, .regular ⟨.polynomial 45,[204, 31, 198, 6, 29, 37, 26],⟨areaIndex (3,8,9),true,(30089/200000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 211, 233, 224, 11, 214, 29],⟨areaIndex (0,2,7),true,(128447/1000000)⟩⟩, .regular ⟨.polynomial 47,[209, 225, 10, 215, 223, 212, 30],⟨areaIndex (2,5,7),true,(149423/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(149423/1000000)⟩, ⟨areaIndex (0,2,7),true,(128447/1000000)⟩, ⟨areaIndex (3,8,9),true,(30089/200000)⟩,
   ⟨areaIndex (2,5,8),true,(26473/200000)⟩, ⟨areaIndex (0,2,5),true,(72531/500000)⟩, ⟨areaIndex (1,3,4),true,(32249/125000)⟩,
   ⟨areaIndex (2,5,7),true,(37203/250000)⟩, ⟨areaIndex (0,1,3),true,(128143/500000)⟩, ⟨areaIndex (2,4,5),true,(172049/500000)⟩,
   ⟨areaIndex (2,3,4),true,(21209/62500)⟩, ⟨areaIndex (1,5,9),true,(138427/250000)⟩, ⟨areaIndex (1,4,5),true,(66161/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 34,[227, 204, 14, 221, 156, 209, 187],⟨areaIndex (2,4,8),true,(7427/62500)⟩⟩, .regular ⟨.polynomial 35,[33, 222, 11, 210, 223, 205, 188],⟨areaIndex (4,8,9),true,(10983/100000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 230, 237, 221, 15, 207, 162],⟨areaIndex (4,7,9),true,(14399/125000)⟩⟩, .regular ⟨.polynomial 39,[18, 234, 2],⟨areaIndex (0,2,4),true,(8443/20000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 232, 215],⟨areaIndex (0,2,9),true,(314447/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 8, 209],⟨areaIndex (2,4,5),true,(344197/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[219, 217, 3],⟨areaIndex (2,4,9),true,(37649/125000)⟩⟩, .regular ⟨.polynomial 18,[7, 218, 129],⟨areaIndex (2,5,9),true,(23093/62500)⟩⟩,
   .regular ⟨.polynomial 46,[215, 10, 209],⟨areaIndex (3,5,9),true,(67289/200000)⟩⟩, .regular ⟨.polynomial 20,[22],⟨areaIndex (1,3,4),false,(32197/50000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(39407/62500)⟩⟩, .regular ⟨.polynomial 42,[20],⟨areaIndex (2,4,5),false,(41291/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(41291/62500)⟩, ⟨areaIndex (4,5,9),false,(39407/62500)⟩, ⟨areaIndex (1,3,4),false,(32197/50000)⟩,
   ⟨areaIndex (3,5,9),true,(67289/200000)⟩, ⟨areaIndex (2,5,9),true,(23093/62500)⟩, ⟨areaIndex (2,4,9),true,(37649/125000)⟩,
   ⟨areaIndex (2,4,5),true,(344197/1000000)⟩, ⟨areaIndex (0,2,9),true,(314447/1000000)⟩, ⟨areaIndex (0,2,4),true,(8443/20000)⟩,
   ⟨areaIndex (4,7,9),true,(14399/125000)⟩, ⟨areaIndex (4,8,9),true,(10983/100000)⟩, ⟨areaIndex (2,4,8),true,(7427/62500)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 42,[6],⟨areaIndex (2,3,4),false,(655803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[210, 232, 241, 32, 242, 31, 214],⟨areaIndex (5,7,8),true,(6239/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[207, 225, 242, 15, 249, 23, 222],⟨areaIndex (3,4,7),true,(76681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[208, 226, 243, 16, 248, 39, 17],⟨areaIndex (3,7,8),true,(138381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[202, 220, 34, 237, 243, 25, 30],⟨areaIndex (2,3,8),true,(42349/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[203, 221, 35, 238, 243, 230, 17],⟨areaIndex (2,7,8),true,(24869/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 3, 231, 234, 174, 242, 29],⟨areaIndex (1,5,7),true,(13349/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 232, 235, 174, 229],⟨areaIndex (3,5,7),false,(636567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[202, 17, 231, 233, 263, 33, 32],⟨areaIndex (0,1,7),true,(85139/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 7, 5, 228, 245, 2],⟨areaIndex (1,5,8),true,(1449/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[11, 223, 20, 226, 35, 262, 34],⟨areaIndex (0,1,8),true,(170577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[12, 224, 21, 227, 19, 27, 18],⟨areaIndex (0,2,8),true,(52729/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(52729/250000)⟩, ⟨areaIndex (0,1,8),true,(170577/1000000)⟩, ⟨areaIndex (1,5,8),true,(1449/10000)⟩,
   ⟨areaIndex (0,1,7),true,(85139/500000)⟩, ⟨areaIndex (3,5,7),false,(636567/1000000)⟩, ⟨areaIndex (1,5,7),true,(13349/40000)⟩,
   ⟨areaIndex (2,7,8),true,(24869/250000)⟩, ⟨areaIndex (2,3,8),true,(42349/125000)⟩, ⟨areaIndex (3,7,8),true,(138381/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(76681/500000)⟩, ⟨areaIndex (5,7,8),true,(6239/62500)⟩, ⟨areaIndex (2,3,4),false,(655803/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 25,[6, 10],⟨areaIndex (2,3,5),true,(14123/20000)⟩⟩, .regular ⟨.polynomial 0,[2, 256, 246],⟨areaIndex (0,1,4),true,(356577/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 254, 245],⟨areaIndex (0,1,9),true,(178139/500000)⟩⟩, .regular ⟨.polynomial 27,[248, 5, 231],⟨areaIndex (1,4,5),true,(3309/10000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 247, 150],⟨areaIndex (1,5,9),true,(55379/100000)⟩⟩, .regular ⟨.polynomial 28,[245, 242, 14],⟨areaIndex (2,3,4),true,(169681/500000)⟩⟩,
   .regular ⟨.polynomial 44,[270, 252, 3, 254, 214],⟨areaIndex (0,1,3),true,(32067/125000)⟩⟩, .regular ⟨.polynomial 30,[258, 241, 255, 1, 186],⟨areaIndex (1,3,4),true,(64501/250000)⟩⟩,
   .regular ⟨.polynomial 7,[272, 7, 266, 188, 219],⟨areaIndex (0,2,5),true,(145077/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 19, 33, 240, 13],⟨areaIndex (2,5,8),true,(26513/200000)⟩⟩,
   .regular ⟨.polynomial 45,[241, 27, 235, 4, 25, 33, 22],⟨areaIndex (3,8,9),true,(75343/500000)⟩⟩, .regular ⟨.polynomial 33,[4, 248, 270, 261, 9, 251, 25],⟨areaIndex (0,2,7),true,(128841/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(128841/1000000)⟩, ⟨areaIndex (3,8,9),true,(75343/500000)⟩, ⟨areaIndex (2,5,8),true,(26513/200000)⟩,
   ⟨areaIndex (0,2,5),true,(145077/1000000)⟩, ⟨areaIndex (1,3,4),true,(64501/250000)⟩, ⟨areaIndex (0,1,3),true,(32067/125000)⟩,
   ⟨areaIndex (2,3,4),true,(169681/500000)⟩, ⟨areaIndex (1,5,9),true,(55379/100000)⟩, ⟨areaIndex (1,4,5),true,(3309/10000)⟩,
   ⟨areaIndex (0,1,9),true,(178139/500000)⟩, ⟨areaIndex (0,1,4),true,(356577/1000000)⟩, ⟨areaIndex (2,3,5),true,(14123/20000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 47,[246, 262, 8, 252, 260, 249, 26],⟨areaIndex (2,5,7),true,(149767/1000000)⟩⟩, .regular ⟨.polynomial 34,[264, 241, 12, 258, 193, 246, 224],⟨areaIndex (2,4,8),true,(118847/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[29, 259, 9, 247, 260, 242, 225],⟨areaIndex (4,8,9),true,(27481/250000)⟩⟩, .regular ⟨.polynomial 37,[7, 267, 274, 258, 13, 244, 199],⟨areaIndex (4,7,9),true,(5763/50000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 271, 2],⟨areaIndex (0,2,4),true,(422763/1000000)⟩⟩, .regular ⟨.polynomial 15,[5, 269, 252],⟨areaIndex (0,2,9),true,(314841/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 8, 246],⟨areaIndex (2,4,5),true,(86103/250000)⟩⟩, .regular ⟨.polynomial 41,[256, 254, 3],⟨areaIndex (2,4,9),true,(15063/50000)⟩⟩,
   .regular ⟨.polynomial 18,[7, 255, 166],⟨areaIndex (2,5,9),true,(46229/125000)⟩⟩, .regular ⟨.polynomial 46,[252, 10, 246],⟨areaIndex (3,5,9),true,(168343/500000)⟩⟩,
   .regular ⟨.polynomial 20,[20],⟨areaIndex (1,3,4),false,(643423/1000000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(78771/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(78771/125000)⟩, ⟨areaIndex (1,3,4),false,(643423/1000000)⟩, ⟨areaIndex (3,5,9),true,(168343/500000)⟩,
   ⟨areaIndex (2,5,9),true,(46229/125000)⟩, ⟨areaIndex (2,4,9),true,(15063/50000)⟩, ⟨areaIndex (2,4,5),true,(86103/250000)⟩,
   ⟨areaIndex (0,2,9),true,(314841/1000000)⟩, ⟨areaIndex (0,2,4),true,(422763/1000000)⟩, ⟨areaIndex (4,7,9),true,(5763/50000)⟩,
   ⟨areaIndex (4,8,9),true,(27481/250000)⟩, ⟨areaIndex (2,4,8),true,(118847/1000000)⟩, ⟨areaIndex (2,5,7),true,(149767/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 42,[18],⟨areaIndex (2,4,5),false,(330319/500000)⟩⟩, .regular ⟨.polynomial 42,[6],⟨areaIndex (2,3,4),false,(163897/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[247, 269, 278, 29, 279, 28, 251],⟨areaIndex (5,7,8),true,(24959/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[244, 262, 279, 15, 286, 21, 259],⟨areaIndex (3,4,7),true,(38341/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[245, 263, 280, 16, 285, 35, 17],⟨areaIndex (3,7,8),true,(69237/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[239, 257, 31, 274, 280, 23, 28],⟨areaIndex (2,3,8),true,(338821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[240, 258, 32, 275, 280, 267, 17],⟨areaIndex (2,7,8),true,(19903/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 3, 268, 271, 211, 279, 27],⟨areaIndex (1,5,7),true,(333757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 4, 269, 272, 211, 266],⟨areaIndex (3,5,7),false,(318239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[239, 17, 268, 270, 300, 31, 30],⟨areaIndex (0,1,7),true,(170411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 7, 5, 265, 282, 2],⟨areaIndex (1,5,8),true,(18117/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[11, 260, 20, 263, 33, 299, 32],⟨areaIndex (0,1,8),true,(170753/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(170753/1000000)⟩, ⟨areaIndex (1,5,8),true,(18117/125000)⟩, ⟨areaIndex (0,1,7),true,(170411/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(318239/500000)⟩, ⟨areaIndex (1,5,7),true,(333757/1000000)⟩, ⟨areaIndex (2,7,8),true,(19903/200000)⟩,
   ⟨areaIndex (2,3,8),true,(338821/1000000)⟩, ⟨areaIndex (3,7,8),true,(69237/500000)⟩, ⟨areaIndex (3,4,7),true,(38341/250000)⟩,
   ⟨areaIndex (5,7,8),true,(24959/250000)⟩, ⟨areaIndex (2,3,4),false,(163897/250000)⟩, ⟨areaIndex (2,4,5),false,(330319/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[12, 261, 21, 264, 19, 27, 18],⟨areaIndex (0,2,8),true,(211111/1000000)⟩⟩, .regular ⟨.polynomial 25,[6, 10],⟨areaIndex (2,3,5),true,(706201/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 293, 283],⟨areaIndex (0,1,4),true,(356753/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 291, 282],⟨areaIndex (0,1,9),true,(356411/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[285, 5, 268],⟨areaIndex (1,4,5),true,(41367/125000)⟩⟩, .regular ⟨.polynomial 1,[9, 284, 187],⟨areaIndex (1,5,9),true,(276911/500000)⟩⟩,
   .regular ⟨.polynomial 28,[282, 279, 14],⟨areaIndex (2,3,4),true,(84841/250000)⟩⟩, .regular ⟨.polynomial 44,[307, 289, 3, 291, 251],⟨areaIndex (0,1,3),true,(128311/500000)⟩⟩,
   .regular ⟨.polynomial 30,[295, 278, 292, 1, 223],⟨areaIndex (1,3,4),true,(129003/500000)⟩⟩, .regular ⟨.polynomial 7,[309, 7, 303, 225, 256],⟨areaIndex (0,2,5),true,(72541/500000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 19, 33, 277, 13],⟨areaIndex (2,5,8),true,(26531/200000)⟩⟩, .regular ⟨.polynomial 45,[278, 27, 272, 4, 25, 33, 22],⟨areaIndex (3,8,9),true,(150751/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(150751/1000000)⟩, ⟨areaIndex (2,5,8),true,(26531/200000)⟩, ⟨areaIndex (0,2,5),true,(72541/500000)⟩,
   ⟨areaIndex (1,3,4),true,(129003/500000)⟩, ⟨areaIndex (0,1,3),true,(128311/500000)⟩, ⟨areaIndex (2,3,4),true,(84841/250000)⟩,
   ⟨areaIndex (1,5,9),true,(276911/500000)⟩, ⟨areaIndex (1,4,5),true,(41367/125000)⟩, ⟨areaIndex (0,1,9),true,(356411/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(356753/1000000)⟩, ⟨areaIndex (2,3,5),true,(706201/1000000)⟩, ⟨areaIndex (0,2,8),true,(211111/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 33,[4, 285, 307, 298, 9, 288, 25],⟨areaIndex (0,2,7),true,(128983/1000000)⟩⟩, .regular ⟨.polynomial 47,[283, 299, 8, 289, 297, 286, 26],⟨areaIndex (2,5,7),true,(37473/250000)⟩⟩,
   .regular ⟨.polynomial 34,[301, 278, 12, 295, 230, 283, 261],⟨areaIndex (2,4,8),true,(29713/250000)⟩⟩, .regular ⟨.polynomial 35,[29, 296, 9, 284, 297, 279, 262],⟨areaIndex (4,8,9),true,(2199/20000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 304, 311, 295, 13, 281, 236],⟨areaIndex (4,7,9),true,(115283/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 308, 2],⟨areaIndex (0,2,4),true,(422963/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 306, 289],⟨areaIndex (0,2,9),true,(314983/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 8, 283],⟨areaIndex (2,4,5),true,(344507/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[293, 291, 3],⟨areaIndex (2,4,9),true,(301283/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 292, 203],⟨areaIndex (2,5,9),true,(369957/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[289, 10, 283],⟨areaIndex (3,5,9),true,(336751/1000000)⟩⟩, .regular ⟨.polynomial 20,[20],⟨areaIndex (1,3,4),false,(643247/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(643247/1000000)⟩, ⟨areaIndex (3,5,9),true,(336751/1000000)⟩, ⟨areaIndex (2,5,9),true,(369957/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(301283/1000000)⟩, ⟨areaIndex (2,4,5),true,(344507/1000000)⟩, ⟨areaIndex (0,2,9),true,(314983/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(422963/1000000)⟩, ⟨areaIndex (4,7,9),true,(115283/1000000)⟩, ⟨areaIndex (4,8,9),true,(2199/20000)⟩,
   ⟨areaIndex (2,4,8),true,(29713/250000)⟩, ⟨areaIndex (2,5,7),true,(37473/250000)⟩, ⟨areaIndex (0,2,7),true,(128983/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(630043/1000000)⟩⟩, .regular ⟨.polynomial 42,[18],⟨areaIndex (2,4,5),false,(165159/250000)⟩⟩,
   .regular ⟨.polynomial 42,[6],⟨areaIndex (2,3,4),false,(655493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[284, 306, 315, 29, 316, 28, 288],⟨areaIndex (5,7,8),true,(99841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[281, 299, 316, 15, 323, 21, 296],⟨areaIndex (3,4,7),true,(30673/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[282, 300, 317, 16, 322, 35, 17],⟨areaIndex (3,7,8),true,(138503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[279, 306, 313, 316, 311, 15, 299],⟨areaIndex (4,7,8),true,(6029/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[277, 295, 32, 312, 318, 24, 29],⟨areaIndex (2,3,8),true,(33883/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[278, 296, 33, 313, 318, 305, 18],⟨areaIndex (2,7,8),true,(99529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 4, 306, 309, 249, 317, 28],⟨areaIndex (1,5,7),true,(33377/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 5, 307, 310, 249, 304],⟨areaIndex (3,5,7),false,(636439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[277, 18, 306, 308, 338, 32, 31],⟨areaIndex (0,1,7),true,(21307/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(21307/125000)⟩, ⟨areaIndex (3,5,7),false,(636439/1000000)⟩, ⟨areaIndex (1,5,7),true,(33377/100000)⟩,
   ⟨areaIndex (2,7,8),true,(99529/1000000)⟩, ⟨areaIndex (2,3,8),true,(33883/100000)⟩, ⟨areaIndex (4,7,8),true,(6029/62500)⟩,
   ⟨areaIndex (3,7,8),true,(138503/1000000)⟩, ⟨areaIndex (3,4,7),true,(30673/200000)⟩, ⟨areaIndex (5,7,8),true,(99841/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(655493/1000000)⟩, ⟨areaIndex (2,4,5),false,(165159/250000)⟩, ⟨areaIndex (4,5,9),false,(630043/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 8, 6, 303, 320, 2],⟨areaIndex (1,5,8),true,(18119/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[12, 298, 21, 301, 34, 337, 33],⟨areaIndex (0,1,8),true,(85407/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[13, 299, 22, 302, 20, 28, 19],⟨areaIndex (0,2,8),true,(105589/500000)⟩⟩, .regular ⟨.polynomial 25,[6, 11],⟨areaIndex (2,3,5),true,(35311/50000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 331, 321],⟨areaIndex (0,1,4),true,(178407/500000)⟩⟩, .regular ⟨.polynomial 26,[5, 329, 320],⟨areaIndex (0,1,9),true,(44557/125000)⟩⟩,
   .regular ⟨.polynomial 27,[323, 5, 306],⟨areaIndex (1,4,5),true,(41369/125000)⟩⟩, .regular ⟨.polynomial 1,[9, 322, 225],⟨areaIndex (1,5,9),true,(110767/200000)⟩⟩,
   .regular ⟨.polynomial 28,[320, 317, 15],⟨areaIndex (2,3,4),true,(67873/200000)⟩⟩, .regular ⟨.polynomial 44,[345, 327, 3, 329, 289],⟨areaIndex (0,1,3),true,(256651/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[333, 316, 330, 1, 261],⟨areaIndex (1,3,4),true,(258007/1000000)⟩⟩, .regular ⟨.polynomial 7,[347, 7, 341, 263, 294],⟨areaIndex (0,2,5),true,(36271/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(36271/250000)⟩, ⟨areaIndex (1,3,4),true,(258007/1000000)⟩, ⟨areaIndex (0,1,3),true,(256651/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(67873/200000)⟩, ⟨areaIndex (1,5,9),true,(110767/200000)⟩, ⟨areaIndex (1,4,5),true,(41369/125000)⟩,
   ⟨areaIndex (0,1,9),true,(44557/125000)⟩, ⟨areaIndex (0,1,4),true,(178407/500000)⟩, ⟨areaIndex (2,3,5),true,(35311/50000)⟩,
   ⟨areaIndex (0,2,8),true,(105589/500000)⟩, ⟨areaIndex (0,1,8),true,(85407/500000)⟩, ⟨areaIndex (1,5,8),true,(18119/125000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 32,[8, 20, 34, 315, 13],⟨areaIndex (2,5,8),true,(13269/100000)⟩⟩, .regular ⟨.polynomial 45,[316, 28, 310, 4, 26, 34, 23],⟨areaIndex (3,8,9),true,(150769/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 323, 345, 336, 9, 326, 26],⟨areaIndex (0,2,7),true,(129031/1000000)⟩⟩, .regular ⟨.polynomial 47,[321, 337, 8, 327, 335, 324, 27],⟨areaIndex (2,5,7),true,(9371/62500)⟩⟩,
   .regular ⟨.polynomial 34,[339, 316, 12, 333, 268, 321, 299],⟨areaIndex (2,4,8),true,(59427/500000)⟩⟩, .regular ⟨.polynomial 35,[30, 334, 9, 322, 335, 317, 300],⟨areaIndex (4,8,9),true,(109957/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 342, 349, 333, 13, 319, 274],⟨areaIndex (4,7,9),true,(115291/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 346, 2],⟨areaIndex (0,2,4),true,(52879/125000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 344, 327],⟨areaIndex (0,2,9),true,(315031/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 8, 321],⟨areaIndex (2,4,5),true,(10767/31250)⟩⟩,
   .regular ⟨.polynomial 41,[331, 329, 3],⟨areaIndex (2,4,9),true,(301291/1000000)⟩⟩, .regular ⟨.polynomial 18,[7, 330, 241],⟨areaIndex (2,5,9),true,(370001/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(370001/1000000)⟩, ⟨areaIndex (2,4,9),true,(301291/1000000)⟩, ⟨areaIndex (2,4,5),true,(10767/31250)⟩,
   ⟨areaIndex (0,2,9),true,(315031/1000000)⟩, ⟨areaIndex (0,2,4),true,(52879/125000)⟩, ⟨areaIndex (4,7,9),true,(115291/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(109957/1000000)⟩, ⟨areaIndex (2,4,8),true,(59427/500000)⟩, ⟨areaIndex (2,5,7),true,(9371/62500)⟩,
   ⟨areaIndex (0,2,7),true,(129031/1000000)⟩, ⟨areaIndex (3,8,9),true,(150769/1000000)⟩, ⟨areaIndex (2,5,8),true,(13269/100000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 46,[327, 10, 321],⟨areaIndex (3,5,9),true,(336769/1000000)⟩⟩, .regular ⟨.polynomial 20,[20],⟨areaIndex (1,3,4),false,(321593/500000)⟩⟩,
   .regular ⟨.polynomial 21,[2],⟨areaIndex (4,5,9),false,(629999/1000000)⟩⟩, .regular ⟨.polynomial 42,[18],⟨areaIndex (2,4,5),false,(132127/200000)⟩⟩,
   .regular ⟨.polynomial 42,[6],⟨areaIndex (2,3,4),false,(20483/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[323, 346, 356, 27, 17, 281, 1],⟨areaIndex (2,5,8),false,(427581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[323, 345, 354, 30, 355, 29, 327],⟨areaIndex (5,7,8),true,(99843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[320, 338, 355, 16, 360, 35, 17],⟨areaIndex (3,7,8),true,(8657/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[314, 332, 31, 349, 355, 23, 28],⟨areaIndex (2,3,8),true,(338833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[315, 333, 32, 350, 355, 342, 17],⟨areaIndex (2,7,8),true,(49767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 41, 343, 346, 286, 354, 27],⟨areaIndex (1,5,7),true,(13351/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 42, 344, 347, 286, 341],⟨areaIndex (3,5,7),false,(79553/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(79553/125000)⟩, ⟨areaIndex (1,5,7),true,(13351/40000)⟩, ⟨areaIndex (2,7,8),true,(49767/500000)⟩,
   ⟨areaIndex (2,3,8),true,(338833/1000000)⟩, ⟨areaIndex (3,7,8),true,(8657/62500)⟩, ⟨areaIndex (5,7,8),true,(99843/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(427581/1000000)⟩, ⟨areaIndex (2,3,4),false,(20483/31250)⟩, ⟨areaIndex (2,4,5),false,(132127/200000)⟩,
   ⟨areaIndex (4,5,9),false,(629999/1000000)⟩, ⟨areaIndex (1,3,4),false,(321593/500000)⟩, ⟨areaIndex (3,5,9),true,(336769/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[314, 17, 343, 345, 375, 31, 30],⟨areaIndex (0,1,7),true,(21309/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[1, 6, 5, 340, 357, 2],⟨areaIndex (1,5,8),true,(72479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[11, 335, 20, 338, 33, 374, 32],⟨areaIndex (0,1,8),true,(34167/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[12, 336, 21, 339, 19, 27, 18],⟨areaIndex (0,2,8),true,(211201/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6, 9],⟨areaIndex (2,3,5),true,(706227/1000000)⟩⟩, .regular ⟨.polynomial 0,[2, 368, 358],⟨areaIndex (0,1,4),true,(71367/200000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 366, 357],⟨areaIndex (0,1,9),true,(44559/125000)⟩⟩, .regular ⟨.polynomial 48,[3, 370, 26],⟨areaIndex (0,2,4),true,(84611/200000)⟩⟩,
   .regular ⟨.polynomial 27,[361, 6, 344],⟨areaIndex (1,4,5),true,(165479/500000)⟩⟩, .regular ⟨.polynomial 1,[10, 360, 263],⟨areaIndex (1,5,9),true,(6923/12500)⟩⟩,
   .regular ⟨.polynomial 49,[346, 51, 15],⟨areaIndex (4,5,7),true,(289307/1000000)⟩⟩, .regular ⟨.polynomial 44,[383, 365, 4, 367, 327],⟨areaIndex (0,1,3),true,(256661/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(256661/1000000)⟩, ⟨areaIndex (4,5,7),true,(289307/1000000)⟩, ⟨areaIndex (1,5,9),true,(6923/12500)⟩,
   ⟨areaIndex (1,4,5),true,(165479/500000)⟩, ⟨areaIndex (0,2,4),true,(84611/200000)⟩, ⟨areaIndex (0,1,9),true,(44559/125000)⟩,
   ⟨areaIndex (0,1,4),true,(71367/200000)⟩, ⟨areaIndex (2,3,5),true,(706227/1000000)⟩, ⟨areaIndex (0,2,8),true,(211201/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(34167/200000)⟩, ⟨areaIndex (1,5,8),true,(72479/500000)⟩, ⟨areaIndex (0,1,7),true,(21309/125000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 32,[7, 17, 32, 351, 12],⟨areaIndex (2,5,8),true,(132703/1000000)⟩⟩, .regular ⟨.polynomial 45,[352, 26, 346, 40, 24, 32, 21],⟨areaIndex (3,8,9),true,(6031/40000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 359, 381, 372, 8, 362, 24],⟨areaIndex (0,2,7),true,(16131/125000)⟩⟩, .regular ⟨.polynomial 47,[357, 373, 6, 363, 371, 360, 25],⟨areaIndex (2,5,7),true,(149951/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[375, 5, 372, 361, 304, 59, 303],⟨areaIndex (1,4,7),true,(99517/500000)⟩⟩, .regular ⟨.polynomial 35,[28, 370, 7, 358, 371, 353, 336],⟨areaIndex (4,8,9),true,(109959/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[43, 378, 385, 369, 12, 355, 310],⟨areaIndex (4,7,9),true,(57647/500000)⟩⟩, .regular ⟨.polynomial 15,[4, 379, 362],⟨areaIndex (0,2,9),true,(39381/125000)⟩⟩,
   .regular ⟨.polynomial 40,[39, 7, 356],⟨areaIndex (2,4,5),true,(344557/1000000)⟩⟩, .regular ⟨.polynomial 41,[366, 364, 2],⟨areaIndex (2,4,9),true,(150647/500000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 365, 276],⟨areaIndex (2,5,9),true,(11563/31250)⟩⟩, .regular ⟨.polynomial 46,[362, 9, 356],⟨areaIndex (3,5,9),true,(13471/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(13471/40000)⟩, ⟨areaIndex (2,5,9),true,(11563/31250)⟩, ⟨areaIndex (2,4,9),true,(150647/500000)⟩,
   ⟨areaIndex (2,4,5),true,(344557/1000000)⟩, ⟨areaIndex (0,2,9),true,(39381/125000)⟩, ⟨areaIndex (4,7,9),true,(57647/500000)⟩,
   ⟨areaIndex (4,8,9),true,(109959/1000000)⟩, ⟨areaIndex (1,4,7),true,(99517/500000)⟩, ⟨areaIndex (2,5,7),true,(149951/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(16131/125000)⟩, ⟨areaIndex (3,8,9),true,(6031/40000)⟩, ⟨areaIndex (2,5,8),true,(132703/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 51,[360, 6, 357],⟨areaIndex (4,5,9),true,(295959/1000000)⟩⟩, .regular ⟨.polynomial 20,[19],⟨areaIndex (1,3,4),false,(128633/200000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,5,9),false,(704041/1000000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(19687/31250)⟩⟩,
   .regular ⟨.polynomial 42,[7],⟨areaIndex (2,3,4),false,(655443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[358, 380, 389, 28, 390, 27, 362],⟨areaIndex (5,7,8),true,(24961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[355, 373, 390, 15, 395, 33, 16],⟨areaIndex (3,7,8),true,(27703/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[349, 367, 29, 384, 390, 58, 26],⟨areaIndex (2,3,8),true,(169417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[350, 368, 30, 385, 390, 377, 16],⟨areaIndex (2,7,8),true,(6221/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 76, 378, 381, 57, 399, 397],⟨areaIndex (0,5,7),true,(65789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 77, 379, 382, 322, 390, 25],⟨areaIndex (1,5,7),true,(333777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[6, 78, 380, 383, 322, 377],⟨areaIndex (3,5,7),false,(636419/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(636419/1000000)⟩, ⟨areaIndex (1,5,7),true,(333777/1000000)⟩, ⟨areaIndex (0,5,7),true,(65789/500000)⟩,
   ⟨areaIndex (2,7,8),true,(6221/62500)⟩, ⟨areaIndex (2,3,8),true,(169417/500000)⟩, ⟨areaIndex (3,7,8),true,(27703/200000)⟩,
   ⟨areaIndex (5,7,8),true,(24961/250000)⟩, ⟨areaIndex (2,3,4),false,(655443/1000000)⟩, ⟨areaIndex (4,5,9),false,(19687/31250)⟩,
   ⟨areaIndex (2,5,9),false,(704041/1000000)⟩, ⟨areaIndex (1,3,4),false,(128633/200000)⟩, ⟨areaIndex (4,5,9),true,(295959/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[350, 17, 379, 381, 411, 30, 29],⟨areaIndex (0,1,7),true,(170477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 7, 6, 376, 396, 325, 395],⟨areaIndex (1,2,8),true,(81331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 8, 7, 377, 394, 3],⟨areaIndex (1,5,8),true,(453/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 9, 8, 378, 34, 23],⟨areaIndex (2,5,8),true,(33177/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[12, 373, 22, 376, 34, 412, 33],⟨areaIndex (0,1,8),true,(85421/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[13, 374, 23, 377, 33, 65, 21],⟨areaIndex (0,2,8),true,(211209/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 12],⟨areaIndex (2,3,5),true,(70623/100000)⟩⟩, .regular ⟨.polynomial 0,[2, 406, 396],⟨areaIndex (0,1,4),true,(178421/500000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 404, 395],⟨areaIndex (0,1,9),true,(356477/1000000)⟩⟩, .regular ⟨.polynomial 27,[398, 6, 381],⟨areaIndex (1,4,5),true,(4137/12500)⟩⟩,
   .regular ⟨.polynomial 1,[11, 397, 300],⟨areaIndex (1,5,9),true,(276921/500000)⟩⟩, .regular ⟨.polynomial 49,[383, 88, 17],⟨areaIndex (4,5,7),true,(72327/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(72327/250000)⟩, ⟨areaIndex (1,5,9),true,(276921/500000)⟩, ⟨areaIndex (1,4,5),true,(4137/12500)⟩,
   ⟨areaIndex (0,1,9),true,(356477/1000000)⟩, ⟨areaIndex (0,1,4),true,(178421/500000)⟩, ⟨areaIndex (2,3,5),true,(70623/100000)⟩,
   ⟨areaIndex (0,2,8),true,(211209/1000000)⟩, ⟨areaIndex (0,1,8),true,(85421/500000)⟩, ⟨areaIndex (2,5,8),true,(33177/250000)⟩,
   ⟨areaIndex (1,5,8),true,(453/3125)⟩, ⟨areaIndex (1,2,8),true,(81331/500000)⟩, ⟨areaIndex (0,1,7),true,(170477/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 44,[420, 402, 3, 404, 364],⟨areaIndex (0,1,3),true,(51333/200000)⟩⟩, .regular ⟨.polynomial 7,[421, 6, 415, 337, 368],⟨areaIndex (0,2,5),true,(29017/200000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 410, 26, 35, 397, 16, 23],⟨areaIndex (0,3,7),true,(172399/1000000)⟩⟩, .regular ⟨.polynomial 53,[78, 12, 393, 13, 8, 404, 59],⟨areaIndex (1,3,8),true,(98391/500000)⟩⟩,
   .regular ⟨.polynomial 45,[391, 30, 385, 79, 28, 71, 60],⟨areaIndex (3,8,9),true,(18847/125000)⟩⟩, .regular ⟨.polynomial 33,[4, 398, 420, 411, 9, 401, 27],⟨areaIndex (0,2,7),true,(64527/500000)⟩⟩,
   .regular ⟨.polynomial 47,[396, 412, 8, 402, 410, 399, 28],⟨areaIndex (2,5,7),true,(37489/250000)⟩⟩, .regular ⟨.polynomial 34,[414, 391, 12, 408, 343, 396, 374],⟨areaIndex (2,4,8),true,(23771/200000)⟩⟩,
   .regular ⟨.polynomial 35,[32, 409, 9, 397, 410, 392, 375],⟨areaIndex (4,8,9),true,(2749/25000)⟩⟩, .regular ⟨.polynomial 54,[416, 27, 413, 24, 345, 26, 344],⟨areaIndex (1,7,8),true,(35151/250000)⟩⟩,
   .regular ⟨.polynomial 37,[83, 418, 425, 409, 14, 395, 350],⟨areaIndex (4,7,9),true,(23059/200000)⟩⟩, .regular ⟨.polynomial 55,[5, 8, 407],⟨areaIndex (0,2,3),true,(394453/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(394453/1000000)⟩, ⟨areaIndex (4,7,9),true,(23059/200000)⟩, ⟨areaIndex (1,7,8),true,(35151/250000)⟩,
   ⟨areaIndex (4,8,9),true,(2749/25000)⟩, ⟨areaIndex (2,4,8),true,(23771/200000)⟩, ⟨areaIndex (2,5,7),true,(37489/250000)⟩,
   ⟨areaIndex (0,2,7),true,(64527/500000)⟩, ⟨areaIndex (3,8,9),true,(18847/125000)⟩, ⟨areaIndex (1,3,8),true,(98391/500000)⟩,
   ⟨areaIndex (0,3,7),true,(172399/1000000)⟩, ⟨areaIndex (0,2,5),true,(29017/200000)⟩, ⟨areaIndex (0,1,3),true,(51333/200000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 56,[43, 411, 1],⟨areaIndex (1,4,9),true,(407329/1000000)⟩⟩, .regular ⟨.polynomial 57,[3, 412, 301],⟨areaIndex (1,8,9),true,(165277/500000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 22, 398],⟨areaIndex (2,4,5),true,(344563/1000000)⟩⟩, .regular ⟨.polynomial 41,[408, 406, 4],⟨areaIndex (2,4,9),true,(60259/200000)⟩⟩,
   .regular ⟨.polynomial 46,[403, 11, 397],⟨areaIndex (3,5,9),true,(42097/125000)⟩⟩, .regular ⟨.polynomial 51,[401, 8, 398],⟨areaIndex (4,5,9),true,(7399/25000)⟩⟩,
   .regular ⟨.polynomial 20,[22],⟨areaIndex (1,3,4),false,(321579/500000)⟩⟩, .regular ⟨.polynomial 21,[1],⟨areaIndex (2,5,9),false,(17601/25000)⟩⟩,
   .regular ⟨.polynomial 24,[25],⟨areaIndex (3,4,5),false,(29377/100000)⟩⟩, .regular ⟨.polynomial 42,[6],⟨areaIndex (2,3,4),false,(655437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[399, 421, 430, 33, 20, 358, 2],⟨areaIndex (2,5,7),false,(462683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[398, 15, 434, 29, 363, 430, 4],⟨areaIndex (1,3,8),false,(594837/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(594837/1000000)⟩, ⟨areaIndex (2,5,7),false,(462683/1000000)⟩, ⟨areaIndex (2,3,4),false,(655437/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(29377/100000)⟩, ⟨areaIndex (2,5,9),false,(17601/25000)⟩, ⟨areaIndex (1,3,4),false,(321579/500000)⟩,
   ⟨areaIndex (4,5,9),true,(7399/25000)⟩, ⟨areaIndex (3,5,9),true,(42097/125000)⟩, ⟨areaIndex (2,4,9),true,(60259/200000)⟩,
   ⟨areaIndex (2,4,5),true,(344563/1000000)⟩, ⟨areaIndex (1,8,9),true,(165277/500000)⟩, ⟨areaIndex (1,4,9),true,(407329/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[397, 415, 432, 18, 438, 29, 7],⟨areaIndex (3,5,7),true,(174921/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[398, 416, 433, 19, 438, 41, 20],⟨areaIndex (3,7,8),true,(34629/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[392, 410, 35, 427, 433, 101, 31],⟨areaIndex (2,3,8),true,(67767/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[393, 411, 36, 428, 433, 420, 20],⟨areaIndex (2,7,8),true,(99537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 119, 421, 424, 364, 432, 30],⟨areaIndex (1,5,7),true,(166889/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[7, 120, 422, 425, 7],⟨areaIndex (3,4,7),false,(469437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 121, 423, 426, 365, 420],⟨areaIndex (3,5,7),false,(9944/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[9, 122, 424, 427, 87, 10],⟨areaIndex (4,5,7),false,(514843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[10, 123, 425, 428, 394, 420],⟨areaIndex (4,7,9),false,(440137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,8, false⟩,[11, 124, 426, 429, 87, 420, 417],⟨areaIndex (5,7,8),false,(279851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[12, 125, 427, 430, 14, 17, 16],⟨areaIndex (5,7,9),false,(414469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,3, false⟩,[370, 10, 28, 431, 404, 439],⟨areaIndex (1,3,7),false,(89047/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(89047/200000)⟩, ⟨areaIndex (5,7,9),false,(414469/1000000)⟩, ⟨areaIndex (5,7,8),false,(279851/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(440137/1000000)⟩, ⟨areaIndex (4,5,7),false,(514843/1000000)⟩, ⟨areaIndex (3,5,7),false,(9944/15625)⟩,
   ⟨areaIndex (3,4,7),false,(469437/1000000)⟩, ⟨areaIndex (1,5,7),true,(166889/500000)⟩, ⟨areaIndex (2,7,8),true,(99537/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(67767/200000)⟩, ⟨areaIndex (3,7,8),true,(34629/250000)⟩, ⟨areaIndex (3,5,7),true,(174921/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, false⟩,[371, 423, 44, 9, 410, 407],⟨areaIndex (0,5,8),false,(492631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[6, 55, 11, 424, 441, 8],⟨areaIndex (1,5,8),true,(144961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, true⟩,[7, 56, 12, 425, 113, 94, 431],⟨areaIndex (2,4,8),false,(393621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[8, 57, 13, 426, 44, 32],⟨areaIndex (2,5,8),true,(132709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[8, 58, 129, 424, 19, 10],⟨areaIndex (3,4,8),false,(69097/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,7, false⟩,[9, 59, 130, 425, 9],⟨areaIndex (4,7,8),false,(321999/1000000)⟩⟩,
   .support 58 ⟨areaIndex (3,5,9), areaIndex (0,3,5), areaIndex (0,3,9), (1156/625)⟩ [25, 413] ⟨areaIndex (0,3,9),true,(95377/500000)⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(95377/500000)⟩, ⟨areaIndex (4,7,8),false,(321999/1000000)⟩, ⟨areaIndex (3,4,8),false,(69097/200000)⟩,
   ⟨areaIndex (2,5,8),true,(132709/1000000)⟩, ⟨areaIndex (2,4,8),false,(393621/1000000)⟩, ⟨areaIndex (1,5,8),true,(144961/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(492631/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,2),false,(138001563/250000000)⟩, ⟨areaIndex (0,1,3),true,(51333/200000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (0,1,4),true,(178421/500000)⟩, ⟨areaIndex (0,1,4),false,(87060051/125000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),false,(510481/1000000)⟩, ⟨areaIndex (0,2,3),true,(394453/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩, ⟨areaIndex (0,2,5),true,(29017/200000)⟩, ⟨areaIndex (0,2,5),false,(176748254307/250000000000)⟩,
   ⟨areaIndex (0,2,7),false,(478361/1000000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,3,4),false,(166455795533/250000000000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(95377/500000)⟩,
   ⟨areaIndex (0,4,5),false,(16245184257/25000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),false,(492631/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),false,(191403/250000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),false,(321579/500000)⟩, ⟨areaIndex (1,3,5),true,(306551/500000)⟩,
   ⟨areaIndex (1,3,5),false,(197843051/200000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),false,(89047/200000)⟩,
   ⟨areaIndex (1,3,8),true,(98391/500000)⟩, ⟨areaIndex (1,3,8),false,(594837/1000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(4137/12500)⟩, ⟨areaIndex (1,4,5),false,(81027/100000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(407329/1000000)⟩, ⟨areaIndex (1,4,9),false,(858279987589/1000000000000)⟩, ⟨areaIndex (1,5,8),true,(144961/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(72683/125000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(165277/500000)⟩,
   ⟨areaIndex (2,3,4),true,(67873/200000)⟩, ⟨areaIndex (2,3,4),false,(655437/1000000)⟩, ⟨areaIndex (2,3,5),true,(70623/100000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(132127/200000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(23771/200000)⟩, ⟨areaIndex (2,4,8),false,(393621/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(60259/200000)⟩, ⟨areaIndex (2,5,7),true,(37489/250000)⟩, ⟨areaIndex (2,5,7),false,(462683/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(132709/1000000)⟩, ⟨areaIndex (2,5,8),false,(427581/1000000)⟩, ⟨areaIndex (2,7,8),true,(99537/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),false,(80692304329/250000000000)⟩, ⟨areaIndex (3,4,5),false,(29377/100000)⟩,
   ⟨areaIndex (3,4,7),true,(30673/200000)⟩, ⟨areaIndex (3,4,7),false,(469437/1000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),false,(69097/200000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(42097/125000)⟩,
   ⟨areaIndex (3,5,9),false,(785533/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(18847/125000)⟩,
   ⟨areaIndex (4,5,7),true,(72327/250000)⟩, ⟨areaIndex (4,5,7),false,(514843/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(6029/62500)⟩, ⟨areaIndex (4,7,8),false,(321999/1000000)⟩, ⟨areaIndex (4,7,9),true,(23059/200000)⟩,
   ⟨areaIndex (4,7,9),false,(440137/1000000)⟩, ⟨areaIndex (4,8,9),true,(2749/25000)⟩, ⟨areaIndex (5,7,8),true,(24961/250000)⟩,
   ⟨areaIndex (5,7,8),false,(279851/1000000)⟩, ⟨areaIndex (5,7,9),true,(25413/200000)⟩, ⟨areaIndex (5,7,9),false,(414469/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppppmmStage2
