module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmppppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmppppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((180661/1000000),(721/1000)), ((113503/1000000),(201211/500000)), ((574777/1000000),(881577/1000000)), ((611399/1000000),(907/1000)), ((574777/1000000),(881577/1000000)), ((611399/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((334383/1000000),(788577/1000000)), ((60541/500000),(575311/1000000)), ((113503/1000000),(568169/1000000)), ((67401/200000),(208749/250000)), ((367029/500000),(1)), ((60541/500000),(140857/250000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(946545739/1000000000)⟩, ⟨areaIndex (1,3,5),false,(989444221/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(302237268837/500000000000)⟩, ⟨areaIndex (1,2,4),false,(384037/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(871862476083/1000000000000)⟩, ⟨areaIndex (0,3,4),false,(285880352287/500000000000)⟩, ⟨areaIndex (0,2,9),false,(157607809639/250000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩, ⟨areaIndex (0,1,9),false,(175778776321/250000000000)⟩,
   ⟨areaIndex (0,1,4),false,(149578551/200000000)⟩, ⟨areaIndex (0,1,3),false,(198962623/250000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(611399/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(214119647713/500000000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(114775527607/500000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (946545739/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989444221/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (302237268837/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (384037/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (871862476083/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (285880352287/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (157607809639/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (175778776321/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (149578551/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (611399/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (214119647713/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (114775527607/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 2 1 3 4 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 4 2 3 5 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 4 2 5 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 8 1 3 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 9 2 4 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 7 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 9 2 4 5 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 8 2 3 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 8 0 2 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 9 0 2 3 4

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 8 9 0 2 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,2,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,4,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,5,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (4,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,1,9) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,2,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,4) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,3,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,4,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,5,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (2,8,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (3,5,9) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 5 1 3 4 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 7 0 3 4 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,2,4,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,2,7,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (1,2,4,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,4,7,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (4,5,8,9)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .fan (1,3,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (4,5,9) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 2 8 0 1 7 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 5 9 2 4 7 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (0,1,7,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (0,2,3,4)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (1,2,3,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (2,3,7,8)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (0,2,4,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def terms68 : SignedPoly := [((-1),[(0,3,4),(0,4,7)]), ((-1023/1000),[(0,3,4)]), ((1023/1000),[(3,4,7)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation69 : Relation := .fan (1,2,4) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (0,4,7,9)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .fan (0,4,7) 8

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨9,0,2,3,5⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 0 7 2 3 4 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 0 7 2 3 5 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 2 7 3 4 8 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 5 9 2 3 7 8

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (0,3,4,7)

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 0 8 2 3 4 5

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 5 9 3 4 7 8

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 0 8 2 3 4 9

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .six 0 8 2 3 5 9

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .affine (0,2,3,7)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (0,2,8,9)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (1,5,7,9)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .affine (2,7,8,9)

def clause90 : Clause := [(relation90.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hs,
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
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   clause68_holds S hs,
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 45, 26],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 0,[10, 52, 46],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[62, 48, 59, 54, 14],⟨areaIndex (0,2,5),true,(48931/500000)⟩⟩, .regular ⟨.polynomial 2,[56, 48, 55, 50, 10],⟨areaIndex (0,2,8),true,(91269/500000)⟩⟩,
   .regular ⟨.polynomial 3,[56, 27, 0, 31, 2],⟨areaIndex (0,2,7),true,(58597/500000)⟩⟩, .regular ⟨.polynomial 4,[33, 28, 32, 30, 3],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[65, 25, 55, 42, 9],⟨areaIndex (0,3,9),true,(164091/1000000)⟩⟩, .regular ⟨.polynomial 6,[53, 33, 52, 35, 16],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 7,[55, 34, 53, 38, 7],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 8,[48, 59, 28, 69, 45, 61, 19],⟨areaIndex (1,4,9),true,(279949/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[27, 62, 34, 59, 39, 56, 11],⟨areaIndex (0,4,9),true,(147967/500000)⟩⟩, .regular ⟨.polynomial 10,[25, 63, 32, 57, 35, 56, 17],⟨areaIndex (2,5,8),true,(33387/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(33387/250000)⟩, ⟨areaIndex (0,4,9),true,(147967/500000)⟩, ⟨areaIndex (1,4,9),true,(279949/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(101837/1000000)⟩, ⟨areaIndex (4,5,8),true,(25661/250000)⟩, ⟨areaIndex (0,3,9),true,(164091/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (0,2,7),true,(58597/500000)⟩, ⟨areaIndex (0,2,8),true,(91269/500000)⟩,
   ⟨areaIndex (0,2,5),true,(48931/500000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,2,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[31, 67, 2, 59, 48, 57, 15],⟨areaIndex (0,8,9),true,(6269/62500)⟩⟩, .regular ⟨.polynomial 12,[40, 0, 36, 2, 39, 56, 21],⟨areaIndex (4,7,8),true,(99609/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[47, 70, 63, 55, 66, 51, 24],⟨areaIndex (1,4,7),true,(22939/200000)⟩⟩, .regular ⟨.polynomial 14,[7, 44, 3, 34, 41, 32, 15],⟨areaIndex (3,8,9),true,(113213/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[33, 42, 40, 7, 45, 8, 17],⟨areaIndex (4,8,9),true,(61169/500000)⟩⟩, .regular ⟨.polynomial 16,[69, 32, 63, 40, 14, 3, 17],⟨areaIndex (0,7,8),true,(294/3125)⟩⟩,
   .regular ⟨.polynomial 17,[56, 61, 66, 52, 75, 34, 31],⟨areaIndex (5,7,9),true,(28729/250000)⟩⟩, .regular ⟨.polynomial 18,[52, 62, 68, 41, 71, 35, 29],⟨areaIndex (4,7,9),true,(22939/200000)⟩⟩,
   .regular ⟨.polynomial 19,[73, 34, 68, 41, 17, 4, 21],⟨areaIndex (0,8,9),true,(136017/1000000)⟩⟩, .regular ⟨.polynomial 20,[30, 17, 66],⟨areaIndex (2,4,8),false,(606039/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[69, 67, 13],⟨areaIndex (0,3,4),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 22,[68, 5, 9],⟨areaIndex (0,4,7),true,(286689/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(286689/1000000)⟩, ⟨areaIndex (0,3,4),true,(287837/1000000)⟩, ⟨areaIndex (2,4,8),false,(606039/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(136017/1000000)⟩, ⟨areaIndex (4,7,9),true,(22939/200000)⟩, ⟨areaIndex (5,7,9),true,(28729/250000)⟩,
   ⟨areaIndex (0,7,8),true,(294/3125)⟩, ⟨areaIndex (4,8,9),true,(61169/500000)⟩, ⟨areaIndex (3,8,9),true,(113213/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(22939/200000)⟩, ⟨areaIndex (4,7,8),true,(99609/1000000)⟩, ⟨areaIndex (0,8,9),true,(6269/62500)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[69, 3, 7],⟨areaIndex (0,4,9),true,(70271/200000)⟩⟩, .regular ⟨.polynomial 24,[52, 48, 11],⟨areaIndex (2,4,8),true,(285609/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 48, 7],⟨areaIndex (2,5,9),true,(313139/1000000)⟩⟩, .regular ⟨.polynomial 26,[45, 11, 41],⟨areaIndex (3,5,9),true,(299213/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 14, 43],⟨areaIndex (4,5,7),true,(295253/1000000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (0,1,3),false,(712163/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[58],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 30,[4],⟨areaIndex (4,5,9),false,(686861/1000000)⟩⟩,
   .support 31 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [53, 10] ⟨areaIndex (2,4,9),true,(28429/250000)⟩, .regular ⟨.polynomial 32,[75],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 33,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 33,[67],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(28429/250000)⟩, ⟨areaIndex (4,5,9),false,(686861/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (0,1,3),false,(712163/1000000)⟩, ⟨areaIndex (4,5,7),true,(295253/1000000)⟩, ⟨areaIndex (3,5,9),true,(299213/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(313139/1000000)⟩, ⟨areaIndex (2,4,8),true,(285609/1000000)⟩, ⟨areaIndex (0,4,9),true,(70271/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[64],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[49, 72, 82, 92, 30, 73, 56],⟨areaIndex (3,8,9),true,(124969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[49, 72, 81, 94, 15, 77, 57],⟨areaIndex (3,4,7),true,(128027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[48, 66, 15, 34, 32, 68, 58],⟨areaIndex (3,7,9),true,(100499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[49, 14, 85, 36, 49],⟨areaIndex (0,2,8),false,(62871/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[50, 15, 86, 37, 49, 10],⟨areaIndex (2,8,9),false,(1987/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[51, 16, 87, 38, 19, 75],⟨areaIndex (3,4,8),true,(6609/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[52, 17, 88, 39, 89, 71],⟨areaIndex (4,5,8),true,(103341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,9, true⟩,[53, 18, 89, 40, 19, 11],⟨areaIndex (4,8,9),true,(62913/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[53, 67, 88, 40, 92, 75, 7],⟨areaIndex (3,7,8),true,(126381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[54, 68, 89, 41, 90, 34, 60],⟨areaIndex (5,7,8),true,(98981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[54, 4, 92, 94, 57, 10],⟨areaIndex (2,3,8),false,(129371/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(129371/200000)⟩, ⟨areaIndex (5,7,8),true,(98981/1000000)⟩, ⟨areaIndex (3,7,8),true,(126381/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(62913/500000)⟩, ⟨areaIndex (4,5,8),true,(103341/1000000)⟩, ⟨areaIndex (3,4,8),true,(6609/62500)⟩,
   ⟨areaIndex (2,8,9),false,(1987/4000)⟩, ⟨areaIndex (0,2,8),false,(62871/125000)⟩, ⟨areaIndex (3,7,9),true,(100499/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(128027/1000000)⟩, ⟨areaIndex (3,8,9),true,(124969/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[55, 5, 93, 95, 57, 81],⟨areaIndex (2,4,8),false,(575529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[56, 6, 94, 96, 92, 9, 29],⟨areaIndex (7,8,9),true,(24437/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[55, 81, 87, 91, 108, 102, 27],⟨areaIndex (0,4,7),true,(83949/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[56, 82, 88, 92, 86, 25, 8],⟨areaIndex (4,7,8),true,(60259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[56, 79, 37, 93, 88, 81, 71],⟨areaIndex (3,7,9),true,(115521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 7, 76, 84, 50, 101, 97],⟨areaIndex (0,5,7),true,(120691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[6, 8, 77, 85, 86, 42],⟨areaIndex (2,5,7),true,(59489/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[55, 26, 0, 82, 55],⟨areaIndex (4,5,7),false,(669599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[56, 12, 44, 30, 116, 114, 113],⟨areaIndex (0,1,8),true,(15147/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[57, 13, 45, 31, 20, 21],⟨areaIndex (3,4,8),false,(51929/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[58, 14, 46, 32, 87, 77, 30],⟨areaIndex (3,8,9),true,(159807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[10, 7, 82, 86, 111, 55],⟨areaIndex (0,2,7),true,(3541/25000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(3541/25000)⟩, ⟨areaIndex (3,8,9),true,(159807/1000000)⟩, ⟨areaIndex (3,4,8),false,(51929/200000)⟩,
   ⟨areaIndex (0,1,8),true,(15147/125000)⟩, ⟨areaIndex (4,5,7),false,(669599/1000000)⟩, ⟨areaIndex (2,5,7),true,(59489/500000)⟩,
   ⟨areaIndex (0,5,7),true,(120691/1000000)⟩, ⟨areaIndex (3,7,9),true,(115521/1000000)⟩, ⟨areaIndex (4,7,8),true,(60259/500000)⟩,
   ⟨areaIndex (0,4,7),true,(83949/250000)⟩, ⟨areaIndex (7,8,9),true,(24437/250000)⟩, ⟨areaIndex (2,4,8),false,(575529/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[11, 8, 83, 87, 88, 48],⟨areaIndex (2,5,7),true,(133723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[12, 9, 84, 88, 24, 3],⟨areaIndex (3,4,7),false,(249063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[20, 12, 84, 85, 122, 5, 116],⟨areaIndex (0,1,7),true,(133097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[7, 16, 11, 19, 27, 1],⟨areaIndex (3,4,8),false,(12599/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[32, 78, 19, 20, 122, 121, 118],⟨areaIndex (0,1,8),true,(18271/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[33, 79, 20, 21, 14, 11, 108],⟨areaIndex (0,7,8),true,(65473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[34, 80, 21, 22, 94, 39],⟨areaIndex (2,5,8),true,(141079/1000000)⟩⟩, .regular ⟨.polynomial 35,[1, 90],⟨areaIndex (0,2,4),true,(182699/250000)⟩⟩,
   .regular ⟨.polynomial 36,[91, 21],⟨areaIndex (2,3,5),true,(698831/1000000)⟩⟩, .regular ⟨.polynomial 37,[92, 22],⟨areaIndex (2,4,5),true,(698831/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 115, 105],⟨areaIndex (0,1,4),true,(41521/125000)⟩⟩, .regular ⟨.polynomial 39,[8, 114, 105],⟨areaIndex (0,1,9),true,(319097/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(319097/1000000)⟩, ⟨areaIndex (0,1,4),true,(41521/125000)⟩, ⟨areaIndex (2,4,5),true,(698831/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(698831/1000000)⟩, ⟨areaIndex (0,2,4),true,(182699/250000)⟩, ⟨areaIndex (2,5,8),true,(141079/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(65473/500000)⟩, ⟨areaIndex (0,1,8),true,(18271/125000)⟩, ⟨areaIndex (3,4,8),false,(12599/50000)⟩,
   ⟨areaIndex (0,1,7),true,(133097/1000000)⟩, ⟨areaIndex (3,4,7),false,(249063/1000000)⟩, ⟨areaIndex (2,5,7),true,(133723/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 40,[12, 115, 94],⟨areaIndex (0,2,9),true,(8191/25000)⟩⟩, .regular ⟨.polynomial 41,[120, 118, 30],⟨areaIndex (0,3,4),true,(9117/31250)⟩⟩,
   .regular ⟨.polynomial 42,[105, 97, 28],⟨areaIndex (2,3,8),true,(312381/1000000)⟩⟩, .regular ⟨.polynomial 43,[102, 98, 23],⟨areaIndex (2,4,8),true,(153259/500000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 98, 57],⟨areaIndex (2,5,9),true,(341639/1000000)⟩⟩, .regular ⟨.polynomial 45,[100, 99, 27],⟨areaIndex (2,8,9),true,(70937/250000)⟩⟩,
   .regular ⟨.polynomial 46,[96, 19, 92],⟨areaIndex (3,5,9),true,(345807/1000000)⟩⟩, .regular ⟨.polynomial 47,[11, 108, 6, 112, 89],⟨areaIndex (2,4,9),true,(120641/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 103, 107, 13, 31],⟨areaIndex (2,5,7),true,(135721/1000000)⟩⟩, .regular ⟨.polynomial 6,[127, 5, 126, 11, 90],⟨areaIndex (4,5,8),true,(106057/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[139, 13, 130, 48, 84],⟨areaIndex (0,2,5),true,(36089/250000)⟩⟩, .regular ⟨.polynomial 49,[13, 97, 6, 1, 51],⟨areaIndex (2,5,8),true,(36843/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(36843/250000)⟩, ⟨areaIndex (0,2,5),true,(36089/250000)⟩, ⟨areaIndex (4,5,8),true,(106057/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(135721/1000000)⟩, ⟨areaIndex (2,4,9),true,(120641/1000000)⟩, ⟨areaIndex (3,5,9),true,(345807/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(70937/250000)⟩, ⟨areaIndex (2,5,9),true,(341639/1000000)⟩, ⟨areaIndex (2,4,8),true,(153259/500000)⟩,
   ⟨areaIndex (2,3,8),true,(312381/1000000)⟩, ⟨areaIndex (0,3,4),true,(9117/31250)⟩, ⟨areaIndex (0,2,9),true,(8191/25000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 7,[131, 8, 129, 9, 20],⟨areaIndex (0,2,8),true,(228421/1000000)⟩⟩, .regular ⟨.polynomial 7,[132, 9, 130, 10, 44],⟨areaIndex (3,4,8),true,(22887/200000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 18, 9, 12, 115, 132, 51],⟨areaIndex (0,4,9),true,(398053/1000000)⟩⟩, .regular ⟨.polynomial 12,[114, 66, 110, 0, 11, 130, 95],⟨areaIndex (4,7,8),true,(124001/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[127, 7, 49, 54, 125, 18, 53],⟨areaIndex (1,4,7),true,(5417/40000)⟩⟩, .regular ⟨.polynomial 51,[15, 112, 134, 120, 136, 116, 25],⟨areaIndex (0,2,7),true,(44081/250000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 14, 13, 4, 119, 8, 55],⟨areaIndex (4,8,9),true,(170843/1000000)⟩⟩, .regular ⟨.polynomial 17,[129, 134, 139, 125, 148, 38, 61],⟨areaIndex (5,7,9),true,(131361/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[125, 135, 18, 114, 24, 39, 102],⟨areaIndex (4,7,9),true,(69249/500000)⟩⟩, .regular ⟨.polynomial 20,[102, 8, 138],⟨areaIndex (2,4,8),false,(140039/250000)⟩⟩,
   .regular ⟨.polynomial 52,[103, 21, 63],⟨areaIndex (0,4,9),false,(859937/1000000)⟩⟩, .regular ⟨.polynomial 53,[5, 138, 117],⟨areaIndex (0,2,9),true,(90581/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(90581/250000)⟩, ⟨areaIndex (0,4,9),false,(859937/1000000)⟩, ⟨areaIndex (2,4,8),false,(140039/250000)⟩,
   ⟨areaIndex (4,7,9),true,(69249/500000)⟩, ⟨areaIndex (5,7,9),true,(131361/1000000)⟩, ⟨areaIndex (4,8,9),true,(170843/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(44081/250000)⟩, ⟨areaIndex (1,4,7),true,(5417/40000)⟩, ⟨areaIndex (4,7,8),true,(124001/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(398053/1000000)⟩, ⟨areaIndex (3,4,8),true,(22887/200000)⟩, ⟨areaIndex (0,2,8),true,(228421/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[143, 141, 10],⟨areaIndex (0,3,4),true,(60087/200000)⟩⟩, .regular ⟨.polynomial 54,[138, 8, 124],⟨areaIndex (1,2,4),true,(12857/40000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 132, 5],⟨areaIndex (1,4,9),true,(366923/1000000)⟩⟩, .regular ⟨.polynomial 24,[126, 122, 11],⟨areaIndex (2,4,8),true,(310001/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 122, 8],⟨areaIndex (2,5,9),true,(180041/500000)⟩⟩, .regular ⟨.polynomial 27,[19, 13, 54],⟨areaIndex (4,5,7),true,(329039/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[20, 11, 116],⟨areaIndex (4,5,9),true,(3699/10000)⟩⟩, .regular ⟨.polynomial 28,[6],⟨areaIndex (0,1,3),false,(139913/200000)⟩⟩,
   .regular ⟨.polynomial 29,[34],⟨areaIndex (2,4,9),false,(301169/1000000)⟩⟩, .regular ⟨.polynomial 29,[25],⟨areaIndex (2,4,5),false,(879359/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (2,5,9),false,(6301/10000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (4,5,9),false,(319959/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(319959/500000)⟩, ⟨areaIndex (2,5,9),false,(6301/10000)⟩, ⟨areaIndex (2,4,5),false,(879359/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(301169/1000000)⟩, ⟨areaIndex (0,1,3),false,(139913/200000)⟩, ⟨areaIndex (4,5,9),true,(3699/10000)⟩,
   ⟨areaIndex (4,5,7),true,(329039/1000000)⟩, ⟨areaIndex (2,5,9),true,(180041/500000)⟩, ⟨areaIndex (2,4,8),true,(310001/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(366923/1000000)⟩, ⟨areaIndex (1,2,4),true,(12857/40000)⟩, ⟨areaIndex (0,3,4),true,(60087/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 31 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [30, 14] ⟨areaIndex (2,4,9),true,(64189/500000)⟩, .regular ⟨.polynomial 33,[40],⟨areaIndex (3,4,5),false,(301169/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[40],⟨areaIndex (2,3,4),false,(301169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[122, 145, 154, 48, 14, 150, 130],⟨areaIndex (3,4,7),true,(129693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[121, 12, 157, 27, 121],⟨areaIndex (0,2,8),false,(29911/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[122, 13, 158, 28, 17, 18],⟨areaIndex (0,8,9),false,(214303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[123, 14, 159, 29, 124, 3],⟨areaIndex (2,3,8),false,(640349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[124, 15, 160, 30, 123, 10],⟨areaIndex (2,8,9),false,(119653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[125, 16, 161, 31, 19, 149],⟨areaIndex (3,4,8),true,(59069/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[126, 17, 162, 32, 163, 47],⟨areaIndex (4,5,8),true,(13303/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[126, 140, 161, 28, 165, 43, 59],⟨areaIndex (3,7,8),true,(144047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[127, 141, 162, 29, 163, 35, 133],⟨areaIndex (5,7,8),true,(5051/50000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(5051/50000)⟩, ⟨areaIndex (3,7,8),true,(144047/1000000)⟩, ⟨areaIndex (4,5,8),true,(13303/125000)⟩,
   ⟨areaIndex (3,4,8),true,(59069/500000)⟩, ⟨areaIndex (2,8,9),false,(119653/250000)⟩, ⟨areaIndex (2,3,8),false,(640349/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(214303/500000)⟩, ⟨areaIndex (0,2,8),false,(29911/62500)⟩, ⟨areaIndex (3,4,7),true,(129693/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(301169/1000000)⟩, ⟨areaIndex (3,4,5),false,(301169/1000000)⟩, ⟨areaIndex (2,4,9),true,(64189/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[127, 3, 165, 167, 163, 67, 27],⟨areaIndex (7,8,9),true,(104063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[126, 152, 158, 162, 50, 53, 24],⟨areaIndex (0,4,7),true,(181179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[127, 153, 159, 163, 157, 22, 5],⟨areaIndex (4,7,8),true,(15681/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[8, 4, 146, 154, 40, 171, 167],⟨areaIndex (0,5,7),true,(26313/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[18, 22, 43, 151, 153, 143, 45],⟨areaIndex (3,7,9),true,(14967/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[19, 23, 44, 152, 19],⟨areaIndex (4,5,7),false,(325319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[20, 8, 42, 26, 15, 16],⟨areaIndex (3,4,8),false,(250697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[21, 9, 43, 27, 156, 146, 48],⟨areaIndex (3,8,9),true,(91061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[34, 5, 151, 155, 58, 44],⟨areaIndex (2,5,7),true,(140491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[35, 6, 152, 156, 18, 2],⟨areaIndex (3,4,7),false,(60697/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[14, 9, 152, 153, 190, 65, 58],⟨areaIndex (0,1,7),true,(2301/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 11, 8, 13, 21, 1],⟨areaIndex (3,4,8),false,(12243/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(12243/50000)⟩, ⟨areaIndex (0,1,7),true,(2301/15625)⟩, ⟨areaIndex (3,4,7),false,(60697/250000)⟩,
   ⟨areaIndex (2,5,7),true,(140491/1000000)⟩, ⟨areaIndex (3,8,9),true,(91061/500000)⟩, ⟨areaIndex (3,4,8),false,(250697/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(325319/500000)⟩, ⟨areaIndex (3,7,9),true,(14967/125000)⟩, ⟨areaIndex (0,5,7),true,(26313/200000)⟩,
   ⟨areaIndex (4,7,8),true,(15681/125000)⟩, ⟨areaIndex (0,4,7),true,(181179/500000)⟩, ⟨areaIndex (7,8,9),true,(104063/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[24, 146, 41, 14, 61, 189, 60],⟨areaIndex (0,1,8),true,(2067/12500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[25, 147, 42, 15, 65, 50, 37],⟨areaIndex (0,2,8),true,(265833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[26, 148, 43, 16, 12, 10, 177],⟨areaIndex (0,7,8),true,(71221/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[27, 149, 44, 17, 37, 101, 175],⟨areaIndex (1,2,8),true,(87927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[28, 150, 45, 18, 66, 35],⟨areaIndex (2,5,8),true,(80723/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[29, 151, 46, 19, 32, 30],⟨areaIndex (2,8,9),false,(95501/200000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 161],⟨areaIndex (0,2,4),true,(185573/250000)⟩⟩, .regular ⟨.polynomial 36,[162, 19],⟨areaIndex (2,3,5),true,(70087/100000)⟩⟩,
   .regular ⟨.polynomial 37,[163, 20],⟨areaIndex (2,4,5),true,(70087/100000)⟩⟩, .regular ⟨.polynomial 38,[8, 186, 176],⟨areaIndex (0,1,4),true,(1098/3125)⟩⟩,
   .regular ⟨.polynomial 39,[11, 185, 176],⟨areaIndex (0,1,9),true,(20829/62500)⟩⟩, .regular ⟨.polynomial 0,[152, 9, 188],⟨areaIndex (2,4,8),false,(65343/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(65343/125000)⟩, ⟨areaIndex (0,1,9),true,(20829/62500)⟩, ⟨areaIndex (0,1,4),true,(1098/3125)⟩,
   ⟨areaIndex (2,4,5),true,(70087/100000)⟩, ⟨areaIndex (2,3,5),true,(70087/100000)⟩, ⟨areaIndex (0,2,4),true,(185573/250000)⟩,
   ⟨areaIndex (2,8,9),false,(95501/200000)⟩, ⟨areaIndex (2,5,8),true,(80723/500000)⟩, ⟨areaIndex (1,2,8),true,(87927/500000)⟩,
   ⟨areaIndex (0,7,8),true,(71221/500000)⟩, ⟨areaIndex (0,2,8),true,(265833/1000000)⟩, ⟨areaIndex (0,1,8),true,(2067/12500)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 41,[191, 189, 27],⟨areaIndex (0,3,4),true,(152069/500000)⟩⟩, .regular ⟨.polynomial 57,[182, 179, 20],⟨areaIndex (1,3,9),true,(38217/125000)⟩⟩,
   .regular ⟨.polynomial 42,[177, 169, 27],⟨areaIndex (2,3,8),true,(330047/1000000)⟩⟩, .regular ⟨.polynomial 43,[174, 170, 24],⟨areaIndex (2,4,8),true,(38931/125000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 170, 56],⟨areaIndex (2,5,9),true,(91213/250000)⟩⟩, .regular ⟨.polynomial 45,[172, 171, 28],⟨areaIndex (2,8,9),true,(290063/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[168, 22, 164],⟨areaIndex (3,5,9),true,(184061/500000)⟩⟩, .regular ⟨.polynomial 58,[33, 60, 165],⟨areaIndex (4,5,9),true,(370267/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[185, 23, 12, 179, 46],⟨areaIndex (2,3,7),true,(93043/1000000)⟩⟩, .regular ⟨.polynomial 4,[12, 176, 180, 16, 9],⟨areaIndex (2,5,7),true,(38353/250000)⟩⟩,
   .regular ⟨.polynomial 60,[15, 173, 9, 45, 59],⟨areaIndex (2,3,4),true,(125681/1000000)⟩⟩, .regular ⟨.polynomial 6,[201, 7, 200, 14, 164],⟨areaIndex (4,5,8),true,(13349/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(13349/125000)⟩, ⟨areaIndex (2,3,4),true,(125681/1000000)⟩, ⟨areaIndex (2,5,7),true,(38353/250000)⟩,
   ⟨areaIndex (2,3,7),true,(93043/1000000)⟩, ⟨areaIndex (4,5,9),true,(370267/1000000)⟩, ⟨areaIndex (3,5,9),true,(184061/500000)⟩,
   ⟨areaIndex (2,8,9),true,(290063/1000000)⟩, ⟨areaIndex (2,5,9),true,(91213/250000)⟩, ⟨areaIndex (2,4,8),true,(38931/125000)⟩,
   ⟨areaIndex (2,3,8),true,(330047/1000000)⟩, ⟨areaIndex (1,3,9),true,(38217/125000)⟩, ⟨areaIndex (0,3,4),true,(152069/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 48,[213, 16, 204, 122, 158],⟨areaIndex (0,2,5),true,(144547/1000000)⟩⟩, .regular ⟨.polynomial 49,[16, 171, 8, 1, 49],⟨areaIndex (2,5,8),true,(81373/500000)⟩⟩,
   .regular ⟨.polynomial 7,[205, 10, 203, 11, 45],⟨areaIndex (3,4,8),true,(124659/1000000)⟩⟩, .regular ⟨.polynomial 11,[178, 26, 60, 206, 13, 204, 45],⟨areaIndex (1,3,4),true,(36367/200000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 6, 48, 126, 197, 19, 125],⟨areaIndex (1,4,7),true,(71257/500000)⟩⟩, .regular ⟨.polynomial 51,[16, 184, 206, 8, 208, 188, 29],⟨areaIndex (0,2,7),true,(7447/40000)⟩⟩,
   .regular ⟨.polynomial 61,[196, 28, 205, 26, 19, 185, 24],⟨areaIndex (0,1,7),true,(150931/1000000)⟩⟩, .regular ⟨.polynomial 15,[12, 15, 14, 4, 192, 7, 128],⟨areaIndex (4,8,9),true,(93751/500000)⟩⟩,
   .regular ⟨.polynomial 62,[191, 178, 187, 12, 16, 72, 57],⟨areaIndex (4,7,8),true,(26661/200000)⟩⟩, .regular ⟨.polynomial 17,[203, 208, 213, 199, 222, 40, 61],⟨areaIndex (5,7,9),true,(134287/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 209, 21, 188, 27, 41, 176],⟨areaIndex (4,7,9),true,(91/625)⟩⟩, .regular ⟨.polynomial 63,[4, 210, 201],⟨areaIndex (0,1,9),true,(336931/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(336931/1000000)⟩, ⟨areaIndex (4,7,9),true,(91/625)⟩, ⟨areaIndex (5,7,9),true,(134287/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(26661/200000)⟩, ⟨areaIndex (4,8,9),true,(93751/500000)⟩, ⟨areaIndex (0,1,7),true,(150931/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(7447/40000)⟩, ⟨areaIndex (1,4,7),true,(71257/500000)⟩, ⟨areaIndex (1,3,4),true,(36367/200000)⟩,
   ⟨areaIndex (3,4,8),true,(124659/1000000)⟩, ⟨areaIndex (2,5,8),true,(81373/500000)⟩, ⟨areaIndex (0,2,5),true,(144547/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 64,[177, 23, 57],⟨areaIndex (0,2,3),false,(54913/62500)⟩⟩, .regular ⟨.polynomial 52,[178, 73, 64],⟨areaIndex (0,4,9),false,(410211/500000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 213, 192],⟨areaIndex (0,2,9),true,(14887/40000)⟩⟩, .regular ⟨.polynomial 21,[218, 216, 12],⟨areaIndex (0,3,4),true,(310659/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[213, 209, 19],⟨areaIndex (1,2,3),true,(279043/1000000)⟩⟩, .regular ⟨.polynomial 54,[214, 12, 200],⟨areaIndex (1,2,4),true,(164257/500000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 208, 7],⟨areaIndex (1,4,9),true,(190557/500000)⟩⟩, .regular ⟨.polynomial 66,[22, 198, 56],⟨areaIndex (2,3,8),true,(33009/100000)⟩⟩,
   .regular ⟨.polynomial 24,[203, 199, 11],⟨areaIndex (2,4,8),true,(63861/200000)⟩⟩, .regular ⟨.polynomial 25,[23, 199, 11],⟨areaIndex (2,5,9),true,(380699/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 13, 58],⟨areaIndex (4,5,7),true,(341117/1000000)⟩⟩, .regular ⟨.polynomial 56,[23, 15, 193],⟨areaIndex (4,5,9),true,(193647/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(193647/500000)⟩, ⟨areaIndex (4,5,7),true,(341117/1000000)⟩, ⟨areaIndex (2,5,9),true,(380699/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(63861/200000)⟩, ⟨areaIndex (2,3,8),true,(33009/100000)⟩, ⟨areaIndex (1,4,9),true,(190557/500000)⟩,
   ⟨areaIndex (1,2,4),true,(164257/500000)⟩, ⟨areaIndex (1,2,3),true,(279043/1000000)⟩, ⟨areaIndex (0,3,4),true,(310659/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(14887/40000)⟩, ⟨areaIndex (0,4,9),false,(410211/500000)⟩, ⟨areaIndex (0,2,3),false,(54913/62500)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[8],⟨areaIndex (0,1,3),false,(689341/1000000)⟩⟩, .regular ⟨.polynomial 29,[40],⟨areaIndex (2,4,9),false,(29913/100000)⟩⟩,
   .regular ⟨.polynomial 29,[73],⟨areaIndex (2,4,5),false,(435811/500000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (2,5,9),false,(306353/500000)⟩⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (4,5,9),false,(619301/1000000)⟩⟩, .support 31 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [35, 41] ⟨areaIndex (2,4,9),true,(141843/1000000)⟩,
   .regular ⟨.polynomial 32,[13],⟨areaIndex (1,2,5),true,(279043/1000000)⟩⟩, .regular ⟨.polynomial 33,[47],⟨areaIndex (3,4,5),false,(29913/100000)⟩⟩,
   .regular ⟨.polynomial 34,[47],⟨areaIndex (2,3,4),false,(29913/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[200, 223, 232, 26, 17, 29, 208],⟨areaIndex (3,4,7),true,(133539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[199, 13, 235, 56, 199],⟨areaIndex (0,2,8),false,(58659/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[200, 14, 236, 57, 20, 21],⟨areaIndex (0,8,9),false,(397457/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(397457/1000000)⟩, ⟨areaIndex (0,2,8),false,(58659/125000)⟩, ⟨areaIndex (3,4,7),true,(133539/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(29913/100000)⟩, ⟨areaIndex (3,4,5),false,(29913/100000)⟩, ⟨areaIndex (1,2,5),true,(279043/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(141843/1000000)⟩, ⟨areaIndex (4,5,9),false,(619301/1000000)⟩, ⟨areaIndex (2,5,9),false,(306353/500000)⟩,
   ⟨areaIndex (2,4,5),false,(435811/500000)⟩, ⟨areaIndex (2,4,9),false,(29913/100000)⟩, ⟨areaIndex (0,1,3),false,(689341/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[201, 15, 237, 58, 23, 3],⟨areaIndex (2,3,8),false,(38199/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[202, 16, 238, 59, 201, 11],⟨areaIndex (2,8,9),false,(58003/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[203, 17, 239, 60, 22, 39],⟨areaIndex (3,4,8),true,(62889/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[204, 18, 240, 61, 241, 54],⟨areaIndex (4,5,8),true,(107621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[204, 218, 239, 34, 243, 20, 68],⟨areaIndex (3,7,8),true,(77147/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[205, 219, 240, 35, 241, 39, 211],⟨areaIndex (5,7,8),true,(12911/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[205, 3, 243, 245, 241, 73, 31],⟨areaIndex (7,8,9),true,(6619/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[204, 46, 236, 240, 57, 60, 27],⟨areaIndex (0,4,7),true,(373957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[7, 3, 223, 47, 43, 248, 244],⟨areaIndex (0,5,7),true,(26863/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[18, 22, 47, 228, 46, 61],⟨areaIndex (2,3,7),true,(96901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[19, 23, 48, 229, 231, 221, 51],⟨areaIndex (3,7,9),true,(61177/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[20, 24, 49, 230, 20],⟨areaIndex (4,5,7),false,(62521/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(62521/100000)⟩, ⟨areaIndex (3,7,9),true,(61177/500000)⟩, ⟨areaIndex (2,3,7),true,(96901/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(26863/200000)⟩, ⟨areaIndex (0,4,7),true,(373957/1000000)⟩, ⟨areaIndex (7,8,9),true,(6619/62500)⟩,
   ⟨areaIndex (5,7,8),true,(12911/125000)⟩, ⟨areaIndex (3,7,8),true,(77147/500000)⟩, ⟨areaIndex (4,5,8),true,(107621/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(62889/500000)⟩, ⟨areaIndex (2,8,9),false,(58003/125000)⟩, ⟨areaIndex (2,3,8),false,(38199/62500)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[21, 8, 46, 27, 15, 16],⟨areaIndex (3,4,8),false,(121639/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[22, 9, 47, 28, 234, 224, 54],⟨areaIndex (3,8,9),true,(96893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[62, 41, 229, 233, 65, 48],⟨areaIndex (2,5,7),true,(153643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[63, 42, 230, 234, 18, 2],⟨areaIndex (3,4,7),false,(235977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[14, 9, 230, 231, 268, 75, 40],⟨areaIndex (0,1,7),true,(156391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[5, 11, 44, 13, 21, 1],⟨areaIndex (3,4,8),false,(119421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[25, 224, 46, 14, 68, 267, 42],⟨areaIndex (0,1,8),true,(174187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[26, 225, 47, 15, 72, 54, 40],⟨areaIndex (0,2,8),true,(136933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[27, 226, 48, 16, 12, 11, 255],⟨areaIndex (0,7,8),true,(147699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[28, 227, 49, 17, 39, 26, 253],⟨areaIndex (1,2,8),true,(92347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[29, 228, 50, 18, 73, 36],⟨areaIndex (2,5,8),true,(85703/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[30, 229, 51, 19, 33, 31],⟨areaIndex (2,8,9),false,(229571/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(229571/500000)⟩, ⟨areaIndex (2,5,8),true,(85703/500000)⟩, ⟨areaIndex (1,2,8),true,(92347/500000)⟩,
   ⟨areaIndex (0,7,8),true,(147699/1000000)⟩, ⟨areaIndex (0,2,8),true,(136933/500000)⟩, ⟨areaIndex (0,1,8),true,(174187/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(119421/500000)⟩, ⟨areaIndex (0,1,7),true,(156391/1000000)⟩, ⟨areaIndex (3,4,7),false,(235977/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(153643/1000000)⟩, ⟨areaIndex (3,8,9),true,(96893/500000)⟩, ⟨areaIndex (3,4,8),false,(121639/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[3, 239],⟨areaIndex (0,2,4),true,(747549/1000000)⟩⟩, .regular ⟨.polynomial 36,[240, 19],⟨areaIndex (2,3,5),true,(351569/500000)⟩⟩,
   .regular ⟨.polynomial 37,[241, 20],⟨areaIndex (2,4,5),true,(351569/500000)⟩⟩, .regular ⟨.polynomial 38,[8, 264, 254],⟨areaIndex (0,1,4),true,(360187/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 263, 254],⟨areaIndex (0,1,9),true,(342391/1000000)⟩⟩, .regular ⟨.polynomial 0,[230, 9, 266],⟨areaIndex (2,4,8),false,(514711/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[269, 267, 27],⟨areaIndex (0,3,4),true,(155889/500000)⟩⟩, .regular ⟨.polynomial 57,[260, 257, 20],⟨areaIndex (1,3,9),true,(154177/500000)⟩⟩,
   .regular ⟨.polynomial 42,[22, 247, 27],⟨areaIndex (2,3,8),true,(68839/200000)⟩⟩, .regular ⟨.polynomial 44,[18, 247, 59],⟨areaIndex (2,5,9),true,(38093/100000)⟩⟩,
   .regular ⟨.polynomial 45,[249, 248, 27],⟨areaIndex (2,8,9),true,(4561/15625)⟩⟩, .regular ⟨.polynomial 46,[245, 21, 241],⟨areaIndex (3,5,9),true,(189893/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(189893/500000)⟩, ⟨areaIndex (2,8,9),true,(4561/15625)⟩, ⟨areaIndex (2,5,9),true,(38093/100000)⟩,
   ⟨areaIndex (2,3,8),true,(68839/200000)⟩, ⟨areaIndex (1,3,9),true,(154177/500000)⟩, ⟨areaIndex (0,3,4),true,(155889/500000)⟩,
   ⟨areaIndex (2,4,8),false,(514711/1000000)⟩, ⟨areaIndex (0,1,9),true,(342391/1000000)⟩, ⟨areaIndex (0,1,4),true,(360187/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(351569/500000)⟩, ⟨areaIndex (2,3,5),true,(351569/500000)⟩, ⟨areaIndex (0,2,4),true,(747549/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 58,[32, 64, 242],⟨areaIndex (4,5,9),true,(388123/1000000)⟩⟩, .regular ⟨.polynomial 59,[74, 22, 11, 256, 46],⟨areaIndex (2,3,7),true,(97177/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 253, 257, 15, 8],⟨areaIndex (2,5,7),true,(2469/15625)⟩⟩, .regular ⟨.polynomial 60,[14, 250, 8, 45, 61],⟨areaIndex (2,3,4),true,(69321/500000)⟩⟩,
   .regular ⟨.polynomial 6,[278, 55, 277, 13, 241],⟨areaIndex (4,5,8),true,(5393/50000)⟩⟩, .regular ⟨.polynomial 48,[290, 15, 281, 46, 235],⟨areaIndex (0,2,5),true,(144773/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 248, 8, 1, 49],⟨areaIndex (2,5,8),true,(85967/500000)⟩⟩, .regular ⟨.polynomial 7,[282, 58, 280, 10, 44],⟨areaIndex (3,4,8),true,(131491/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[255, 25, 61, 283, 12, 281, 44],⟨areaIndex (1,3,4),true,(50521/250000)⟩⟩, .regular ⟨.polynomial 50,[0, 6, 47, 50, 274, 18, 202],⟨areaIndex (1,4,7),true,(148387/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 261, 283, 8, 285, 265, 28],⟨areaIndex (0,2,7),true,(3909/20000)⟩⟩, .regular ⟨.polynomial 61,[273, 27, 282, 25, 18, 262, 23],⟨areaIndex (0,1,7),true,(162233/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(162233/1000000)⟩, ⟨areaIndex (0,2,7),true,(3909/20000)⟩, ⟨areaIndex (1,4,7),true,(148387/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(50521/250000)⟩, ⟨areaIndex (3,4,8),true,(131491/1000000)⟩, ⟨areaIndex (2,5,8),true,(85967/500000)⟩,
   ⟨areaIndex (0,2,5),true,(144773/1000000)⟩, ⟨areaIndex (4,5,8),true,(5393/50000)⟩, ⟨areaIndex (2,3,4),true,(69321/500000)⟩,
   ⟨areaIndex (2,5,7),true,(2469/15625)⟩, ⟨areaIndex (2,3,7),true,(97177/1000000)⟩, ⟨areaIndex (4,5,9),true,(388123/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 15,[12, 63, 14, 4, 269, 7, 205],⟨areaIndex (4,8,9),true,(99993/500000)⟩⟩, .regular ⟨.polynomial 62,[268, 255, 264, 12, 64, 75, 57],⟨areaIndex (4,7,8),true,(143009/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[280, 285, 290, 276, 299, 39, 61],⟨areaIndex (5,7,9),true,(136631/1000000)⟩⟩, .regular ⟨.polynomial 18,[11, 286, 20, 265, 26, 40, 74],⟨areaIndex (4,7,9),true,(151779/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[4, 287, 278],⟨areaIndex (0,1,9),true,(348233/1000000)⟩⟩, .regular ⟨.polynomial 64,[254, 22, 56],⟨areaIndex (0,2,3),false,(868929/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[255, 7, 273],⟨areaIndex (0,4,7),false,(593127/1000000)⟩⟩, .regular ⟨.polynomial 52,[256, 76, 65],⟨areaIndex (0,4,9),false,(202133/250000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 291, 270],⟨areaIndex (0,2,9),true,(7629/20000)⟩⟩, .regular ⟨.polynomial 21,[296, 294, 13],⟨areaIndex (0,3,4),true,(317491/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[295, 37, 8],⟨areaIndex (0,4,7),true,(95927/250000)⟩⟩, .regular ⟨.polynomial 65,[292, 288, 21],⟨areaIndex (1,2,3),true,(283177/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(283177/1000000)⟩, ⟨areaIndex (0,4,7),true,(95927/250000)⟩, ⟨areaIndex (0,3,4),true,(317491/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(7629/20000)⟩, ⟨areaIndex (0,4,9),false,(202133/250000)⟩, ⟨areaIndex (0,4,7),false,(593127/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(868929/1000000)⟩, ⟨areaIndex (0,1,9),true,(348233/1000000)⟩, ⟨areaIndex (4,7,9),true,(151779/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(136631/1000000)⟩, ⟨areaIndex (4,7,8),true,(143009/1000000)⟩, ⟨areaIndex (4,8,9),true,(99993/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 54,[293, 14, 279],⟨areaIndex (1,2,4),true,(334387/1000000)⟩⟩, .regular ⟨.polynomial 55,[15, 287, 9],⟨areaIndex (1,4,9),true,(196583/500000)⟩⟩,
   .regular ⟨.polynomial 66,[24, 277, 57],⟨areaIndex (2,3,8),true,(344471/1000000)⟩⟩, .regular ⟨.polynomial 24,[282, 278, 13],⟨areaIndex (2,4,8),true,(329009/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[25, 278, 13],⟨areaIndex (2,5,9),true,(387647/1000000)⟩⟩, .regular ⟨.polynomial 27,[24, 15, 59],⟨areaIndex (4,5,7),true,(354157/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[73, 17, 272],⟨areaIndex (4,5,8),false,(65263/200000)⟩⟩, .regular ⟨.polynomial 56,[26, 74, 273],⟨areaIndex (4,8,9),false,(418441/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[27, 19, 274],⟨areaIndex (4,5,9),true,(200423/500000)⟩⟩, .regular ⟨.polynomial 28,[11],⟨areaIndex (0,1,3),false,(682509/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[43],⟨areaIndex (2,4,9),false,(148431/500000)⟩⟩, .regular ⟨.polynomial 29,[77],⟨areaIndex (2,4,5),false,(858157/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(858157/1000000)⟩, ⟨areaIndex (2,4,9),false,(148431/500000)⟩, ⟨areaIndex (0,1,3),false,(682509/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(200423/500000)⟩, ⟨areaIndex (4,8,9),false,(418441/1000000)⟩, ⟨areaIndex (4,5,8),false,(65263/200000)⟩,
   ⟨areaIndex (4,5,7),true,(354157/1000000)⟩, ⟨areaIndex (2,5,9),true,(387647/1000000)⟩, ⟨areaIndex (2,4,8),true,(329009/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(344471/1000000)⟩, ⟨areaIndex (1,4,9),true,(196583/500000)⟩, ⟨areaIndex (1,2,4),true,(334387/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 30,[3],⟨areaIndex (2,5,9),false,(299577/500000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (4,5,9),false,(612353/1000000)⟩⟩,
   .support 68 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [58, 19] ⟨areaIndex (0,3,4),false,(140393/250000)⟩, .support 31 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [40, 45] ⟨areaIndex (2,4,9),true,(29007/200000)⟩,
   .regular ⟨.polynomial 32,[16],⟨areaIndex (1,2,5),true,(283177/1000000)⟩⟩, .regular ⟨.polynomial 33,[51],⟨areaIndex (3,4,5),false,(148431/500000)⟩⟩,
   .regular ⟨.polynomial 34,[51],⟨areaIndex (2,3,4),false,(148431/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[282, 305, 314, 31, 21, 34, 290],⟨areaIndex (3,4,7),true,(137121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[281, 16, 317, 60, 281],⟨areaIndex (0,2,8),false,(28723/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[282, 17, 318, 61, 24, 25],⟨areaIndex (0,8,9),false,(61/160)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[283, 18, 319, 62, 28, 3],⟨areaIndex (2,3,8),false,(149887/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[284, 19, 320, 63, 25, 43],⟨areaIndex (3,4,8),true,(66557/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(66557/500000)⟩, ⟨areaIndex (2,3,8),false,(149887/250000)⟩, ⟨areaIndex (0,8,9),false,(61/160)⟩,
   ⟨areaIndex (0,2,8),false,(28723/62500)⟩, ⟨areaIndex (3,4,7),true,(137121/1000000)⟩, ⟨areaIndex (2,3,4),false,(148431/500000)⟩,
   ⟨areaIndex (3,4,5),false,(148431/500000)⟩, ⟨areaIndex (1,2,5),true,(283177/1000000)⟩, ⟨areaIndex (2,4,9),true,(29007/200000)⟩,
   ⟨areaIndex (0,3,4),false,(140393/250000)⟩, ⟨areaIndex (4,5,9),false,(612353/1000000)⟩, ⟨areaIndex (2,5,9),false,(299577/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[285, 20, 321, 64, 322, 57],⟨areaIndex (4,5,8),true,(27221/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[285, 299, 320, 38, 324, 22, 71],⟨areaIndex (3,7,8),true,(80671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[286, 300, 321, 39, 322, 43, 292],⟨areaIndex (5,7,8),true,(26161/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[12, 3, 324, 326, 322, 76, 35],⟨areaIndex (7,8,9),true,(21519/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 2, 303, 50, 46, 328, 324],⟨areaIndex (0,5,7),true,(16973/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[17, 23, 50, 308, 49, 63],⟨areaIndex (2,3,7),true,(101729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[18, 24, 51, 309, 311, 301, 54],⟨areaIndex (3,7,9),true,(124079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[19, 6, 48, 27, 12, 13],⟨areaIndex (3,4,8),false,(47477/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[20, 7, 49, 28, 313, 303, 56],⟨areaIndex (3,8,9),true,(4059/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[63, 43, 308, 312, 32, 71],⟨areaIndex (1,2,7),true,(93789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[64, 44, 309, 313, 67, 51],⟨areaIndex (2,5,7),true,(158111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[65, 45, 310, 314, 16, 3],⟨areaIndex (3,4,7),false,(116239/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(116239/500000)⟩, ⟨areaIndex (2,5,7),true,(158111/1000000)⟩, ⟨areaIndex (1,2,7),true,(93789/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(4059/20000)⟩, ⟨areaIndex (3,4,8),false,(47477/200000)⟩, ⟨areaIndex (3,7,9),true,(124079/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(101729/1000000)⟩, ⟨areaIndex (0,5,7),true,(16973/125000)⟩, ⟨areaIndex (7,8,9),true,(21519/200000)⟩,
   ⟨areaIndex (5,7,8),true,(26161/250000)⟩, ⟨areaIndex (3,7,8),true,(80671/500000)⟩, ⟨areaIndex (4,5,8),true,(27221/250000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[66, 46, 311, 315, 24, 29],⟨areaIndex (4,5,7),false,(607007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[73, 9, 311, 312, 26, 29],⟨areaIndex (4,7,9),false,(61039/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[1, 11, 48, 13, 20, 2],⟨areaIndex (3,4,8),false,(29267/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[25, 305, 50, 14, 71, 348, 46],⟨areaIndex (0,1,8),true,(89481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[26, 306, 51, 15, 75, 58, 43],⟨areaIndex (0,2,8),true,(139201/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[27, 307, 52, 16, 42, 12, 336],⟨areaIndex (0,7,8),true,(151123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[28, 308, 53, 17, 41, 25, 334],⟨areaIndex (1,2,8),true,(191769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[29, 309, 54, 18, 76, 38],⟨areaIndex (2,5,8),true,(43929/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[30, 310, 55, 19, 33, 31],⟨areaIndex (2,8,9),false,(446707/1000000)⟩⟩, .regular ⟨.polynomial 35,[3, 320],⟨areaIndex (0,2,4),true,(750973/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[321, 19],⟨areaIndex (2,3,5),true,(352247/500000)⟩⟩, .regular ⟨.polynomial 37,[322, 20],⟨areaIndex (2,4,5),true,(352247/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(352247/500000)⟩, ⟨areaIndex (2,3,5),true,(352247/500000)⟩, ⟨areaIndex (0,2,4),true,(750973/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(446707/1000000)⟩, ⟨areaIndex (2,5,8),true,(43929/250000)⟩, ⟨areaIndex (1,2,8),true,(191769/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(151123/1000000)⟩, ⟨areaIndex (0,2,8),true,(139201/500000)⟩, ⟨areaIndex (0,1,8),true,(89481/500000)⟩,
   ⟨areaIndex (3,4,8),false,(29267/125000)⟩, ⟨areaIndex (4,7,9),false,(61039/200000)⟩, ⟨areaIndex (4,5,7),false,(607007/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 38,[8, 345, 335],⟨areaIndex (0,1,4),true,(182481/500000)⟩⟩, .regular ⟨.polynomial 0,[310, 8, 346],⟨areaIndex (2,4,8),false,(20407/40000)⟩⟩,
   .regular ⟨.polynomial 41,[349, 347, 26],⟨areaIndex (0,3,4),true,(159557/500000)⟩⟩, .regular ⟨.polynomial 69,[17, 65, 330],⟨areaIndex (1,2,4),true,(41897/125000)⟩⟩,
   .regular ⟨.polynomial 57,[341, 338, 21],⟨areaIndex (1,3,9),true,(310079/1000000)⟩⟩, .regular ⟨.polynomial 42,[23, 328, 27],⟨areaIndex (2,3,8),true,(356071/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 328, 63],⟨areaIndex (2,5,9),true,(193871/500000)⟩⟩, .regular ⟨.polynomial 45,[330, 329, 27],⟨areaIndex (2,8,9),true,(58719/200000)⟩⟩,
   .regular ⟨.polynomial 46,[326, 23, 322],⟨areaIndex (3,5,9),true,(7779/20000)⟩⟩, .regular ⟨.polynomial 58,[32, 68, 323],⟨areaIndex (4,5,9),true,(40187/100000)⟩⟩,
   .regular ⟨.polynomial 70,[6, 333, 15, 337, 8],⟨areaIndex (1,2,7),true,(96057/1000000)⟩⟩, .regular ⟨.polynomial 59,[79, 24, 12, 338, 47],⟨areaIndex (2,3,7),true,(101891/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(101891/1000000)⟩, ⟨areaIndex (1,2,7),true,(96057/1000000)⟩, ⟨areaIndex (4,5,9),true,(40187/100000)⟩,
   ⟨areaIndex (3,5,9),true,(7779/20000)⟩, ⟨areaIndex (2,8,9),true,(58719/200000)⟩, ⟨areaIndex (2,5,9),true,(193871/500000)⟩,
   ⟨areaIndex (2,3,8),true,(356071/1000000)⟩, ⟨areaIndex (1,3,9),true,(310079/1000000)⟩, ⟨areaIndex (1,2,4),true,(41897/125000)⟩,
   ⟨areaIndex (0,3,4),true,(159557/500000)⟩, ⟨areaIndex (2,4,8),false,(20407/40000)⟩, ⟨areaIndex (0,1,4),true,(182481/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 4,[12, 335, 339, 16, 10],⟨areaIndex (2,5,7),true,(160453/1000000)⟩⟩, .regular ⟨.polynomial 60,[15, 332, 10, 45, 65],⟨areaIndex (2,3,4),true,(71811/500000)⟩⟩,
   .regular ⟨.polynomial 6,[360, 58, 359, 14, 323],⟨areaIndex (4,5,8),true,(109027/1000000)⟩⟩, .regular ⟨.polynomial 48,[372, 16, 363, 46, 317],⟨areaIndex (0,2,5),true,(73033/500000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 330, 9, 1, 50],⟨areaIndex (2,5,8),true,(176029/1000000)⟩⟩, .regular ⟨.polynomial 7,[364, 61, 362, 11, 44],⟨areaIndex (3,4,8),true,(27727/200000)⟩⟩,
   .regular ⟨.polynomial 11,[337, 26, 64, 365, 13, 363, 44],⟨areaIndex (1,3,4),true,(269/1250)⟩⟩, .regular ⟨.polynomial 50,[0, 6, 47, 50, 356, 19, 284],⟨areaIndex (1,4,7),true,(38279/250000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 343, 365, 8, 367, 347, 29],⟨areaIndex (0,2,7),true,(40833/200000)⟩⟩, .regular ⟨.polynomial 61,[355, 28, 364, 26, 76, 344, 24],⟨areaIndex (0,1,7),true,(170383/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 66, 15, 4, 351, 7, 287],⟨areaIndex (4,8,9),true,(105767/500000)⟩⟩, .regular ⟨.polynomial 62,[350, 337, 346, 13, 67, 80, 58],⟨areaIndex (4,7,8),true,(949/6250)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(949/6250)⟩, ⟨areaIndex (4,8,9),true,(105767/500000)⟩, ⟨areaIndex (0,1,7),true,(170383/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(40833/200000)⟩, ⟨areaIndex (1,4,7),true,(38279/250000)⟩, ⟨areaIndex (1,3,4),true,(269/1250)⟩,
   ⟨areaIndex (3,4,8),true,(27727/200000)⟩, ⟨areaIndex (2,5,8),true,(176029/1000000)⟩, ⟨areaIndex (0,2,5),true,(73033/500000)⟩,
   ⟨areaIndex (4,5,8),true,(109027/1000000)⟩, ⟨areaIndex (2,3,4),true,(71811/500000)⟩, ⟨areaIndex (2,5,7),true,(160453/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 17,[362, 367, 372, 358, 381, 41, 62],⟨areaIndex (5,7,9),true,(69117/500000)⟩⟩, .regular ⟨.polynomial 18,[11, 368, 22, 347, 27, 42, 79],⟨areaIndex (4,7,9),true,(156761/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[4, 369, 360],⟨areaIndex (0,1,9),true,(356383/1000000)⟩⟩, .regular ⟨.polynomial 64,[336, 24, 56],⟨areaIndex (0,2,3),false,(34373/40000)⟩⟩,
   .regular ⟨.polynomial 67,[337, 7, 355],⟨areaIndex (0,4,7),false,(146103/250000)⟩⟩, .regular ⟨.polynomial 53,[8, 372, 351],⟨areaIndex (0,2,9),true,(78033/200000)⟩⟩,
   .regular ⟨.polynomial 21,[377, 375, 12],⟨areaIndex (0,3,4),true,(64927/200000)⟩⟩, .regular ⟨.polynomial 22,[376, 37, 7],⟨areaIndex (0,4,7),true,(395963/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[3, 375, 42],⟨areaIndex (0,4,9),false,(796607/1000000)⟩⟩, .regular ⟨.polynomial 65,[22, 370, 21],⟨areaIndex (1,2,3),true,(72737/250000)⟩⟩,
   .regular ⟨.polynomial 54,[23, 14, 361],⟨areaIndex (1,2,4),true,(342173/1000000)⟩⟩, .regular ⟨.polynomial 55,[15, 369, 9],⟨areaIndex (1,4,9),true,(402877/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(402877/1000000)⟩, ⟨areaIndex (1,2,4),true,(342173/1000000)⟩, ⟨areaIndex (1,2,3),true,(72737/250000)⟩,
   ⟨areaIndex (0,4,9),false,(796607/1000000)⟩, ⟨areaIndex (0,4,7),true,(395963/1000000)⟩, ⟨areaIndex (0,3,4),true,(64927/200000)⟩,
   ⟨areaIndex (0,2,9),true,(78033/200000)⟩, ⟨areaIndex (0,4,7),false,(146103/250000)⟩, ⟨areaIndex (0,2,3),false,(34373/40000)⟩,
   ⟨areaIndex (0,1,9),true,(356383/1000000)⟩, ⟨areaIndex (4,7,9),true,(156761/1000000)⟩, ⟨areaIndex (5,7,9),true,(69117/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 66,[24, 359, 58],⟨areaIndex (2,3,8),true,(356233/1000000)⟩⟩, .regular ⟨.polynomial 24,[364, 360, 13],⟨areaIndex (2,4,8),true,(4223/12500)⟩⟩,
   .regular ⟨.polynomial 25,[25, 360, 13],⟨areaIndex (2,5,9),true,(391687/1000000)⟩⟩, .regular ⟨.polynomial 27,[24, 15, 60],⟨areaIndex (4,5,7),true,(365511/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[74, 17, 354],⟨areaIndex (4,5,8),false,(307819/1000000)⟩⟩, .regular ⟨.polynomial 56,[26, 75, 355],⟨areaIndex (4,8,9),false,(205163/500000)⟩⟩,
   .regular ⟨.polynomial 56,[27, 19, 356],⟨areaIndex (4,5,9),true,(413561/1000000)⟩⟩, .regular ⟨.polynomial 28,[12],⟨areaIndex (0,1,3),false,(135073/200000)⟩⟩,
   .regular ⟨.polynomial 29,[44],⟨areaIndex (2,4,9),false,(147753/500000)⟩⟩, .regular ⟨.polynomial 29,[77],⟨areaIndex (2,4,5),false,(170993/200000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (2,5,9),false,(586439/1000000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (4,5,9),false,(608313/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(608313/1000000)⟩, ⟨areaIndex (2,5,9),false,(586439/1000000)⟩, ⟨areaIndex (2,4,5),false,(170993/200000)⟩,
   ⟨areaIndex (2,4,9),false,(147753/500000)⟩, ⟨areaIndex (0,1,3),false,(135073/200000)⟩, ⟨areaIndex (4,5,9),true,(413561/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(205163/500000)⟩, ⟨areaIndex (4,5,8),false,(307819/1000000)⟩, ⟨areaIndex (4,5,7),true,(365511/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(391687/1000000)⟩, ⟨areaIndex (2,4,8),true,(4223/12500)⟩, ⟨areaIndex (2,3,8),true,(356233/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.support 68 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [60, 19] ⟨areaIndex (0,3,4),false,(135563/250000)⟩, .support 31 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [41, 47] ⟨areaIndex (2,4,9),true,(147177/1000000)⟩,
   .regular ⟨.polynomial 32,[16],⟨areaIndex (1,2,5),true,(72737/250000)⟩⟩, .regular ⟨.polynomial 33,[52],⟨areaIndex (3,4,5),false,(147753/500000)⟩⟩,
   .regular ⟨.polynomial 34,[52],⟨areaIndex (2,3,4),false,(147753/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[364, 387, 396, 31, 22, 34, 372],⟨areaIndex (3,4,7),true,(139801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[363, 16, 399, 61, 363],⟨areaIndex (0,2,8),false,(450737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[364, 17, 400, 62, 25, 22],⟨areaIndex (0,8,9),false,(183067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[365, 18, 401, 63, 28, 3],⟨areaIndex (2,3,8),false,(590619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[366, 19, 402, 64, 26, 43],⟨areaIndex (3,4,8),true,(69779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[367, 20, 403, 65, 404, 58],⟨areaIndex (4,5,8),true,(54979/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[367, 381, 402, 38, 406, 22, 74],⟨areaIndex (3,7,8),true,(83719/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(83719/500000)⟩, ⟨areaIndex (4,5,8),true,(54979/500000)⟩, ⟨areaIndex (3,4,8),true,(69779/500000)⟩,
   ⟨areaIndex (2,3,8),false,(590619/1000000)⟩, ⟨areaIndex (0,8,9),false,(183067/500000)⟩, ⟨areaIndex (0,2,8),false,(450737/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(139801/1000000)⟩, ⟨areaIndex (2,3,4),false,(147753/500000)⟩, ⟨areaIndex (3,4,5),false,(147753/500000)⟩,
   ⟨areaIndex (1,2,5),true,(72737/250000)⟩, ⟨areaIndex (2,4,9),true,(147177/1000000)⟩, ⟨areaIndex (0,3,4),false,(135563/250000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[368, 382, 403, 39, 404, 43, 374],⟨areaIndex (5,7,8),true,(3289/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[12, 3, 406, 408, 404, 78, 35],⟨areaIndex (7,8,9),true,(21853/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 2, 385, 50, 46, 410, 406],⟨areaIndex (0,5,7),true,(137331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[17, 23, 50, 390, 49, 64],⟨areaIndex (2,3,7),true,(51793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[18, 24, 51, 391, 393, 383, 55],⟨areaIndex (3,7,9),true,(15649/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[19, 6, 48, 27, 394, 384, 56],⟨areaIndex (3,8,9),true,(26243/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[64, 42, 389, 393, 38, 35, 413],⟨areaIndex (0,3,7),false,(469901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[65, 43, 390, 394, 32, 72],⟨areaIndex (1,2,7),true,(24333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[66, 44, 391, 395, 68, 51],⟨areaIndex (2,5,7),true,(16051/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[67, 45, 392, 396, 16, 78],⟨areaIndex (3,4,7),false,(230451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[68, 46, 393, 397, 24, 29],⟨areaIndex (4,5,7),false,(299687/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[74, 9, 393, 394, 26, 29],⟨areaIndex (4,7,9),false,(18551/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(18551/62500)⟩, ⟨areaIndex (4,5,7),false,(299687/500000)⟩, ⟨areaIndex (3,4,7),false,(230451/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(16051/100000)⟩, ⟨areaIndex (1,2,7),true,(24333/250000)⟩, ⟨areaIndex (0,3,7),false,(469901/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(26243/125000)⟩, ⟨areaIndex (3,7,9),true,(15649/125000)⟩, ⟨areaIndex (2,3,7),true,(51793/500000)⟩,
   ⟨areaIndex (0,5,7),true,(137331/1000000)⟩, ⟨areaIndex (7,8,9),true,(21853/200000)⟩, ⟨areaIndex (5,7,8),true,(3289/31250)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[1, 11, 48, 13, 20, 2],⟨areaIndex (3,4,8),false,(115841/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[25, 387, 50, 14, 72, 430, 46],⟨areaIndex (0,1,8),true,(91093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[26, 388, 51, 15, 76, 58, 44],⟨areaIndex (0,2,8),true,(70667/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[27, 389, 52, 16, 43, 12, 418],⟨areaIndex (0,7,8),true,(154733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[28, 390, 53, 17, 41, 25, 416],⟨areaIndex (1,2,8),true,(24991/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[29, 391, 54, 18, 77, 38],⟨areaIndex (2,5,8),true,(35701/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[30, 392, 55, 19, 33, 31],⟨areaIndex (2,8,9),false,(435957/1000000)⟩⟩, .regular ⟨.polynomial 35,[3, 402],⟨areaIndex (0,2,4),true,(754583/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[403, 19],⟨areaIndex (2,3,5),true,(352549/500000)⟩⟩, .regular ⟨.polynomial 37,[404, 20],⟨areaIndex (2,4,5),true,(352549/500000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 427, 417],⟨areaIndex (0,1,4),true,(184093/500000)⟩⟩, .regular ⟨.polynomial 0,[392, 8, 428],⟨areaIndex (2,4,8),false,(505909/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(505909/1000000)⟩, ⟨areaIndex (0,1,4),true,(184093/500000)⟩, ⟨areaIndex (2,4,5),true,(352549/500000)⟩,
   ⟨areaIndex (2,3,5),true,(352549/500000)⟩, ⟨areaIndex (0,2,4),true,(754583/1000000)⟩, ⟨areaIndex (2,8,9),false,(435957/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(35701/200000)⟩, ⟨areaIndex (1,2,8),true,(24991/125000)⟩, ⟨areaIndex (0,7,8),true,(154733/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(70667/250000)⟩, ⟨areaIndex (0,1,8),true,(91093/500000)⟩, ⟨areaIndex (3,4,8),false,(115841/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 41,[431, 429, 26],⟨areaIndex (0,3,4),true,(162779/500000)⟩⟩, .regular ⟨.polynomial 72,[430, 9, 61],⟨areaIndex (0,4,7),true,(399573/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[18, 66, 413],⟨areaIndex (1,2,4),true,(42931/125000)⟩⟩, .regular ⟨.polynomial 57,[424, 421, 22],⟨areaIndex (1,3,9),true,(38899/125000)⟩⟩,
   .regular ⟨.polynomial 42,[24, 411, 28],⟨areaIndex (2,3,8),true,(45503/125000)⟩⟩, .regular ⟨.polynomial 44,[20, 411, 64],⟨areaIndex (2,5,9),true,(6121/15625)⟩⟩,
   .regular ⟨.polynomial 46,[408, 24, 404],⟨areaIndex (3,5,9),true,(49493/125000)⟩⟩, .regular ⟨.polynomial 58,[32, 68, 405],⟨areaIndex (4,5,9),true,(103623/250000)⟩⟩,
   .regular ⟨.polynomial 70,[5, 415, 15, 419, 8],⟨areaIndex (1,2,7),true,(99887/1000000)⟩⟩, .regular ⟨.polynomial 59,[79, 24, 12, 420, 47],⟨areaIndex (2,3,7),true,(103661/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 417, 421, 16, 10],⟨areaIndex (2,5,7),true,(16243/100000)⟩⟩, .regular ⟨.polynomial 60,[15, 414, 10, 45, 62],⟨areaIndex (2,3,4),true,(74121/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(74121/500000)⟩, ⟨areaIndex (2,5,7),true,(16243/100000)⟩, ⟨areaIndex (2,3,7),true,(103661/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(99887/1000000)⟩, ⟨areaIndex (4,5,9),true,(103623/250000)⟩, ⟨areaIndex (3,5,9),true,(49493/125000)⟩,
   ⟨areaIndex (2,5,9),true,(6121/15625)⟩, ⟨areaIndex (2,3,8),true,(45503/125000)⟩, ⟨areaIndex (1,3,9),true,(38899/125000)⟩,
   ⟨areaIndex (1,2,4),true,(42931/125000)⟩, ⟨areaIndex (0,4,7),true,(399573/1000000)⟩, ⟨areaIndex (0,3,4),true,(162779/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 6,[442, 58, 441, 14, 405],⟨areaIndex (4,5,8),true,(55011/500000)⟩⟩, .regular ⟨.polynomial 48,[454, 16, 445, 46, 399],⟨areaIndex (0,2,5),true,(74157/500000)⟩⟩,
   .regular ⟨.polynomial 73,[0, 7, 446, 8, 363],⟨areaIndex (0,5,9),true,(5789/31250)⟩⟩, .regular ⟨.polynomial 49,[17, 413, 9, 2, 51],⟨areaIndex (2,5,8),true,(178649/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[447, 62, 445, 11, 45],⟨areaIndex (3,4,8),true,(72407/500000)⟩⟩, .regular ⟨.polynomial 74,[71, 10, 2, 430, 54],⟨areaIndex (0,3,9),true,(292803/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[6, 445, 421, 81, 431, 16, 35],⟨areaIndex (2,4,9),true,(148827/1000000)⟩⟩, .regular ⟨.polynomial 11,[422, 29, 67, 450, 15, 448, 47],⟨areaIndex (1,3,4),true,(227653/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 9, 50, 53, 441, 22, 369],⟨areaIndex (1,4,7),true,(19739/125000)⟩⟩, .regular ⟨.polynomial 51,[20, 428, 450, 11, 452, 432, 32],⟨areaIndex (0,2,7),true,(1677/8000)⟩⟩,
   .regular ⟨.polynomial 61,[440, 31, 449, 29, 79, 429, 27],⟨areaIndex (0,1,7),true,(89487/500000)⟩⟩, .regular ⟨.polynomial 15,[16, 69, 17, 6, 436, 10, 372],⟨areaIndex (4,8,9),true,(221309/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(221309/1000000)⟩, ⟨areaIndex (0,1,7),true,(89487/500000)⟩, ⟨areaIndex (0,2,7),true,(1677/8000)⟩,
   ⟨areaIndex (1,4,7),true,(19739/125000)⟩, ⟨areaIndex (1,3,4),true,(227653/1000000)⟩, ⟨areaIndex (2,4,9),true,(148827/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(292803/1000000)⟩, ⟨areaIndex (3,4,8),true,(72407/500000)⟩, ⟨areaIndex (2,5,8),true,(178649/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(5789/31250)⟩, ⟨areaIndex (0,2,5),true,(74157/500000)⟩, ⟨areaIndex (4,5,8),true,(55011/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 62,[435, 422, 431, 16, 70, 83, 61],⟨areaIndex (4,7,8),true,(32023/200000)⟩⟩, .regular ⟨.polynomial 17,[447, 452, 457, 443, 466, 44, 65],⟨areaIndex (5,7,9),true,(2797/20000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 453, 25, 432, 30, 45, 82],⟨areaIndex (4,7,9),true,(161209/1000000)⟩⟩, .regular ⟨.polynomial 63,[4, 454, 445],⟨areaIndex (0,1,9),true,(182487/500000)⟩⟩,
   .regular ⟨.polynomial 64,[421, 27, 59],⟨areaIndex (0,2,3),false,(34061/40000)⟩⟩, .regular ⟨.polynomial 67,[422, 7, 440],⟨areaIndex (0,4,7),false,(72369/125000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 457, 436],⟨areaIndex (0,2,9),true,(633/1600)⟩⟩, .regular ⟨.polynomial 21,[462, 460, 14],⟨areaIndex (0,3,4),true,(165407/500000)⟩⟩,
   .regular ⟨.polynomial 22,[461, 40, 7],⟨areaIndex (0,4,7),true,(50981/125000)⟩⟩, .regular ⟨.polynomial 71,[3, 460, 45],⟨areaIndex (0,4,9),false,(48923/62500)⟩⟩,
   .regular ⟨.polynomial 65,[25, 455, 24],⟨areaIndex (1,2,3),true,(74137/250000)⟩⟩, .regular ⟨.polynomial 54,[26, 14, 446],⟨areaIndex (1,2,4),true,(350799/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(350799/1000000)⟩, ⟨areaIndex (1,2,3),true,(74137/250000)⟩, ⟨areaIndex (0,4,9),false,(48923/62500)⟩,
   ⟨areaIndex (0,4,7),true,(50981/125000)⟩, ⟨areaIndex (0,3,4),true,(165407/500000)⟩, ⟨areaIndex (0,2,9),true,(633/1600)⟩,
   ⟨areaIndex (0,4,7),false,(72369/125000)⟩, ⟨areaIndex (0,2,3),false,(34061/40000)⟩, ⟨areaIndex (0,1,9),true,(182487/500000)⟩,
   ⟨areaIndex (4,7,9),true,(161209/1000000)⟩, ⟨areaIndex (5,7,9),true,(2797/20000)⟩, ⟨areaIndex (4,7,8),true,(32023/200000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 55,[15, 454, 9],⟨areaIndex (1,4,9),true,(412121/1000000)⟩⟩, .regular ⟨.polynomial 66,[27, 444, 61],⟨areaIndex (2,3,8),true,(364099/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[449, 445, 13],⟨areaIndex (2,4,8),true,(69223/200000)⟩⟩, .regular ⟨.polynomial 25,[28, 445, 13],⟨areaIndex (2,5,9),true,(4941/12500)⟩⟩,
   .regular ⟨.polynomial 27,[27, 15, 63],⟨areaIndex (4,5,7),true,(75077/200000)⟩⟩, .regular ⟨.polynomial 56,[77, 17, 439],⟨areaIndex (4,5,8),false,(73501/250000)⟩⟩,
   .regular ⟨.polynomial 56,[29, 78, 440],⟨areaIndex (4,8,9),false,(405291/1000000)⟩⟩, .regular ⟨.polynomial 56,[30, 19, 441],⟨areaIndex (4,5,9),true,(424331/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12],⟨areaIndex (0,1,3),false,(334593/500000)⟩⟩, .regular ⟨.polynomial 29,[47],⟨areaIndex (2,4,9),false,(147451/500000)⟩⟩,
   .regular ⟨.polynomial 29,[27],⟨areaIndex (2,4,5),false,(851173/1000000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (2,5,9),false,(575669/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(575669/1000000)⟩, ⟨areaIndex (2,4,5),false,(851173/1000000)⟩, ⟨areaIndex (2,4,9),false,(147451/500000)⟩,
   ⟨areaIndex (0,1,3),false,(334593/500000)⟩, ⟨areaIndex (4,5,9),true,(424331/1000000)⟩, ⟨areaIndex (4,8,9),false,(405291/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(73501/250000)⟩, ⟨areaIndex (4,5,7),true,(75077/200000)⟩, ⟨areaIndex (2,5,9),true,(4941/12500)⟩,
   ⟨areaIndex (2,4,8),true,(69223/200000)⟩, ⟨areaIndex (2,3,8),true,(364099/1000000)⟩, ⟨areaIndex (1,4,9),true,(412121/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 30,[8],⟨areaIndex (4,5,9),false,(7559/12500)⟩⟩, .support 68 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [17, 19] ⟨areaIndex (3,4,7),true,(71797/500000)⟩,
   .support 68 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [64, 20] ⟨areaIndex (0,3,4),false,(106183/200000)⟩, .regular ⟨.polynomial 32,[16],⟨areaIndex (1,2,5),true,(74137/250000)⟩⟩,
   .regular ⟨.polynomial 33,[55],⟨areaIndex (3,4,5),false,(147451/500000)⟩⟩, .regular ⟨.polynomial 34,[55],⟨areaIndex (2,3,4),false,(147451/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[447, 15, 483, 63, 447],⟨areaIndex (0,2,8),false,(221231/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[448, 16, 484, 64, 24, 21],⟨areaIndex (0,8,9),false,(70227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[449, 17, 485, 65, 27, 2],⟨areaIndex (2,3,8),false,(583221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[450, 18, 486, 66, 25, 45],⟨areaIndex (3,4,8),true,(72759/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[451, 19, 487, 67, 488, 60],⟨areaIndex (4,5,8),true,(22179/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[451, 465, 486, 37, 490, 21, 77],⟨areaIndex (3,7,8),true,(171877/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(171877/1000000)⟩, ⟨areaIndex (4,5,8),true,(22179/200000)⟩, ⟨areaIndex (3,4,8),true,(72759/500000)⟩,
   ⟨areaIndex (2,3,8),false,(583221/1000000)⟩, ⟨areaIndex (0,8,9),false,(70227/200000)⟩, ⟨areaIndex (0,2,8),false,(221231/500000)⟩,
   ⟨areaIndex (2,3,4),false,(147451/500000)⟩, ⟨areaIndex (3,4,5),false,(147451/500000)⟩, ⟨areaIndex (1,2,5),true,(74137/250000)⟩,
   ⟨areaIndex (0,3,4),false,(106183/200000)⟩, ⟨areaIndex (3,4,7),true,(71797/500000)⟩, ⟨areaIndex (4,5,9),false,(7559/12500)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[452, 466, 487, 38, 488, 44, 458],⟨areaIndex (5,7,8),true,(52817/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[10, 3, 490, 492, 488, 80, 34],⟨areaIndex (7,8,9),true,(110587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 2, 469, 52, 48, 494, 490],⟨areaIndex (0,5,7),true,(1737/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[16, 22, 52, 474, 51, 66],⟨areaIndex (2,3,7),true,(6583/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 23, 53, 475, 477, 467, 57],⟨areaIndex (3,7,9),true,(126099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[18, 6, 49, 26, 478, 468, 58],⟨areaIndex (3,8,9),true,(216187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[66, 41, 473, 477, 37, 34, 497],⟨areaIndex (0,3,7),false,(460549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[67, 42, 474, 478, 31, 74],⟨areaIndex (1,2,7),true,(50619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[68, 43, 475, 479, 70, 52],⟨areaIndex (2,5,7),true,(162457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[69, 44, 476, 480, 15, 80],⟨areaIndex (3,4,7),false,(22907/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[70, 45, 477, 481, 23, 28],⟨areaIndex (4,5,7),false,(592281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[76, 9, 477, 478, 25, 28],⟨areaIndex (4,7,9),false,(290831/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(290831/1000000)⟩, ⟨areaIndex (4,5,7),false,(592281/1000000)⟩, ⟨areaIndex (3,4,7),false,(22907/100000)⟩,
   ⟨areaIndex (2,5,7),true,(162457/1000000)⟩, ⟨areaIndex (1,2,7),true,(50619/500000)⟩, ⟨areaIndex (0,3,7),false,(460549/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(216187/1000000)⟩, ⟨areaIndex (3,7,9),true,(126099/1000000)⟩, ⟨areaIndex (2,3,7),true,(6583/62500)⟩,
   ⟨areaIndex (0,5,7),true,(1737/12500)⟩, ⟨areaIndex (7,8,9),true,(110587/1000000)⟩, ⟨areaIndex (5,7,8),true,(52817/500000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[1, 11, 47, 13, 19, 2],⟨areaIndex (3,4,8),false,(11499/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[24, 471, 49, 14, 74, 514, 45],⟨areaIndex (0,1,8),true,(46299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[25, 472, 50, 15, 78, 60, 43],⟨areaIndex (0,2,8),true,(35863/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[26, 473, 51, 16, 42, 12, 502],⟨areaIndex (0,7,8),true,(989/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[27, 474, 52, 17, 40, 24, 500],⟨areaIndex (1,2,8),true,(207139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[28, 475, 53, 18, 79, 37],⟨areaIndex (2,5,8),true,(45231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[29, 476, 54, 19, 32, 30],⟨areaIndex (2,8,9),false,(426923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[30, 477, 55, 20, 30],⟨areaIndex (4,8,9),false,(16033/40000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 487],⟨areaIndex (0,2,4),true,(75809/100000)⟩⟩, .regular ⟨.polynomial 36,[488, 20],⟨areaIndex (2,3,5),true,(176371/250000)⟩⟩,
   .regular ⟨.polynomial 37,[489, 21],⟨areaIndex (2,4,5),true,(176371/250000)⟩⟩, .regular ⟨.polynomial 38,[9, 512, 502],⟨areaIndex (0,1,4),true,(92799/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(92799/250000)⟩, ⟨areaIndex (2,4,5),true,(176371/250000)⟩, ⟨areaIndex (2,3,5),true,(176371/250000)⟩,
   ⟨areaIndex (0,2,4),true,(75809/100000)⟩, ⟨areaIndex (4,8,9),false,(16033/40000)⟩, ⟨areaIndex (2,8,9),false,(426923/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(45231/250000)⟩, ⟨areaIndex (1,2,8),true,(207139/1000000)⟩, ⟨areaIndex (0,7,8),true,(989/6250)⟩,
   ⟨areaIndex (0,2,8),true,(35863/125000)⟩, ⟨areaIndex (0,1,8),true,(46299/250000)⟩, ⟨areaIndex (3,4,8),false,(11499/50000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 0,[477, 9, 513],⟨areaIndex (2,4,8),false,(501673/1000000)⟩⟩, .regular ⟨.polynomial 41,[516, 514, 27],⟨areaIndex (0,3,4),true,(165759/500000)⟩⟩,
   .regular ⟨.polynomial 72,[515, 10, 61],⟨areaIndex (0,4,7),true,(82271/200000)⟩⟩, .regular ⟨.polynomial 69,[19, 66, 498],⟨areaIndex (1,2,4),true,(7043/20000)⟩⟩,
   .regular ⟨.polynomial 57,[509, 506, 23],⟨areaIndex (1,3,9),true,(312099/1000000)⟩⟩, .regular ⟨.polynomial 42,[25, 496, 29],⟨areaIndex (2,3,8),true,(74041/200000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 496, 64],⟨areaIndex (2,5,9),true,(395307/1000000)⟩⟩, .regular ⟨.polynomial 46,[493, 25, 489],⟨areaIndex (3,5,9),true,(402187/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[33, 68, 490],⟨areaIndex (4,5,9),true,(106301/250000)⟩⟩, .regular ⟨.polynomial 76,[534, 75, 65, 525, 48],⟨areaIndex (0,5,9),true,(96429/500000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 507, 63, 82, 65],⟨areaIndex (2,4,9),true,(151669/1000000)⟩⟩, .regular ⟨.polynomial 70,[7, 502, 18, 506, 10],⟨areaIndex (1,2,7),true,(324/3125)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(324/3125)⟩, ⟨areaIndex (2,4,9),true,(151669/1000000)⟩, ⟨areaIndex (0,5,9),true,(96429/500000)⟩,
   ⟨areaIndex (4,5,9),true,(106301/250000)⟩, ⟨areaIndex (3,5,9),true,(402187/1000000)⟩, ⟨areaIndex (2,5,9),true,(395307/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(74041/200000)⟩, ⟨areaIndex (1,3,9),true,(312099/1000000)⟩, ⟨areaIndex (1,2,4),true,(7043/20000)⟩,
   ⟨areaIndex (0,4,7),true,(82271/200000)⟩, ⟨areaIndex (0,3,4),true,(165759/500000)⟩, ⟨areaIndex (2,4,8),false,(501673/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 59,[84, 27, 14, 507, 49],⟨areaIndex (2,3,7),true,(843/8000)⟩⟩, .regular ⟨.polynomial 4,[14, 504, 508, 19, 12],⟨areaIndex (2,5,7),true,(82161/500000)⟩⟩,
   .regular ⟨.polynomial 60,[17, 501, 12, 3, 64],⟨areaIndex (2,3,4),true,(77151/500000)⟩⟩, .regular ⟨.polynomial 6,[529, 60, 528, 16, 492],⟨areaIndex (4,5,8),true,(13867/125000)⟩⟩,
   .regular ⟨.polynomial 48,[541, 18, 532, 48, 486],⟨areaIndex (0,2,5),true,(149929/1000000)⟩⟩, .regular ⟨.polynomial 49,[18, 499, 10, 1, 52],⟨areaIndex (2,5,8),true,(36203/200000)⟩⟩,
   .regular ⟨.polynomial 7,[533, 63, 531, 12, 29],⟨areaIndex (0,2,8),true,(289667/1000000)⟩⟩, .regular ⟨.polynomial 7,[534, 64, 532, 13, 48],⟨areaIndex (3,4,8),true,(150561/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[73, 12, 10, 517, 56],⟨areaIndex (0,3,9),true,(76889/250000)⟩⟩, .regular ⟨.polynomial 75,[6, 532, 508, 83, 518, 18, 38],⟨areaIndex (2,4,9),true,(78277/500000)⟩⟩,
   .regular ⟨.polynomial 77,[24, 533, 14, 84, 519, 43, 58],⟨areaIndex (0,3,7),true,(282873/1000000)⟩⟩, .regular ⟨.polynomial 11,[510, 33, 70, 538, 18, 536, 51],⟨areaIndex (1,3,4),true,(240863/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(240863/1000000)⟩, ⟨areaIndex (0,3,7),true,(282873/1000000)⟩, ⟨areaIndex (2,4,9),true,(78277/500000)⟩,
   ⟨areaIndex (0,3,9),true,(76889/250000)⟩, ⟨areaIndex (3,4,8),true,(150561/1000000)⟩, ⟨areaIndex (0,2,8),true,(289667/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(36203/200000)⟩, ⟨areaIndex (0,2,5),true,(149929/1000000)⟩, ⟨areaIndex (4,5,8),true,(13867/125000)⟩,
   ⟨areaIndex (2,3,4),true,(77151/500000)⟩, ⟨areaIndex (2,5,7),true,(82161/500000)⟩, ⟨areaIndex (2,3,7),true,(843/8000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 50,[0, 10, 58, 56, 529, 25, 457],⟨areaIndex (1,4,7),true,(162923/1000000)⟩⟩, .regular ⟨.polynomial 51,[23, 516, 538, 12, 540, 520, 36],⟨areaIndex (0,2,7),true,(214279/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[6, 516, 44, 521, 513, 517, 30],⟨areaIndex (2,3,7),true,(106671/1000000)⟩⟩, .regular ⟨.polynomial 61,[529, 8, 538, 34, 83, 518, 32],⟨areaIndex (0,1,7),true,(11733/62500)⟩⟩,
   .regular ⟨.polynomial 15,[20, 73, 21, 8, 525, 12, 461],⟨areaIndex (4,8,9),true,(230471/1000000)⟩⟩, .regular ⟨.polynomial 79,[2, 511, 520, 21, 23, 87, 65],⟨areaIndex (3,7,8),true,(86071/500000)⟩⟩,
   .regular ⟨.polynomial 62,[525, 512, 521, 21, 75, 88, 66],⟨areaIndex (4,7,8),true,(167799/1000000)⟩⟩, .regular ⟨.polynomial 17,[537, 542, 547, 533, 556, 50, 70],⟨areaIndex (5,7,9),true,(141267/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[17, 543, 30, 522, 35, 51, 87],⟨areaIndex (4,7,9),true,(165321/1000000)⟩⟩, .regular ⟨.polynomial 63,[5, 544, 535],⟨areaIndex (0,1,9),true,(11679/31250)⟩⟩,
   .regular ⟨.polynomial 64,[511, 32, 64],⟨areaIndex (0,2,3),false,(844961/1000000)⟩⟩, .regular ⟨.polynomial 67,[512, 9, 530],⟨areaIndex (0,4,7),false,(287149/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(287149/500000)⟩, ⟨areaIndex (0,2,3),false,(844961/1000000)⟩, ⟨areaIndex (0,1,9),true,(11679/31250)⟩,
   ⟨areaIndex (4,7,9),true,(165321/1000000)⟩, ⟨areaIndex (5,7,9),true,(141267/1000000)⟩, ⟨areaIndex (4,7,8),true,(167799/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(86071/500000)⟩, ⟨areaIndex (4,8,9),true,(230471/1000000)⟩, ⟨areaIndex (0,1,7),true,(11733/62500)⟩,
   ⟨areaIndex (2,3,7),true,(106671/1000000)⟩, ⟨areaIndex (0,2,7),true,(214279/1000000)⟩, ⟨areaIndex (1,4,7),true,(162923/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 20,[513, 17, 549],⟨areaIndex (2,4,8),false,(49891/100000)⟩⟩, .regular ⟨.polynomial 53,[11, 548, 527],⟨areaIndex (0,2,9),true,(400279/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[15, 2, 52],⟨areaIndex (0,3,4),false,(104099/200000)⟩⟩, .regular ⟨.polynomial 21,[554, 552, 19],⟨areaIndex (0,3,4),true,(336561/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[553, 48, 9],⟨areaIndex (0,4,7),true,(419039/1000000)⟩⟩, .regular ⟨.polynomial 71,[5, 552, 53],⟨areaIndex (0,4,9),false,(772129/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[30, 547, 15],⟨areaIndex (1,2,3),true,(303351/1000000)⟩⟩, .regular ⟨.polynomial 54,[31, 18, 538],⟨areaIndex (1,2,4),true,(359603/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[19, 546, 11],⟨areaIndex (1,4,9),true,(105311/250000)⟩⟩, .regular ⟨.polynomial 66,[18, 536, 15],⟨areaIndex (2,3,8),true,(371813/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[541, 537, 15],⟨areaIndex (2,4,8),true,(353799/1000000)⟩⟩, .regular ⟨.polynomial 25,[33, 537, 15],⟨areaIndex (2,5,9),true,(398589/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(398589/1000000)⟩, ⟨areaIndex (2,4,8),true,(353799/1000000)⟩, ⟨areaIndex (2,3,8),true,(371813/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(105311/250000)⟩, ⟨areaIndex (1,2,4),true,(359603/1000000)⟩, ⟨areaIndex (1,2,3),true,(303351/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(772129/1000000)⟩, ⟨areaIndex (0,4,7),true,(419039/1000000)⟩, ⟨areaIndex (0,3,4),true,(336561/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(104099/200000)⟩, ⟨areaIndex (0,2,9),true,(400279/1000000)⟩, ⟨areaIndex (2,4,8),false,(49891/100000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 27,[32, 17, 71],⟨areaIndex (4,5,7),true,(384369/1000000)⟩⟩, .regular ⟨.polynomial 56,[84, 20, 531],⟨areaIndex (4,5,8),false,(281249/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[34, 85, 532],⟨areaIndex (4,8,9),false,(25049/62500)⟩⟩, .regular ⟨.polynomial 56,[35, 22, 533],⟨areaIndex (4,5,9),true,(434407/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12],⟨areaIndex (0,1,3),false,(663439/1000000)⟩⟩, .regular ⟨.polynomial 29,[54],⟨areaIndex (2,4,9),false,(73629/250000)⟩⟩,
   .regular ⟨.polynomial 29,[32],⟨areaIndex (2,4,5),false,(421723/500000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (2,5,9),false,(565593/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (4,5,9),false,(601411/1000000)⟩⟩, .support 68 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [17, 21] ⟨areaIndex (3,4,7),true,(7381/50000)⟩,
   .regular ⟨.polynomial 32,[15],⟨areaIndex (1,2,5),true,(303351/1000000)⟩⟩, .regular ⟨.polynomial 33,[61],⟨areaIndex (3,4,5),false,(73629/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(73629/250000)⟩, ⟨areaIndex (1,2,5),true,(303351/1000000)⟩, ⟨areaIndex (3,4,7),true,(7381/50000)⟩,
   ⟨areaIndex (4,5,9),false,(601411/1000000)⟩, ⟨areaIndex (2,5,9),false,(565593/1000000)⟩, ⟨areaIndex (2,4,5),false,(421723/500000)⟩,
   ⟨areaIndex (2,4,9),false,(73629/250000)⟩, ⟨areaIndex (0,1,3),false,(663439/1000000)⟩, ⟨areaIndex (4,5,9),true,(434407/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(25049/62500)⟩, ⟨areaIndex (4,5,8),false,(281249/1000000)⟩, ⟨areaIndex (4,5,7),true,(384369/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 34,[61],⟨areaIndex (2,3,4),false,(73629/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[538, 14, 574, 42, 538],⟨areaIndex (0,2,8),false,(217389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[539, 15, 575, 43, 24, 20],⟨areaIndex (0,8,9),false,(169287/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[540, 16, 576, 44, 28, 2],⟨areaIndex (2,3,8),false,(7187/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[541, 17, 577, 45, 24, 49],⟨areaIndex (3,4,8),true,(37837/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[542, 18, 578, 46, 579, 66],⟨areaIndex (4,5,8),true,(55873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[542, 556, 577, 40, 581, 20, 84],⟨areaIndex (3,7,8),true,(22/125)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[543, 557, 578, 41, 579, 49, 549],⟨areaIndex (5,7,8),true,(105983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[29, 3, 581, 583, 579, 87, 35],⟨areaIndex (7,8,9),true,(27959/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[5, 2, 560, 42, 52, 585, 581],⟨areaIndex (0,5,7),true,(4391/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[15, 21, 56, 565, 55, 72],⟨areaIndex (2,3,7),true,(107849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 22, 57, 566, 568, 558, 63],⟨areaIndex (3,7,9),true,(127091/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(127091/1000000)⟩, ⟨areaIndex (2,3,7),true,(107849/1000000)⟩, ⟨areaIndex (0,5,7),true,(4391/31250)⟩,
   ⟨areaIndex (7,8,9),true,(27959/250000)⟩, ⟨areaIndex (5,7,8),true,(105983/1000000)⟩, ⟨areaIndex (3,7,8),true,(22/125)⟩,
   ⟨areaIndex (4,5,8),true,(55873/500000)⟩, ⟨areaIndex (3,4,8),true,(37837/250000)⟩, ⟨areaIndex (2,3,8),false,(7187/12500)⟩,
   ⟨areaIndex (0,8,9),false,(169287/500000)⟩, ⟨areaIndex (0,2,8),false,(217389/500000)⟩, ⟨areaIndex (2,3,4),false,(73629/250000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[17, 6, 54, 25, 569, 559, 64],⟨areaIndex (3,8,9),true,(111347/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[36, 42, 564, 568, 38, 33, 588],⟨areaIndex (0,3,7),false,(112469/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[37, 43, 565, 569, 30, 81],⟨areaIndex (1,2,7),true,(26411/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[38, 44, 566, 570, 76, 57],⟨areaIndex (2,5,7),true,(165249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[39, 45, 567, 571, 15, 87],⟨areaIndex (3,4,7),false,(227587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[40, 46, 568, 572, 22, 27],⟨areaIndex (4,5,7),false,(290713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[83, 9, 568, 569, 24, 27],⟨areaIndex (4,7,9),false,(285641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[1, 11, 48, 13, 19, 2],⟨areaIndex (3,4,8),false,(227969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[23, 562, 51, 14, 80, 605, 46],⟨areaIndex (0,1,8),true,(9409/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[24, 563, 52, 15, 84, 64, 43],⟨areaIndex (0,2,8),true,(290489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 564, 53, 16, 41, 12, 593],⟨areaIndex (0,7,8),true,(20203/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[26, 565, 54, 17, 39, 24, 591],⟨areaIndex (1,2,8),true,(53709/250000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(53709/250000)⟩, ⟨areaIndex (0,7,8),true,(20203/125000)⟩, ⟨areaIndex (0,2,8),true,(290489/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(9409/50000)⟩, ⟨areaIndex (3,4,8),false,(227969/1000000)⟩, ⟨areaIndex (4,7,9),false,(285641/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(290713/500000)⟩, ⟨areaIndex (3,4,7),false,(227587/1000000)⟩, ⟨areaIndex (2,5,7),true,(165249/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(26411/250000)⟩, ⟨areaIndex (0,3,7),false,(112469/250000)⟩, ⟨areaIndex (3,8,9),true,(111347/500000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[27, 566, 55, 18, 85, 36],⟨areaIndex (2,5,8),true,(183153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[28, 567, 56, 19, 31, 29],⟨areaIndex (2,8,9),false,(52323/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,5, true⟩,[29, 568, 57, 20, 29],⟨areaIndex (4,5,8),false,(13897/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[30, 569, 58, 21, 30],⟨areaIndex (4,8,9),false,(79333/200000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 579],⟨areaIndex (0,2,4),true,(380737/500000)⟩⟩, .regular ⟨.polynomial 36,[580, 21],⟨areaIndex (2,3,5),true,(705833/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[581, 22],⟨areaIndex (2,4,5),true,(705833/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 604, 594],⟨areaIndex (0,1,4),true,(18709/50000)⟩⟩,
   .regular ⟨.polynomial 0,[569, 10, 605],⟨areaIndex (2,4,8),false,(62261/125000)⟩⟩, .regular ⟨.polynomial 41,[608, 606, 28],⟨areaIndex (0,3,4),true,(84337/250000)⟩⟩,
   .regular ⟨.polynomial 72,[607, 11, 63],⟨areaIndex (0,4,7),true,(422423/1000000)⟩⟩, .regular ⟨.polynomial 69,[20, 70, 590],⟨areaIndex (1,2,4),true,(361567/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(361567/1000000)⟩, ⟨areaIndex (0,4,7),true,(422423/1000000)⟩, ⟨areaIndex (0,3,4),true,(84337/250000)⟩,
   ⟨areaIndex (2,4,8),false,(62261/125000)⟩, ⟨areaIndex (0,1,4),true,(18709/50000)⟩, ⟨areaIndex (2,4,5),true,(705833/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(705833/1000000)⟩, ⟨areaIndex (0,2,4),true,(380737/500000)⟩, ⟨areaIndex (4,8,9),false,(79333/200000)⟩,
   ⟨areaIndex (4,5,8),false,(13897/50000)⟩, ⟨areaIndex (2,8,9),false,(52323/125000)⟩, ⟨areaIndex (2,5,8),true,(183153/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 57,[601, 598, 24],⟨areaIndex (1,3,9),true,(313091/1000000)⟩⟩, .regular ⟨.polynomial 42,[26, 588, 30],⟨areaIndex (2,3,8),true,(376849/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 588, 66],⟨areaIndex (2,5,9),true,(99879/250000)⟩⟩, .regular ⟨.polynomial 46,[585, 26, 581],⟨areaIndex (3,5,9),true,(204347/500000)⟩⟩,
   .regular ⟨.polynomial 58,[34, 71, 582],⟨areaIndex (4,5,9),true,(435217/1000000)⟩⟩, .regular ⟨.polynomial 76,[626, 80, 67, 617, 48],⟨areaIndex (0,5,9),true,(100139/500000)⟩⟩,
   .regular ⟨.polynomial 47,[13, 599, 64, 87, 67],⟨areaIndex (2,4,9),true,(156907/1000000)⟩⟩, .regular ⟨.polynomial 70,[7, 594, 19, 598, 10],⟨areaIndex (1,2,7),true,(53811/500000)⟩⟩,
   .regular ⟨.polynomial 59,[89, 28, 14, 599, 49],⟨areaIndex (2,3,7),true,(108057/1000000)⟩⟩, .regular ⟨.polynomial 4,[14, 596, 600, 20, 12],⟨areaIndex (2,5,7),true,(82993/500000)⟩⟩,
   .regular ⟨.polynomial 60,[17, 593, 12, 3, 64],⟨areaIndex (2,3,4),true,(16027/100000)⟩⟩, .regular ⟨.polynomial 6,[621, 60, 620, 16, 584],⟨areaIndex (4,5,8),true,(111783/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(111783/1000000)⟩, ⟨areaIndex (2,3,4),true,(16027/100000)⟩, ⟨areaIndex (2,5,7),true,(82993/500000)⟩,
   ⟨areaIndex (2,3,7),true,(108057/1000000)⟩, ⟨areaIndex (1,2,7),true,(53811/500000)⟩, ⟨areaIndex (2,4,9),true,(156907/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(100139/500000)⟩, ⟨areaIndex (4,5,9),true,(435217/1000000)⟩, ⟨areaIndex (3,5,9),true,(204347/500000)⟩,
   ⟨areaIndex (2,5,9),true,(99879/250000)⟩, ⟨areaIndex (2,3,8),true,(376849/1000000)⟩, ⟨areaIndex (1,3,9),true,(313091/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 48,[633, 18, 624, 49, 578],⟨areaIndex (0,2,5),true,(3797/25000)⟩⟩, .regular ⟨.polynomial 49,[18, 591, 10, 1, 52],⟨areaIndex (2,5,8),true,(45851/250000)⟩⟩,
   .regular ⟨.polynomial 7,[625, 63, 623, 12, 30],⟨areaIndex (0,2,8),true,(74517/250000)⟩⟩, .regular ⟨.polynomial 7,[626, 64, 624, 13, 49],⟨areaIndex (3,4,8),true,(156287/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[625, 2, 624, 65, 50],⟨areaIndex (4,5,8),true,(28727/250000)⟩⟩, .regular ⟨.polynomial 81,[51, 26, 626, 3, 66],⟨areaIndex (0,5,8),false,(293347/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[76, 14, 12, 611, 58],⟨areaIndex (0,3,9),true,(32217/100000)⟩⟩, .regular ⟨.polynomial 75,[8, 626, 602, 89, 612, 20, 41],⟨areaIndex (2,4,9),true,(10297/62500)⟩⟩,
   .regular ⟨.polynomial 77,[26, 627, 16, 90, 613, 46, 60],⟨areaIndex (0,3,7),true,(147/500)⟩⟩, .regular ⟨.polynomial 11,[604, 36, 72, 632, 20, 630, 54],⟨areaIndex (1,3,4),true,(253397/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[27, 633, 28, 631, 57, 4, 56],⟨areaIndex (3,4,5),true,(103247/1000000)⟩⟩, .regular ⟨.polynomial 50,[1, 13, 61, 60, 624, 28, 552],⟨areaIndex (1,4,7),true,(84059/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(84059/500000)⟩, ⟨areaIndex (3,4,5),true,(103247/1000000)⟩, ⟨areaIndex (1,3,4),true,(253397/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(147/500)⟩, ⟨areaIndex (2,4,9),true,(10297/62500)⟩, ⟨areaIndex (0,3,9),true,(32217/100000)⟩,
   ⟨areaIndex (0,5,8),false,(293347/1000000)⟩, ⟨areaIndex (4,5,8),true,(28727/250000)⟩, ⟨areaIndex (3,4,8),true,(156287/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(74517/250000)⟩, ⟨areaIndex (2,5,8),true,(45851/250000)⟩, ⟨areaIndex (0,2,5),true,(3797/25000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 51,[26, 611, 633, 15, 635, 615, 40],⟨areaIndex (0,2,7),true,(109821/500000)⟩⟩, .regular ⟨.polynomial 78,[9, 611, 48, 616, 608, 612, 33],⟨areaIndex (2,3,7),true,(55329/500000)⟩⟩,
   .regular ⟨.polynomial 61,[624, 11, 633, 38, 88, 613, 36],⟨areaIndex (0,1,7),true,(196989/1000000)⟩⟩, .regular ⟨.polynomial 15,[23, 76, 24, 11, 620, 10, 556],⟨areaIndex (4,8,9),true,(48009/200000)⟩⟩,
   .regular ⟨.polynomial 79,[2, 606, 615, 24, 26, 92, 68],⟨areaIndex (3,7,8),true,(179521/1000000)⟩⟩, .regular ⟨.polynomial 62,[620, 607, 616, 24, 78, 93, 69],⟨areaIndex (4,7,8),true,(175221/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[632, 637, 642, 628, 651, 54, 73],⟨areaIndex (5,7,9),true,(14263/100000)⟩⟩, .regular ⟨.polynomial 18,[20, 638, 33, 617, 38, 55, 92],⟨areaIndex (4,7,9),true,(169303/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[5, 639, 630],⟨areaIndex (0,1,9),true,(382989/1000000)⟩⟩, .regular ⟨.polynomial 64,[606, 35, 68],⟨areaIndex (0,2,3),false,(167749/200000)⟩⟩,
   .regular ⟨.polynomial 67,[607, 9, 625],⟨areaIndex (0,4,7),false,(113787/200000)⟩⟩, .regular ⟨.polynomial 20,[608, 20, 644],⟨areaIndex (2,4,8),false,(490509/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(490509/1000000)⟩, ⟨areaIndex (0,4,7),false,(113787/200000)⟩, ⟨areaIndex (0,2,3),false,(167749/200000)⟩,
   ⟨areaIndex (0,1,9),true,(382989/1000000)⟩, ⟨areaIndex (4,7,9),true,(169303/1000000)⟩, ⟨areaIndex (5,7,9),true,(14263/100000)⟩,
   ⟨areaIndex (4,7,8),true,(175221/1000000)⟩, ⟨areaIndex (3,7,8),true,(179521/1000000)⟩, ⟨areaIndex (4,8,9),true,(48009/200000)⟩,
   ⟨areaIndex (0,1,7),true,(196989/1000000)⟩, ⟨areaIndex (2,3,7),true,(55329/500000)⟩, ⟨areaIndex (0,2,7),true,(109821/500000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 53,[11, 643, 622],⟨areaIndex (0,2,9),true,(202821/500000)⟩⟩, .regular ⟨.polynomial 80,[16, 2, 56],⟨areaIndex (0,3,4),false,(251261/500000)⟩⟩,
   .regular ⟨.polynomial 21,[649, 647, 22],⟨areaIndex (0,3,4),true,(342287/1000000)⟩⟩, .regular ⟨.polynomial 22,[648, 52, 9],⟨areaIndex (0,4,7),true,(85969/200000)⟩⟩,
   .regular ⟨.polynomial 71,[5, 647, 57],⟨areaIndex (0,4,9),false,(95197/125000)⟩⟩, .regular ⟨.polynomial 65,[33, 642, 15],⟨areaIndex (1,2,3),true,(3891/12500)⟩⟩,
   .regular ⟨.polynomial 54,[34, 18, 633],⟨areaIndex (1,2,4),true,(18437/50000)⟩⟩, .regular ⟨.polynomial 55,[19, 641, 11],⟨areaIndex (1,4,9),true,(430421/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[18, 631, 15],⟨areaIndex (2,3,8),true,(383179/1000000)⟩⟩, .regular ⟨.polynomial 24,[636, 632, 15],⟨areaIndex (2,4,8),true,(361221/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[36, 632, 15],⟨areaIndex (2,5,9),true,(25101/62500)⟩⟩, .regular ⟨.polynomial 27,[30, 17, 75],⟨areaIndex (4,5,7),true,(24757/62500)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(24757/62500)⟩, ⟨areaIndex (2,5,9),true,(25101/62500)⟩, ⟨areaIndex (2,4,8),true,(361221/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(383179/1000000)⟩, ⟨areaIndex (1,4,9),true,(430421/1000000)⟩, ⟨areaIndex (1,2,4),true,(18437/50000)⟩,
   ⟨areaIndex (1,2,3),true,(3891/12500)⟩, ⟨areaIndex (0,4,9),false,(95197/125000)⟩, ⟨areaIndex (0,4,7),true,(85969/200000)⟩,
   ⟨areaIndex (0,3,4),true,(342287/1000000)⟩, ⟨areaIndex (0,3,4),false,(251261/500000)⟩, ⟨areaIndex (0,2,9),true,(202821/500000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 56,[87, 20, 626],⟨areaIndex (4,5,8),false,(134183/500000)⟩⟩, .regular ⟨.polynomial 56,[32, 88, 627],⟨areaIndex (4,8,9),false,(393503/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[33, 22, 628],⟨areaIndex (4,5,9),true,(447953/1000000)⟩⟩, .regular ⟨.polynomial 28,[12],⟨areaIndex (0,1,3),false,(657713/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[57],⟨areaIndex (2,4,9),false,(294167/1000000)⟩⟩, .regular ⟨.polynomial 29,[33],⟨areaIndex (2,4,5),false,(52203/62500)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (2,5,9),false,(552047/1000000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (4,5,9),false,(37399/62500)⟩⟩,
   .support 68 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [17, 21] ⟨areaIndex (3,4,7),true,(75963/500000)⟩, .regular ⟨.polynomial 32,[15],⟨areaIndex (1,2,5),true,(3891/12500)⟩⟩,
   .regular ⟨.polynomial 33,[35],⟨areaIndex (2,3,5),false,(896753/1000000)⟩⟩, .regular ⟨.polynomial 33,[65],⟨areaIndex (3,4,5),false,(294167/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(294167/1000000)⟩, ⟨areaIndex (2,3,5),false,(896753/1000000)⟩, ⟨areaIndex (1,2,5),true,(3891/12500)⟩,
   ⟨areaIndex (3,4,7),true,(75963/500000)⟩, ⟨areaIndex (4,5,9),false,(37399/62500)⟩, ⟨areaIndex (2,5,9),false,(552047/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(52203/62500)⟩, ⟨areaIndex (2,4,9),false,(294167/1000000)⟩, ⟨areaIndex (0,1,3),false,(657713/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(447953/1000000)⟩, ⟨areaIndex (4,8,9),false,(393503/1000000)⟩, ⟨areaIndex (4,5,8),false,(134183/500000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 34,[65],⟨areaIndex (2,3,4),false,(294167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[634, 15, 670, 46, 634],⟨areaIndex (0,2,8),false,(106839/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[635, 16, 671, 47, 25, 21],⟨areaIndex (0,8,9),false,(40799/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[636, 17, 672, 48, 29, 2],⟨areaIndex (2,3,8),false,(283069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[637, 18, 673, 49, 25, 53],⟨areaIndex (3,4,8),true,(157157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[637, 651, 672, 40, 676, 20, 88],⟨areaIndex (3,7,8),true,(180991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[638, 652, 673, 41, 674, 52, 644],⟨areaIndex (5,7,8),true,(3323/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[29, 2, 676, 678, 674, 91, 35],⟨areaIndex (7,8,9),true,(11343/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[4, 2, 655, 42, 55, 680, 676],⟨areaIndex (0,5,7),true,(142377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 21, 59, 660, 662, 652, 65],⟨areaIndex (3,7,9),true,(2563/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[16, 53, 56, 24, 27, 12],⟨areaIndex (1,2,8),true,(215587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[17, 54, 57, 25, 664, 654, 67],⟨areaIndex (3,8,9),true,(28691/125000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(28691/125000)⟩, ⟨areaIndex (1,2,8),true,(215587/1000000)⟩, ⟨areaIndex (3,7,9),true,(2563/20000)⟩,
   ⟨areaIndex (0,5,7),true,(142377/1000000)⟩, ⟨areaIndex (7,8,9),true,(11343/100000)⟩, ⟨areaIndex (5,7,8),true,(3323/31250)⟩,
   ⟨areaIndex (3,7,8),true,(180991/1000000)⟩, ⟨areaIndex (3,4,8),true,(157157/1000000)⟩, ⟨areaIndex (2,3,8),false,(283069/500000)⟩,
   ⟨areaIndex (0,8,9),false,(40799/125000)⟩, ⟨areaIndex (0,2,8),false,(106839/250000)⟩, ⟨areaIndex (2,3,4),false,(294167/1000000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[36, 42, 659, 663, 38, 33, 683],⟨areaIndex (0,3,7),false,(87633/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[37, 43, 660, 664, 30, 2],⟨areaIndex (1,2,7),true,(110787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[38, 44, 661, 665, 79, 60],⟨areaIndex (2,5,7),true,(84299/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[39, 45, 662, 666, 14, 91],⟨areaIndex (3,4,7),false,(225843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[40, 46, 663, 667, 22, 27],⟨areaIndex (4,5,7),false,(284703/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[87, 9, 663, 664, 24, 27],⟨areaIndex (4,7,9),false,(279157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[1, 11, 48, 61, 18, 2],⟨areaIndex (3,4,8),false,(56361/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[23, 657, 51, 62, 83, 700, 46],⟨areaIndex (0,1,8),true,(192387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[24, 658, 52, 63, 40, 11, 687],⟨areaIndex (0,7,8),true,(165159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[25, 659, 53, 64, 38, 23, 685],⟨areaIndex (1,2,8),true,(223419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[26, 660, 54, 65, 87, 35],⟨areaIndex (2,5,8),true,(93411/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[27, 661, 55, 66, 30, 28],⟨areaIndex (2,8,9),false,(202979/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(202979/500000)⟩, ⟨areaIndex (2,5,8),true,(93411/500000)⟩, ⟨areaIndex (1,2,8),true,(223419/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(165159/1000000)⟩, ⟨areaIndex (0,1,8),true,(192387/1000000)⟩, ⟨areaIndex (3,4,8),false,(56361/250000)⟩,
   ⟨areaIndex (4,7,9),false,(279157/1000000)⟩, ⟨areaIndex (4,5,7),false,(284703/500000)⟩, ⟨areaIndex (3,4,7),false,(225843/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(84299/500000)⟩, ⟨areaIndex (1,2,7),true,(110787/1000000)⟩, ⟨areaIndex (0,3,7),false,(87633/200000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,4,5, true⟩,[28, 662, 56, 67, 28],⟨areaIndex (4,5,8),false,(265339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[29, 663, 57, 68, 29],⟨areaIndex (4,8,9),false,(97619/250000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 673],⟨areaIndex (0,2,4),true,(765009/1000000)⟩⟩, .regular ⟨.polynomial 36,[674, 20],⟨areaIndex (2,3,5),true,(353093/500000)⟩⟩,
   .regular ⟨.polynomial 37,[675, 21],⟨areaIndex (2,4,5),true,(353093/500000)⟩⟩, .regular ⟨.polynomial 38,[9, 698, 688],⟨areaIndex (0,1,4),true,(378387/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[701, 699, 25],⟨areaIndex (0,3,4),true,(343157/1000000)⟩⟩, .regular ⟨.polynomial 72,[700, 10, 61],⟨areaIndex (0,4,7),true,(21669/50000)⟩⟩,
   .regular ⟨.polynomial 69,[18, 68, 683],⟨areaIndex (1,2,4),true,(74381/200000)⟩⟩, .regular ⟨.polynomial 57,[694, 691, 23],⟨areaIndex (1,3,9),true,(6283/20000)⟩⟩,
   .regular ⟨.polynomial 42,[68, 681, 28],⟨areaIndex (2,3,8),true,(384649/1000000)⟩⟩, .regular ⟨.polynomial 44,[20, 681, 64],⟨areaIndex (2,5,9),true,(101057/250000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(101057/250000)⟩, ⟨areaIndex (2,3,8),true,(384649/1000000)⟩, ⟨areaIndex (1,3,9),true,(6283/20000)⟩,
   ⟨areaIndex (1,2,4),true,(74381/200000)⟩, ⟨areaIndex (0,4,7),true,(21669/50000)⟩, ⟨areaIndex (0,3,4),true,(343157/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(378387/1000000)⟩, ⟨areaIndex (2,4,5),true,(353093/500000)⟩, ⟨areaIndex (2,3,5),true,(353093/500000)⟩,
   ⟨areaIndex (0,2,4),true,(765009/1000000)⟩, ⟨areaIndex (4,8,9),false,(97619/250000)⟩, ⟨areaIndex (4,5,8),false,(265339/1000000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 46,[678, 24, 674],⟨areaIndex (3,5,9),true,(51941/125000)⟩⟩, .regular ⟨.polynomial 76,[718, 78, 64, 709, 45],⟨areaIndex (0,5,9),true,(208017/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[5, 685, 16, 689, 62],⟨areaIndex (1,2,7),true,(14109/125000)⟩⟩, .regular ⟨.polynomial 59,[88, 24, 11, 690, 45],⟨areaIndex (2,3,7),true,(5549/50000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 687, 691, 17, 64],⟨areaIndex (2,5,7),true,(169313/1000000)⟩⟩, .regular ⟨.polynomial 60,[14, 684, 10, 81, 60],⟨areaIndex (2,3,4),true,(83827/500000)⟩⟩,
   .regular ⟨.polynomial 48,[723, 14, 714, 44, 668],⟨areaIndex (0,2,5),true,(154149/1000000)⟩⟩, .regular ⟨.polynomial 49,[14, 681, 7, 86, 47],⟨areaIndex (2,5,8),true,(93689/500000)⟩⟩,
   .regular ⟨.polynomial 7,[715, 58, 713, 9, 25],⟨areaIndex (0,2,8),true,(61537/200000)⟩⟩, .regular ⟨.polynomial 7,[716, 59, 714, 10, 43],⟨areaIndex (3,4,8),true,(81157/500000)⟩⟩,
   .regular ⟨.polynomial 81,[715, 2, 714, 60, 44],⟨areaIndex (4,5,8),true,(14923/125000)⟩⟩, .regular ⟨.polynomial 81,[45, 22, 716, 3, 61],⟨areaIndex (0,5,8),false,(265677/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,5,8),false,(265677/1000000)⟩, ⟨areaIndex (4,5,8),true,(14923/125000)⟩, ⟨areaIndex (3,4,8),true,(81157/500000)⟩,
   ⟨areaIndex (0,2,8),true,(61537/200000)⟩, ⟨areaIndex (2,5,8),true,(93689/500000)⟩, ⟨areaIndex (0,2,5),true,(154149/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(83827/500000)⟩, ⟨areaIndex (2,5,7),true,(169313/1000000)⟩, ⟨areaIndex (2,3,7),true,(5549/50000)⟩,
   ⟨areaIndex (1,2,7),true,(14109/125000)⟩, ⟨areaIndex (0,5,9),true,(208017/1000000)⟩, ⟨areaIndex (3,5,9),true,(51941/125000)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 74,[71, 11, 10, 701, 53],⟨areaIndex (0,3,9),true,(340371/1000000)⟩⟩, .regular ⟨.polynomial 75,[7, 716, 692, 84, 702, 17, 36],⟨areaIndex (2,4,9),true,(174187/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[22, 717, 13, 85, 703, 41, 55],⟨areaIndex (0,3,7),true,(308277/1000000)⟩⟩, .regular ⟨.polynomial 11,[694, 31, 67, 722, 17, 720, 48],⟨areaIndex (1,3,4),true,(26697/100000)⟩⟩,
   .regular ⟨.polynomial 82,[23, 723, 24, 721, 51, 4, 50],⟨areaIndex (3,4,5),true,(124479/1000000)⟩⟩, .regular ⟨.polynomial 50,[1, 12, 56, 55, 714, 24, 54],⟨areaIndex (1,4,7),true,(88189/500000)⟩⟩,
   .regular ⟨.polynomial 51,[23, 701, 723, 14, 725, 705, 35],⟨areaIndex (0,2,7),true,(28213/125000)⟩⟩, .regular ⟨.polynomial 78,[9, 701, 43, 706, 698, 702, 29],⟨areaIndex (2,3,7),true,(4619/40000)⟩⟩,
   .regular ⟨.polynomial 61,[714, 11, 723, 34, 83, 703, 32],⟨areaIndex (0,1,7),true,(209407/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 71, 21, 11, 710, 10, 58],⟨areaIndex (4,8,9),true,(10117/40000)⟩⟩,
   .regular ⟨.polynomial 62,[709, 696, 705, 67, 72, 87, 63],⟨areaIndex (4,7,8),true,(92229/500000)⟩⟩, .regular ⟨.polynomial 83,[62, 697, 0, 22, 13, 88, 63],⟨areaIndex (3,7,8),true,(190391/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(190391/1000000)⟩, ⟨areaIndex (4,7,8),true,(92229/500000)⟩, ⟨areaIndex (4,8,9),true,(10117/40000)⟩,
   ⟨areaIndex (0,1,7),true,(209407/1000000)⟩, ⟨areaIndex (2,3,7),true,(4619/40000)⟩, ⟨areaIndex (0,2,7),true,(28213/125000)⟩,
   ⟨areaIndex (1,4,7),true,(88189/500000)⟩, ⟨areaIndex (3,4,5),true,(124479/1000000)⟩, ⟨areaIndex (1,3,4),true,(26697/100000)⟩,
   ⟨areaIndex (0,3,7),true,(308277/1000000)⟩, ⟨areaIndex (2,4,9),true,(174187/1000000)⟩, ⟨areaIndex (0,3,9),true,(340371/1000000)⟩] ++ state55

theorem steps56_checked : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 17,[722, 727, 732, 718, 741, 50, 68],⟨areaIndex (5,7,9),true,(144021/1000000)⟩⟩, .regular ⟨.polynomial 18,[19, 728, 30, 707, 34, 51, 87],⟨areaIndex (4,7,9),true,(86761/500000)⟩⟩,
   .regular ⟨.polynomial 63,[5, 729, 720],⟨areaIndex (0,1,9),true,(395407/1000000)⟩⟩, .regular ⟨.polynomial 64,[696, 32, 62],⟨areaIndex (0,2,3),false,(832587/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[697, 9, 715],⟨areaIndex (0,4,7),false,(562873/1000000)⟩⟩, .regular ⟨.polynomial 20,[698, 20, 734],⟨areaIndex (2,4,8),false,(120223/250000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 733, 712],⟨areaIndex (0,2,9),true,(51463/125000)⟩⟩, .regular ⟨.polynomial 80,[16, 2, 51],⟨areaIndex (0,3,4),false,(480439/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[739, 737, 22],⟨areaIndex (0,3,4),true,(174157/500000)⟩⟩, .regular ⟨.polynomial 22,[738, 48, 10],⟨areaIndex (0,4,7),true,(442617/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[5, 737, 52],⟨areaIndex (0,4,9),false,(74903/100000)⟩⟩, .regular ⟨.polynomial 65,[32, 732, 15],⟨areaIndex (1,2,3),true,(321347/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(321347/1000000)⟩, ⟨areaIndex (0,4,9),false,(74903/100000)⟩, ⟨areaIndex (0,4,7),true,(442617/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(174157/500000)⟩, ⟨areaIndex (0,3,4),false,(480439/1000000)⟩, ⟨areaIndex (0,2,9),true,(51463/125000)⟩,
   ⟨areaIndex (2,4,8),false,(120223/250000)⟩, ⟨areaIndex (0,4,7),false,(562873/1000000)⟩, ⟨areaIndex (0,2,3),false,(832587/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(395407/1000000)⟩, ⟨areaIndex (4,7,9),true,(86761/500000)⟩, ⟨areaIndex (5,7,9),true,(144021/1000000)⟩] ++ state56

theorem steps57_checked : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 54,[33, 18, 723],⟨areaIndex (1,2,4),true,(1529/4000)⟩⟩, .regular ⟨.polynomial 55,[19, 731, 11],⟨areaIndex (1,4,9),true,(4429/10000)⟩⟩,
   .regular ⟨.polynomial 66,[18, 721, 14],⟨areaIndex (2,3,8),true,(199433/500000)⟩⟩, .regular ⟨.polynomial 24,[726, 722, 16],⟨areaIndex (2,4,8),true,(185229/500000)⟩⟩,
   .regular ⟨.polynomial 25,[35, 722, 15],⟨areaIndex (2,5,9),true,(203167/500000)⟩⟩, .regular ⟨.polynomial 27,[30, 18, 70],⟨areaIndex (4,5,7),true,(205089/500000)⟩⟩,
   .regular ⟨.polynomial 56,[82, 20, 716],⟨areaIndex (4,5,8),false,(252459/1000000)⟩⟩, .regular ⟨.polynomial 56,[32, 21, 717],⟨areaIndex (4,5,9),true,(465309/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[11],⟨areaIndex (0,1,3),false,(325843/500000)⟩⟩, .regular ⟨.polynomial 29,[52],⟨areaIndex (2,4,9),false,(146907/500000)⟩⟩,
   .regular ⟨.polynomial 29,[32],⟨areaIndex (2,4,5),false,(825813/1000000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (2,5,9),false,(534691/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(534691/1000000)⟩, ⟨areaIndex (2,4,5),false,(825813/1000000)⟩, ⟨areaIndex (2,4,9),false,(146907/500000)⟩,
   ⟨areaIndex (0,1,3),false,(325843/500000)⟩, ⟨areaIndex (4,5,9),true,(465309/1000000)⟩, ⟨areaIndex (4,5,8),false,(252459/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(205089/500000)⟩, ⟨areaIndex (2,5,9),true,(203167/500000)⟩, ⟨areaIndex (2,4,8),true,(185229/500000)⟩,
   ⟨areaIndex (2,3,8),true,(199433/500000)⟩, ⟨areaIndex (1,4,9),true,(4429/10000)⟩, ⟨areaIndex (1,2,4),true,(1529/4000)⟩] ++ state57

theorem steps58_checked : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 30,[7],⟨areaIndex (4,5,9),false,(296833/500000)⟩⟩, .support 68 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [16, 20] ⟨areaIndex (3,4,7),true,(31333/200000)⟩,
   .regular ⟨.polynomial 32,[14],⟨areaIndex (1,2,5),true,(321347/1000000)⟩⟩, .regular ⟨.polynomial 33,[34],⟨areaIndex (2,3,5),false,(875521/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[60],⟨areaIndex (3,4,5),false,(146907/500000)⟩⟩, .regular ⟨.polynomial 34,[60],⟨areaIndex (2,3,4),false,(146907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[723, 14, 759, 45, 723],⟨areaIndex (0,2,8),false,(418119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[724, 15, 760, 46, 24, 20],⟨areaIndex (0,8,9),false,(311823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[725, 16, 761, 47, 28, 2],⟨areaIndex (2,3,8),false,(111343/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[726, 17, 762, 48, 24, 51],⟨areaIndex (3,4,8),true,(32811/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[726, 740, 761, 39, 762, 50, 732],⟨areaIndex (5,7,8),true,(53461/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[27, 1, 764, 766, 762, 85, 33],⟨areaIndex (7,8,9),true,(11539/100000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(11539/100000)⟩, ⟨areaIndex (5,7,8),true,(53461/500000)⟩, ⟨areaIndex (3,4,8),true,(32811/200000)⟩,
   ⟨areaIndex (2,3,8),false,(111343/200000)⟩, ⟨areaIndex (0,8,9),false,(311823/1000000)⟩, ⟨areaIndex (0,2,8),false,(418119/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(146907/500000)⟩, ⟨areaIndex (3,4,5),false,(146907/500000)⟩, ⟨areaIndex (2,3,5),false,(875521/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(321347/1000000)⟩, ⟨areaIndex (3,4,7),true,(31333/200000)⟩, ⟨areaIndex (4,5,9),false,(296833/500000)⟩] ++ state58

theorem steps59_checked : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[8, 738, 52, 21, 9, 758],⟨areaIndex (1,5,8),true,(32997/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[4, 37, 744, 41, 54, 769, 765],⟨areaIndex (0,5,7),true,(144983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[5, 38, 745, 42, 11, 760, 1],⟨areaIndex (1,5,7),true,(293033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 21, 58, 750, 752, 742, 62],⟨areaIndex (3,7,9),true,(129321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[17, 53, 56, 24, 27, 13],⟨areaIndex (1,2,8),true,(28861/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[18, 54, 57, 25, 754, 744, 64],⟨areaIndex (3,8,9),true,(47537/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,3, false⟩,[36, 43, 749, 753, 38, 33, 773],⟨areaIndex (0,3,7),false,(106303/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[37, 44, 750, 754, 30, 2],⟨areaIndex (1,2,7),true,(4743/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[38, 45, 751, 755, 75, 60],⟨areaIndex (2,5,7),true,(86403/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[39, 46, 752, 756, 15, 86],⟨areaIndex (3,4,7),false,(55943/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[40, 47, 753, 757, 23, 27],⟨areaIndex (4,5,7),false,(138807/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 12, 48, 60, 34, 20, 3],⟨areaIndex (1,2,8),true,(59179/250000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(59179/250000)⟩, ⟨areaIndex (4,5,7),false,(138807/250000)⟩, ⟨areaIndex (3,4,7),false,(55943/250000)⟩,
   ⟨areaIndex (2,5,7),true,(86403/500000)⟩, ⟨areaIndex (1,2,7),true,(4743/40000)⟩, ⟨areaIndex (0,3,7),false,(106303/250000)⟩,
   ⟨areaIndex (3,8,9),true,(47537/200000)⟩, ⟨areaIndex (1,2,8),true,(28861/125000)⟩, ⟨areaIndex (3,7,9),true,(129321/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(293033/1000000)⟩, ⟨areaIndex (0,5,7),true,(144983/1000000)⟩, ⟨areaIndex (1,5,8),true,(32997/200000)⟩] ++ state59

theorem steps60_checked : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[1, 13, 49, 61, 19, 2],⟨areaIndex (3,4,8),false,(111087/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[24, 747, 51, 62, 79, 790, 46],⟨areaIndex (0,1,8),true,(198519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 748, 52, 63, 40, 12, 777],⟨areaIndex (0,7,8),true,(33983/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[26, 749, 53, 64, 82, 34],⟨areaIndex (2,5,8),true,(96169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[27, 750, 54, 65, 30, 28],⟨areaIndex (2,8,9),false,(389433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,5, true⟩,[28, 751, 55, 66, 28],⟨areaIndex (4,5,8),false,(247741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[29, 752, 56, 67, 29],⟨areaIndex (4,8,9),false,(190641/500000)⟩⟩, .regular ⟨.polynomial 36,[762, 20],⟨areaIndex (2,3,5),true,(176693/250000)⟩⟩,
   .regular ⟨.polynomial 37,[763, 21],⟨areaIndex (2,4,5),true,(176693/250000)⟩⟩, .regular ⟨.polynomial 38,[7, 786, 776],⟨areaIndex (0,1,4),true,(384519/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[73, 787, 42],⟨areaIndex (0,2,4),true,(771143/1000000)⟩⟩, .regular ⟨.polynomial 41,[790, 788, 25],⟨areaIndex (0,3,4),true,(70011/200000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(70011/200000)⟩, ⟨areaIndex (0,2,4),true,(771143/1000000)⟩, ⟨areaIndex (0,1,4),true,(384519/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(176693/250000)⟩, ⟨areaIndex (2,3,5),true,(176693/250000)⟩, ⟨areaIndex (4,8,9),false,(190641/500000)⟩,
   ⟨areaIndex (4,5,8),false,(247741/1000000)⟩, ⟨areaIndex (2,8,9),false,(389433/1000000)⟩, ⟨areaIndex (2,5,8),true,(96169/500000)⟩,
   ⟨areaIndex (0,7,8),true,(33983/200000)⟩, ⟨areaIndex (0,1,8),true,(198519/1000000)⟩, ⟨areaIndex (3,4,8),false,(111087/500000)⟩] ++ state60

theorem steps61_checked : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 72,[789, 9, 61],⟨areaIndex (0,4,7),true,(447373/1000000)⟩⟩, .regular ⟨.polynomial 69,[17, 67, 772],⟨areaIndex (1,2,4),true,(387953/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[783, 780, 22],⟨areaIndex (1,3,9),true,(315321/1000000)⟩⟩, .regular ⟨.polynomial 44,[18, 769, 62],⟨areaIndex (2,5,9),true,(409827/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[766, 22, 762],⟨areaIndex (3,5,9),true,(84737/200000)⟩⟩, .regular ⟨.polynomial 76,[806, 76, 62, 797, 44],⟨areaIndex (0,5,9),true,(43571/200000)⟩⟩,
   .regular ⟨.polynomial 70,[4, 773, 18, 777, 60],⟨areaIndex (1,2,7),true,(24161/200000)⟩⟩, .regular ⟨.polynomial 4,[10, 774, 778, 15, 61],⟨areaIndex (2,5,7),true,(173879/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 771, 8, 78, 57],⟨areaIndex (2,3,4),true,(3543/20000)⟩⟩, .regular ⟨.polynomial 48,[810, 13, 801, 42, 755],⟨areaIndex (0,2,5),true,(157043/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 768, 6, 83, 45],⟨areaIndex (2,5,8),true,(193133/1000000)⟩⟩, .regular ⟨.polynomial 84,[76, 31, 798, 75, 28],⟨areaIndex (2,7,9),true,(939/10000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(939/10000)⟩, ⟨areaIndex (2,5,8),true,(193133/1000000)⟩, ⟨areaIndex (0,2,5),true,(157043/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(3543/20000)⟩, ⟨areaIndex (2,5,7),true,(173879/1000000)⟩, ⟨areaIndex (1,2,7),true,(24161/200000)⟩,
   ⟨areaIndex (0,5,9),true,(43571/200000)⟩, ⟨areaIndex (3,5,9),true,(84737/200000)⟩, ⟨areaIndex (2,5,9),true,(409827/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(315321/1000000)⟩, ⟨areaIndex (1,2,4),true,(387953/1000000)⟩, ⟨areaIndex (0,4,7),true,(447373/1000000)⟩] ++ state61

theorem steps62_checked : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.polynomial 7,[803, 56, 801, 57, 23],⟨areaIndex (0,2,8),true,(322031/1000000)⟩⟩, .regular ⟨.polynomial 7,[804, 57, 802, 58, 42],⟨areaIndex (3,4,8),true,(42779/250000)⟩⟩,
   .regular ⟨.polynomial 81,[803, 3, 802, 58, 43],⟨areaIndex (4,5,8),true,(31339/250000)⟩⟩, .regular ⟨.polynomial 81,[44, 21, 804, 4, 59],⟨areaIndex (0,5,8),false,(23113/100000)⟩⟩,
   .regular ⟨.polynomial 74,[69, 11, 10, 789, 52],⟨areaIndex (0,3,9),true,(364123/1000000)⟩⟩, .regular ⟨.polynomial 75,[8, 804, 780, 82, 790, 16, 34],⟨areaIndex (2,4,9),true,(46489/250000)⟩⟩,
   .regular ⟨.polynomial 77,[22, 805, 13, 83, 791, 40, 35],⟨areaIndex (2,5,9),true,(25699/62500)⟩⟩, .regular ⟨.polynomial 77,[23, 806, 14, 84, 792, 41, 55],⟨areaIndex (0,3,7),true,(326993/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[783, 30, 66, 811, 17, 809, 48],⟨areaIndex (1,3,4),true,(285343/1000000)⟩⟩, .regular ⟨.polynomial 82,[24, 812, 25, 810, 51, 5, 50],⟨areaIndex (3,4,5),true,(151991/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[785, 9, 4, 813, 795, 811, 50],⟨areaIndex (2,3,4),true,(89621/500000)⟩⟩, .regular ⟨.polynomial 86,[18, 10, 4, 814, 796, 811, 55],⟨areaIndex (0,8,9),true,(209393/1000000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(209393/1000000)⟩, ⟨areaIndex (2,3,4),true,(89621/500000)⟩, ⟨areaIndex (3,4,5),true,(151991/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(285343/1000000)⟩, ⟨areaIndex (0,3,7),true,(326993/1000000)⟩, ⟨areaIndex (2,5,9),true,(25699/62500)⟩,
   ⟨areaIndex (2,4,9),true,(46489/250000)⟩, ⟨areaIndex (0,3,9),true,(364123/1000000)⟩, ⟨areaIndex (0,5,8),false,(23113/100000)⟩,
   ⟨areaIndex (4,5,8),true,(31339/250000)⟩, ⟨areaIndex (3,4,8),true,(42779/250000)⟩, ⟨areaIndex (0,2,8),true,(322031/1000000)⟩] ++ state62

theorem steps63_checked : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 50,[3, 16, 58, 57, 805, 27, 56],⟨areaIndex (1,4,7),true,(37849/200000)⟩⟩, .regular ⟨.polynomial 51,[25, 792, 814, 89, 816, 796, 36],⟨areaIndex (0,2,7),true,(46759/200000)⟩⟩,
   .regular ⟨.polynomial 78,[12, 14, 44, 797, 789, 793, 31],⟨areaIndex (2,3,7),true,(307/2500)⟩⟩, .regular ⟨.polynomial 61,[805, 14, 814, 39, 84, 794, 34],⟨areaIndex (0,1,7),true,(11393/50000)⟩⟩,
   .regular ⟨.polynomial 15,[23, 72, 9, 14, 801, 13, 60],⟨areaIndex (4,8,9),true,(34119/125000)⟩⟩, .regular ⟨.polynomial 62,[800, 787, 796, 69, 73, 88, 65],⟨areaIndex (4,7,8),true,(49223/250000)⟩⟩,
   .regular ⟨.polynomial 83,[64, 788, 0, 25, 16, 89, 65],⟨areaIndex (3,7,8),true,(206571/1000000)⟩⟩, .regular ⟨.polynomial 17,[813, 818, 823, 809, 832, 51, 70],⟨areaIndex (5,7,9),true,(1819/12500)⟩⟩,
   .regular ⟨.polynomial 18,[9, 819, 32, 20, 33, 52, 88],⟨areaIndex (4,7,9),true,(89639/500000)⟩⟩, .regular ⟨.polynomial 63,[5, 820, 811],⟨areaIndex (0,1,9),true,(20693/50000)⟩⟩,
   .regular ⟨.polynomial 64,[787, 34, 64],⟨areaIndex (0,2,3),false,(103167/125000)⟩⟩, .regular ⟨.polynomial 87,[9, 15, 8],⟨areaIndex (0,2,3),true,(170897/250000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(170897/250000)⟩, ⟨areaIndex (0,2,3),false,(103167/125000)⟩, ⟨areaIndex (0,1,9),true,(20693/50000)⟩,
   ⟨areaIndex (4,7,9),true,(89639/500000)⟩, ⟨areaIndex (5,7,9),true,(1819/12500)⟩, ⟨areaIndex (3,7,8),true,(206571/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(49223/250000)⟩, ⟨areaIndex (4,8,9),true,(34119/125000)⟩, ⟨areaIndex (0,1,7),true,(11393/50000)⟩,
   ⟨areaIndex (2,3,7),true,(307/2500)⟩, ⟨areaIndex (0,2,7),true,(46759/200000)⟩, ⟨areaIndex (1,4,7),true,(37849/200000)⟩] ++ state63

theorem steps64_checked : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.polynomial 67,[789, 10, 807],⟨areaIndex (0,4,7),false,(277391/500000)⟩⟩, .regular ⟨.polynomial 20,[24, 826, 81],⟨areaIndex (0,2,4),true,(785489/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[791, 25, 827],⟨areaIndex (2,4,8),false,(233273/500000)⟩⟩, .regular ⟨.polynomial 53,[13, 826, 27],⟨areaIndex (0,2,9),true,(84139/200000)⟩⟩,
   .regular ⟨.polynomial 88,[69, 16, 47],⟨areaIndex (0,2,9),false,(598159/1000000)⟩⟩, .regular ⟨.polynomial 80,[21, 4, 55],⟨areaIndex (0,3,4),false,(451561/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[833, 831, 28],⟨areaIndex (0,3,4),true,(89279/250000)⟩⟩, .regular ⟨.polynomial 22,[832, 52, 13],⟨areaIndex (0,4,7),true,(459807/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[833, 20, 15],⟨areaIndex (0,4,9),true,(115069/200000)⟩⟩, .regular ⟨.polynomial 65,[38, 826, 18],⟨areaIndex (1,2,3),true,(67321/200000)⟩⟩,
   .regular ⟨.polynomial 54,[39, 21, 817],⟨areaIndex (1,2,4),true,(8061/20000)⟩⟩, .regular ⟨.polynomial 89,[68, 825, 15],⟨areaIndex (1,5,9),true,(531553/1000000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(531553/1000000)⟩, ⟨areaIndex (1,2,4),true,(8061/20000)⟩, ⟨areaIndex (1,2,3),true,(67321/200000)⟩,
   ⟨areaIndex (0,4,9),true,(115069/200000)⟩, ⟨areaIndex (0,4,7),true,(459807/1000000)⟩, ⟨areaIndex (0,3,4),true,(89279/250000)⟩,
   ⟨areaIndex (0,3,4),false,(451561/1000000)⟩, ⟨areaIndex (0,2,9),false,(598159/1000000)⟩, ⟨areaIndex (0,2,9),true,(84139/200000)⟩,
   ⟨areaIndex (2,4,8),false,(233273/500000)⟩, ⟨areaIndex (0,2,4),true,(785489/1000000)⟩, ⟨areaIndex (0,4,7),false,(277391/500000)⟩] ++ state64

theorem steps65_checked : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def steps66 : List Step :=
  [.regular ⟨.polynomial 66,[21, 815, 17],⟨areaIndex (2,3,8),true,(422371/1000000)⟩⟩, .regular ⟨.polynomial 24,[820, 816, 19],⟨areaIndex (2,4,8),true,(95723/250000)⟩⟩,
   .regular ⟨.polynomial 25,[42, 38, 18],⟨areaIndex (2,5,9),true,(413299/1000000)⟩⟩, .regular ⟨.polynomial 90,[818, 39, 75],⟨areaIndex (2,8,9),true,(30229/100000)⟩⟩,
   .regular ⟨.polynomial 27,[37, 22, 77],⟨areaIndex (4,5,7),true,(42917/100000)⟩⟩, .regular ⟨.polynomial 56,[88, 24, 811],⟨areaIndex (4,5,8),false,(113857/500000)⟩⟩,
   .regular ⟨.polynomial 56,[39, 25, 812],⟨areaIndex (4,5,9),true,(122827/250000)⟩⟩, .regular ⟨.polynomial 28,[12],⟨areaIndex (0,1,3),false,(160721/250000)⟩⟩,
   .regular ⟨.polynomial 29,[59],⟨areaIndex (2,4,9),false,(73307/250000)⟩⟩, .regular ⟨.polynomial 29,[39],⟨areaIndex (2,4,5),false,(203511/250000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (2,5,9),false,(127173/250000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (4,5,9),false,(586701/1000000)⟩⟩]

def state66 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(586701/1000000)⟩, ⟨areaIndex (2,5,9),false,(127173/250000)⟩, ⟨areaIndex (2,4,5),false,(203511/250000)⟩,
   ⟨areaIndex (2,4,9),false,(73307/250000)⟩, ⟨areaIndex (0,1,3),false,(160721/250000)⟩, ⟨areaIndex (4,5,9),true,(122827/250000)⟩,
   ⟨areaIndex (4,5,8),false,(113857/500000)⟩, ⟨areaIndex (4,5,7),true,(42917/100000)⟩, ⟨areaIndex (2,8,9),true,(30229/100000)⟩,
   ⟨areaIndex (2,5,9),true,(413299/1000000)⟩, ⟨areaIndex (2,4,8),true,(95723/250000)⟩, ⟨areaIndex (2,3,8),true,(422371/1000000)⟩] ++ state65

theorem steps66_checked : replayFast facts clauses state65 steps66 = some state66 := by decide +kernel

def steps67 : List Step :=
  [.regular ⟨.polynomial 32,[14],⟨areaIndex (1,2,5),true,(67321/200000)⟩⟩, .regular ⟨.polynomial 33,[39],⟨areaIndex (2,3,5),false,(848009/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[65],⟨areaIndex (2,3,4),false,(73307/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[816, 13, 852, 50, 28, 0],⟨areaIndex (2,3,8),false,(67987/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[817, 14, 853, 51, 21, 41],⟨areaIndex (3,4,8),true,(174013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[24, 53, 852, 39, 853, 54, 823],⟨areaIndex (5,7,8),true,(13571/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[24, 1, 855, 857, 853, 86, 33],⟨areaIndex (7,8,9),true,(118249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[5, 829, 56, 18, 6, 849],⟨areaIndex (1,5,8),true,(1101/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[4, 37, 835, 41, 58, 860, 856],⟨areaIndex (0,5,7),true,(149127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 16, 61, 840, 842, 832, 64],⟨areaIndex (3,7,9),true,(65389/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[12, 55, 59, 20, 23, 9],⟨areaIndex (1,2,8),true,(63487/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[13, 56, 60, 21, 14, 12],⟨areaIndex (2,8,9),false,(379239/1000000)⟩⟩]

def state67 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(379239/1000000)⟩, ⟨areaIndex (1,2,8),true,(63487/250000)⟩, ⟨areaIndex (3,7,9),true,(65389/500000)⟩,
   ⟨areaIndex (0,5,7),true,(149127/1000000)⟩, ⟨areaIndex (1,5,8),true,(1101/6250)⟩, ⟨areaIndex (7,8,9),true,(118249/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(13571/125000)⟩, ⟨areaIndex (3,4,8),true,(174013/1000000)⟩, ⟨areaIndex (2,3,8),false,(67987/125000)⟩,
   ⟨areaIndex (2,3,4),false,(73307/250000)⟩, ⟨areaIndex (2,3,5),false,(848009/1000000)⟩, ⟨areaIndex (1,2,5),true,(67321/200000)⟩] ++ state66

theorem steps67_checked : replayFast facts clauses state66 steps67 = some state67 := by decide +kernel

def steps68 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[14, 57, 61, 22, 10, 50],⟨areaIndex (3,5,8),false,(21189/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[15, 58, 62, 23, 846, 836, 68],⟨areaIndex (3,8,9),true,(12427/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,2, false⟩,[35, 44, 841, 845, 27, 3],⟨areaIndex (1,2,7),true,(32741/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[36, 45, 842, 846, 78, 64],⟨areaIndex (2,5,7),true,(22423/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,9, false⟩,[37, 46, 843, 847, 58, 24],⟨areaIndex (2,7,9),true,(3893/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,5, true⟩,[38, 47, 844, 848, 15, 55, 4],⟨areaIndex (3,5,7),false,(52187/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,4,5, true⟩,[39, 48, 845, 849, 20, 24],⟨areaIndex (4,5,7),false,(267449/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,5, true⟩,[7, 12, 2, 846, 18, 11, 31],⟨areaIndex (1,5,7),true,(15667/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[8, 13, 3, 847, 41, 62],⟨areaIndex (2,4,7),false,(161063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 15, 50, 843, 863, 1],⟨areaIndex (1,5,8),true,(22879/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 16, 52, 67, 35, 21, 7],⟨areaIndex (1,2,8),true,(65471/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[23, 841, 54, 68, 85, 884, 49],⟨areaIndex (0,1,8),true,(41553/200000)⟩⟩]

def state68 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(41553/200000)⟩, ⟨areaIndex (1,2,8),true,(65471/250000)⟩, ⟨areaIndex (1,5,8),true,(22879/125000)⟩,
   ⟨areaIndex (2,4,7),false,(161063/1000000)⟩, ⟨areaIndex (1,5,7),true,(15667/50000)⟩, ⟨areaIndex (4,5,7),false,(267449/500000)⟩,
   ⟨areaIndex (3,5,7),false,(52187/100000)⟩, ⟨areaIndex (2,7,9),true,(3893/40000)⟩, ⟨areaIndex (2,5,7),true,(22423/125000)⟩,
   ⟨areaIndex (1,2,7),true,(32741/250000)⟩, ⟨areaIndex (3,8,9),true,(12427/50000)⟩, ⟨areaIndex (3,5,8),false,(21189/100000)⟩] ++ state67

theorem steps68_checked : replayFast facts clauses state67 steps68 = some state68 := by decide +kernel

def steps69 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[24, 842, 55, 69, 40, 15, 871],⟨areaIndex (0,7,8),true,(35451/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[25, 843, 56, 70, 88, 34],⟨areaIndex (2,5,8),true,(200339/1000000)⟩⟩]

def state69 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(200339/1000000)⟩, ⟨areaIndex (0,7,8),true,(35451/200000)⟩] ++ state68

theorem steps69_checked : replayFast facts clauses state68 steps69 = some state69 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(160721/250000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(11393/50000)⟩,
   ⟨areaIndex (0,1,8),true,(41553/200000)⟩, ⟨areaIndex (0,1,9),true,(20693/50000)⟩, ⟨areaIndex (0,2,3),true,(170897/250000)⟩,
   ⟨areaIndex (0,2,4),true,(785489/1000000)⟩, ⟨areaIndex (0,2,7),true,(46759/200000)⟩, ⟨areaIndex (0,2,8),true,(322031/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(84139/200000)⟩, ⟨areaIndex (0,3,4),true,(89279/250000)⟩, ⟨areaIndex (0,3,7),true,(326993/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(364123/1000000)⟩, ⟨areaIndex (0,4,7),true,(459807/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(115069/200000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(35451/200000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(209393/1000000)⟩, ⟨areaIndex (1,2,7),true,(32741/250000)⟩,
   ⟨areaIndex (1,2,8),true,(65471/250000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(315321/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(22879/125000)⟩, ⟨areaIndex (2,3,4),false,(73307/250000)⟩, ⟨areaIndex (2,3,8),true,(422371/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),false,(161063/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(95723/250000)⟩, ⟨areaIndex (2,5,7),true,(22423/125000)⟩, ⟨areaIndex (2,5,8),true,(200339/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(52187/100000)⟩, ⟨areaIndex (3,5,9),true,(84737/200000)⟩,
   ⟨areaIndex (3,7,9),true,(65389/500000)⟩, ⟨areaIndex (3,8,9),true,(12427/50000)⟩, ⟨areaIndex (4,5,7),true,(42917/100000)⟩,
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
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hb55 := replayFast_sound hs hx hr hb54 steps54_checked
  have hb56 := replayFast_sound hs hx hr hb55 steps55_checked
  have hb57 := replayFast_sound hs hx hr hb56 steps56_checked
  have hb58 := replayFast_sound hs hx hr hb57 steps57_checked
  have hb59 := replayFast_sound hs hx hr hb58 steps58_checked
  have hb60 := replayFast_sound hs hx hr hb59 steps59_checked
  have hb61 := replayFast_sound hs hx hr hb60 steps60_checked
  have hb62 := replayFast_sound hs hx hr hb61 steps61_checked
  have hb63 := replayFast_sound hs hx hr hb62 steps62_checked
  have hb64 := replayFast_sound hs hx hr hb63 steps63_checked
  have hb65 := replayFast_sound hs hx hr hb64 steps64_checked
  have hb66 := replayFast_sound hs hx hr hb65 steps65_checked
  have hb67 := replayFast_sound hs hx hr hb66 steps66_checked
  have hb68 := replayFast_sound hs hx hr hb67 steps67_checked
  have hb69 := replayFast_sound hs hx hr hb68 steps68_checked
  have hb70 := replayFast_sound hs hx hr hb69 steps69_checked
  have hsub : exported.all (state69.contains) = true := by decide +kernel
  intro e he
  exact hb70 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmppppmmStage0
