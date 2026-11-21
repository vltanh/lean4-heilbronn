module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmmppppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmppppmpStage0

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
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(187267113889/250000000000)⟩, ⟨areaIndex (2,4,9),false,(425223/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(946545739/1000000000)⟩, ⟨areaIndex (2,3,4),false,(425223/1000000)⟩, ⟨areaIndex (1,5,9),false,(237611942071/250000000000)⟩,
   ⟨areaIndex (1,3,4),false,(302237268837/500000000000)⟩, ⟨areaIndex (1,2,9),false,(54094299709/125000000000)⟩, ⟨areaIndex (1,2,4),false,(384037/500000)⟩,
   ⟨areaIndex (0,5,9),false,(819339/1000000)⟩, ⟨areaIndex (0,4,9),false,(871862476083/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(819339/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(285880352287/500000000000)⟩, ⟨areaIndex (0,2,9),false,(157607809639/250000000000)⟩, ⟨areaIndex (0,2,5),false,(722310417603/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(442486661/500000000)⟩, ⟨areaIndex (0,1,4),false,(149578551/200000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(62732886111/250000000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(214119647713/500000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(114775527607/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (187267113889/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (425223/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (425223/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (237611942071/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (54094299709/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (819339/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (871862476083/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (819339/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (722310417603/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (149578551/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (62732886111/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (214119647713/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (114775527607/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,5,9) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (2,5,9) 8

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨9,1,2,5,7⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨9,1,3,5,7⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 1 2 5 7 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 0 1 2 5 8 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 0 4 2 3 5 9

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 0 8 2 3 5 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 0 9 2 4 7 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 7 0 2 3 4

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 7 8 0 2 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 7 8 1 2 5 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,4,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,5,8,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,2,5,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (1,3,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,4,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (2,7,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (4,5,7,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def terms44 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation51 : Relation := .fan (0,3,4) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,3,5) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,3,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (2,4,8) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (2,8,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (5,7,9) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨9,1,4,5,7⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨9,2,3,5,7⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 0 8 2 3 4 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 2 5 3 4 7 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 2 7 0 4 8 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 2 7 3 4 5 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 3 4 0 2 7 9

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 4 8 2 3 5 9

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 5 9 0 3 4 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 7 8 0 2 5 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 7 8 3 4 5 9

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,2,7,8)

def clause74 : Clause := [(relation74.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   clause44_holds S hbox hs,
   clause45_holds S hbox hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 21],⟨areaIndex (2,7,8),false,(149219/1000000)⟩⟩, .regular ⟨.polynomial 1,[16, 52, 33],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[17, 57, 53],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 40, 34],⟨areaIndex (3,5,7),false,(380273/500000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 37, 35],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 36, 32],⟨areaIndex (5,7,9),false,(563069/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 32, 25],⟨areaIndex (2,5,8),false,(377069/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 37, 26],⟨areaIndex (2,8,9),false,(563069/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 60, 67, 64, 25],⟨areaIndex (0,2,5),true,(48931/500000)⟩⟩, .regular ⟨.polynomial 7,[66, 60, 65, 62, 21],⟨areaIndex (0,2,8),true,(91269/500000)⟩⟩,
   .regular ⟨.polynomial 8,[71, 39, 1, 55, 23],⟨areaIndex (1,2,5),true,(116813/1000000)⟩⟩, .regular ⟨.polynomial 9,[67, 39, 1, 44, 8],⟨areaIndex (0,2,7),true,(58597/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(58597/500000)⟩, ⟨areaIndex (1,2,5),true,(116813/1000000)⟩, ⟨areaIndex (0,2,8),true,(91269/500000)⟩,
   ⟨areaIndex (0,2,5),true,(48931/500000)⟩, ⟨areaIndex (2,8,9),false,(563069/1000000)⟩, ⟨areaIndex (2,5,8),false,(377069/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(563069/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩, ⟨areaIndex (3,5,7),false,(380273/500000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (2,7,8),false,(149219/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[51, 41, 47, 46, 15],⟨areaIndex (2,4,9),true,(155013/1000000)⟩⟩, .regular ⟨.polynomial 11,[43, 40, 42, 41, 5],⟨areaIndex (2,5,7),true,(25997/200000)⟩⟩,
   .regular ⟨.polynomial 12,[74, 38, 68, 57, 20],⟨areaIndex (0,3,9),true,(164091/1000000)⟩⟩, .regular ⟨.polynomial 13,[53, 39, 50, 40, 19],⟨areaIndex (3,5,9),true,(172123/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[72, 40, 70, 3, 26],⟨areaIndex (2,3,4),true,(7727/62500)⟩⟩, .regular ⟨.polynomial 15,[69, 49, 68, 51, 32],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 16,[77, 47, 67, 7, 23],⟨areaIndex (0,2,5),true,(25549/250000)⟩⟩, .regular ⟨.polynomial 17,[57, 40, 5, 42, 15],⟨areaIndex (2,5,8),true,(100757/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[58, 39, 0, 4, 20],⟨areaIndex (3,5,8),true,(21863/200000)⟩⟩, .regular ⟨.polynomial 19,[55, 42, 7, 3, 16],⟨areaIndex (2,5,8),true,(11197/100000)⟩⟩,
   .regular ⟨.polynomial 20,[56, 41, 0, 44, 22],⟨areaIndex (4,5,8),true,(15459/125000)⟩⟩, .regular ⟨.polynomial 21,[9, 42, 52, 44, 17],⟨areaIndex (2,5,8),true,(68047/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(68047/500000)⟩, ⟨areaIndex (4,5,8),true,(15459/125000)⟩, ⟨areaIndex (2,5,8),true,(11197/100000)⟩,
   ⟨areaIndex (3,5,8),true,(21863/200000)⟩, ⟨areaIndex (2,5,8),true,(100757/1000000)⟩, ⟨areaIndex (0,2,5),true,(25549/250000)⟩,
   ⟨areaIndex (4,5,8),true,(25661/250000)⟩, ⟨areaIndex (2,3,4),true,(7727/62500)⟩, ⟨areaIndex (3,5,9),true,(172123/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(164091/1000000)⟩, ⟨areaIndex (2,5,7),true,(25997/200000)⟩, ⟨areaIndex (2,4,9),true,(155013/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[77, 56, 75, 60, 22],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 23,[61, 46, 53, 4, 18],⟨areaIndex (3,7,8),true,(95773/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[71, 46, 66, 55, 31],⟨areaIndex (2,7,9),true,(47603/500000)⟩⟩, .regular ⟨.polynomial 25,[70, 47, 67, 11, 32],⟨areaIndex (3,7,9),true,(98741/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[63, 50, 57, 52, 29],⟨areaIndex (3,5,9),true,(25833/125000)⟩⟩, .regular ⟨.polynomial 27,[15, 87, 49, 90, 2, 88, 29],⟨areaIndex (0,1,7),true,(94873/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 88, 49, 91, 56, 89, 30],⟨areaIndex (0,1,8),true,(31/320)⟩⟩, .regular ⟨.polynomial 29,[2, 87, 60, 85, 66, 83, 34],⟨areaIndex (0,4,9),true,(182611/500000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 22, 61, 85, 67, 82, 35],⟨areaIndex (0,8,9),true,(58589/500000)⟩⟩, .regular ⟨.polynomial 31,[66, 0, 61, 1, 65, 81, 46],⟨areaIndex (4,7,8),true,(351/3125)⟩⟩,
   .regular ⟨.polynomial 32,[17, 4, 88, 80, 90, 78, 50],⟨areaIndex (1,4,7),true,(7219/62500)⟩⟩, .regular ⟨.polynomial 33,[91, 56, 87, 63, 16, 1, 37],⟨areaIndex (0,7,8),true,(96043/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(96043/1000000)⟩, ⟨areaIndex (1,4,7),true,(7219/62500)⟩, ⟨areaIndex (4,7,8),true,(351/3125)⟩,
   ⟨areaIndex (0,8,9),true,(58589/500000)⟩, ⟨areaIndex (0,4,9),true,(182611/500000)⟩, ⟨areaIndex (0,1,8),true,(31/320)⟩,
   ⟨areaIndex (0,1,7),true,(94873/1000000)⟩, ⟨areaIndex (3,5,9),true,(25833/125000)⟩, ⟨areaIndex (3,7,9),true,(98741/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(47603/500000)⟩, ⟨areaIndex (3,7,8),true,(95773/1000000)⟩, ⟨areaIndex (3,4,8),true,(101837/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[25, 54, 77, 64, 81, 57, 36],⟨areaIndex (1,7,8),true,(28053/250000)⟩⟩, .regular ⟨.polynomial 35,[90, 88, 12],⟨areaIndex (0,3,4),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[89, 2, 4],⟨areaIndex (0,4,7),true,(301363/1000000)⟩⟩, .regular ⟨.polynomial 37,[89, 6, 58],⟨areaIndex (0,5,9),true,(151589/500000)⟩⟩,
   .regular ⟨.polynomial 38,[47, 45, 69],⟨areaIndex (1,2,5),false,(689203/1000000)⟩⟩, .regular ⟨.polynomial 39,[85, 81, 13],⟨areaIndex (1,3,9),true,(284741/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[79, 70, 16],⟨areaIndex (2,3,8),true,(281773/1000000)⟩⟩, .regular ⟨.polynomial 41,[76, 71, 9],⟨areaIndex (2,4,8),true,(3729/12500)⟩⟩,
   .regular ⟨.polynomial 42,[72, 17, 62],⟨areaIndex (2,8,9),true,(140603/500000)⟩⟩, .regular ⟨.polynomial 43,[22, 11, 66],⟨areaIndex (4,5,7),true,(10281/31250)⟩⟩,
   .regular ⟨.polynomial 44,[80],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 44,[34],⟨areaIndex (2,4,5),false,(844987/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(844987/1000000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,7),true,(10281/31250)⟩,
   ⟨areaIndex (2,8,9),true,(140603/500000)⟩, ⟨areaIndex (2,4,8),true,(3729/12500)⟩, ⟨areaIndex (2,3,8),true,(281773/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(284741/1000000)⟩, ⟨areaIndex (1,2,5),false,(689203/1000000)⟩, ⟨areaIndex (0,5,9),true,(151589/500000)⟩,
   ⟨areaIndex (0,4,7),true,(301363/1000000)⟩, ⟨areaIndex (0,3,4),true,(287837/1000000)⟩, ⟨areaIndex (1,7,8),true,(28053/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[77],⟨areaIndex (4,5,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 46,[96],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 46,[9],⟨areaIndex (1,2,3),false,(689203/1000000)⟩⟩, .regular ⟨.polynomial 47,[76],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 48,[86],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[70, 95, 104, 22, 38, 11, 77],⟨areaIndex (3,8,9),true,(62841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[69, 87, 15, 42, 39, 89, 78],⟨areaIndex (3,7,9),true,(100499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[70, 11, 106, 45, 68, 8],⟨areaIndex (2,8,9),false,(1987/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[71, 12, 107, 46, 18, 39],⟨areaIndex (3,4,8),true,(27611/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[70, 30, 105, 45, 110, 14, 3],⟨areaIndex (3,7,8),true,(63461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[70, 1, 109, 111, 73, 41],⟨areaIndex (2,4,8),false,(574681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[70, 38, 109, 112, 107, 4, 79],⟨areaIndex (7,8,9),true,(114963/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(114963/1000000)⟩, ⟨areaIndex (2,4,8),false,(574681/1000000)⟩, ⟨areaIndex (3,7,8),true,(63461/500000)⟩,
   ⟨areaIndex (3,4,8),true,(27611/250000)⟩, ⟨areaIndex (2,8,9),false,(1987/4000)⟩, ⟨areaIndex (3,7,9),true,(100499/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(62841/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,3),false,(689203/1000000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[69, 79, 27, 110, 22, 85, 84],⟨areaIndex (3,4,8),true,(23023/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[10, 98, 105, 107, 30, 51, 114],⟨areaIndex (0,7,8),true,(21121/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[11, 99, 106, 108, 104, 18, 1],⟨areaIndex (4,7,8),true,(123689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[71, 96, 28, 109, 21, 98, 87],⟨areaIndex (3,7,9),true,(14527/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[12, 43, 40, 21, 17, 88, 15],⟨areaIndex (4,8,9),false,(246131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[17, 19, 51, 98, 52, 94],⟨areaIndex (2,7,9),true,(25057/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[18, 20, 52, 99, 14, 91],⟨areaIndex (3,5,7),false,(130669/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[19, 21, 53, 100, 67, 89],⟨areaIndex (5,7,9),false,(102559/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[9, 5, 96, 101, 102, 44],⟨areaIndex (2,5,7),true,(134333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[69, 89, 3, 0, 69],⟨areaIndex (2,5,7),false,(369841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[70, 89, 25, 46, 108, 41],⟨areaIndex (3,5,8),true,(12371/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[15, 11, 5, 99, 47, 100],⟨areaIndex (2,5,7),true,(157387/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(157387/1000000)⟩, ⟨areaIndex (3,5,8),true,(12371/100000)⟩, ⟨areaIndex (2,5,7),false,(369841/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(134333/1000000)⟩, ⟨areaIndex (5,7,9),false,(102559/200000)⟩, ⟨areaIndex (3,5,7),false,(130669/200000)⟩,
   ⟨areaIndex (2,7,9),true,(25057/250000)⟩, ⟨areaIndex (4,8,9),false,(246131/1000000)⟩, ⟨areaIndex (3,7,9),true,(14527/125000)⟩,
   ⟨areaIndex (4,7,8),true,(123689/1000000)⟩, ⟨areaIndex (0,7,8),true,(21121/200000)⟩, ⟨areaIndex (3,4,8),true,(23023/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[16, 12, 6, 100, 25, 7],⟨areaIndex (4,7,9),false,(236633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,9, false⟩,[6, 94, 15, 2, 97, 24, 0],⟨areaIndex (4,8,9),false,(236071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[6, 14, 93, 95, 2, 103],⟨areaIndex (2,5,8),true,(77203/500000)⟩⟩, .regular ⟨.polynomial 49,[13, 103],⟨areaIndex (0,2,4),true,(141091/200000)⟩⟩,
   .regular ⟨.polynomial 50,[39, 97],⟨areaIndex (1,5,9),true,(356031/500000)⟩⟩, .regular ⟨.polynomial 51,[130, 128, 16],⟨areaIndex (0,3,4),true,(60223/200000)⟩⟩,
   .regular ⟨.polynomial 52,[131, 128, 7],⟨areaIndex (0,3,5),true,(30971/100000)⟩⟩, .regular ⟨.polynomial 53,[123, 119, 15],⟨areaIndex (1,3,9),true,(37777/125000)⟩⟩,
   .regular ⟨.polynomial 54,[113, 108, 17],⟨areaIndex (2,4,8),true,(309689/1000000)⟩⟩, .regular ⟨.polynomial 55,[109, 15, 21],⟨areaIndex (2,8,9),true,(308191/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[103, 101, 22],⟨areaIndex (5,7,9),true,(300963/1000000)⟩⟩, .regular ⟨.polynomial 10,[66, 112, 118, 117, 31],⟨areaIndex (2,4,9),true,(82879/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(82879/500000)⟩, ⟨areaIndex (5,7,9),true,(300963/1000000)⟩, ⟨areaIndex (2,8,9),true,(308191/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(309689/1000000)⟩, ⟨areaIndex (1,3,9),true,(37777/125000)⟩, ⟨areaIndex (0,3,5),true,(30971/100000)⟩,
   ⟨areaIndex (0,3,4),true,(60223/200000)⟩, ⟨areaIndex (1,5,9),true,(356031/500000)⟩, ⟨areaIndex (0,2,4),true,(141091/200000)⟩,
   ⟨areaIndex (2,5,8),true,(77203/500000)⟩, ⟨areaIndex (4,8,9),false,(236071/1000000)⟩, ⟨areaIndex (4,7,9),false,(236633/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 57,[117, 113, 0, 12, 36],⟨areaIndex (2,7,9),true,(13407/125000)⟩⟩, .regular ⟨.polynomial 11,[10, 0, 114, 113, 29],⟨areaIndex (2,5,7),true,(163267/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[124, 110, 121, 111, 33],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩, .regular ⟨.polynomial 58,[121, 111, 3, 112, 38],⟨areaIndex (2,3,4),true,(261299/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[122, 112, 4, 113, 35],⟨areaIndex (4,5,9),true,(261299/1000000)⟩⟩, .regular ⟨.polynomial 58,[36, 40, 123, 113, 5],⟨areaIndex (3,4,5),false,(175521/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[149, 119, 50, 40, 95],⟨areaIndex (0,2,5),true,(156903/1000000)⟩⟩, .regular ⟨.polynomial 59,[12, 125, 105, 1, 39],⟨areaIndex (0,4,5),true,(97197/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[40, 43, 121, 117, 126],⟨areaIndex (3,5,9),false,(306917/1000000)⟩⟩, .regular ⟨.polynomial 20,[127, 112, 18, 4, 93],⟨areaIndex (4,5,8),true,(17503/125000)⟩⟩,
   .regular ⟨.polynomial 61,[145, 12, 61, 13, 20],⟨areaIndex (0,2,8),true,(275131/1000000)⟩⟩, .regular ⟨.polynomial 62,[15, 6, 18, 119, 2],⟨areaIndex (1,4,9),true,(473061/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(473061/1000000)⟩, ⟨areaIndex (0,2,8),true,(275131/1000000)⟩, ⟨areaIndex (4,5,8),true,(17503/125000)⟩,
   ⟨areaIndex (3,5,9),false,(306917/1000000)⟩, ⟨areaIndex (0,4,5),true,(97197/1000000)⟩, ⟨areaIndex (0,2,5),true,(156903/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(175521/1000000)⟩, ⟨areaIndex (4,5,9),true,(261299/1000000)⟩, ⟨areaIndex (2,3,4),true,(261299/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (2,5,7),true,(163267/1000000)⟩, ⟨areaIndex (2,7,9),true,(13407/125000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[16, 13, 136, 9, 101],⟨areaIndex (3,7,9),true,(119101/1000000)⟩⟩, .regular ⟨.polynomial 63,[102, 24, 137, 8, 1],⟨areaIndex (5,7,9),false,(424061/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[133, 9, 127, 122, 5],⟨areaIndex (2,4,9),true,(72367/250000)⟩⟩, .regular ⟨.polynomial 26,[134, 10, 128, 123, 52],⟨areaIndex (3,5,9),true,(58067/200000)⟩⟩,
   .regular ⟨.polynomial 26,[53, 7, 129, 124, 11],⟨areaIndex (2,3,9),false,(56209/500000)⟩⟩, .regular ⟨.polynomial 26,[54, 8, 136, 12, 125],⟨areaIndex (2,5,9),false,(748557/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[55, 9, 137, 13, 131],⟨areaIndex (3,4,9),false,(100311/1000000)⟩⟩, .regular ⟨.polynomial 64,[132, 6, 2, 5, 10],⟨areaIndex (2,7,9),true,(22797/200000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 28, 133, 26, 139, 12, 52],⟨areaIndex (0,4,9),true,(233093/500000)⟩⟩, .regular ⟨.polynomial 65,[129, 10, 6, 158, 140, 156, 52],⟨areaIndex (0,8,9),true,(99929/500000)⟩⟩,
   .regular ⟨.polynomial 31,[139, 0, 134, 1, 25, 154, 119],⟨areaIndex (4,7,8),true,(71969/500000)⟩⟩, .regular ⟨.polynomial 66,[34, 55, 4, 37, 10, 141, 136],⟨areaIndex (3,4,7),false,(7613/31250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(7613/31250)⟩, ⟨areaIndex (4,7,8),true,(71969/500000)⟩, ⟨areaIndex (0,8,9),true,(99929/500000)⟩,
   ⟨areaIndex (0,4,9),true,(233093/500000)⟩, ⟨areaIndex (2,7,9),true,(22797/200000)⟩, ⟨areaIndex (3,4,9),false,(100311/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(748557/1000000)⟩, ⟨areaIndex (2,3,9),false,(56209/500000)⟩, ⟨areaIndex (3,5,9),true,(58067/200000)⟩,
   ⟨areaIndex (2,4,9),true,(72367/250000)⟩, ⟨areaIndex (5,7,9),false,(424061/1000000)⟩, ⟨areaIndex (3,7,9),true,(119101/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 67,[159, 4, 2, 141, 3, 136, 34],⟨areaIndex (0,2,7),true,(307291/1000000)⟩⟩, .regular ⟨.polynomial 68,[134, 5, 9, 142, 133, 23, 60],⟨areaIndex (2,3,7),true,(172501/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[1, 134, 6, 32, 158, 22, 2],⟨areaIndex (0,2,9),true,(178973/500000)⟩⟩, .regular ⟨.polynomial 70,[59, 37, 11, 30, 146, 17, 140],⟨areaIndex (3,4,8),false,(160203/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[34, 131, 163, 12, 165, 23, 0],⟨areaIndex (0,5,9),true,(61879/125000)⟩⟩, .regular ⟨.polynomial 72,[22, 53, 0, 141, 2, 134, 11],⟨areaIndex (0,7,8),true,(13007/100000)⟩⟩,
   .regular ⟨.polynomial 73,[139, 54, 14, 7, 138, 135, 65],⟨areaIndex (3,7,8),true,(199773/1000000)⟩⟩, .regular ⟨.polynomial 74,[6, 1, 114],⟨areaIndex (0,2,8),true,(144071/500000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 144, 1],⟨areaIndex (2,3,8),true,(232637/500000)⟩⟩, .regular ⟨.polynomial 41,[150, 145, 10],⟨areaIndex (2,4,8),true,(164969/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(164969/500000)⟩, ⟨areaIndex (2,3,8),true,(232637/500000)⟩, ⟨areaIndex (0,2,8),true,(144071/500000)⟩,
   ⟨areaIndex (3,7,8),true,(199773/1000000)⟩, ⟨areaIndex (0,7,8),true,(13007/100000)⟩, ⟨areaIndex (0,5,9),true,(61879/125000)⟩,
   ⟨areaIndex (3,4,8),false,(160203/1000000)⟩, ⟨areaIndex (0,2,9),true,(178973/500000)⟩, ⟨areaIndex (2,3,7),true,(172501/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(307291/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def zeroTest : BaryTest := ⟨(0,2,4), 8,3,8, false⟩

def zeroInputs : List Endpoint := [⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (2,4,8),true,(164969/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(144071/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(232637/500000)⟩,
   ⟨areaIndex (3,4,8),false,(160203/1000000)⟩]

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hsub : zeroInputs.all (state9.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb10 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-17754529/32651000000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmppppmpStage0
