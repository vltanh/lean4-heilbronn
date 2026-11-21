module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpppmmmpL-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmplStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((120473/1000000),(147547/250000)), ((105731/1000000),(517323/1000000)), ((544661/1000000),(219413/250000)), ((16639/40000),(880439/1000000)), ((544661/1000000),(219413/250000)), ((106057/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((29243/100000),(668579/1000000)), ((213473/1000000),(76859/125000)), ((19751/100000),(437631/1000000)), ((312653/500000),(22351/25000)), ((178119/250000),(1)), ((120473/1000000),(282239/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(14250985003/25000000000)⟩, ⟨areaIndex (2,5,8),false,(110263891619/200000000000)⟩, ⟨areaIndex (2,4,5),false,(219413/250000)⟩,
   ⟨areaIndex (2,3,5),false,(934879786179/1000000000000)⟩, ⟨areaIndex (1,5,8),false,(10660693581/25000000000)⟩, ⟨areaIndex (1,4,5),false,(219413/250000)⟩,
   ⟨areaIndex (1,3,5),false,(987358695909/1000000000000)⟩, ⟨areaIndex (1,3,4),false,(2846740373/4000000000)⟩, ⟨areaIndex (1,2,5),false,(771921/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(771921/1000000)⟩, ⟨areaIndex (0,5,9),false,(879527/1000000)⟩, ⟨areaIndex (0,5,8),false,(384908280537/1000000000000)⟩,
   ⟨areaIndex (0,4,9),false,(879527/1000000)⟩, ⟨areaIndex (0,4,5),false,(192979657651/250000000000)⟩, ⟨areaIndex (0,3,5),false,(879527/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(731645344147/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(192979657651/250000000000)⟩, ⟨areaIndex (0,2,4),false,(219413/250000)⟩,
   ⟨areaIndex (0,2,3),false,(211231842663/250000000000)⟩, ⟨areaIndex (0,1,4),false,(182496212963/250000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(10703/100000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(259542673963/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(10749014997/25000000000)⟩,
   ⟨areaIndex (2,3,4),true,(30587/250000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(6769779901/20000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(47114980787/100000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(544661/1000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (14250985003/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (110263891619/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (219413/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (934879786179/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (10660693581/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (219413/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (987358695909/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (2846740373/4000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (771921/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (771921/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (879527/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (384908280537/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (879527/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (192979657651/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (879527/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (731645344147/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (192979657651/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (219413/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (211231842663/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (182496212963/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,8) true true
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (10703/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (259542673963/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (10749014997/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (30587/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (6769779901/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (47114980787/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (544661/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 7 2 3 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 7 0 2 4 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 9 2 3 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,4,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((879527/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,1,3) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,3,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .fan (0,4,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,5,8) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .fan (2,5,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 5 0 3 4 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 5 7 2 3 4 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def terms36 : SignedPoly := [((1),[(0,1,3),(1,3,4)]), ((-1156/625),[(0,1,3)]), ((1156/625),[(0,1,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 5 8 2 3 4 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,5,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,2,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,2,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,3,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,1,2,4,8⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 3 8 0 2 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (4,5,8,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   clause17_holds S hbox hs,
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   clause36_holds S hs,
   clause37_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 32, 22],⟨areaIndex (2,4,8),false,(126413/250000)⟩⟩, .regular ⟨.polynomial 1,[62, 52, 60, 58, 20],⟨areaIndex (0,2,5),true,(52467/500000)⟩⟩,
   .regular ⟨.polynomial 2,[63, 37, 0, 48, 19],⟨areaIndex (1,2,5),true,(106897/1000000)⟩⟩, .regular ⟨.polynomial 3,[42, 34, 39, 38, 6],⟨areaIndex (2,4,9),true,(2111/20000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 34, 41, 37, 5],⟨areaIndex (2,3,7),true,(116309/1000000)⟩⟩, .regular ⟨.polynomial 5,[40, 35, 39, 38, 6],⟨areaIndex (2,4,7),true,(67561/500000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 28, 56, 41, 19],⟨areaIndex (2,4,8),true,(9327/62500)⟩⟩, .regular ⟨.polynomial 7,[66, 42, 58, 4, 12],⟨areaIndex (0,2,5),true,(107521/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 30, 58, 40, 7],⟨areaIndex (0,5,8),true,(102627/1000000)⟩⟩, .regular ⟨.polynomial 9,[48, 58, 37, 65, 44, 62, 12],⟨areaIndex (0,4,7),true,(108963/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 68, 61, 55, 2, 50, 27],⟨areaIndex (1,5,7),true,(1789/15625)⟩⟩, .regular ⟨.polynomial 11,[50, 31, 39, 40, 46, 35, 14],⟨areaIndex (4,7,9),true,(108963/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(108963/1000000)⟩, ⟨areaIndex (1,5,7),true,(1789/15625)⟩, ⟨areaIndex (0,4,7),true,(108963/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(102627/1000000)⟩, ⟨areaIndex (0,2,5),true,(107521/1000000)⟩, ⟨areaIndex (2,4,8),true,(9327/62500)⟩,
   ⟨areaIndex (2,4,7),true,(67561/500000)⟩, ⟨areaIndex (2,3,7),true,(116309/1000000)⟩, ⟨areaIndex (2,4,9),true,(2111/20000)⟩,
   ⟨areaIndex (1,2,5),true,(106897/1000000)⟩, ⟨areaIndex (0,2,5),true,(52467/500000)⟩, ⟨areaIndex (2,4,8),false,(126413/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[68, 65, 7],⟨areaIndex (0,2,3),true,(302309/1000000)⟩⟩, .regular ⟨.polynomial 13,[63, 4, 35],⟨areaIndex (0,4,5),true,(288627/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 61, 2],⟨areaIndex (0,4,9),true,(155463/500000)⟩⟩, .regular ⟨.polynomial 15,[60, 55, 9],⟨areaIndex (1,2,4),true,(160561/500000)⟩⟩,
   .regular ⟨.polynomial 16,[51],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 17,[48],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 18,[46],⟨areaIndex (3,5,9),false,(600527/1000000)⟩⟩, .support 19 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [42, 19] ⟨areaIndex (3,5,7),true,(61767/500000)⟩,
   .regular ⟨.polynomial 20,[6],⟨areaIndex (0,2,5),true,(288627/1000000)⟩⟩, .regular ⟨.polynomial 21,[49],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[40, 17, 75, 78, 8, 57, 50],⟨areaIndex (4,5,7),true,(326003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[41, 18, 76, 79, 73, 16, 50],⟨areaIndex (4,7,8),true,(99189/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(99189/1000000)⟩, ⟨areaIndex (4,5,7),true,(326003/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (0,2,5),true,(288627/1000000)⟩, ⟨areaIndex (3,5,7),true,(61767/500000)⟩, ⟨areaIndex (3,5,9),false,(600527/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (1,2,4),true,(160561/500000)⟩,
   ⟨areaIndex (0,4,9),true,(155463/500000)⟩, ⟨areaIndex (0,4,5),true,(288627/1000000)⟩, ⟨areaIndex (0,2,3),true,(302309/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[42, 19, 77, 80, 15, 56, 49],⟨areaIndex (5,7,8),true,(114797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[42, 19, 15, 81, 77, 61, 51],⟨areaIndex (3,7,9),true,(30409/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[41, 56, 74, 82, 11, 22, 47],⟨areaIndex (4,7,9),true,(24459/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[39, 0, 74, 17, 88, 11, 71],⟨areaIndex (1,2,7),true,(117121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[34, 8, 17, 70, 72, 64, 59],⟨areaIndex (2,7,9),true,(110519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 9, 62, 24, 90, 89, 88],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[32, 52, 62, 23, 9, 16],⟨areaIndex (0,5,8),true,(3823/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,5, false⟩,[32, 6, 61, 64, 47, 42],⟨areaIndex (0,5,7),false,(72053/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[33, 7, 62, 65, 71, 60, 59],⟨areaIndex (3,4,7),true,(65243/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[34, 8, 63, 66, 11, 58],⟨areaIndex (3,5,7),false,(462067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[34, 56, 59, 61, 21, 91, 13],⟨areaIndex (0,2,8),true,(33263/100000)⟩⟩, .regular ⟨.polynomial 22,[65, 11],⟨areaIndex (2,4,5),true,(699039/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(699039/1000000)⟩, ⟨areaIndex (0,2,8),true,(33263/100000)⟩, ⟨areaIndex (3,5,7),false,(462067/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(65243/500000)⟩, ⟨areaIndex (0,5,7),false,(72053/125000)⟩, ⟨areaIndex (0,5,8),true,(3823/31250)⟩,
   ⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (2,7,9),true,(110519/1000000)⟩, ⟨areaIndex (1,2,7),true,(117121/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(24459/200000)⟩, ⟨areaIndex (3,7,9),true,(30409/250000)⟩, ⟨areaIndex (5,7,8),true,(114797/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[6, 89, 78],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 24,[90, 84, 11],⟨areaIndex (0,3,9),true,(76909/250000)⟩⟩,
   .regular ⟨.polynomial 25,[88, 7, 60],⟨areaIndex (0,4,5),true,(19271/62500)⟩⟩, .regular ⟨.polynomial 26,[72, 69, 14],⟨areaIndex (2,5,8),true,(300797/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[73, 11, 60],⟨areaIndex (2,5,9),true,(296519/1000000)⟩⟩, .regular ⟨.polynomial 28,[20, 71, 6, 74, 42],⟨areaIndex (0,2,7),true,(104797/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[81, 1, 78, 6, 20],⟨areaIndex (2,4,9),true,(35121/250000)⟩⟩, .regular ⟨.polynomial 5,[7, 73, 36, 76, 44],⟨areaIndex (2,4,7),true,(143091/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[101, 72, 5, 83, 46],⟨areaIndex (0,3,4),true,(216127/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 71, 2, 73, 27],⟨areaIndex (2,3,4),true,(144529/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[25, 68, 7, 6, 48],⟨areaIndex (0,5,8),true,(136259/1000000)⟩⟩, .regular ⟨.polynomial 8,[12, 69, 97, 7, 58],⟨areaIndex (2,4,8),true,(76523/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(76523/500000)⟩, ⟨areaIndex (0,5,8),true,(136259/1000000)⟩, ⟨areaIndex (2,3,4),true,(144529/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(216127/1000000)⟩, ⟨areaIndex (2,4,7),true,(143091/1000000)⟩, ⟨areaIndex (2,4,9),true,(35121/250000)⟩,
   ⟨areaIndex (0,2,7),true,(104797/1000000)⟩, ⟨areaIndex (2,5,9),true,(296519/1000000)⟩, ⟨areaIndex (2,5,8),true,(300797/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(19271/62500)⟩, ⟨areaIndex (0,3,9),true,(76909/250000)⟩, ⟨areaIndex (0,1,3),true,(302991/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 10,[12, 18, 9, 20, 27, 88, 65],⟨areaIndex (1,5,7),true,(10307/62500)⟩⟩, .regular ⟨.polynomial 32,[4, 82, 16, 28, 102, 13, 27],⟨areaIndex (0,4,7),true,(4257/25000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 70, 76, 83, 86, 27, 33],⟨areaIndex (3,5,7),true,(171269/1000000)⟩⟩, .regular ⟨.polynomial 11,[5, 71, 79, 22, 15, 25, 29],⟨areaIndex (4,7,9),true,(8967/50000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 105, 47],⟨areaIndex (0,2,3),true,(157053/500000)⟩⟩, .regular ⟨.polynomial 13,[103, 6, 75],⟨areaIndex (0,4,5),true,(322259/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[26, 94, 10],⟨areaIndex (1,2,4),true,(88303/250000)⟩⟩, .regular ⟨.polynomial 16,[19],⟨areaIndex (2,4,9),false,(300961/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15],⟨areaIndex (4,5,9),false,(703481/1000000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (0,2,5),true,(322259/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[12],⟨areaIndex (2,4,5),false,(855471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[77, 54, 112, 17, 5, 23, 87],⟨areaIndex (4,5,7),true,(331187/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(331187/1000000)⟩, ⟨areaIndex (2,4,5),false,(855471/1000000)⟩, ⟨areaIndex (0,2,5),true,(322259/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(703481/1000000)⟩, ⟨areaIndex (2,4,9),false,(300961/1000000)⟩, ⟨areaIndex (1,2,4),true,(88303/250000)⟩,
   ⟨areaIndex (0,4,5),true,(322259/1000000)⟩, ⟨areaIndex (0,2,3),true,(157053/500000)⟩, ⟨areaIndex (4,7,9),true,(8967/50000)⟩,
   ⟨areaIndex (3,5,7),true,(171269/1000000)⟩, ⟨areaIndex (0,4,7),true,(4257/25000)⟩, ⟨areaIndex (1,5,7),true,(10307/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[78, 55, 113, 18, 110, 12, 87],⟨areaIndex (4,7,8),true,(99609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[79, 56, 114, 19, 14, 21, 86],⟨areaIndex (5,7,8),true,(60913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[79, 18, 12, 20, 24, 98, 88],⟨areaIndex (3,7,9),true,(127993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[75, 11, 110, 13, 124, 8, 107],⟨areaIndex (1,2,7),true,(60257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[70, 13, 15, 106, 108, 100, 23],⟨areaIndex (2,7,9),true,(112169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[43, 14, 98, 60, 126, 28, 124],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[7, 88, 26, 18, 8, 12],⟨areaIndex (0,5,8),true,(18543/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[68, 5, 97, 100, 21, 95, 94],⟨areaIndex (3,4,7),true,(67881/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[68, 90, 93, 95, 15, 125, 10],⟨areaIndex (0,2,8),true,(7061/20000)⟩⟩, .regular ⟨.polynomial 22,[99, 8],⟨areaIndex (2,4,5),true,(699459/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 123, 112],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩, .regular ⟨.polynomial 24,[124, 118, 8],⟨areaIndex (0,3,9),true,(313993/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(313993/1000000)⟩, ⟨areaIndex (0,1,3),true,(153043/500000)⟩, ⟨areaIndex (2,4,5),true,(699459/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(7061/20000)⟩, ⟨areaIndex (3,4,7),true,(67881/500000)⟩, ⟨areaIndex (0,5,8),true,(18543/125000)⟩,
   ⟨areaIndex (0,1,7),true,(60043/500000)⟩, ⟨areaIndex (2,7,9),true,(112169/1000000)⟩, ⟨areaIndex (1,2,7),true,(60257/500000)⟩,
   ⟨areaIndex (3,7,9),true,(127993/1000000)⟩, ⟨areaIndex (5,7,8),true,(60913/500000)⟩, ⟨areaIndex (4,7,8),true,(99609/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 25,[122, 5, 94],⟨areaIndex (0,4,5),true,(41793/125000)⟩⟩, .regular ⟨.polynomial 26,[106, 103, 11],⟨areaIndex (2,5,8),true,(153913/500000)⟩⟩,
   .regular ⟨.polynomial 27,[107, 9, 94],⟨areaIndex (2,5,9),true,(298169/1000000)⟩⟩, .regular ⟨.polynomial 35,[92, 53, 17, 29, 5],⟨areaIndex (0,2,3),false,(838093/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 106, 7, 109, 77],⟨areaIndex (0,2,7),true,(22783/200000)⟩⟩, .regular ⟨.polynomial 3,[31, 2, 113, 7, 55],⟨areaIndex (2,4,9),true,(149991/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 108, 30, 111, 79],⟨areaIndex (2,4,7),true,(28761/200000)⟩⟩, .regular ⟨.polynomial 29,[136, 107, 6, 33, 20],⟨areaIndex (0,3,4),true,(234119/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 106, 2, 108, 23],⟨areaIndex (2,3,4),true,(75977/500000)⟩⟩, .regular ⟨.polynomial 31,[23, 103, 8, 7, 22],⟨areaIndex (0,5,8),true,(155341/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 104, 132, 8, 93],⟨areaIndex (2,4,8),true,(79839/500000)⟩⟩, .regular ⟨.polynomial 10,[13, 17, 10, 19, 25, 123, 100],⟨areaIndex (1,5,7),true,(87881/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(87881/500000)⟩, ⟨areaIndex (2,4,8),true,(79839/500000)⟩, ⟨areaIndex (0,5,8),true,(155341/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(75977/500000)⟩, ⟨areaIndex (0,3,4),true,(234119/1000000)⟩, ⟨areaIndex (2,4,7),true,(28761/200000)⟩,
   ⟨areaIndex (2,4,9),true,(149991/1000000)⟩, ⟨areaIndex (0,2,7),true,(22783/200000)⟩, ⟨areaIndex (0,2,3),false,(838093/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(298169/1000000)⟩, ⟨areaIndex (2,5,8),true,(153913/500000)⟩, ⟨areaIndex (0,4,5),true,(41793/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 32,[4, 117, 16, 26, 137, 14, 62],⟨areaIndex (0,4,7),true,(1811/10000)⟩⟩, .regular ⟨.polynomial 33,[4, 105, 111, 118, 121, 25, 29],⟨areaIndex (3,5,7),true,(178033/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 106, 114, 21, 16, 23, 64],⟨areaIndex (4,7,9),true,(93587/500000)⟩⟩, .regular ⟨.polynomial 12,[10, 140, 82],⟨areaIndex (0,2,3),true,(40403/125000)⟩⟩,
   .regular ⟨.polynomial 13,[138, 6, 110],⟨areaIndex (0,4,5),true,(341341/1000000)⟩⟩, .regular ⟨.polynomial 15,[25, 129, 10],⟨areaIndex (1,2,4),true,(357319/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[20],⟨areaIndex (2,4,9),false,(300541/1000000)⟩⟩, .regular ⟨.polynomial 17,[16],⟨areaIndex (4,5,9),false,(701831/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (0,2,5),true,(341341/1000000)⟩⟩, .regular ⟨.polynomial 34,[12],⟨areaIndex (2,4,5),false,(424023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[18, 89, 147, 17, 5, 24, 122],⟨areaIndex (4,5,7),true,(83577/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[19, 90, 148, 18, 145, 12, 122],⟨areaIndex (4,7,8),true,(100399/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(100399/1000000)⟩, ⟨areaIndex (4,5,7),true,(83577/250000)⟩, ⟨areaIndex (2,4,5),false,(424023/500000)⟩,
   ⟨areaIndex (0,2,5),true,(341341/1000000)⟩, ⟨areaIndex (4,5,9),false,(701831/1000000)⟩, ⟨areaIndex (2,4,9),false,(300541/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(357319/1000000)⟩, ⟨areaIndex (0,4,5),true,(341341/1000000)⟩, ⟨areaIndex (0,2,3),true,(40403/125000)⟩,
   ⟨areaIndex (4,7,9),true,(93587/500000)⟩, ⟨areaIndex (3,5,7),true,(178033/1000000)⟩, ⟨areaIndex (0,4,7),true,(1811/10000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 91, 149, 19, 14, 22, 121],⟨areaIndex (5,7,8),true,(125489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[114, 18, 12, 20, 25, 133, 123],⟨areaIndex (3,7,9),true,(12921/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[110, 11, 145, 13, 159, 8, 142],⟨areaIndex (1,2,7),true,(30237/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[105, 13, 15, 141, 143, 135, 24],⟨areaIndex (2,7,9),true,(4493/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[78, 14, 133, 95, 161, 29, 159],⟨areaIndex (0,1,7),true,(24097/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[7, 123, 27, 18, 8, 12],⟨areaIndex (0,5,8),true,(161333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[103, 5, 132, 135, 21, 130, 129],⟨areaIndex (3,4,7),true,(68897/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[103, 125, 128, 130, 15, 160, 10],⟨areaIndex (0,2,8),true,(181153/500000)⟩⟩,
   .regular ⟨.polynomial 22,[134, 8],⟨areaIndex (2,4,5),true,(700249/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 158, 147],⟨areaIndex (0,1,3),true,(61297/200000)⟩⟩,
   .regular ⟨.polynomial 24,[159, 153, 8],⟨areaIndex (0,3,9),true,(31521/100000)⟩⟩, .regular ⟨.polynomial 25,[157, 5, 129],⟨areaIndex (0,4,5),true,(347333/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(347333/1000000)⟩, ⟨areaIndex (0,3,9),true,(31521/100000)⟩, ⟨areaIndex (0,1,3),true,(61297/200000)⟩,
   ⟨areaIndex (2,4,5),true,(700249/1000000)⟩, ⟨areaIndex (0,2,8),true,(181153/500000)⟩, ⟨areaIndex (3,4,7),true,(68897/500000)⟩,
   ⟨areaIndex (0,5,8),true,(161333/1000000)⟩, ⟨areaIndex (0,1,7),true,(24097/200000)⟩, ⟨areaIndex (2,7,9),true,(4493/40000)⟩,
   ⟨areaIndex (1,2,7),true,(30237/250000)⟩, ⟨areaIndex (3,7,9),true,(12921/100000)⟩, ⟨areaIndex (5,7,8),true,(125489/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 26,[141, 138, 11],⟨areaIndex (2,5,8),true,(311489/1000000)⟩⟩, .regular ⟨.polynomial 27,[142, 9, 129],⟨areaIndex (2,5,9),true,(11933/40000)⟩⟩,
   .regular ⟨.polynomial 35,[127, 88, 17, 29, 5],⟨areaIndex (0,2,3),false,(82959/100000)⟩⟩, .regular ⟨.polynomial 28,[18, 141, 7, 144, 112],⟨areaIndex (0,2,7),true,(23739/200000)⟩⟩,
   .regular ⟨.polynomial 3,[31, 2, 148, 7, 90],⟨areaIndex (2,4,9),true,(38299/250000)⟩⟩, .regular ⟨.polynomial 5,[8, 143, 30, 146, 114],⟨areaIndex (2,4,7),true,(145057/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[171, 142, 6, 33, 20],⟨areaIndex (0,3,4),true,(15089/62500)⟩⟩, .regular ⟨.polynomial 30,[10, 141, 2, 143, 23],⟨areaIndex (2,3,4),true,(15369/100000)⟩⟩,
   .regular ⟨.polynomial 31,[23, 138, 8, 7, 22],⟨areaIndex (0,5,8),true,(10313/62500)⟩⟩, .regular ⟨.polynomial 8,[13, 139, 167, 8, 128],⟨areaIndex (2,4,8),true,(162799/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[13, 17, 10, 19, 25, 158, 135],⟨areaIndex (1,5,7),true,(90083/500000)⟩⟩, .regular ⟨.polynomial 32,[4, 152, 16, 26, 172, 14, 97],⟨areaIndex (0,4,7),true,(186699/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(186699/1000000)⟩, ⟨areaIndex (1,5,7),true,(90083/500000)⟩, ⟨areaIndex (2,4,8),true,(162799/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(10313/62500)⟩, ⟨areaIndex (2,3,4),true,(15369/100000)⟩, ⟨areaIndex (0,3,4),true,(15089/62500)⟩,
   ⟨areaIndex (2,4,7),true,(145057/1000000)⟩, ⟨areaIndex (2,4,9),true,(38299/250000)⟩, ⟨areaIndex (0,2,7),true,(23739/200000)⟩,
   ⟨areaIndex (0,2,3),false,(82959/100000)⟩, ⟨areaIndex (2,5,9),true,(11933/40000)⟩, ⟨areaIndex (2,5,8),true,(311489/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 33,[4, 140, 146, 153, 156, 25, 29],⟨areaIndex (3,5,7),true,(35957/200000)⟩⟩, .regular ⟨.polynomial 11,[5, 141, 149, 21, 16, 23, 99],⟨areaIndex (4,7,9),true,(9439/50000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 175, 117],⟨areaIndex (0,2,3),true,(82001/250000)⟩⟩, .regular ⟨.polynomial 13,[173, 6, 145],⟨areaIndex (0,4,5),true,(10969/31250)⟩⟩,
   .regular ⟨.polynomial 15,[25, 164, 10],⟨areaIndex (1,2,4),true,(71801/200000)⟩⟩, .regular ⟨.polynomial 16,[20],⟨areaIndex (2,4,9),false,(299751/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[16],⟨areaIndex (4,5,9),false,(28067/40000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (0,2,5),true,(10969/31250)⟩⟩,
   .regular ⟨.polynomial 34,[12],⟨areaIndex (2,4,5),false,(84631/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[18, 124, 182, 17, 5, 24, 157],⟨areaIndex (4,5,7),true,(336319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[19, 125, 183, 18, 180, 12, 157],⟨areaIndex (4,7,8),true,(12603/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 126, 184, 19, 14, 22, 156],⟨areaIndex (5,7,8),true,(31897/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(31897/250000)⟩, ⟨areaIndex (4,7,8),true,(12603/125000)⟩, ⟨areaIndex (4,5,7),true,(336319/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(84631/100000)⟩, ⟨areaIndex (0,2,5),true,(10969/31250)⟩, ⟨areaIndex (4,5,9),false,(28067/40000)⟩,
   ⟨areaIndex (2,4,9),false,(299751/1000000)⟩, ⟨areaIndex (1,2,4),true,(71801/200000)⟩, ⟨areaIndex (0,4,5),true,(10969/31250)⟩,
   ⟨areaIndex (0,2,3),true,(82001/250000)⟩, ⟨areaIndex (4,7,9),true,(9439/50000)⟩, ⟨areaIndex (3,5,7),true,(35957/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[149, 18, 12, 20, 25, 168, 158],⟨areaIndex (3,7,9),true,(64863/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[145, 11, 180, 13, 194, 8, 177],⟨areaIndex (1,2,7),true,(121127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[140, 13, 15, 176, 178, 170, 24],⟨areaIndex (2,7,9),true,(112339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[113, 14, 168, 130, 196, 29, 194],⟨areaIndex (0,1,7),true,(15067/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[7, 158, 27, 18, 8, 12],⟨areaIndex (0,5,8),true,(83881/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[138, 5, 167, 170, 21, 165, 164],⟨areaIndex (3,4,7),true,(6921/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[138, 160, 163, 165, 15, 195, 10],⟨areaIndex (0,2,8),true,(367103/1000000)⟩⟩, .regular ⟨.polynomial 22,[169, 8],⟨areaIndex (2,4,5),true,(350337/500000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 193, 182],⟨areaIndex (0,1,3),true,(38317/125000)⟩⟩, .regular ⟨.polynomial 24,[194, 188, 8],⟨areaIndex (0,3,9),true,(157863/500000)⟩⟩,
   .regular ⟨.polynomial 25,[192, 5, 164],⟨areaIndex (0,4,5),true,(176881/500000)⟩⟩, .regular ⟨.polynomial 26,[176, 173, 11],⟨areaIndex (2,5,8),true,(78397/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(78397/250000)⟩, ⟨areaIndex (0,4,5),true,(176881/500000)⟩, ⟨areaIndex (0,3,9),true,(157863/500000)⟩,
   ⟨areaIndex (0,1,3),true,(38317/125000)⟩, ⟨areaIndex (2,4,5),true,(350337/500000)⟩, ⟨areaIndex (0,2,8),true,(367103/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(6921/50000)⟩, ⟨areaIndex (0,5,8),true,(83881/500000)⟩, ⟨areaIndex (0,1,7),true,(15067/125000)⟩,
   ⟨areaIndex (2,7,9),true,(112339/1000000)⟩, ⟨areaIndex (1,2,7),true,(121127/1000000)⟩, ⟨areaIndex (3,7,9),true,(64863/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 27,[177, 9, 164],⟨areaIndex (2,5,9),true,(298339/1000000)⟩⟩, .regular ⟨.polynomial 35,[162, 123, 17, 29, 5],⟨areaIndex (0,2,3),false,(20653/25000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 176, 7, 179, 147],⟨areaIndex (0,2,7),true,(24227/200000)⟩⟩, .regular ⟨.polynomial 3,[31, 2, 183, 7, 125],⟨areaIndex (2,4,9),true,(38493/250000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 178, 30, 181, 149],⟨areaIndex (2,4,7),true,(18207/125000)⟩⟩, .regular ⟨.polynomial 29,[206, 177, 6, 33, 20],⟨areaIndex (0,3,4),true,(243799/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 176, 2, 178, 23],⟨areaIndex (2,3,4),true,(154089/1000000)⟩⟩, .regular ⟨.polynomial 31,[23, 173, 8, 7, 22],⟨areaIndex (0,5,8),true,(169653/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 174, 202, 8, 163],⟨areaIndex (2,4,8),true,(32893/200000)⟩⟩, .regular ⟨.polynomial 10,[13, 17, 10, 19, 25, 193, 170],⟨areaIndex (1,5,7),true,(182247/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 187, 16, 26, 207, 14, 132],⟨areaIndex (0,4,7),true,(47303/250000)⟩⟩, .regular ⟨.polynomial 33,[4, 175, 181, 188, 191, 25, 29],⟨areaIndex (3,5,7),true,(90503/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(90503/500000)⟩, ⟨areaIndex (0,4,7),true,(47303/250000)⟩, ⟨areaIndex (1,5,7),true,(182247/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(32893/200000)⟩, ⟨areaIndex (0,5,8),true,(169653/1000000)⟩, ⟨areaIndex (2,3,4),true,(154089/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(243799/1000000)⟩, ⟨areaIndex (2,4,7),true,(18207/125000)⟩, ⟨areaIndex (2,4,9),true,(38493/250000)⟩,
   ⟨areaIndex (0,2,7),true,(24227/200000)⟩, ⟨areaIndex (0,2,3),false,(20653/25000)⟩, ⟨areaIndex (2,5,9),true,(298339/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 11,[5, 176, 184, 21, 16, 23, 134],⟨areaIndex (4,7,9),true,(37883/200000)⟩⟩, .regular ⟨.polynomial 12,[10, 210, 152],⟨areaIndex (0,2,3),true,(82611/250000)⟩⟩,
   .regular ⟨.polynomial 13,[208, 6, 180],⟨areaIndex (0,4,5),true,(355653/1000000)⟩⟩, .regular ⟨.polynomial 15,[25, 199, 10],⟨areaIndex (1,2,4),true,(359783/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[20],⟨areaIndex (2,4,9),false,(149663/500000)⟩⟩, .regular ⟨.polynomial 17,[16],⟨areaIndex (4,5,9),false,(701661/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (0,2,5),true,(355653/1000000)⟩⟩, .regular ⟨.polynomial 34,[12],⟨areaIndex (2,4,5),false,(845911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[18, 159, 217, 17, 5, 24, 192],⟨areaIndex (4,5,7),true,(337261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[19, 160, 218, 18, 215, 12, 192],⟨areaIndex (4,7,8),true,(20209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[20, 161, 219, 19, 14, 22, 191],⟨areaIndex (5,7,8),true,(8039/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[184, 18, 12, 20, 25, 203, 193],⟨areaIndex (3,7,9),true,(129963/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(129963/1000000)⟩, ⟨areaIndex (5,7,8),true,(8039/62500)⟩, ⟨areaIndex (4,7,8),true,(20209/200000)⟩,
   ⟨areaIndex (4,5,7),true,(337261/1000000)⟩, ⟨areaIndex (2,4,5),false,(845911/1000000)⟩, ⟨areaIndex (0,2,5),true,(355653/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(701661/1000000)⟩, ⟨areaIndex (2,4,9),false,(149663/500000)⟩, ⟨areaIndex (1,2,4),true,(359783/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(355653/1000000)⟩, ⟨areaIndex (0,2,3),true,(82611/250000)⟩, ⟨areaIndex (4,7,9),true,(37883/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[180, 11, 215, 13, 229, 8, 212],⟨areaIndex (1,2,7),true,(121209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[175, 13, 15, 211, 213, 205, 24],⟨areaIndex (2,7,9),true,(112341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[148, 14, 203, 165, 231, 29, 229],⟨areaIndex (0,1,7),true,(120543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[7, 193, 27, 18, 8, 12],⟨areaIndex (0,5,8),true,(2671/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[173, 5, 202, 205, 21, 200, 199],⟨areaIndex (3,4,7),true,(138627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[173, 195, 198, 200, 15, 230, 10],⟨areaIndex (0,2,8),true,(73901/200000)⟩⟩,
   .regular ⟨.polynomial 22,[204, 8],⟨areaIndex (2,4,5),true,(140179/200000)⟩⟩, .regular ⟨.polynomial 23,[4, 228, 217],⟨areaIndex (0,1,3),true,(306543/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[229, 223, 8],⟨areaIndex (0,3,9),true,(315963/1000000)⟩⟩, .regular ⟨.polynomial 25,[227, 5, 199],⟨areaIndex (0,4,5),true,(22309/62500)⟩⟩,
   .regular ⟨.polynomial 26,[211, 208, 11],⟨areaIndex (2,5,8),true,(4916/15625)⟩⟩, .regular ⟨.polynomial 27,[212, 9, 199],⟨areaIndex (2,5,9),true,(298341/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(298341/1000000)⟩, ⟨areaIndex (2,5,8),true,(4916/15625)⟩, ⟨areaIndex (0,4,5),true,(22309/62500)⟩,
   ⟨areaIndex (0,3,9),true,(315963/1000000)⟩, ⟨areaIndex (0,1,3),true,(306543/1000000)⟩, ⟨areaIndex (2,4,5),true,(140179/200000)⟩,
   ⟨areaIndex (0,2,8),true,(73901/200000)⟩, ⟨areaIndex (3,4,7),true,(138627/1000000)⟩, ⟨areaIndex (0,5,8),true,(2671/15625)⟩,
   ⟨areaIndex (0,1,7),true,(120543/1000000)⟩, ⟨areaIndex (2,7,9),true,(112341/1000000)⟩, ⟨areaIndex (1,2,7),true,(121209/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 35,[197, 158, 17, 29, 5],⟨areaIndex (0,2,3),false,(824639/1000000)⟩⟩, .regular ⟨.polynomial 28,[18, 211, 7, 214, 182],⟨areaIndex (0,2,7),true,(30581/250000)⟩⟩,
   .regular ⟨.polynomial 3,[31, 2, 218, 7, 160],⟨areaIndex (2,4,9),true,(77083/500000)⟩⟩, .regular ⟨.polynomial 5,[8, 213, 30, 216, 184],⟨areaIndex (2,4,7),true,(72987/500000)⟩⟩,
   .regular ⟨.polynomial 29,[241, 212, 6, 33, 20],⟨areaIndex (0,3,4),true,(244661/1000000)⟩⟩, .regular ⟨.polynomial 30,[10, 211, 2, 213, 23],⟨areaIndex (2,3,4),true,(154199/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[23, 208, 8, 7, 22],⟨areaIndex (0,5,8),true,(8593/50000)⟩⟩, .regular ⟨.polynomial 8,[13, 209, 237, 8, 198],⟨areaIndex (2,4,8),true,(10331/62500)⟩⟩,
   .regular ⟨.polynomial 32,[3, 221, 15, 25, 241, 13, 166],⟨areaIndex (0,4,7),true,(95173/500000)⟩⟩, .regular ⟨.polynomial 33,[3, 209, 215, 222, 225, 24, 28],⟨areaIndex (3,5,7),true,(18159/100000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 210, 218, 20, 15, 22, 168],⟨areaIndex (4,7,9),true,(1897/10000)⟩⟩, .regular ⟨.polynomial 12,[9, 244, 186],⟨areaIndex (0,2,3),true,(331633/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(331633/1000000)⟩, ⟨areaIndex (4,7,9),true,(1897/10000)⟩, ⟨areaIndex (3,5,7),true,(18159/100000)⟩,
   ⟨areaIndex (0,4,7),true,(95173/500000)⟩, ⟨areaIndex (2,4,8),true,(10331/62500)⟩, ⟨areaIndex (0,5,8),true,(8593/50000)⟩,
   ⟨areaIndex (2,3,4),true,(154199/1000000)⟩, ⟨areaIndex (0,3,4),true,(244661/1000000)⟩, ⟨areaIndex (2,4,7),true,(72987/500000)⟩,
   ⟨areaIndex (2,4,9),true,(77083/500000)⟩, ⟨areaIndex (0,2,7),true,(30581/250000)⟩, ⟨areaIndex (0,2,3),false,(824639/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 13,[242, 5, 214],⟨areaIndex (0,4,5),true,(17893/50000)⟩⟩, .regular ⟨.polynomial 15,[24, 233, 9],⟨areaIndex (1,2,4),true,(360183/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14],⟨areaIndex (4,5,9),false,(701659/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (0,2,5),true,(17893/50000)⟩⟩,
   .regular ⟨.polynomial 34,[10],⟨areaIndex (2,4,5),false,(845801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[16, 192, 250, 15, 247, 9, 224],⟨areaIndex (4,7,8),true,(101153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[17, 193, 251, 16, 11, 19, 223],⟨areaIndex (5,7,8),true,(32279/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[216, 15, 10, 17, 22, 235, 225],⟨areaIndex (3,7,9),true,(130083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[212, 9, 247, 11, 261, 6, 244],⟨areaIndex (1,2,7),true,(121251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[179, 11, 234, 196, 262, 25, 260],⟨areaIndex (0,1,7),true,(3767/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[5, 224, 23, 14, 6, 9],⟨areaIndex (0,5,8),true,(86233/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[204, 4, 233, 236, 17, 231, 230],⟨areaIndex (3,4,7),true,(34677/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(34677/250000)⟩, ⟨areaIndex (0,5,8),true,(86233/500000)⟩, ⟨areaIndex (0,1,7),true,(3767/31250)⟩,
   ⟨areaIndex (1,2,7),true,(121251/1000000)⟩, ⟨areaIndex (3,7,9),true,(130083/1000000)⟩, ⟨areaIndex (5,7,8),true,(32279/250000)⟩,
   ⟨areaIndex (4,7,8),true,(101153/1000000)⟩, ⟨areaIndex (2,4,5),false,(845801/1000000)⟩, ⟨areaIndex (0,2,5),true,(17893/50000)⟩,
   ⟨areaIndex (4,5,9),false,(701659/1000000)⟩, ⟨areaIndex (1,2,4),true,(360183/1000000)⟩, ⟨areaIndex (0,4,5),true,(17893/50000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[204, 226, 229, 231, 12, 261, 8],⟨areaIndex (0,2,8),true,(185333/500000)⟩⟩, .support 36 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [29, 212] ⟨areaIndex (0,1,4),true,(11787/62500)⟩,
   .regular ⟨.polynomial 22,[236, 8],⟨areaIndex (2,4,5),true,(701003/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 260, 249],⟨areaIndex (0,1,3),true,(19159/62500)⟩⟩,
   .regular ⟨.polynomial 24,[261, 255, 8],⟨areaIndex (0,3,9),true,(316083/1000000)⟩⟩, .regular ⟨.polynomial 25,[259, 6, 231],⟨areaIndex (0,4,5),true,(179233/500000)⟩⟩,
   .regular ⟨.polynomial 26,[243, 240, 11],⟨areaIndex (2,5,8),true,(78779/250000)⟩⟩, .regular ⟨.polynomial 35,[228, 189, 15, 25, 4],⟨areaIndex (0,2,3),false,(82397/100000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 242, 7, 245, 213],⟨areaIndex (0,2,7),true,(30723/250000)⟩⟩, .regular ⟨.polynomial 3,[27, 33, 249, 6, 191],⟨areaIndex (2,4,9),true,(77113/500000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 244, 26, 247, 215],⟨areaIndex (2,4,7),true,(36533/250000)⟩⟩, .regular ⟨.polynomial 29,[272, 243, 5, 29, 18],⟨areaIndex (0,3,4),true,(30627/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(30627/125000)⟩, ⟨areaIndex (2,4,7),true,(36533/250000)⟩, ⟨areaIndex (2,4,9),true,(77113/500000)⟩,
   ⟨areaIndex (0,2,7),true,(30723/250000)⟩, ⟨areaIndex (0,2,3),false,(82397/100000)⟩, ⟨areaIndex (2,5,8),true,(78779/250000)⟩,
   ⟨areaIndex (0,4,5),true,(179233/500000)⟩, ⟨areaIndex (0,3,9),true,(316083/1000000)⟩, ⟨areaIndex (0,1,3),true,(19159/62500)⟩,
   ⟨areaIndex (2,4,5),true,(701003/1000000)⟩, ⟨areaIndex (0,1,4),true,(11787/62500)⟩, ⟨areaIndex (0,2,8),true,(185333/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 30,[9, 242, 2, 244, 21],⟨areaIndex (2,3,4),true,(154237/1000000)⟩⟩, .regular ⟨.polynomial 31,[21, 239, 7, 6, 20],⟨areaIndex (0,5,8),true,(1729/10000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 240, 268, 7, 229],⟨areaIndex (2,4,8),true,(33139/200000)⟩⟩, .regular ⟨.polynomial 32,[3, 252, 15, 23, 272, 12, 197],⟨areaIndex (0,4,7),true,(19087/100000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 240, 248, 50, 13, 20, 198],⟨areaIndex (4,7,9),true,(189841/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 274, 216],⟨areaIndex (0,2,3),true,(332201/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[272, 4, 244],⟨areaIndex (0,4,5),true,(3589/10000)⟩⟩, .regular ⟨.polynomial 15,[22, 263, 8],⟨areaIndex (1,2,4),true,(360383/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[16],⟨areaIndex (0,3,4),false,(43341/62500)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (0,2,5),true,(3589/10000)⟩⟩,
   .regular ⟨.polynomial 34,[9],⟨areaIndex (2,4,5),false,(845763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[15, 222, 280, 14, 277, 8, 254],⟨areaIndex (4,7,8),true,(25301/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(25301/250000)⟩, ⟨areaIndex (2,4,5),false,(845763/1000000)⟩, ⟨areaIndex (0,2,5),true,(3589/10000)⟩,
   ⟨areaIndex (0,3,4),false,(43341/62500)⟩, ⟨areaIndex (1,2,4),true,(360383/1000000)⟩, ⟨areaIndex (0,4,5),true,(3589/10000)⟩,
   ⟨areaIndex (0,2,3),true,(332201/1000000)⟩, ⟨areaIndex (4,7,9),true,(189841/1000000)⟩, ⟨areaIndex (0,4,7),true,(19087/100000)⟩,
   ⟨areaIndex (2,4,8),true,(33139/200000)⟩, ⟨areaIndex (0,5,8),true,(1729/10000)⟩, ⟨areaIndex (2,3,4),true,(154237/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[16, 223, 281, 15, 10, 17, 253],⟨areaIndex (5,7,8),true,(32337/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[246, 14, 9, 16, 20, 265, 255],⟨areaIndex (3,7,9),true,(4067/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[242, 9, 277, 10, 291, 6, 274],⟨areaIndex (1,2,7),true,(15159/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[4, 253, 20, 12, 5, 8],⟨areaIndex (0,5,8),true,(2706/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[233, 3, 262, 265, 15, 260, 259],⟨areaIndex (3,4,7),true,(69371/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[233, 255, 258, 260, 25, 27, 292],⟨areaIndex (0,1,8),true,(71717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[234, 256, 259, 261, 12, 291, 8],⟨areaIndex (0,2,8),true,(185609/500000)⟩⟩, .regular ⟨.polynomial 22,[265, 7],⟨areaIndex (2,4,5),true,(350527/500000)⟩⟩,
   .regular ⟨.polynomial 24,[289, 283, 6],⟨areaIndex (0,3,9),true,(19759/62500)⟩⟩, .regular ⟨.polynomial 25,[287, 5, 259],⟨areaIndex (0,4,5),true,(22449/62500)⟩⟩,
   .regular ⟨.polynomial 26,[271, 268, 9],⟨areaIndex (2,5,8),true,(78837/250000)⟩⟩, .regular ⟨.polynomial 35,[256, 217, 13, 22, 3],⟨areaIndex (0,2,3),false,(411831/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(411831/500000)⟩, ⟨areaIndex (2,5,8),true,(78837/250000)⟩, ⟨areaIndex (0,4,5),true,(22449/62500)⟩,
   ⟨areaIndex (0,3,9),true,(19759/62500)⟩, ⟨areaIndex (2,4,5),true,(350527/500000)⟩, ⟨areaIndex (0,2,8),true,(185609/500000)⟩,
   ⟨areaIndex (0,1,8),true,(71717/500000)⟩, ⟨areaIndex (3,4,7),true,(69371/500000)⟩, ⟨areaIndex (0,5,8),true,(2706/15625)⟩,
   ⟨areaIndex (1,2,7),true,(15159/125000)⟩, ⟨areaIndex (3,7,9),true,(4067/31250)⟩, ⟨areaIndex (5,7,8),true,(32337/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 28,[14, 270, 5, 273, 241],⟨areaIndex (0,2,7),true,(3079/25000)⟩⟩, .regular ⟨.polynomial 3,[24, 61, 277, 5, 219],⟨areaIndex (2,4,9),true,(19281/125000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 272, 23, 275, 243],⟨areaIndex (2,4,7),true,(4569/31250)⟩⟩, .regular ⟨.polynomial 29,[300, 271, 5, 26, 16],⟨areaIndex (0,3,4),true,(122587/500000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 270, 2, 272, 49],⟨areaIndex (2,3,4),true,(154253/1000000)⟩⟩, .regular ⟨.polynomial 31,[19, 267, 7, 6, 18],⟨areaIndex (0,5,8),true,(43347/250000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 268, 296, 7, 257],⟨areaIndex (2,4,8),true,(33177/200000)⟩⟩, .regular ⟨.polynomial 32,[3, 280, 14, 21, 300, 11, 225],⟨areaIndex (0,4,7),true,(95557/500000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 268, 276, 78, 12, 18, 226],⟨areaIndex (4,7,9),true,(23739/125000)⟩⟩, .regular ⟨.polynomial 12,[8, 302, 244],⟨areaIndex (0,2,3),true,(332469/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[300, 4, 272],⟨areaIndex (0,4,5),true,(89847/250000)⟩⟩, .regular ⟨.polynomial 15,[20, 291, 8],⟨areaIndex (1,2,4),true,(2253/6250)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(2253/6250)⟩, ⟨areaIndex (0,4,5),true,(89847/250000)⟩, ⟨areaIndex (0,2,3),true,(332469/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(23739/125000)⟩, ⟨areaIndex (0,4,7),true,(95557/500000)⟩, ⟨areaIndex (2,4,8),true,(33177/200000)⟩,
   ⟨areaIndex (0,5,8),true,(43347/250000)⟩, ⟨areaIndex (2,3,4),true,(154253/1000000)⟩, ⟨areaIndex (0,3,4),true,(122587/500000)⟩,
   ⟨areaIndex (2,4,7),true,(4569/31250)⟩, ⟨areaIndex (2,4,9),true,(19281/125000)⟩, ⟨areaIndex (0,2,7),true,(3079/25000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 20,[1],⟨areaIndex (0,2,5),true,(89847/250000)⟩⟩, .regular ⟨.polynomial 34,[8],⟨areaIndex (2,4,5),false,(845747/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[18],⟨areaIndex (2,3,4),false,(149473/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[15, 250, 308, 14, 4, 19, 283],⟨areaIndex (4,5,7),true,(67601/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[16, 251, 309, 15, 306, 9, 283],⟨areaIndex (4,7,8),true,(101229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[17, 252, 310, 16, 11, 18, 282],⟨areaIndex (5,7,8),true,(8091/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[275, 15, 10, 17, 21, 294, 284],⟨areaIndex (3,7,9),true,(130173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[271, 10, 306, 11, 320, 7, 303],⟨areaIndex (1,2,7),true,(60641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[6, 282, 21, 13, 7, 9],⟨areaIndex (0,5,8),true,(173521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[262, 3, 291, 294, 16, 289, 288],⟨areaIndex (3,4,7),true,(69379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[262, 284, 287, 289, 12, 319, 9],⟨areaIndex (0,2,8),true,(371479/1000000)⟩⟩, .regular ⟨.polynomial 22,[293, 6],⟨areaIndex (2,4,5),true,(701079/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(701079/1000000)⟩, ⟨areaIndex (0,2,8),true,(371479/1000000)⟩, ⟨areaIndex (3,4,7),true,(69379/500000)⟩,
   ⟨areaIndex (0,5,8),true,(173521/1000000)⟩, ⟨areaIndex (1,2,7),true,(60641/500000)⟩, ⟨areaIndex (3,7,9),true,(130173/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(8091/62500)⟩, ⟨areaIndex (4,7,8),true,(101229/1000000)⟩, ⟨areaIndex (4,5,7),true,(67601/200000)⟩,
   ⟨areaIndex (2,3,4),false,(149473/500000)⟩, ⟨areaIndex (2,4,5),false,(845747/1000000)⟩, ⟨areaIndex (0,2,5),true,(89847/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 24,[317, 311, 5],⟨areaIndex (0,3,9),true,(316173/1000000)⟩⟩, .regular ⟨.polynomial 25,[315, 4, 287],⟨areaIndex (0,4,5),true,(359521/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[299, 296, 8],⟨areaIndex (2,5,8),true,(4929/15625)⟩⟩, .regular ⟨.polynomial 35,[284, 245, 14, 22, 3],⟨areaIndex (0,2,3),false,(823517/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 298, 5, 301, 269],⟨areaIndex (0,2,7),true,(123287/1000000)⟩⟩, .regular ⟨.polynomial 3,[24, 89, 305, 5, 247],⟨areaIndex (2,4,9),true,(77129/500000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 300, 23, 303, 271],⟨areaIndex (2,4,7),true,(36561/250000)⟩⟩, .regular ⟨.polynomial 29,[328, 299, 5, 26, 17],⟨areaIndex (0,3,4),true,(245247/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 298, 2, 300, 77],⟨areaIndex (2,3,4),true,(7713/50000)⟩⟩, .regular ⟨.polynomial 38,[20, 17, 7, 306, 19],⟨areaIndex (0,5,7),true,(183163/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 296, 8, 7, 20],⟨areaIndex (0,5,8),true,(173617/1000000)⟩⟩, .regular ⟨.polynomial 8,[12, 297, 325, 8, 286],⟨areaIndex (2,4,8),true,(82987/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(82987/500000)⟩, ⟨areaIndex (0,5,8),true,(173617/1000000)⟩, ⟨areaIndex (0,5,7),true,(183163/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(7713/50000)⟩, ⟨areaIndex (0,3,4),true,(245247/1000000)⟩, ⟨areaIndex (2,4,7),true,(36561/250000)⟩,
   ⟨areaIndex (2,4,9),true,(77129/500000)⟩, ⟨areaIndex (0,2,7),true,(123287/1000000)⟩, ⟨areaIndex (0,2,3),false,(823517/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(4929/15625)⟩, ⟨areaIndex (0,4,5),true,(359521/1000000)⟩, ⟨areaIndex (0,3,9),true,(316173/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 32,[4, 309, 14, 23, 329, 12, 254],⟨areaIndex (0,4,7),true,(191229/1000000)⟩⟩, .regular ⟨.polynomial 39,[303, 10, 7, 302, 313, 299, 22],⟨areaIndex (5,8,9),true,(10941/62500)⟩⟩,
   .regular ⟨.polynomial 11,[5, 298, 306, 108, 14, 19, 256],⟨areaIndex (4,7,9),true,(37989/200000)⟩⟩, .regular ⟨.polynomial 12,[10, 332, 274],⟨areaIndex (0,2,3),true,(83149/250000)⟩⟩,
   .regular ⟨.polynomial 13,[330, 5, 302],⟨areaIndex (0,4,5),true,(359617/1000000)⟩⟩, .regular ⟨.polynomial 14,[4, 328, 2],⟨areaIndex (0,4,9),true,(237087/500000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 329, 302],⟨areaIndex (0,5,9),true,(369163/1000000)⟩⟩, .regular ⟨.polynomial 15,[23, 323, 12],⟨areaIndex (1,2,4),true,(180263/500000)⟩⟩,
   .regular ⟨.polynomial 16,[20],⟨areaIndex (2,4,9),false,(298921/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (0,2,5),true,(359617/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[13],⟨areaIndex (2,4,5),false,(42287/50000)⟩⟩, .regular ⟨.polynomial 34,[23],⟨areaIndex (2,3,4),false,(298921/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(298921/1000000)⟩, ⟨areaIndex (2,4,5),false,(42287/50000)⟩, ⟨areaIndex (0,2,5),true,(359617/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(298921/1000000)⟩, ⟨areaIndex (1,2,4),true,(180263/500000)⟩, ⟨areaIndex (0,5,9),true,(369163/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(237087/500000)⟩, ⟨areaIndex (0,4,5),true,(359617/1000000)⟩, ⟨areaIndex (0,2,3),true,(83149/250000)⟩,
   ⟨areaIndex (4,7,9),true,(37989/200000)⟩, ⟨areaIndex (5,8,9),true,(10941/62500)⟩, ⟨areaIndex (0,4,7),true,(191229/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[20, 283, 341, 19, 338, 12, 315],⟨areaIndex (4,7,8),true,(2531/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[21, 284, 342, 20, 14, 22, 314],⟨areaIndex (5,7,8),true,(129507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[307, 19, 13, 21, 25, 326, 316],⟨areaIndex (3,7,9),true,(130187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[303, 12, 338, 14, 352, 7, 335],⟨areaIndex (1,2,7),true,(121287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[301, 21, 332, 0, 58, 29, 342],⟨areaIndex (0,7,8),true,(27221/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[6, 315, 26, 17, 7, 12],⟨areaIndex (0,5,8),true,(173679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, false⟩,[7, 316, 27, 18, 332, 294],⟨areaIndex (3,5,8),false,(21763/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[296, 5, 325, 328, 31, 19],⟨areaIndex (2,4,7),true,(146259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[297, 6, 326, 329, 23, 324, 323],⟨areaIndex (3,4,7),true,(27753/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[297, 319, 322, 324, 17, 354, 11],⟨areaIndex (0,2,8),true,(185801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[298, 320, 323, 325, 33, 16, 15],⟨areaIndex (0,8,9),true,(70119/200000)⟩⟩, .regular ⟨.polynomial 22,[329, 10],⟨areaIndex (2,4,5),true,(70109/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(70109/100000)⟩, ⟨areaIndex (0,8,9),true,(70119/200000)⟩, ⟨areaIndex (0,2,8),true,(185801/500000)⟩,
   ⟨areaIndex (3,4,7),true,(27753/200000)⟩, ⟨areaIndex (2,4,7),true,(146259/1000000)⟩, ⟨areaIndex (3,5,8),false,(21763/62500)⟩,
   ⟨areaIndex (0,5,8),true,(173679/1000000)⟩, ⟨areaIndex (0,7,8),true,(27221/200000)⟩, ⟨areaIndex (1,2,7),true,(121287/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(130187/1000000)⟩, ⟨areaIndex (5,7,8),true,(129507/1000000)⟩, ⟨areaIndex (4,7,8),true,(2531/25000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 41,[315, 7, 330],⟨areaIndex (0,2,7),false,(502541/1000000)⟩⟩, .regular ⟨.polynomial 24,[354, 348, 10],⟨areaIndex (0,3,9),true,(316187/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[352, 8, 324],⟨areaIndex (0,4,5),true,(359679/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 343, 7],⟨areaIndex (1,2,4),true,(180273/500000)⟩⟩,
   .regular ⟨.polynomial 43,[346, 344, 7],⟨areaIndex (1,3,4),true,(64953/200000)⟩⟩, .regular ⟨.polynomial 26,[338, 335, 15],⟨areaIndex (2,5,8),true,(315507/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[367, 6, 20, 2, 323],⟨areaIndex (1,2,5),true,(27753/125000)⟩⟩, .regular ⟨.polynomial 35,[324, 285, 21, 34, 7],⟨areaIndex (0,2,3),false,(823451/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[22, 338, 10, 341, 309],⟨areaIndex (0,2,7),true,(61673/500000)⟩⟩, .regular ⟨.polynomial 44,[5, 345, 353, 36, 24],⟨areaIndex (1,2,3),true,(32033/200000)⟩⟩,
   .regular ⟨.polynomial 3,[37, 130, 346, 10, 288],⟨areaIndex (2,4,9),true,(77131/500000)⟩⟩, .regular ⟨.polynomial 5,[11, 341, 35, 344, 312],⟨areaIndex (2,4,7),true,(146261/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(146261/1000000)⟩, ⟨areaIndex (2,4,9),true,(77131/500000)⟩, ⟨areaIndex (1,2,3),true,(32033/200000)⟩,
   ⟨areaIndex (0,2,7),true,(61673/500000)⟩, ⟨areaIndex (0,2,3),false,(823451/1000000)⟩, ⟨areaIndex (1,2,5),true,(27753/125000)⟩,
   ⟨areaIndex (2,5,8),true,(315507/1000000)⟩, ⟨areaIndex (1,3,4),true,(64953/200000)⟩, ⟨areaIndex (1,2,4),true,(180273/500000)⟩,
   ⟨areaIndex (0,4,5),true,(359679/1000000)⟩, ⟨areaIndex (0,3,9),true,(316187/1000000)⟩, ⟨areaIndex (0,2,7),false,(502541/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 45,[350, 338, 348, 340, 24],⟨areaIndex (3,5,9),true,(220571/1000000)⟩⟩, .regular ⟨.polynomial 29,[370, 341, 10, 40, 26],⟨areaIndex (0,3,4),true,(245281/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 340, 3, 342, 119],⟨areaIndex (2,3,4),true,(154263/1000000)⟩⟩, .regular ⟨.polynomial 46,[29, 343, 12, 353, 28],⟨areaIndex (0,3,5),true,(18843/62500)⟩⟩,
   .regular ⟨.polynomial 31,[30, 338, 13, 10, 29],⟨areaIndex (0,5,8),true,(43431/250000)⟩⟩, .regular ⟨.polynomial 47,[10, 339, 358, 11, 30],⟨areaIndex (1,5,8),true,(150689/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 340, 368, 12, 329],⟨areaIndex (2,4,8),true,(2594/15625)⟩⟩, .regular ⟨.polynomial 48,[369, 41, 20, 341, 330],⟨areaIndex (4,8,9),true,(25401/200000)⟩⟩,
   .regular ⟨.polynomial 10,[20, 118, 17, 28, 34, 360, 337],⟨areaIndex (1,5,7),true,(36821/200000)⟩⟩, .regular ⟨.polynomial 32,[7, 354, 24, 35, 374, 21, 299],⟨areaIndex (0,4,7),true,(95641/500000)⟩⟩,
   .regular ⟨.polynomial 49,[379, 347, 19, 359, 36, 349, 35],⟨areaIndex (0,3,8),true,(26227/125000)⟩⟩, .regular ⟨.polynomial 39,[349, 17, 12, 348, 359, 345, 35],⟨areaIndex (5,8,9),true,(10943/62500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(10943/62500)⟩, ⟨areaIndex (0,3,8),true,(26227/125000)⟩, ⟨areaIndex (0,4,7),true,(95641/500000)⟩,
   ⟨areaIndex (1,5,7),true,(36821/200000)⟩, ⟨areaIndex (4,8,9),true,(25401/200000)⟩, ⟨areaIndex (2,4,8),true,(2594/15625)⟩,
   ⟨areaIndex (1,5,8),true,(150689/1000000)⟩, ⟨areaIndex (0,5,8),true,(43431/250000)⟩, ⟨areaIndex (0,3,5),true,(18843/62500)⟩,
   ⟨areaIndex (2,3,4),true,(154263/1000000)⟩, ⟨areaIndex (0,3,4),true,(245281/1000000)⟩, ⟨areaIndex (3,5,9),true,(220571/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 11,[9, 344, 352, 154, 24, 33, 302],⟨areaIndex (4,7,9),true,(189961/1000000)⟩⟩, .regular ⟨.polynomial 12,[16, 378, 320],⟨areaIndex (0,2,3),true,(66531/200000)⟩⟩,
   .regular ⟨.polynomial 13,[376, 9, 348],⟨areaIndex (0,4,5),true,(89931/250000)⟩⟩, .regular ⟨.polynomial 15,[35, 367, 15],⟨areaIndex (1,2,4),true,(90137/250000)⟩⟩,
   .regular ⟨.polynomial 50,[350, 8, 4],⟨areaIndex (4,5,9),true,(395093/1000000)⟩⟩, .regular ⟨.polynomial 16,[29],⟨areaIndex (2,4,9),false,(29891/100000)⟩⟩,
   .regular ⟨.polynomial 17,[1],⟨areaIndex (2,5,9),false,(604907/1000000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (0,2,5),true,(89931/250000)⟩⟩,
   .regular ⟨.polynomial 34,[17],⟨areaIndex (2,4,5),false,(845737/1000000)⟩⟩, .regular ⟨.polynomial 34,[33],⟨areaIndex (2,3,4),false,(29891/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[26, 329, 387, 25, 7, 34, 362],⟨areaIndex (4,5,7),true,(42259/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[27, 330, 388, 26, 18, 29, 360],⟨areaIndex (5,7,8),true,(129531/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(129531/1000000)⟩, ⟨areaIndex (4,5,7),true,(42259/125000)⟩, ⟨areaIndex (2,3,4),false,(29891/100000)⟩,
   ⟨areaIndex (2,4,5),false,(845737/1000000)⟩, ⟨areaIndex (0,2,5),true,(89931/250000)⟩, ⟨areaIndex (2,5,9),false,(604907/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(29891/100000)⟩, ⟨areaIndex (4,5,9),true,(395093/1000000)⟩, ⟨areaIndex (1,2,4),true,(90137/250000)⟩,
   ⟨areaIndex (0,4,5),true,(89931/250000)⟩, ⟨areaIndex (0,2,3),true,(66531/200000)⟩, ⟨areaIndex (4,7,9),true,(189961/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[353, 24, 14, 27, 34, 372, 362],⟨areaIndex (3,7,9),true,(65097/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[350, 359, 20, 387, 129, 32, 380],⟨areaIndex (1,3,8),true,(82619/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[351, 360, 21, 388, 36, 364, 25],⟨areaIndex (3,8,9),true,(67629/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[351, 14, 386, 17, 400, 11, 383],⟨areaIndex (1,2,7),true,(12129/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,5,8, false⟩,[347, 43, 380, 382, 344, 45, 362],⟨areaIndex (5,7,8),false,(34833/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, true⟩,[8, 6, 374, 29, 9, 14],⟨areaIndex (0,5,7),true,(183351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,9, true⟩,[9, 7, 375, 30, 396, 354, 352],⟨areaIndex (0,7,9),false,(490773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, true⟩,[10, 8, 376, 31, 352, 351],⟨areaIndex (1,2,7),false,(115839/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, true⟩,[11, 9, 377, 32, 10, 322],⟨areaIndex (2,3,7),false,(48297/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, true⟩,[12, 10, 378, 33, 15, 14],⟨areaIndex (2,7,9),false,(20591/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 11, 379, 34, 12, 346],⟨areaIndex (3,4,7),false,(6234/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[14, 369, 41, 28, 15, 20],⟨areaIndex (0,5,8),true,(173753/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(173753/1000000)⟩, ⟨areaIndex (3,4,7),false,(6234/15625)⟩, ⟨areaIndex (2,7,9),false,(20591/62500)⟩,
   ⟨areaIndex (2,3,7),false,(48297/125000)⟩, ⟨areaIndex (1,2,7),false,(115839/250000)⟩, ⟨areaIndex (0,7,9),false,(490773/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(183351/1000000)⟩, ⟨areaIndex (5,7,8),false,(34833/100000)⟩, ⟨areaIndex (1,2,7),true,(12129/100000)⟩,
   ⟨areaIndex (3,8,9),true,(67629/500000)⟩, ⟨areaIndex (1,3,8),true,(82619/250000)⟩, ⟨areaIndex (3,7,9),true,(65097/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,1,3, true⟩,[15, 370, 42, 29, 38, 355, 354],⟨areaIndex (1,3,8),false,(189583/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[16, 371, 43, 30, 16],⟨areaIndex (2,4,8),false,(43723/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[17, 372, 44, 31, 20, 19],⟨areaIndex (2,8,9),false,(106059/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[18, 373, 45, 32, 17, 351],⟨areaIndex (3,4,8),false,(327569/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,5,9, true⟩,[19, 374, 46, 33, 172, 157],⟨areaIndex (5,8,9),false,(226981/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[354, 17, 383, 386, 38, 381, 380],⟨areaIndex (3,4,7),true,(138769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,8,9, false⟩,[355, 18, 384, 387, 3, 1],⟨areaIndex (7,8,9),false,(370401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[24, 375, 185, 388, 392, 380, 16],⟨areaIndex (3,7,8),true,(125101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[356, 378, 381, 383, 19, 31, 376],⟨areaIndex (7,8,9),true,(57443/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[162, 33, 37, 379, 132, 371, 55],⟨areaIndex (0,3,8),false,(674613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,7, false⟩,[163, 34, 38, 380, 11, 324, 21],⟨areaIndex (3,7,8),false,(22989/62500)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(22989/62500)⟩, ⟨areaIndex (0,3,8),false,(674613/1000000)⟩, ⟨areaIndex (7,8,9),true,(57443/500000)⟩,
   ⟨areaIndex (3,7,8),true,(125101/1000000)⟩, ⟨areaIndex (7,8,9),false,(370401/1000000)⟩, ⟨areaIndex (3,4,7),true,(138769/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(226981/500000)⟩, ⟨areaIndex (3,4,8),false,(327569/1000000)⟩, ⟨areaIndex (2,8,9),false,(106059/250000)⟩,
   ⟨areaIndex (2,4,8),false,(43723/100000)⟩, ⟨areaIndex (1,3,8),false,(189583/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(19159/62500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(3767/31250)⟩, ⟨areaIndex (0,2,3),true,(66531/200000)⟩, ⟨areaIndex (0,2,3),false,(823451/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(544661/1000000)⟩, ⟨areaIndex (0,2,4),false,(219413/250000)⟩, ⟨areaIndex (0,2,5),true,(89931/250000)⟩,
   ⟨areaIndex (0,2,5),false,(192979657651/250000000000)⟩, ⟨areaIndex (0,2,7),false,(502541/1000000)⟩, ⟨areaIndex (0,3,5),true,(18843/62500)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(26227/125000)⟩, ⟨areaIndex (0,3,8),false,(674613/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(89931/250000)⟩, ⟨areaIndex (0,4,7),true,(95641/500000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(183351/1000000)⟩, ⟨areaIndex (0,5,7),false,(72053/125000)⟩, ⟨areaIndex (0,5,8),true,(173753/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(384908280537/1000000000000)⟩, ⟨areaIndex (0,7,9),false,(490773/1000000)⟩, ⟨areaIndex (1,2,5),true,(27753/125000)⟩,
   ⟨areaIndex (1,2,7),true,(12129/100000)⟩, ⟨areaIndex (1,2,7),false,(115839/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(47114980787/100000000000)⟩, ⟨areaIndex (1,3,5),false,(987358695909/1000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(82619/250000)⟩, ⟨areaIndex (1,3,8),false,(189583/250000)⟩, ⟨areaIndex (1,4,5),true,(6769779901/20000000000)⟩,
   ⟨areaIndex (1,4,5),false,(219413/250000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(36821/200000)⟩,
   ⟨areaIndex (1,5,8),true,(150689/1000000)⟩, ⟨areaIndex (1,5,8),false,(10660693581/25000000000)⟩, ⟨areaIndex (2,3,4),false,(29891/100000)⟩,
   ⟨areaIndex (2,3,5),true,(10749014997/25000000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,7),true,(116309/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(48297/125000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(70109/100000)⟩,
   ⟨areaIndex (2,4,5),false,(845737/1000000)⟩, ⟨areaIndex (2,4,8),false,(43723/100000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(315507/1000000)⟩, ⟨areaIndex (2,5,8),false,(110263891619/200000000000)⟩, ⟨areaIndex (2,5,9),true,(298341/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(112341/1000000)⟩, ⟨areaIndex (2,7,9),false,(20591/62500)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(138769/1000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),false,(327569/1000000)⟩, ⟨areaIndex (3,5,7),false,(462067/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(220571/1000000)⟩, ⟨areaIndex (3,5,9),false,(600527/1000000)⟩, ⟨areaIndex (3,7,8),true,(125101/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(22989/62500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(129531/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(34833/100000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(57443/500000)⟩,
   ⟨areaIndex (7,8,9),false,(370401/1000000)⟩]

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
  have hsub : exported.all (state29.contains) = true := by decide +kernel
  intro e he
  exact hb30 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmmmplStage2
