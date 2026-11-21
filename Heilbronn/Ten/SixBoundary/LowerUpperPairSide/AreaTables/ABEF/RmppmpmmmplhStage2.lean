module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmmmpLH-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmplhStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((74741/200000),(31003/50000)), ((37123/250000),(509029/1000000)), ((90749/200000),(88077/100000)), ((436871/1000000),(907/1000)), ((37123/250000),(509029/1000000)), ((150729/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((60373/250000),(924619/2000000)), ((344051/1000000),(164929/250000)), ((112013/250000),(907/1000)), ((247503/500000),(216333/250000)), ((71/100),(1)), ((127/1000),(556407/1000000))]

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
   Bracket.fact (0,2,8) true, Bracket.fact (1,4,8) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(80697/100000)⟩, ⟨areaIndex (3,4,9),false,(269979/390625)⟩, ⟨areaIndex (2,4,5),false,(120121850811/200000000000)⟩,
   ⟨areaIndex (2,3,5),false,(191560343/200000000)⟩, ⟨areaIndex (2,3,4),false,(823119471/1000000000)⟩, ⟨areaIndex (1,5,9),false,(233532497061/250000000000)⟩,
   ⟨areaIndex (1,4,9),false,(212877/250000)⟩, ⟨areaIndex (1,4,7),false,(125527/400000)⟩, ⟨areaIndex (1,3,5),false,(246547561/250000000)⟩,
   ⟨areaIndex (1,3,4),false,(212877/250000)⟩, ⟨areaIndex (1,2,4),false,(366139/500000)⟩, ⟨areaIndex (1,2,3),false,(332088073/500000000)⟩,
   ⟨areaIndex (0,5,9),false,(125259/200000)⟩, ⟨areaIndex (0,4,9),false,(150374999889/200000000000)⟩, ⟨areaIndex (0,3,5),false,(125259/200000)⟩,
   ⟨areaIndex (0,3,4),false,(77114419291/125000000000)⟩, ⟨areaIndex (0,2,8),false,(9730282993/12500000000)⟩, ⟨areaIndex (0,2,5),false,(11032436943/20000000000)⟩,
   ⟨areaIndex (0,2,3),false,(4363940719/5000000000)⟩, ⟨areaIndex (0,1,4),false,(509029/1000000)⟩, ⟨areaIndex (0,1,3),false,(38306039063/50000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(37123/250000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(40236625667/100000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(37123/250000)⟩, ⟨areaIndex (0,1,3),true,(47885580709/125000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (80697/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (269979/390625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (120121850811/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (191560343/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (823119471/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (233532497061/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (212877/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (125527/400000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (246547561/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (212877/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (366139/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (332088073/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (150374999889/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (77114419291/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (9730282993/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (11032436943/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (4363940719/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (509029/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (38306039063/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (37123/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (40236625667/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (37123/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (47885580709/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 4 0 3 5 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 5 1 3 7 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 4 7 2 3 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 8 0 1 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 8 9 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,3,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,5,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,5,8,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def terms16 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,1,8) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,3,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .fan (1,2,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,4,8) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (2,4,5) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,5,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (3,4,7) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (3,5,7) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 0 7 1 3 4 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 1 7 2 3 5 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 2 7 0 1 3 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (3,4,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((1),[(2,5,9),(0,5,9)]), ((1023/1000),[(2,5,9)]), ((1023/1000),[(0,2,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation35 : Relation := .fan (3,4,9) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (3,5,9) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,2,3,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def terms38 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .affine (1,3,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,3,4,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,3,5,7)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 4 8 2 3 5 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,2,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,5,8) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,3,4,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,3,4,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[14, 60, 29],⟨areaIndex (0,5,8),false,(88059/200000)⟩⟩, .regular ⟨.polynomial 1,[4, 43, 30],⟨areaIndex (2,5,8),false,(385901/500000)⟩⟩,
   .regular ⟨.polynomial 2,[71, 52, 68, 56, 22],⟨areaIndex (1,2,5),true,(47767/500000)⟩⟩, .regular ⟨.polynomial 3,[56, 52, 55, 54, 9],⟨areaIndex (1,2,3),true,(106269/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[72, 36, 64, 55, 19],⟨areaIndex (1,3,8),true,(16237/100000)⟩⟩, .regular ⟨.polynomial 5,[70, 34, 65, 48, 19],⟨areaIndex (2,3,8),true,(162801/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 37, 57, 47, 10],⟨areaIndex (1,3,9),true,(114431/1000000)⟩⟩, .regular ⟨.polynomial 7,[4, 37, 57, 45, 10],⟨areaIndex (1,5,7),true,(95213/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[70, 54, 37, 75, 68, 56, 17],⟨areaIndex (0,5,8),true,(123851/1000000)⟩⟩, .regular ⟨.polynomial 9,[36, 6, 54, 52, 4, 47, 7],⟨areaIndex (1,3,7),true,(114701/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 49, 47, 43, 51, 35, 13],⟨areaIndex (4,7,9),true,(11739/100000)⟩⟩, .regular ⟨.polynomial 11,[79, 35, 73, 57, 77, 43, 19],⟨areaIndex (0,4,8),true,(61913/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(61913/500000)⟩, ⟨areaIndex (4,7,9),true,(11739/100000)⟩, ⟨areaIndex (1,3,7),true,(114701/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(123851/1000000)⟩, ⟨areaIndex (1,5,7),true,(95213/1000000)⟩, ⟨areaIndex (1,3,9),true,(114431/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(162801/1000000)⟩, ⟨areaIndex (1,3,8),true,(16237/100000)⟩, ⟨areaIndex (1,2,3),true,(106269/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(47767/500000)⟩, ⟨areaIndex (2,5,8),false,(385901/500000)⟩, ⟨areaIndex (0,5,8),false,(88059/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 47, 52, 38, 55, 35, 16],⟨areaIndex (5,8,9),true,(120441/1000000)⟩⟩, .regular ⟨.polynomial 13,[73, 4, 42],⟨areaIndex (0,3,5),true,(309851/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 59, 36],⟨areaIndex (1,5,8),true,(281213/1000000)⟩⟩, .regular ⟨.polynomial 15,[44, 41, 2],⟨areaIndex (3,5,9),true,(306441/1000000)⟩⟩,
   .support 16 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [69, 18] ⟨areaIndex (1,2,5),true,(115197/1000000)⟩, .regular ⟨.polynomial 17,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 18,[58],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[35, 55, 75, 82, 78, 59, 43],⟨areaIndex (4,5,7),true,(115221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[34, 49, 11, 80, 38, 37],⟨areaIndex (0,2,8),false,(86937/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[35, 50, 12, 81, 88, 30, 69],⟨areaIndex (1,4,8),false,(138631/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[36, 51, 13, 82, 88, 30],⟨areaIndex (1,5,8),false,(339749/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[37, 52, 14, 83, 87, 5],⟨areaIndex (2,5,8),false,(311913/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(311913/500000)⟩, ⟨areaIndex (1,5,8),false,(339749/500000)⟩, ⟨areaIndex (1,4,8),false,(138631/250000)⟩,
   ⟨areaIndex (0,2,8),false,(86937/125000)⟩, ⟨areaIndex (4,5,7),true,(115221/1000000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(115197/1000000)⟩, ⟨areaIndex (3,5,9),true,(306441/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(281213/1000000)⟩, ⟨areaIndex (0,3,5),true,(309851/1000000)⟩, ⟨areaIndex (5,8,9),true,(120441/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[37, 13, 79, 82, 93, 77, 76],⟨areaIndex (1,2,7),true,(58003/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[37, 46, 80, 82, 13, 49, 48],⟨areaIndex (4,7,8),true,(97577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[35, 59, 73, 16, 92, 12, 85],⟨areaIndex (0,5,7),true,(29171/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[36, 60, 74, 17, 77, 75],⟨areaIndex (1,5,7),true,(95799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[37, 60, 74, 23, 94, 14, 87],⟨areaIndex (0,5,8),true,(41013/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[37, 58, 14, 24, 81, 70, 66],⟨areaIndex (2,8,9),true,(123623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[8, 4, 75, 77, 81, 25],⟨areaIndex (1,3,7),true,(143623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[8, 53, 76, 3, 27, 74, 25],⟨areaIndex (2,3,7),true,(194679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[9, 54, 77, 4, 84, 69, 2],⟨areaIndex (2,7,9),true,(61387/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[38, 54, 77, 5, 79, 57, 56],⟨areaIndex (4,7,8),true,(111517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 64, 72, 2, 103, 102, 100],⟨areaIndex (0,1,7),true,(15343/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[37, 15, 73, 74, 17, 69],⟨areaIndex (3,5,7),false,(122343/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(122343/200000)⟩, ⟨areaIndex (0,1,7),true,(15343/125000)⟩, ⟨areaIndex (4,7,8),true,(111517/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(61387/500000)⟩, ⟨areaIndex (2,3,7),true,(194679/1000000)⟩, ⟨areaIndex (1,3,7),true,(143623/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(123623/1000000)⟩, ⟨areaIndex (0,5,8),true,(41013/250000)⟩, ⟨areaIndex (1,5,7),true,(95799/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(29171/250000)⟩, ⟨areaIndex (4,7,8),true,(97577/1000000)⟩, ⟨areaIndex (1,2,7),true,(58003/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[38, 16, 74, 75, 77, 67, 20],⟨areaIndex (3,7,9),true,(3097/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[38, 60, 63, 69, 5, 76, 4],⟨areaIndex (2,7,8),true,(3459/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[39, 61, 64, 70, 68, 18, 59],⟨areaIndex (5,7,8),true,(60509/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 66, 68, 80, 76, 6],⟨areaIndex (2,8,9),true,(31451/250000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 67],⟨areaIndex (2,3,5),true,(355269/500000)⟩⟩, .regular ⟨.polynomial 19,[23, 68],⟨areaIndex (2,7,8),false,(6143/20000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 98, 87],⟨areaIndex (0,1,8),true,(38593/125000)⟩⟩, .regular ⟨.polynomial 0,[103, 14, 72],⟨areaIndex (0,3,5),true,(87513/250000)⟩⟩,
   .regular ⟨.polynomial 21,[105, 99, 7],⟨areaIndex (0,3,9),true,(6817/20000)⟩⟩, .regular ⟨.polynomial 22,[20, 92, 84],⟨areaIndex (1,2,4),true,(151003/500000)⟩⟩,
   .regular ⟨.polynomial 23,[93, 91, 12],⟨areaIndex (1,4,8),true,(297517/1000000)⟩⟩, .regular ⟨.polynomial 24,[86, 85, 27],⟨areaIndex (2,4,5),true,(301221/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(301221/1000000)⟩, ⟨areaIndex (1,4,8),true,(297517/1000000)⟩, ⟨areaIndex (1,2,4),true,(151003/500000)⟩,
   ⟨areaIndex (0,3,9),true,(6817/20000)⟩, ⟨areaIndex (0,3,5),true,(87513/250000)⟩, ⟨areaIndex (0,1,8),true,(38593/125000)⟩,
   ⟨areaIndex (2,7,8),false,(6143/20000)⟩, ⟨areaIndex (2,3,5),true,(355269/500000)⟩, ⟨areaIndex (2,8,9),true,(31451/250000)⟩,
   ⟨areaIndex (5,7,8),true,(60509/500000)⟩, ⟨areaIndex (2,7,8),true,(3459/31250)⟩, ⟨areaIndex (3,7,9),true,(3097/20000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[86, 15, 69],⟨areaIndex (2,5,9),true,(154387/500000)⟩⟩, .regular ⟨.polynomial 26,[81, 76, 15],⟨areaIndex (3,4,7),true,(297517/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[79, 77, 11],⟨areaIndex (3,5,7),true,(153509/500000)⟩⟩, .regular ⟨.polynomial 3,[5, 44, 103, 102, 57],⟨areaIndex (1,2,3),true,(58191/500000)⟩⟩,
   .regular ⟨.polynomial 5,[117, 81, 112, 11, 66],⟨areaIndex (2,3,8),true,(165257/1000000)⟩⟩, .regular ⟨.polynomial 28,[113, 37, 8, 82, 67],⟨areaIndex (3,8,9),true,(96117/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 85, 105, 95, 35],⟨areaIndex (1,3,9),true,(16819/125000)⟩⟩, .regular ⟨.polynomial 29,[121, 14, 11, 38, 63],⟨areaIndex (0,2,5),true,(53947/500000)⟩⟩,
   .regular ⟨.polynomial 7,[39, 5, 106, 94, 38],⟨areaIndex (1,5,7),true,(110153/1000000)⟩⟩, .regular ⟨.polynomial 30,[108, 30, 91, 22, 105, 118, 65],⟨areaIndex (0,4,7),true,(10769/100000)⟩⟩,
   .regular ⟨.polynomial 31,[42, 33, 9, 27, 99, 1, 40],⟨areaIndex (1,7,9),true,(49691/500000)⟩⟩, .regular ⟨.polynomial 9,[86, 42, 104, 18, 54, 97, 35],⟨areaIndex (1,3,7),true,(73653/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(73653/500000)⟩, ⟨areaIndex (1,7,9),true,(49691/500000)⟩, ⟨areaIndex (0,4,7),true,(10769/100000)⟩,
   ⟨areaIndex (1,5,7),true,(110153/1000000)⟩, ⟨areaIndex (0,2,5),true,(53947/500000)⟩, ⟨areaIndex (1,3,9),true,(16819/125000)⟩,
   ⟨areaIndex (3,8,9),true,(96117/1000000)⟩, ⟨areaIndex (2,3,8),true,(165257/1000000)⟩, ⟨areaIndex (1,2,3),true,(58191/500000)⟩,
   ⟨areaIndex (3,5,7),true,(153509/500000)⟩, ⟨areaIndex (3,4,7),true,(297517/1000000)⟩, ⟨areaIndex (2,5,9),true,(154387/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 32,[128, 98, 16, 35, 126, 28, 68],⟨areaIndex (0,2,7),true,(95661/1000000)⟩⟩, .regular ⟨.polynomial 10,[45, 100, 12, 11, 102, 41, 43],⟨areaIndex (4,7,9),true,(3613/25000)⟩⟩,
   .regular ⟨.polynomial 12,[96, 22, 14, 8, 21, 85, 43],⟨areaIndex (5,8,9),true,(148033/1000000)⟩⟩, .regular ⟨.polynomial 33,[95, 9, 86],⟨areaIndex (3,4,9),true,(282117/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[93, 10, 1],⟨areaIndex (3,5,9),true,(6743/20000)⟩⟩, .support 16 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [19, 67] ⟨areaIndex (1,2,5),true,(15587/125000)⟩,
   .support 34 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [17, 78] ⟨areaIndex (0,2,9),true,(59869/500000)⟩, .regular ⟨.polynomial 18,[19],⟨areaIndex (2,3,4),false,(698779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[47, 30, 124, 7, 127, 20, 92],⟨areaIndex (4,5,7),true,(60421/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[83, 98, 40, 129, 13, 51],⟨areaIndex (2,5,8),false,(310807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[84, 99, 41, 130, 3, 111, 21],⟨areaIndex (2,8,9),true,(129011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[85, 100, 42, 131, 26, 6],⟨areaIndex (3,8,9),true,(100677/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(100677/1000000)⟩, ⟨areaIndex (2,8,9),true,(129011/1000000)⟩, ⟨areaIndex (2,5,8),false,(310807/500000)⟩,
   ⟨areaIndex (4,5,7),true,(60421/500000)⟩, ⟨areaIndex (2,3,4),false,(698779/1000000)⟩, ⟨areaIndex (0,2,9),true,(59869/500000)⟩,
   ⟨areaIndex (1,2,5),true,(15587/125000)⟩, ⟨areaIndex (3,5,9),true,(6743/20000)⟩, ⟨areaIndex (3,4,9),true,(282117/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(148033/1000000)⟩, ⟨areaIndex (4,7,9),true,(3613/25000)⟩, ⟨areaIndex (0,2,7),true,(95661/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[85, 10, 127, 14, 141, 26, 124],⟨areaIndex (1,2,7),true,(29713/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[82, 23, 120, 13, 139, 29, 132],⟨areaIndex (0,5,7),true,(60537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[83, 106, 27, 69, 140, 30, 133],⟨areaIndex (0,5,8),true,(91407/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[52, 36, 120, 18, 23, 34, 22],⟨areaIndex (2,3,7),true,(25703/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[53, 37, 121, 19, 128, 27, 5],⟨areaIndex (2,7,9),true,(128369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[82, 98, 18, 20, 30, 101, 100],⟨areaIndex (4,7,8),true,(113361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[60, 27, 116, 2, 60],⟨areaIndex (3,5,7),false,(76047/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[81, 10, 117, 118, 120, 15, 14],⟨areaIndex (3,7,9),true,(20011/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 41, 42, 118, 149, 146, 37],⟨areaIndex (0,1,7),true,(125277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[82, 104, 9, 113, 5, 120, 4],⟨areaIndex (2,7,8),true,(112913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[83, 105, 10, 114, 31, 13, 103],⟨areaIndex (5,7,8),true,(125853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 0, 110, 112, 124, 34, 6],⟨areaIndex (2,8,9),true,(131391/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(131391/1000000)⟩, ⟨areaIndex (5,7,8),true,(125853/1000000)⟩, ⟨areaIndex (2,7,8),true,(112913/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(125277/1000000)⟩, ⟨areaIndex (3,7,9),true,(20011/125000)⟩, ⟨areaIndex (3,5,7),false,(76047/125000)⟩,
   ⟨areaIndex (4,7,8),true,(113361/1000000)⟩, ⟨areaIndex (2,7,9),true,(128369/1000000)⟩, ⟨areaIndex (2,3,7),true,(25703/125000)⟩,
   ⟨areaIndex (0,5,8),true,(91407/500000)⟩, ⟨areaIndex (0,5,7),true,(60537/500000)⟩, ⟨areaIndex (1,2,7),true,(29713/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[2, 111],⟨areaIndex (2,3,5),true,(712763/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 141, 130],⟨areaIndex (0,1,8),true,(311277/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[146, 11, 115],⟨areaIndex (0,3,5),true,(184407/500000)⟩⟩, .regular ⟨.polynomial 21,[148, 142, 7],⟨areaIndex (0,3,9),true,(43261/125000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 135, 127],⟨areaIndex (1,2,4),true,(76213/250000)⟩⟩, .regular ⟨.polynomial 23,[136, 134, 11],⟨areaIndex (1,4,8),true,(299361/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[129, 128, 21],⟨areaIndex (2,4,5),true,(153421/500000)⟩⟩, .regular ⟨.polynomial 25,[129, 14, 112],⟨areaIndex (2,5,9),true,(314369/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[124, 119, 14],⟨areaIndex (3,4,7),true,(299361/1000000)⟩⟩, .regular ⟨.polynomial 35,[125, 21, 116],⟨areaIndex (3,4,9),true,(286677/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[123, 121, 11],⟨areaIndex (3,5,7),true,(311853/1000000)⟩⟩, .regular ⟨.polynomial 36,[124, 23, 32],⟨areaIndex (3,5,9),true,(34171/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(34171/100000)⟩, ⟨areaIndex (3,5,7),true,(311853/1000000)⟩, ⟨areaIndex (3,4,9),true,(286677/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(299361/1000000)⟩, ⟨areaIndex (2,5,9),true,(314369/1000000)⟩, ⟨areaIndex (2,4,5),true,(153421/500000)⟩,
   ⟨areaIndex (1,4,8),true,(299361/1000000)⟩, ⟨areaIndex (1,2,4),true,(76213/250000)⟩, ⟨areaIndex (0,3,9),true,(43261/125000)⟩,
   ⟨areaIndex (0,3,5),true,(184407/500000)⟩, ⟨areaIndex (0,1,8),true,(311277/1000000)⟩, ⟨areaIndex (2,3,5),true,(712763/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 3,[7, 41, 148, 147, 102],⟨areaIndex (1,2,3),true,(1937/15625)⟩⟩, .regular ⟨.polynomial 5,[162, 126, 157, 12, 111],⟨areaIndex (2,3,8),true,(41397/250000)⟩⟩,
   .regular ⟨.polynomial 28,[158, 2, 10, 127, 112],⟨areaIndex (3,8,9),true,(25533/250000)⟩⟩, .regular ⟨.polynomial 6,[2, 5, 150, 140, 31],⟨areaIndex (1,3,9),true,(71611/500000)⟩⟩,
   .regular ⟨.polynomial 29,[166, 15, 13, 34, 108],⟨areaIndex (0,2,5),true,(14231/125000)⟩⟩, .regular ⟨.polynomial 7,[35, 6, 151, 139, 83],⟨areaIndex (1,5,7),true,(114033/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[153, 28, 136, 21, 150, 163, 110],⟨areaIndex (0,4,7),true,(111019/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 30, 11, 43, 144, 1, 85],⟨areaIndex (1,7,9),true,(53763/500000)⟩⟩,
   .regular ⟨.polynomial 9,[131, 38, 149, 19, 99, 142, 34],⟨areaIndex (1,3,7),true,(9349/62500)⟩⟩, .regular ⟨.polynomial 32,[173, 143, 18, 32, 171, 29, 113],⟨areaIndex (0,2,7),true,(24991/250000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 145, 14, 13, 147, 37, 88],⟨areaIndex (4,7,9),true,(151187/1000000)⟩⟩, .regular ⟨.polynomial 12,[141, 23, 16, 8, 22, 130, 39],⟨areaIndex (5,8,9),true,(31439/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(31439/200000)⟩, ⟨areaIndex (4,7,9),true,(151187/1000000)⟩, ⟨areaIndex (0,2,7),true,(24991/250000)⟩,
   ⟨areaIndex (1,3,7),true,(9349/62500)⟩, ⟨areaIndex (1,7,9),true,(53763/500000)⟩, ⟨areaIndex (0,4,7),true,(111019/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(114033/1000000)⟩, ⟨areaIndex (0,2,5),true,(14231/125000)⟩, ⟨areaIndex (1,3,9),true,(71611/500000)⟩,
   ⟨areaIndex (3,8,9),true,(25533/250000)⟩, ⟨areaIndex (2,3,8),true,(41397/250000)⟩, ⟨areaIndex (1,2,3),true,(1937/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[140, 9, 131],⟨areaIndex (3,4,9),true,(72033/250000)⟩⟩, .regular ⟨.polynomial 15,[138, 10, 1],⟨areaIndex (3,5,9),true,(352327/1000000)⟩⟩,
   .support 16 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [21, 112] ⟨areaIndex (1,2,5),true,(125871/1000000)⟩, .regular ⟨.polynomial 18,[20],⟨areaIndex (2,3,4),false,(346579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[91, 30, 168, 6, 171, 21, 136],⟨areaIndex (4,5,7),true,(60797/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[127, 142, 38, 173, 12, 95],⟨areaIndex (2,5,8),false,(62073/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[128, 143, 39, 174, 26, 4],⟨areaIndex (3,8,9),true,(103709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[128, 8, 170, 12, 184, 26, 167],⟨areaIndex (1,2,7),true,(29801/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[125, 23, 163, 11, 182, 29, 175],⟨areaIndex (0,5,7),true,(123123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[126, 149, 27, 112, 183, 30, 176],⟨areaIndex (0,5,8),true,(94983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[95, 35, 163, 16, 21, 33, 20],⟨areaIndex (2,3,7),true,(105769/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[96, 36, 164, 17, 171, 27, 35],⟨areaIndex (2,7,9),true,(6487/50000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(6487/50000)⟩, ⟨areaIndex (2,3,7),true,(105769/500000)⟩, ⟨areaIndex (0,5,8),true,(94983/500000)⟩,
   ⟨areaIndex (0,5,7),true,(123123/1000000)⟩, ⟨areaIndex (1,2,7),true,(29801/250000)⟩, ⟨areaIndex (3,8,9),true,(103709/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(62073/100000)⟩, ⟨areaIndex (4,5,7),true,(60797/500000)⟩, ⟨areaIndex (2,3,4),false,(346579/500000)⟩,
   ⟨areaIndex (1,2,5),true,(125871/1000000)⟩, ⟨areaIndex (3,5,9),true,(352327/1000000)⟩, ⟨areaIndex (3,4,9),true,(72033/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[125, 141, 16, 18, 30, 144, 143],⟨areaIndex (4,7,8),true,(14193/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[103, 26, 159, 2, 103],⟨areaIndex (3,5,7),false,(301231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[124, 9, 160, 161, 163, 13, 12],⟨areaIndex (3,7,9),true,(163369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 40, 41, 161, 192, 189, 37],⟨areaIndex (0,1,7),true,(125703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[125, 147, 9, 156, 5, 163, 4],⟨areaIndex (2,7,8),true,(56947/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[126, 148, 10, 157, 30, 12, 146],⟨areaIndex (5,7,8),true,(126739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 0, 153, 155, 167, 34, 6],⟨areaIndex (2,8,9),true,(132843/1000000)⟩⟩, .regular ⟨.polynomial 19,[2, 154],⟨areaIndex (2,3,5),true,(44609/62500)⟩⟩,
   .regular ⟨.polynomial 20,[4, 184, 173],⟨areaIndex (0,1,8),true,(311703/1000000)⟩⟩, .regular ⟨.polynomial 0,[189, 11, 158],⟨areaIndex (0,3,5),true,(187983/500000)⟩⟩,
   .regular ⟨.polynomial 21,[191, 185, 7],⟨areaIndex (0,3,9),true,(349369/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 178, 170],⟨areaIndex (1,2,4),true,(76301/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(76301/250000)⟩, ⟨areaIndex (0,3,9),true,(349369/1000000)⟩, ⟨areaIndex (0,3,5),true,(187983/500000)⟩,
   ⟨areaIndex (0,1,8),true,(311703/1000000)⟩, ⟨areaIndex (2,3,5),true,(44609/62500)⟩, ⟨areaIndex (2,8,9),true,(132843/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(126739/1000000)⟩, ⟨areaIndex (2,7,8),true,(56947/500000)⟩, ⟨areaIndex (0,1,7),true,(125703/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(163369/1000000)⟩, ⟨areaIndex (3,5,7),false,(301231/500000)⟩, ⟨areaIndex (4,7,8),true,(14193/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 23,[179, 177, 11],⟨areaIndex (1,4,8),true,(37443/125000)⟩⟩, .regular ⟨.polynomial 24,[172, 171, 20],⟨areaIndex (2,4,5),true,(153797/500000)⟩⟩,
   .regular ⟨.polynomial 25,[172, 14, 155],⟨areaIndex (2,5,9),true,(15787/50000)⟩⟩, .regular ⟨.polynomial 26,[167, 162, 14],⟨areaIndex (3,4,7),true,(37443/125000)⟩⟩,
   .regular ⟨.polynomial 35,[168, 21, 159],⟨areaIndex (3,4,9),true,(289709/1000000)⟩⟩, .regular ⟨.polynomial 27,[166, 164, 11],⟨areaIndex (3,5,7),true,(312739/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[167, 23, 30],⟨areaIndex (3,5,9),true,(22119/62500)⟩⟩, .regular ⟨.polynomial 3,[7, 39, 191, 190, 145],⟨areaIndex (1,2,3),true,(31783/250000)⟩⟩,
   .regular ⟨.polynomial 28,[200, 1, 9, 169, 154],⟨areaIndex (3,8,9),true,(10443/100000)⟩⟩, .regular ⟨.polynomial 6,[1, 4, 192, 182, 29],⟨areaIndex (1,3,9),true,(18281/125000)⟩⟩,
   .regular ⟨.polynomial 29,[208, 14, 12, 31, 150],⟨areaIndex (0,2,5),true,(115293/1000000)⟩⟩, .regular ⟨.polynomial 7,[32, 5, 193, 181, 125],⟨areaIndex (1,5,7),true,(358/3125)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(358/3125)⟩, ⟨areaIndex (0,2,5),true,(115293/1000000)⟩, ⟨areaIndex (1,3,9),true,(18281/125000)⟩,
   ⟨areaIndex (3,8,9),true,(10443/100000)⟩, ⟨areaIndex (1,2,3),true,(31783/250000)⟩, ⟨areaIndex (3,5,9),true,(22119/62500)⟩,
   ⟨areaIndex (3,5,7),true,(312739/1000000)⟩, ⟨areaIndex (3,4,9),true,(289709/1000000)⟩, ⟨areaIndex (3,4,7),true,(37443/125000)⟩,
   ⟨areaIndex (2,5,9),true,(15787/50000)⟩, ⟨areaIndex (2,4,5),true,(153797/500000)⟩, ⟨areaIndex (1,4,8),true,(37443/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 30,[195, 27, 178, 20, 192, 205, 152],⟨areaIndex (0,4,7),true,(112501/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 29, 10, 40, 186, 1, 127],⟨areaIndex (1,7,9),true,(110331/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[173, 35, 191, 18, 141, 184, 32],⟨areaIndex (1,3,7),true,(3753/25000)⟩⟩, .regular ⟨.polynomial 32,[215, 185, 17, 31, 213, 28, 155],⟨areaIndex (0,2,7),true,(50759/500000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 187, 13, 12, 189, 35, 130],⟨areaIndex (4,7,9),true,(153031/1000000)⟩⟩, .regular ⟨.polynomial 12,[183, 22, 15, 8, 21, 172, 37],⟨areaIndex (5,8,9),true,(79963/500000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 211, 31],⟨areaIndex (0,2,3),true,(50757/125000)⟩⟩, .regular ⟨.polynomial 33,[183, 10, 174],⟨areaIndex (3,4,9),true,(29043/100000)⟩⟩,
   .regular ⟨.polynomial 15,[181, 11, 2],⟨areaIndex (3,5,9),true,(89339/250000)⟩⟩, .regular ⟨.polynomial 38,[13],⟨areaIndex (1,2,5),true,(31783/250000)⟩⟩,
   .regular ⟨.polynomial 18,[20],⟨areaIndex (2,3,4),false,(346203/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[134, 30, 211, 7, 214, 21, 179],⟨areaIndex (4,5,7),true,(60847/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(60847/500000)⟩, ⟨areaIndex (2,3,4),false,(346203/500000)⟩, ⟨areaIndex (1,2,5),true,(31783/250000)⟩,
   ⟨areaIndex (3,5,9),true,(89339/250000)⟩, ⟨areaIndex (3,4,9),true,(29043/100000)⟩, ⟨areaIndex (0,2,3),true,(50757/125000)⟩,
   ⟨areaIndex (5,8,9),true,(79963/500000)⟩, ⟨areaIndex (4,7,9),true,(153031/1000000)⟩, ⟨areaIndex (0,2,7),true,(50759/500000)⟩,
   ⟨areaIndex (1,3,7),true,(3753/25000)⟩, ⟨areaIndex (1,7,9),true,(110331/1000000)⟩, ⟨areaIndex (0,4,7),true,(112501/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[170, 185, 38, 216, 5, 28],⟨areaIndex (2,3,8),true,(166281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[171, 186, 39, 217, 14, 139],⟨areaIndex (2,5,8),false,(124103/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[172, 187, 40, 218, 27, 5],⟨areaIndex (3,8,9),true,(104943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[172, 10, 214, 14, 228, 27, 211],⟨areaIndex (1,2,7),true,(119247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[169, 24, 207, 13, 226, 30, 219],⟨areaIndex (0,5,7),true,(1936/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[170, 193, 28, 156, 227, 31, 220],⟨areaIndex (0,5,8),true,(192541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[139, 36, 207, 18, 22, 34, 5],⟨areaIndex (2,3,7),true,(214019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[140, 37, 208, 19, 215, 28, 36],⟨areaIndex (2,7,9),true,(65101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[169, 185, 18, 20, 31, 188, 187],⟨areaIndex (4,7,8),true,(113563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[147, 27, 203, 2, 147],⟨areaIndex (3,5,7),false,(599981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[168, 10, 204, 205, 207, 14, 13],⟨areaIndex (3,7,9),true,(20563/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 41, 42, 205, 236, 233, 38],⟨areaIndex (0,1,7),true,(62889/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(62889/500000)⟩, ⟨areaIndex (3,7,9),true,(20563/125000)⟩, ⟨areaIndex (3,5,7),false,(599981/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(113563/1000000)⟩, ⟨areaIndex (2,7,9),true,(65101/500000)⟩, ⟨areaIndex (2,3,7),true,(214019/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(192541/1000000)⟩, ⟨areaIndex (0,5,7),true,(1936/15625)⟩, ⟨areaIndex (1,2,7),true,(119247/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(104943/1000000)⟩, ⟨areaIndex (2,5,8),false,(124103/200000)⟩, ⟨areaIndex (2,3,8),true,(166281/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[169, 191, 9, 200, 5, 207, 4],⟨areaIndex (2,7,8),true,(11429/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[170, 192, 10, 201, 31, 13, 190],⟨areaIndex (5,7,8),true,(31731/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 0, 197, 199, 211, 35, 6],⟨areaIndex (2,8,9),true,(33323/250000)⟩⟩, .regular ⟨.polynomial 19,[2, 198],⟨areaIndex (2,3,5),true,(35707/50000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 228, 217],⟨areaIndex (0,1,8),true,(155889/500000)⟩⟩, .regular ⟨.polynomial 0,[233, 11, 202],⟨areaIndex (0,3,5),true,(378541/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[235, 229, 7],⟨areaIndex (0,3,9),true,(43813/125000)⟩⟩, .regular ⟨.polynomial 22,[15, 222, 214],⟨areaIndex (1,2,4),true,(305247/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[223, 221, 11],⟨areaIndex (1,4,8),true,(299563/1000000)⟩⟩, .regular ⟨.polynomial 24,[216, 215, 21],⟨areaIndex (2,4,5),true,(153847/500000)⟩⟩,
   .regular ⟨.polynomial 25,[216, 14, 199],⟨areaIndex (2,5,9),true,(158101/500000)⟩⟩, .regular ⟨.polynomial 26,[211, 206, 14],⟨areaIndex (3,4,7),true,(299563/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(299563/1000000)⟩, ⟨areaIndex (2,5,9),true,(158101/500000)⟩, ⟨areaIndex (2,4,5),true,(153847/500000)⟩,
   ⟨areaIndex (1,4,8),true,(299563/1000000)⟩, ⟨areaIndex (1,2,4),true,(305247/1000000)⟩, ⟨areaIndex (0,3,9),true,(43813/125000)⟩,
   ⟨areaIndex (0,3,5),true,(378541/1000000)⟩, ⟨areaIndex (0,1,8),true,(155889/500000)⟩, ⟨areaIndex (2,3,5),true,(35707/50000)⟩,
   ⟨areaIndex (2,8,9),true,(33323/250000)⟩, ⟨areaIndex (5,7,8),true,(31731/250000)⟩, ⟨areaIndex (2,7,8),true,(11429/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 35,[212, 21, 203],⟨areaIndex (3,4,9),true,(290943/1000000)⟩⟩, .regular ⟨.polynomial 27,[210, 208, 11],⟨areaIndex (3,5,7),true,(78231/250000)⟩⟩,
   .regular ⟨.polynomial 36,[211, 23, 32],⟨areaIndex (3,5,9),true,(357869/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 41, 235, 234, 189],⟨areaIndex (1,2,3),true,(4007/31250)⟩⟩,
   .regular ⟨.polynomial 28,[244, 1, 9, 213, 198],⟨areaIndex (3,8,9),true,(105187/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 4, 236, 226, 30],⟨areaIndex (1,3,9),true,(36773/250000)⟩⟩,
   .regular ⟨.polynomial 29,[252, 14, 12, 32, 194],⟨areaIndex (0,2,5),true,(116143/1000000)⟩⟩, .regular ⟨.polynomial 7,[33, 5, 237, 225, 169],⟨areaIndex (1,5,7),true,(115021/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[239, 27, 222, 20, 236, 249, 196],⟨areaIndex (0,4,7),true,(113057/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 29, 10, 42, 230, 1, 171],⟨areaIndex (1,7,9),true,(111179/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[217, 36, 235, 18, 185, 228, 32],⟨areaIndex (1,3,7),true,(150421/1000000)⟩⟩, .regular ⟨.polynomial 32,[259, 229, 17, 31, 257, 28, 199],⟨areaIndex (0,2,7),true,(319/3125)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(319/3125)⟩, ⟨areaIndex (1,3,7),true,(150421/1000000)⟩, ⟨areaIndex (1,7,9),true,(111179/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(113057/1000000)⟩, ⟨areaIndex (1,5,7),true,(115021/1000000)⟩, ⟨areaIndex (0,2,5),true,(116143/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(36773/250000)⟩, ⟨areaIndex (3,8,9),true,(105187/1000000)⟩, ⟨areaIndex (1,2,3),true,(4007/31250)⟩,
   ⟨areaIndex (3,5,9),true,(357869/1000000)⟩, ⟨areaIndex (3,5,7),true,(78231/250000)⟩, ⟨areaIndex (3,4,9),true,(290943/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 10,[9, 231, 13, 12, 233, 36, 174],⟨areaIndex (4,7,9),true,(153607/1000000)⟩⟩, .regular ⟨.polynomial 12,[227, 22, 15, 8, 21, 216, 38],⟨areaIndex (5,8,9),true,(32113/200000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 255, 31],⟨areaIndex (0,2,3),true,(409099/1000000)⟩⟩, .regular ⟨.polynomial 33,[227, 10, 218],⟨areaIndex (3,4,9),true,(291187/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[225, 11, 2],⟨areaIndex (3,5,9),true,(11211/31250)⟩⟩, .regular ⟨.polynomial 38,[13],⟨areaIndex (1,2,5),true,(4007/31250)⟩⟩,
   .regular ⟨.polynomial 18,[20],⟨areaIndex (2,3,4),false,(346153/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[178, 30, 255, 7, 258, 21, 223],⟨areaIndex (4,5,7),true,(30427/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[214, 229, 38, 260, 5, 28],⟨areaIndex (2,3,8),true,(20849/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[215, 230, 39, 261, 14, 183],⟨areaIndex (2,5,8),false,(620389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[216, 231, 40, 262, 27, 5],⟨areaIndex (3,8,9),true,(105319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[216, 10, 258, 14, 272, 27, 255],⟨areaIndex (1,2,7),true,(29813/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(29813/250000)⟩, ⟨areaIndex (3,8,9),true,(105319/1000000)⟩, ⟨areaIndex (2,5,8),false,(620389/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(20849/125000)⟩, ⟨areaIndex (4,5,7),true,(30427/250000)⟩, ⟨areaIndex (2,3,4),false,(346153/500000)⟩,
   ⟨areaIndex (1,2,5),true,(4007/31250)⟩, ⟨areaIndex (3,5,9),true,(11211/31250)⟩, ⟨areaIndex (3,4,9),true,(291187/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(409099/1000000)⟩, ⟨areaIndex (5,8,9),true,(32113/200000)⟩, ⟨areaIndex (4,7,9),true,(153607/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[213, 24, 251, 13, 270, 30, 263],⟨areaIndex (0,5,7),true,(62093/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[214, 237, 28, 200, 271, 31, 264],⟨areaIndex (0,5,8),true,(96727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[183, 36, 251, 18, 22, 34, 5],⟨areaIndex (2,3,7),true,(6717/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[184, 37, 252, 19, 259, 28, 36],⟨areaIndex (2,7,9),true,(130369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[213, 229, 18, 20, 31, 232, 231],⟨areaIndex (4,7,8),true,(28391/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[191, 27, 247, 2, 191],⟨areaIndex (3,5,7),false,(37441/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[212, 10, 248, 249, 251, 14, 13],⟨areaIndex (3,7,9),true,(164837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 41, 42, 249, 280, 277, 38],⟨areaIndex (0,1,7),true,(31449/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[213, 235, 9, 244, 5, 251, 4],⟨areaIndex (2,7,8),true,(114437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[214, 236, 10, 245, 31, 13, 234],⟨areaIndex (5,7,8),true,(126967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 0, 241, 243, 255, 35, 6],⟨areaIndex (2,8,9),true,(33363/250000)⟩⟩, .regular ⟨.polynomial 19,[2, 242],⟨areaIndex (2,3,5),true,(714287/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(714287/1000000)⟩, ⟨areaIndex (2,8,9),true,(33363/250000)⟩, ⟨areaIndex (5,7,8),true,(126967/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(114437/1000000)⟩, ⟨areaIndex (0,1,7),true,(31449/250000)⟩, ⟨areaIndex (3,7,9),true,(164837/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(37441/62500)⟩, ⟨areaIndex (4,7,8),true,(28391/250000)⟩, ⟨areaIndex (2,7,9),true,(130369/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(6717/31250)⟩, ⟨areaIndex (0,5,8),true,(96727/500000)⟩, ⟨areaIndex (0,5,7),true,(62093/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 20,[4, 272, 261],⟨areaIndex (0,1,8),true,(77949/250000)⟩⟩, .regular ⟨.polynomial 0,[277, 11, 246],⟨areaIndex (0,3,5),true,(189727/500000)⟩⟩,
   .regular ⟨.polynomial 21,[279, 273, 7],⟨areaIndex (0,3,9),true,(350837/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 266, 258],⟨areaIndex (1,2,4),true,(76313/250000)⟩⟩,
   .regular ⟨.polynomial 23,[267, 265, 11],⟨areaIndex (1,4,8),true,(74891/250000)⟩⟩, .regular ⟨.polynomial 24,[260, 259, 21],⟨areaIndex (2,4,5),true,(76927/250000)⟩⟩,
   .regular ⟨.polynomial 25,[260, 14, 243],⟨areaIndex (2,5,9),true,(316369/1000000)⟩⟩, .regular ⟨.polynomial 26,[255, 250, 14],⟨areaIndex (3,4,7),true,(74891/250000)⟩⟩,
   .regular ⟨.polynomial 35,[256, 21, 247],⟨areaIndex (3,4,9),true,(291319/1000000)⟩⟩, .regular ⟨.polynomial 27,[254, 252, 11],⟨areaIndex (3,5,7),true,(312967/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[255, 23, 32],⟨areaIndex (3,5,9),true,(89721/250000)⟩⟩, .regular ⟨.polynomial 3,[7, 41, 279, 278, 233],⟨areaIndex (1,2,3),true,(128527/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(128527/1000000)⟩, ⟨areaIndex (3,5,9),true,(89721/250000)⟩, ⟨areaIndex (3,5,7),true,(312967/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(291319/1000000)⟩, ⟨areaIndex (3,4,7),true,(74891/250000)⟩, ⟨areaIndex (2,5,9),true,(316369/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(76927/250000)⟩, ⟨areaIndex (1,4,8),true,(74891/250000)⟩, ⟨areaIndex (1,2,4),true,(76313/250000)⟩,
   ⟨areaIndex (0,3,9),true,(350837/1000000)⟩, ⟨areaIndex (0,3,5),true,(189727/500000)⟩, ⟨areaIndex (0,1,8),true,(77949/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 28,[288, 1, 9, 257, 242],⟨areaIndex (3,8,9),true,(26347/250000)⟩⟩, .regular ⟨.polynomial 6,[1, 4, 280, 270, 30],⟨areaIndex (1,3,9),true,(147311/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[296, 14, 12, 32, 238],⟨areaIndex (0,2,5),true,(23339/200000)⟩⟩, .regular ⟨.polynomial 7,[33, 5, 281, 269, 213],⟨areaIndex (1,5,7),true,(28851/250000)⟩⟩,
   .regular ⟨.polynomial 30,[283, 27, 266, 20, 280, 293, 240],⟨areaIndex (0,4,7),true,(113257/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 29, 10, 42, 274, 1, 215],⟨areaIndex (1,7,9),true,(111487/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[302, 272, 16, 30, 300, 27, 242],⟨areaIndex (0,2,7),true,(102279/1000000)⟩⟩, .regular ⟨.polynomial 10,[8, 274, 12, 11, 276, 35, 217],⟨areaIndex (4,7,9),true,(19221/125000)⟩⟩,
   .regular ⟨.polynomial 12,[270, 21, 14, 7, 20, 259, 37],⟨areaIndex (5,8,9),true,(160721/1000000)⟩⟩, .regular ⟨.polynomial 37,[2, 298, 30],⟨areaIndex (0,2,3),true,(410223/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[270, 9, 261],⟨areaIndex (3,4,9),true,(72847/250000)⟩⟩, .regular ⟨.polynomial 15,[268, 10, 2],⟨areaIndex (3,5,9),true,(359109/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(359109/1000000)⟩, ⟨areaIndex (3,4,9),true,(72847/250000)⟩, ⟨areaIndex (0,2,3),true,(410223/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(160721/1000000)⟩, ⟨areaIndex (4,7,9),true,(19221/125000)⟩, ⟨areaIndex (0,2,7),true,(102279/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(111487/1000000)⟩, ⟨areaIndex (0,4,7),true,(113257/1000000)⟩, ⟨areaIndex (1,5,7),true,(28851/250000)⟩,
   ⟨areaIndex (0,2,5),true,(23339/200000)⟩, ⟨areaIndex (1,3,9),true,(147311/1000000)⟩, ⟨areaIndex (3,8,9),true,(26347/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 38,[12],⟨areaIndex (1,2,5),true,(128527/1000000)⟩⟩, .regular ⟨.polynomial 18,[19],⟨areaIndex (2,3,4),false,(173073/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[221, 29, 298, 7, 301, 20, 266],⟨areaIndex (4,5,7),true,(12171/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[257, 272, 37, 303, 5, 27],⟨areaIndex (2,3,8),true,(166981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[258, 273, 38, 304, 13, 226],⟨areaIndex (2,5,8),false,(620307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[259, 274, 39, 305, 26, 5],⟨areaIndex (3,8,9),true,(105421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[259, 10, 301, 13, 315, 26, 298],⟨areaIndex (1,2,7),true,(119253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[256, 279, 26, 242, 313, 29, 306],⟨areaIndex (0,5,8),true,(7751/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[225, 34, 293, 16, 20, 32, 4],⟨areaIndex (2,3,7),true,(53807/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[226, 35, 294, 17, 301, 26, 34],⟨areaIndex (2,7,9),true,(130441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[255, 271, 16, 18, 29, 274, 273],⟨areaIndex (4,7,8),true,(22713/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[233, 25, 289, 2, 233],⟨areaIndex (3,5,7),false,(149693/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(149693/250000)⟩, ⟨areaIndex (4,7,8),true,(22713/200000)⟩, ⟨areaIndex (2,7,9),true,(130441/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(53807/250000)⟩, ⟨areaIndex (0,5,8),true,(7751/40000)⟩, ⟨areaIndex (1,2,7),true,(119253/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(105421/1000000)⟩, ⟨areaIndex (2,5,8),false,(620307/1000000)⟩, ⟨areaIndex (2,3,8),true,(166981/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(12171/100000)⟩, ⟨areaIndex (2,3,4),false,(173073/250000)⟩, ⟨areaIndex (1,2,5),true,(128527/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[254, 9, 290, 291, 293, 13, 12],⟨areaIndex (3,7,9),true,(41231/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 39, 40, 291, 322, 319, 36],⟨areaIndex (0,1,7),true,(125803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[255, 277, 8, 286, 5, 293, 4],⟨areaIndex (2,7,8),true,(28621/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[256, 278, 9, 287, 29, 12, 276],⟨areaIndex (5,7,8),true,(126977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 0, 283, 285, 297, 33, 6],⟨areaIndex (2,8,9),true,(33377/250000)⟩⟩, .regular ⟨.polynomial 19,[2, 284],⟨areaIndex (2,3,5),true,(357167/500000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 314, 303],⟨areaIndex (0,1,8),true,(311803/1000000)⟩⟩, .regular ⟨.polynomial 0,[319, 11, 288],⟨areaIndex (0,3,5),true,(15191/40000)⟩⟩,
   .regular ⟨.polynomial 21,[321, 315, 7],⟨areaIndex (0,3,9),true,(87731/250000)⟩⟩, .regular ⟨.polynomial 22,[14, 308, 300],⟨areaIndex (1,2,4),true,(305253/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[309, 307, 11],⟨areaIndex (1,4,8),true,(59913/200000)⟩⟩, .regular ⟨.polynomial 24,[302, 301, 20],⟨areaIndex (2,4,5),true,(30771/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(30771/100000)⟩, ⟨areaIndex (1,4,8),true,(59913/200000)⟩, ⟨areaIndex (1,2,4),true,(305253/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(87731/250000)⟩, ⟨areaIndex (0,3,5),true,(15191/40000)⟩, ⟨areaIndex (0,1,8),true,(311803/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(357167/500000)⟩, ⟨areaIndex (2,8,9),true,(33377/250000)⟩, ⟨areaIndex (5,7,8),true,(126977/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(28621/250000)⟩, ⟨areaIndex (0,1,7),true,(125803/1000000)⟩, ⟨areaIndex (3,7,9),true,(41231/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 25,[302, 14, 285],⟨areaIndex (2,5,9),true,(316441/1000000)⟩⟩, .regular ⟨.polynomial 26,[297, 292, 14],⟨areaIndex (3,4,7),true,(59913/200000)⟩⟩,
   .regular ⟨.polynomial 35,[298, 20, 289],⟨areaIndex (3,4,9),true,(291421/1000000)⟩⟩, .regular ⟨.polynomial 27,[296, 294, 11],⟨areaIndex (3,5,7),true,(312977/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[297, 22, 31],⟨areaIndex (3,5,9),true,(179571/500000)⟩⟩, .regular ⟨.polynomial 3,[7, 39, 321, 320, 275],⟨areaIndex (1,2,3),true,(64303/500000)⟩⟩,
   .regular ⟨.polynomial 28,[330, 1, 9, 299, 284],⟨areaIndex (3,8,9),true,(105439/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 4, 322, 312, 29],⟨areaIndex (1,3,9),true,(73683/500000)⟩⟩,
   .regular ⟨.polynomial 29,[338, 14, 12, 31, 280],⟨areaIndex (0,2,5),true,(58429/500000)⟩⟩, .regular ⟨.polynomial 7,[32, 5, 323, 311, 255],⟨areaIndex (1,5,7),true,(11551/100000)⟩⟩,
   .regular ⟨.polynomial 9,[301, 33, 319, 16, 269, 312, 29],⟨areaIndex (1,3,7),true,(15071/100000)⟩⟩, .regular ⟨.polynomial 32,[343, 313, 15, 28, 341, 26, 283],⟨areaIndex (0,2,7),true,(20469/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(20469/200000)⟩, ⟨areaIndex (1,3,7),true,(15071/100000)⟩, ⟨areaIndex (1,5,7),true,(11551/100000)⟩,
   ⟨areaIndex (0,2,5),true,(58429/500000)⟩, ⟨areaIndex (1,3,9),true,(73683/500000)⟩, ⟨areaIndex (3,8,9),true,(105439/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(64303/500000)⟩, ⟨areaIndex (3,5,9),true,(179571/500000)⟩, ⟨areaIndex (3,5,7),true,(312977/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(291421/1000000)⟩, ⟨areaIndex (3,4,7),true,(59913/200000)⟩, ⟨areaIndex (2,5,9),true,(316441/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 12,[310, 19, 12, 5, 18, 299, 34],⟨areaIndex (5,8,9),true,(160761/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 338, 28],⟨areaIndex (0,2,3),true,(410573/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[287, 325, 12],⟨areaIndex (1,3,7),false,(458943/1000000)⟩⟩, .regular ⟨.polynomial 40,[288, 16, 311],⟨areaIndex (1,3,8),false,(458943/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[312, 9, 303],⟨areaIndex (3,4,9),true,(291439/1000000)⟩⟩, .regular ⟨.polynomial 15,[310, 10, 4],⟨areaIndex (3,5,9),true,(449/1250)⟩⟩,
   .regular ⟨.polynomial 38,[12],⟨areaIndex (1,2,5),true,(64303/500000)⟩⟩, .regular ⟨.polynomial 18,[19],⟨areaIndex (2,3,4),false,(69229/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[298, 313, 36, 344, 6, 26],⟨areaIndex (2,3,8),true,(522/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[299, 314, 37, 345, 12, 267],⟨areaIndex (2,5,8),false,(620283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[300, 315, 38, 346, 25, 4],⟨areaIndex (3,8,9),true,(105447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,2, true⟩,[296, 21, 334, 12, 298, 297],⟨areaIndex (1,2,7),false,(467221/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(467221/1000000)⟩, ⟨areaIndex (3,8,9),true,(105447/1000000)⟩, ⟨areaIndex (2,5,8),false,(620283/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(522/3125)⟩, ⟨areaIndex (2,3,4),false,(69229/100000)⟩, ⟨areaIndex (1,2,5),true,(64303/500000)⟩,
   ⟨areaIndex (3,5,9),true,(449/1250)⟩, ⟨areaIndex (3,4,9),true,(291439/1000000)⟩, ⟨areaIndex (1,3,8),false,(458943/1000000)⟩,
   ⟨areaIndex (1,3,7),false,(458943/1000000)⟩, ⟨areaIndex (0,2,3),true,(410573/1000000)⟩, ⟨areaIndex (5,8,9),true,(160761/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[297, 320, 25, 283, 354, 28, 347],⟨areaIndex (0,5,8),true,(6059/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, true⟩,[298, 321, 26, 284, 300, 5],⟨areaIndex (2,3,8),false,(445669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[267, 34, 335, 16, 20, 32, 5],⟨areaIndex (2,3,7),true,(43061/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[268, 35, 336, 17, 343, 26, 34],⟨areaIndex (2,7,9),true,(130467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[274, 24, 330, 1, 274],⟨areaIndex (3,5,7),false,(119739/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[295, 50, 331, 332, 334, 12, 11],⟨areaIndex (3,7,9),true,(32989/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 38, 39, 332, 363, 360, 35],⟨areaIndex (0,1,7),true,(25161/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[296, 318, 8, 327, 4, 334, 3],⟨areaIndex (2,7,8),true,(57249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[297, 319, 9, 328, 28, 53, 317],⟨areaIndex (5,7,8),true,(6349/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 0, 324, 326, 338, 32, 5],⟨areaIndex (2,8,9),true,(16691/125000)⟩⟩,
   .regular ⟨.polynomial 19,[2, 325],⟨areaIndex (2,3,5),true,(178587/250000)⟩⟩, .regular ⟨.polynomial 20,[4, 355, 344],⟨areaIndex (0,1,8),true,(62361/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(62361/200000)⟩, ⟨areaIndex (2,3,5),true,(178587/250000)⟩, ⟨areaIndex (2,8,9),true,(16691/125000)⟩,
   ⟨areaIndex (5,7,8),true,(6349/50000)⟩, ⟨areaIndex (2,7,8),true,(57249/500000)⟩, ⟨areaIndex (0,1,7),true,(25161/200000)⟩,
   ⟨areaIndex (3,7,9),true,(32989/200000)⟩, ⟨areaIndex (3,5,7),false,(119739/200000)⟩, ⟨areaIndex (2,7,9),true,(130467/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(43061/200000)⟩, ⟨areaIndex (2,3,8),false,(445669/1000000)⟩, ⟨areaIndex (0,5,8),true,(6059/31250)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 0,[360, 11, 329],⟨areaIndex (0,3,5),true,(23743/62500)⟩⟩, .regular ⟨.polynomial 21,[362, 356, 7],⟨areaIndex (0,3,9),true,(70189/200000)⟩⟩,
   .regular ⟨.polynomial 25,[340, 10, 323],⟨areaIndex (2,5,9),true,(316467/1000000)⟩⟩, .regular ⟨.polynomial 35,[335, 16, 326],⟨areaIndex (3,4,9),true,(291447/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[333, 331, 7],⟨areaIndex (3,5,7),true,(15649/50000)⟩⟩, .regular ⟨.polynomial 36,[334, 18, 28],⟨areaIndex (3,5,9),true,(44901/125000)⟩⟩,
   .regular ⟨.polynomial 3,[44, 34, 358, 357, 312],⟨areaIndex (1,2,3),true,(1029/8000)⟩⟩, .regular ⟨.polynomial 28,[367, 1, 5, 336, 321],⟨areaIndex (3,8,9),true,(26363/250000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 4, 359, 349, 24],⟨areaIndex (1,3,9),true,(147379/1000000)⟩⟩, .regular ⟨.polynomial 29,[375, 10, 8, 26, 317],⟨areaIndex (0,2,5),true,(14613/125000)⟩⟩,
   .regular ⟨.polynomial 7,[27, 5, 360, 348, 292],⟨areaIndex (1,5,7),true,(57769/500000)⟩⟩, .regular ⟨.polynomial 32,[379, 349, 10, 64, 377, 20, 319],⟨areaIndex (0,2,7),true,(51183/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(51183/500000)⟩, ⟨areaIndex (1,5,7),true,(57769/500000)⟩, ⟨areaIndex (0,2,5),true,(14613/125000)⟩,
   ⟨areaIndex (1,3,9),true,(147379/1000000)⟩, ⟨areaIndex (3,8,9),true,(26363/250000)⟩, ⟨areaIndex (1,2,3),true,(1029/8000)⟩,
   ⟨areaIndex (3,5,9),true,(44901/125000)⟩, ⟨areaIndex (3,5,7),true,(15649/50000)⟩, ⟨areaIndex (3,4,9),true,(291447/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(316467/1000000)⟩, ⟨areaIndex (0,3,9),true,(70189/200000)⟩, ⟨areaIndex (0,3,5),true,(23743/62500)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 12,[346, 14, 48, 4, 13, 335, 28],⟨areaIndex (5,8,9),true,(40193/250000)⟩⟩, .regular ⟨.polynomial 37,[1, 374, 22],⟨areaIndex (0,2,3),true,(410671/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[296, 352, 9],⟨areaIndex (2,3,7),false,(25051/50000)⟩⟩, .regular ⟨.polynomial 33,[347, 7, 338],⟨areaIndex (3,4,9),true,(72863/250000)⟩⟩,
   .regular ⟨.polynomial 15,[345, 8, 3],⟨areaIndex (3,5,9),true,(44903/125000)⟩⟩, .regular ⟨.polynomial 38,[10],⟨areaIndex (1,2,5),true,(1029/8000)⟩⟩,
   .regular ⟨.polynomial 17,[19],⟨areaIndex (3,4,5),false,(71413/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[333, 348, 30, 379, 5, 20],⟨areaIndex (2,3,8),true,(10441/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[334, 349, 31, 380, 10, 302],⟨areaIndex (2,5,8),false,(155069/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[335, 350, 32, 381, 19, 4],⟨areaIndex (3,8,9),true,(52727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[331, 354, 59, 317, 388, 21, 381],⟨areaIndex (0,5,8),true,(24241/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[300, 26, 368, 12, 16, 24, 3],⟨areaIndex (2,3,7),true,(8613/40000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(8613/40000)⟩, ⟨areaIndex (0,5,8),true,(24241/125000)⟩, ⟨areaIndex (3,8,9),true,(52727/500000)⟩,
   ⟨areaIndex (2,5,8),false,(155069/250000)⟩, ⟨areaIndex (2,3,8),true,(10441/62500)⟩, ⟨areaIndex (3,4,5),false,(71413/250000)⟩,
   ⟨areaIndex (1,2,5),true,(1029/8000)⟩, ⟨areaIndex (3,5,9),true,(44903/125000)⟩, ⟨areaIndex (3,4,9),true,(72863/250000)⟩,
   ⟨areaIndex (2,3,7),false,(25051/50000)⟩, ⟨areaIndex (0,2,3),true,(410671/1000000)⟩, ⟨areaIndex (5,8,9),true,(40193/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[301, 27, 369, 13, 376, 21, 26],⟨areaIndex (2,7,9),true,(32619/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[307, 20, 363, 1, 7, 375],⟨areaIndex (1,5,7),true,(14443/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[308, 21, 364, 2, 308],⟨areaIndex (3,5,7),false,(23947/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[329, 84, 365, 366, 43, 8],⟨areaIndex (3,4,7),false,(522129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[330, 85, 366, 367, 369, 12, 11],⟨areaIndex (3,7,9),true,(164951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 32, 33, 367, 398, 395, 29],⟨areaIndex (0,1,7),true,(62903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[331, 353, 8, 362, 6, 369, 5],⟨areaIndex (2,7,8),true,(57251/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 34, 358, 360, 372, 28, 6],⟨areaIndex (2,8,9),true,(26707/200000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 359],⟨areaIndex (2,3,5),true,(44647/62500)⟩⟩, .regular ⟨.polynomial 20,[3, 389, 378],⟨areaIndex (0,1,8),true,(155903/500000)⟩⟩,
   .regular ⟨.polynomial 0,[394, 11, 363],⟨areaIndex (0,3,5),true,(47491/125000)⟩⟩, .regular ⟨.polynomial 21,[396, 390, 6],⟨areaIndex (0,3,9),true,(350951/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(350951/1000000)⟩, ⟨areaIndex (0,3,5),true,(47491/125000)⟩, ⟨areaIndex (0,1,8),true,(155903/500000)⟩,
   ⟨areaIndex (2,3,5),true,(44647/62500)⟩, ⟨areaIndex (2,8,9),true,(26707/200000)⟩, ⟨areaIndex (2,7,8),true,(57251/500000)⟩,
   ⟨areaIndex (0,1,7),true,(62903/500000)⟩, ⟨areaIndex (3,7,9),true,(164951/1000000)⟩, ⟨areaIndex (3,4,7),false,(522129/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(23947/40000)⟩, ⟨areaIndex (1,5,7),true,(14443/125000)⟩, ⟨areaIndex (2,7,9),true,(32619/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 25,[374, 11, 357],⟨areaIndex (2,5,9),true,(79119/250000)⟩⟩, .regular ⟨.polynomial 35,[369, 15, 360],⟨areaIndex (3,4,9),true,(145727/500000)⟩⟩,
   .regular ⟨.polynomial 36,[367, 16, 25],⟨areaIndex (3,5,9),true,(179613/500000)⟩⟩, .regular ⟨.polynomial 3,[77, 30, 391, 390, 345],⟨areaIndex (1,2,3),true,(12863/100000)⟩⟩,
   .regular ⟨.polynomial 28,[400, 1, 4, 369, 354],⟨areaIndex (3,8,9),true,(21091/200000)⟩⟩, .regular ⟨.polynomial 6,[1, 3, 392, 382, 57],⟨areaIndex (1,3,9),true,(73691/500000)⟩⟩,
   .regular ⟨.polynomial 29,[408, 9, 7, 24, 350],⟨areaIndex (0,2,5),true,(116917/1000000)⟩⟩, .regular ⟨.polynomial 9,[370, 25, 388, 10, 338, 381, 22],⟨areaIndex (1,3,7),true,(75367/500000)⟩⟩,
   .regular ⟨.polynomial 32,[412, 382, 9, 97, 410, 20, 352],⟨areaIndex (0,2,7),true,(102373/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 368, 8, 377, 386, 369, 345],⟨areaIndex (2,4,8),true,(32379/250000)⟩⟩,
   .regular ⟨.polynomial 12,[380, 14, 82, 5, 13, 369, 62],⟨areaIndex (5,8,9),true,(6431/40000)⟩⟩, .regular ⟨.polynomial 37,[2, 408, 23],⟨areaIndex (0,2,3),true,(205349/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(205349/500000)⟩, ⟨areaIndex (5,8,9),true,(6431/40000)⟩, ⟨areaIndex (2,4,8),true,(32379/250000)⟩,
   ⟨areaIndex (0,2,7),true,(102373/1000000)⟩, ⟨areaIndex (1,3,7),true,(75367/500000)⟩, ⟨areaIndex (0,2,5),true,(116917/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(73691/500000)⟩, ⟨areaIndex (3,8,9),true,(21091/200000)⟩, ⟨areaIndex (1,2,3),true,(12863/100000)⟩,
   ⟨areaIndex (3,5,9),true,(179613/500000)⟩, ⟨areaIndex (3,4,9),true,(145727/500000)⟩, ⟨areaIndex (2,5,9),true,(79119/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 15,[377, 7, 1],⟨areaIndex (3,5,9),true,(35923/100000)⟩⟩, .regular ⟨.polynomial 38,[9],⟨areaIndex (1,2,5),true,(12863/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[364, 379, 27, 410, 2, 17],⟨areaIndex (2,3,8),true,(167061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[365, 380, 28, 411, 8, 333],⟨areaIndex (2,5,8),false,(310137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[366, 381, 29, 412, 16, 3],⟨areaIndex (3,8,9),true,(6591/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[362, 87, 400, 9, 419, 18, 412],⟨areaIndex (0,5,7),true,(124337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[363, 386, 91, 349, 420, 19, 413],⟨areaIndex (0,5,8),true,(96971/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[332, 58, 400, 29, 15, 22, 4],⟨areaIndex (2,3,7),true,(21533/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[333, 59, 401, 30, 408, 19, 24],⟨areaIndex (2,7,9),true,(65239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[339, 52, 395, 1, 7, 407],⟨areaIndex (1,5,7),true,(57773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[30, 107, 385, 390, 18, 96, 111],⟨areaIndex (1,2,8),true,(77211/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[360, 382, 6, 391, 3, 398, 2],⟨areaIndex (2,7,8),true,(114503/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(114503/1000000)⟩, ⟨areaIndex (1,2,8),true,(77211/500000)⟩, ⟨areaIndex (1,5,7),true,(57773/500000)⟩,
   ⟨areaIndex (2,7,9),true,(65239/500000)⟩, ⟨areaIndex (2,3,7),true,(21533/100000)⟩, ⟨areaIndex (0,5,8),true,(96971/500000)⟩,
   ⟨areaIndex (0,5,7),true,(124337/1000000)⟩, ⟨areaIndex (3,8,9),true,(6591/62500)⟩, ⟨areaIndex (2,5,8),false,(310137/500000)⟩,
   ⟨areaIndex (2,3,8),true,(167061/1000000)⟩, ⟨areaIndex (1,2,5),true,(12863/100000)⟩, ⟨areaIndex (3,5,9),true,(35923/100000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 19,[0, 387],⟨areaIndex (2,3,5),true,(714353/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 422, 5],⟨areaIndex (0,2,3),true,(410703/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[422, 7, 391],⟨areaIndex (0,3,5),true,(189971/500000)⟩⟩, .regular ⟨.polynomial 44,[5, 408, 66],⟨areaIndex (1,5,8),true,(167763/500000)⟩⟩,
   .regular ⟨.polynomial 3,[102, 22, 416, 415, 370],⟨areaIndex (1,2,3),true,(128631/1000000)⟩⟩, .regular ⟨.polynomial 5,[3, 394, 425, 4, 379],⟨areaIndex (2,3,8),true,(83531/500000)⟩⟩,
   .regular ⟨.polynomial 29,[432, 5, 3, 16, 374],⟨areaIndex (0,2,5),true,(116921/1000000)⟩⟩, .regular ⟨.polynomial 30,[418, 13, 401, 37, 415, 428, 375],⟨areaIndex (0,4,7),true,(22673/200000)⟩⟩,
   .regular ⟨.polynomial 11,[436, 392, 5, 105, 434, 400, 376],⟨areaIndex (0,4,8),true,(80153/500000)⟩⟩, .regular ⟨.polynomial 45,[429, 0, 401],⟨areaIndex (0,3,4),true,(173153/500000)⟩⟩,
   .regular ⟨.polynomial 46,[4, 24, 402],⟨areaIndex (2,3,4),true,(194789/500000)⟩⟩, .regular ⟨.polynomial 38,[6],⟨areaIndex (1,2,5),true,(128631/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(128631/1000000)⟩, ⟨areaIndex (2,3,4),true,(194789/500000)⟩, ⟨areaIndex (0,3,4),true,(173153/500000)⟩,
   ⟨areaIndex (0,4,8),true,(80153/500000)⟩, ⟨areaIndex (0,4,7),true,(22673/200000)⟩, ⟨areaIndex (0,2,5),true,(116921/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(83531/500000)⟩, ⟨areaIndex (1,2,3),true,(128631/1000000)⟩, ⟨areaIndex (1,5,8),true,(167763/500000)⟩,
   ⟨areaIndex (0,3,5),true,(189971/500000)⟩, ⟨areaIndex (0,2,3),true,(410703/1000000)⟩, ⟨areaIndex (2,3,5),true,(714353/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[349, 75, 417, 14, 7, 11, 6],⟨areaIndex (2,3,7),true,(215331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,8, false⟩,[355, 68, 411, 0, 21, 402],⟨areaIndex (5,7,8),false,(399879/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(399879/1000000)⟩, ⟨areaIndex (2,3,7),true,(215331/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(38306039063/50000000000)⟩, ⟨areaIndex (0,1,4),true,(37123/250000)⟩, ⟨areaIndex (0,1,4),false,(509029/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(62903/500000)⟩, ⟨areaIndex (0,1,8),true,(155903/500000)⟩,
   ⟨areaIndex (0,2,3),false,(4363940719/5000000000)⟩, ⟨areaIndex (0,2,5),true,(116921/1000000)⟩, ⟨areaIndex (0,3,4),true,(173153/500000)⟩,
   ⟨areaIndex (0,3,5),true,(189971/500000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(22673/200000)⟩, ⟨areaIndex (0,4,8),true,(80153/500000)⟩, ⟨areaIndex (0,5,8),false,(88059/200000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(128631/1000000)⟩, ⟨areaIndex (1,2,3),false,(332088073/500000000)⟩,
   ⟨areaIndex (1,2,4),true,(305253/1000000)⟩, ⟨areaIndex (1,2,4),false,(366139/500000)⟩, ⟨areaIndex (1,2,5),true,(128631/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(119253/1000000)⟩, ⟨areaIndex (1,2,7),false,(467221/1000000)⟩, ⟨areaIndex (1,2,8),true,(77211/500000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,3,5),false,(246547561/250000000)⟩, ⟨areaIndex (1,3,7),false,(458943/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(16237/100000)⟩, ⟨areaIndex (1,3,8),false,(458943/1000000)⟩, ⟨areaIndex (1,4,5),true,(37123/250000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),false,(125527/400000)⟩, ⟨areaIndex (1,4,8),true,(59913/200000)⟩,
   ⟨areaIndex (1,5,8),true,(167763/500000)⟩, ⟨areaIndex (1,5,8),false,(339749/500000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(194789/500000)⟩, ⟨areaIndex (2,3,4),false,(69229/100000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),false,(25051/50000)⟩, ⟨areaIndex (2,3,8),true,(83531/500000)⟩, ⟨areaIndex (2,3,8),false,(445669/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(30771/100000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(32379/250000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(310137/500000)⟩, ⟨areaIndex (2,7,8),true,(114503/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(6143/20000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(59913/200000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(15649/50000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(12171/100000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(22713/200000)⟩, ⟨areaIndex (5,7,8),false,(399879/1000000)⟩]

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
  have hsub : exported.all (state31.contains) = true := by decide +kernel
  intro e he
  exact hb32 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmplhStage2
