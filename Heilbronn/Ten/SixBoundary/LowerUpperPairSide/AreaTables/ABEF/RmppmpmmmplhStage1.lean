module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmmmpLH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmplhStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((74741/200000),(627547/1000000)), ((37123/250000),(509029/1000000)), ((226421/500000),(88077/100000)), ((436871/1000000),(907/1000)), ((37123/250000),(509029/1000000)), ((373081/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((60373/250000),(924619/2000000)), ((344051/1000000),(663741/1000000)), ((22379/50000),(907/1000)), ((7734/15625),(27043/31250)), ((71/100),(1)), ((127/1000),(278841/500000))]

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
  [⟨areaIndex (3,4,9),false,(269979/390625)⟩, ⟨areaIndex (2,4,5),false,(301695495979/500000000000)⟩, ⟨areaIndex (2,3,5),false,(478942847/500000000)⟩,
   ⟨areaIndex (2,3,4),false,(16464069/20000000)⟩, ⟨areaIndex (1,5,9),false,(116789914443/125000000000)⟩, ⟨areaIndex (1,4,9),false,(212877/250000)⟩,
   ⟨areaIndex (1,3,5),false,(246547561/250000000)⟩, ⟨areaIndex (1,3,4),false,(212877/250000)⟩, ⟨areaIndex (0,5,9),false,(125259/200000)⟩,
   ⟨areaIndex (0,4,9),false,(150374999889/200000000000)⟩, ⟨areaIndex (0,3,5),false,(125259/200000)⟩, ⟨areaIndex (0,3,4),false,(77114419291/125000000000)⟩,
   ⟨areaIndex (0,2,8),false,(77865777733/100000000000)⟩, ⟨areaIndex (0,2,5),false,(11032436943/20000000000)⟩, ⟨areaIndex (0,2,3),false,(87368081881/100000000000)⟩,
   ⟨areaIndex (0,1,3),false,(769796681137/1000000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(37123/250000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(100577304443/250000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(37123/250000)⟩,
   ⟨areaIndex (0,1,3),true,(47885580709/125000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (269979/390625) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (301695495979/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (478942847/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (16464069/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (116789914443/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (77865777733/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (87368081881/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (769796681137/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (100577304443/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 4 0 3 5 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 5 1 3 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 4 7 2 3 5 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 8 0 1 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 8 9 2 3 4 5

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,5,7,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,5,8,9)

def clause14 : Clause := [(relation14.index facts false).getD []]

def terms15 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def relation19 : Relation := .fan (0,1,8) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,3,5) 8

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

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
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
   clause38_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 37, 24],⟨areaIndex (2,5,8),false,(385943/500000)⟩⟩, .regular ⟨.polynomial 1,[65, 46, 62, 50, 16],⟨areaIndex (1,2,5),true,(47539/500000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 46, 49, 48, 7],⟨areaIndex (1,2,3),true,(106269/1000000)⟩⟩, .regular ⟨.polynomial 3,[66, 30, 58, 49, 14],⟨areaIndex (1,3,8),true,(16237/100000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 28, 59, 42, 14],⟨areaIndex (2,3,8),true,(162793/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 31, 51, 41, 8],⟨areaIndex (1,3,9),true,(5721/50000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 31, 51, 39, 8],⟨areaIndex (1,5,7),true,(2971/31250)⟩⟩, .regular ⟨.polynomial 7,[64, 48, 31, 69, 62, 50, 14],⟨areaIndex (0,5,8),true,(123851/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[30, 6, 48, 46, 4, 41, 7],⟨areaIndex (1,3,7),true,(57317/500000)⟩⟩, .regular ⟨.polynomial 9,[32, 43, 41, 37, 45, 29, 11],⟨areaIndex (4,7,9),true,(5869/50000)⟩⟩,
   .regular ⟨.polynomial 10,[73, 29, 67, 51, 71, 37, 16],⟨areaIndex (0,4,8),true,(61913/500000)⟩⟩, .regular ⟨.polynomial 11,[40, 41, 46, 32, 49, 29, 14],⟨areaIndex (5,8,9),true,(120429/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(120429/1000000)⟩, ⟨areaIndex (0,4,8),true,(61913/500000)⟩, ⟨areaIndex (4,7,9),true,(5869/50000)⟩,
   ⟨areaIndex (1,3,7),true,(57317/500000)⟩, ⟨areaIndex (0,5,8),true,(123851/1000000)⟩, ⟨areaIndex (1,5,7),true,(2971/31250)⟩,
   ⟨areaIndex (1,3,9),true,(5721/50000)⟩, ⟨areaIndex (2,3,8),true,(162793/1000000)⟩, ⟨areaIndex (1,3,8),true,(16237/100000)⟩,
   ⟨areaIndex (1,2,3),true,(106269/1000000)⟩, ⟨areaIndex (1,2,5),true,(47539/500000)⟩, ⟨areaIndex (2,5,8),false,(385943/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[67, 4, 36],⟨areaIndex (0,3,5),true,(309851/1000000)⟩⟩, .regular ⟨.polynomial 13,[6, 53, 30],⟨areaIndex (1,5,8),true,(17567/62500)⟩⟩,
   .regular ⟨.polynomial 14,[38, 35, 2],⟨areaIndex (3,5,9),true,(306429/1000000)⟩⟩, .support 15 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [63, 16] ⟨areaIndex (1,2,5),true,(57219/500000)⟩,
   .regular ⟨.polynomial 16,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 17,[52],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[30, 49, 69, 76, 72, 53, 37],⟨areaIndex (4,5,7),true,(23043/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,2, true⟩,[29, 43, 11, 74, 33, 32],⟨areaIndex (0,2,8),false,(696123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[30, 44, 12, 75, 82, 27, 63],⟨areaIndex (1,4,8),false,(138631/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[31, 45, 13, 76, 82, 27],⟨areaIndex (1,5,8),false,(339749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[32, 46, 14, 77, 81, 5],⟨areaIndex (2,5,8),false,(311913/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[32, 13, 73, 76, 87, 71, 70],⟨areaIndex (1,2,7),true,(58003/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(58003/500000)⟩, ⟨areaIndex (2,5,8),false,(311913/500000)⟩, ⟨areaIndex (1,5,8),false,(339749/500000)⟩,
   ⟨areaIndex (1,4,8),false,(138631/250000)⟩, ⟨areaIndex (0,2,8),false,(696123/1000000)⟩, ⟨areaIndex (4,5,7),true,(23043/200000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(57219/500000)⟩,
   ⟨areaIndex (3,5,9),true,(306429/1000000)⟩, ⟨areaIndex (1,5,8),true,(17567/62500)⟩, ⟨areaIndex (0,3,5),true,(309851/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[32, 40, 74, 76, 13, 43, 42],⟨areaIndex (4,7,8),true,(97577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[32, 53, 67, 16, 86, 12, 79],⟨areaIndex (0,5,7),true,(29171/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[33, 54, 68, 17, 71, 69],⟨areaIndex (1,5,7),true,(95787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[34, 54, 68, 23, 88, 14, 81],⟨areaIndex (0,5,8),true,(41013/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[34, 52, 14, 24, 75, 64, 60],⟨areaIndex (2,8,9),true,(123623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[8, 4, 69, 71, 75, 25],⟨areaIndex (1,3,7),true,(143623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[8, 47, 70, 3, 27, 68, 25],⟨areaIndex (2,3,7),true,(194677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[9, 48, 71, 4, 78, 63, 2],⟨areaIndex (2,7,9),true,(122773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[36, 48, 71, 5, 73, 51, 50],⟨areaIndex (4,7,8),true,(55757/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[16, 58, 66, 2, 97, 96, 94],⟨areaIndex (0,1,7),true,(15343/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[35, 15, 67, 68, 17, 63],⟨areaIndex (3,5,7),false,(613077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[36, 16, 68, 69, 71, 61, 20],⟨areaIndex (3,7,9),true,(154563/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(154563/1000000)⟩, ⟨areaIndex (3,5,7),false,(613077/1000000)⟩, ⟨areaIndex (0,1,7),true,(15343/125000)⟩,
   ⟨areaIndex (4,7,8),true,(55757/500000)⟩, ⟨areaIndex (2,7,9),true,(122773/1000000)⟩, ⟨areaIndex (2,3,7),true,(194677/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(143623/1000000)⟩, ⟨areaIndex (2,8,9),true,(123623/1000000)⟩, ⟨areaIndex (0,5,8),true,(41013/250000)⟩,
   ⟨areaIndex (1,5,7),true,(95787/1000000)⟩, ⟨areaIndex (0,5,7),true,(29171/250000)⟩, ⟨areaIndex (4,7,8),true,(97577/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[36, 54, 57, 63, 5, 70, 4],⟨areaIndex (2,7,8),true,(110687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[37, 55, 58, 64, 62, 18, 53],⟨areaIndex (5,7,8),true,(121017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 60, 62, 74, 70, 6],⟨areaIndex (2,8,9),true,(125731/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 61],⟨areaIndex (2,3,5),true,(710537/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6, 91, 80],⟨areaIndex (0,1,8),true,(38593/125000)⟩⟩, .regular ⟨.polynomial 20,[96, 13, 65],⟨areaIndex (0,3,5),true,(87513/250000)⟩⟩,
   .regular ⟨.polynomial 21,[98, 92, 6],⟨areaIndex (0,3,9),true,(340563/1000000)⟩⟩, .regular ⟨.polynomial 22,[19, 85, 77],⟨areaIndex (1,2,4),true,(151003/500000)⟩⟩,
   .regular ⟨.polynomial 23,[86, 84, 11],⟨areaIndex (1,4,8),true,(148757/500000)⟩⟩, .regular ⟨.polynomial 24,[79, 78, 26],⟨areaIndex (2,4,5),true,(60243/200000)⟩⟩,
   .regular ⟨.polynomial 25,[79, 14, 62],⟨areaIndex (2,5,9),true,(308773/1000000)⟩⟩, .regular ⟨.polynomial 26,[74, 69, 14],⟨areaIndex (3,4,7),true,(148757/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(148757/500000)⟩, ⟨areaIndex (2,5,9),true,(308773/1000000)⟩, ⟨areaIndex (2,4,5),true,(60243/200000)⟩,
   ⟨areaIndex (1,4,8),true,(148757/500000)⟩, ⟨areaIndex (1,2,4),true,(151003/500000)⟩, ⟨areaIndex (0,3,9),true,(340563/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(87513/250000)⟩, ⟨areaIndex (0,1,8),true,(38593/125000)⟩, ⟨areaIndex (2,3,5),true,(710537/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(125731/1000000)⟩, ⟨areaIndex (5,7,8),true,(121017/1000000)⟩, ⟨areaIndex (2,7,8),true,(110687/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[72, 70, 10],⟨areaIndex (3,5,7),true,(307017/1000000)⟩⟩, .regular ⟨.polynomial 2,[5, 43, 96, 95, 54],⟨areaIndex (1,2,3),true,(58189/500000)⟩⟩,
   .regular ⟨.polynomial 4,[110, 74, 105, 10, 60],⟨areaIndex (2,3,8),true,(165249/1000000)⟩⟩, .regular ⟨.polynomial 28,[106, 36, 8, 75, 61],⟨areaIndex (3,8,9),true,(96073/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 78, 98, 88, 34],⟨areaIndex (1,3,9),true,(134551/1000000)⟩⟩, .regular ⟨.polynomial 29,[114, 13, 11, 37, 59],⟨areaIndex (0,2,5),true,(861/8000)⟩⟩,
   .regular ⟨.polynomial 6,[38, 5, 99, 87, 37],⟨areaIndex (1,5,7),true,(13737/125000)⟩⟩, .regular ⟨.polynomial 30,[101, 29, 84, 21, 98, 111, 61],⟨areaIndex (0,4,7),true,(10769/100000)⟩⟩,
   .regular ⟨.polynomial 31,[41, 32, 9, 26, 92, 1, 39],⟨areaIndex (1,7,9),true,(49677/500000)⟩⟩, .regular ⟨.polynomial 8,[79, 41, 97, 17, 53, 90, 34],⟨areaIndex (1,3,7),true,(147193/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[121, 91, 16, 34, 119, 27, 64],⟨areaIndex (0,2,7),true,(95661/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 93, 12, 11, 95, 40, 42],⟨areaIndex (4,7,9),true,(144517/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(144517/1000000)⟩, ⟨areaIndex (0,2,7),true,(95661/1000000)⟩, ⟨areaIndex (1,3,7),true,(147193/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(49677/500000)⟩, ⟨areaIndex (0,4,7),true,(10769/100000)⟩, ⟨areaIndex (1,5,7),true,(13737/125000)⟩,
   ⟨areaIndex (0,2,5),true,(861/8000)⟩, ⟨areaIndex (1,3,9),true,(134551/1000000)⟩, ⟨areaIndex (3,8,9),true,(96073/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(165249/1000000)⟩, ⟨areaIndex (1,2,3),true,(58189/500000)⟩, ⟨areaIndex (3,5,7),true,(307017/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 11,[89, 21, 14, 8, 20, 78, 42],⟨areaIndex (5,8,9),true,(37001/250000)⟩⟩, .regular ⟨.polynomial 33,[88, 9, 79],⟨areaIndex (3,4,9),true,(282073/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[86, 10, 1],⟨areaIndex (3,5,9),true,(337077/1000000)⟩⟩, .support 15 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [19, 64] ⟨areaIndex (1,2,5),true,(991/8000)⟩,
   .support 34 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [17, 72] ⟨areaIndex (0,2,9),true,(119737/1000000)⟩, .regular ⟨.polynomial 17,[19],⟨areaIndex (2,3,4),false,(139757/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[46, 29, 117, 7, 120, 20, 85],⟨areaIndex (4,5,7),true,(7551/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[77, 91, 39, 122, 13, 50],⟨areaIndex (2,5,8),false,(310827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[78, 92, 40, 123, 3, 104, 21],⟨areaIndex (2,8,9),true,(12901/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[79, 93, 41, 124, 26, 6],⟨areaIndex (3,8,9),true,(6289/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[79, 10, 120, 14, 134, 26, 117],⟨areaIndex (1,2,7),true,(29713/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[78, 23, 113, 13, 132, 29, 125],⟨areaIndex (0,5,7),true,(60537/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(60537/500000)⟩, ⟨areaIndex (1,2,7),true,(29713/250000)⟩, ⟨areaIndex (3,8,9),true,(6289/62500)⟩,
   ⟨areaIndex (2,8,9),true,(12901/100000)⟩, ⟨areaIndex (2,5,8),false,(310827/500000)⟩, ⟨areaIndex (4,5,7),true,(7551/62500)⟩,
   ⟨areaIndex (2,3,4),false,(139757/200000)⟩, ⟨areaIndex (0,2,9),true,(119737/1000000)⟩, ⟨areaIndex (1,2,5),true,(991/8000)⟩,
   ⟨areaIndex (3,5,9),true,(337077/1000000)⟩, ⟨areaIndex (3,4,9),true,(282073/1000000)⟩, ⟨areaIndex (5,8,9),true,(37001/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[79, 99, 27, 68, 133, 30, 126],⟨areaIndex (0,5,8),true,(182813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[51, 35, 113, 18, 23, 33, 22],⟨areaIndex (2,3,7),true,(205601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[52, 36, 114, 19, 121, 27, 5],⟨areaIndex (2,7,9),true,(25671/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[79, 91, 18, 20, 30, 94, 93],⟨areaIndex (4,7,8),true,(28339/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[59, 27, 109, 2, 59],⟨areaIndex (3,5,7),false,(608399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[78, 10, 110, 111, 113, 15, 14],⟨areaIndex (3,7,9),true,(1997/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 40, 41, 111, 142, 139, 37],⟨areaIndex (0,1,7),true,(5011/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[79, 97, 9, 106, 5, 113, 4],⟨areaIndex (2,7,8),true,(28227/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[80, 98, 10, 107, 31, 13, 96],⟨areaIndex (5,7,8),true,(125847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 0, 103, 105, 117, 34, 6],⟨areaIndex (2,8,9),true,(131387/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 104],⟨areaIndex (2,3,5),true,(356379/500000)⟩⟩, .regular ⟨.polynomial 19,[4, 134, 123],⟨areaIndex (0,1,8),true,(12451/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(12451/40000)⟩, ⟨areaIndex (2,3,5),true,(356379/500000)⟩, ⟨areaIndex (2,8,9),true,(131387/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(125847/1000000)⟩, ⟨areaIndex (2,7,8),true,(28227/250000)⟩, ⟨areaIndex (0,1,7),true,(5011/40000)⟩,
   ⟨areaIndex (3,7,9),true,(1997/12500)⟩, ⟨areaIndex (3,5,7),false,(608399/1000000)⟩, ⟨areaIndex (4,7,8),true,(28339/250000)⟩,
   ⟨areaIndex (2,7,9),true,(25671/200000)⟩, ⟨areaIndex (2,3,7),true,(205601/1000000)⟩, ⟨areaIndex (0,5,8),true,(182813/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[139, 11, 108],⟨areaIndex (0,3,5),true,(368813/1000000)⟩⟩, .regular ⟨.polynomial 21,[141, 135, 7],⟨areaIndex (0,3,9),true,(2161/6250)⟩⟩,
   .regular ⟨.polynomial 22,[15, 128, 120],⟨areaIndex (1,2,4),true,(76213/250000)⟩⟩, .regular ⟨.polynomial 23,[129, 127, 11],⟨areaIndex (1,4,8),true,(74839/250000)⟩⟩,
   .regular ⟨.polynomial 24,[122, 121, 21],⟨areaIndex (2,4,5),true,(4794/15625)⟩⟩, .regular ⟨.polynomial 25,[122, 14, 105],⟨areaIndex (2,5,9),true,(62871/200000)⟩⟩,
   .regular ⟨.polynomial 26,[117, 112, 14],⟨areaIndex (3,4,7),true,(74839/250000)⟩⟩, .regular ⟨.polynomial 35,[118, 21, 109],⟨areaIndex (3,4,9),true,(8957/31250)⟩⟩,
   .regular ⟨.polynomial 27,[116, 114, 11],⟨areaIndex (3,5,7),true,(311847/1000000)⟩⟩, .regular ⟨.polynomial 36,[117, 23, 32],⟨areaIndex (3,5,9),true,(85407/250000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 41, 141, 140, 99],⟨areaIndex (1,2,3),true,(1937/15625)⟩⟩, .regular ⟨.polynomial 4,[155, 119, 150, 12, 105],⟨areaIndex (2,3,8),true,(82789/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(82789/500000)⟩, ⟨areaIndex (1,2,3),true,(1937/15625)⟩, ⟨areaIndex (3,5,9),true,(85407/250000)⟩,
   ⟨areaIndex (3,5,7),true,(311847/1000000)⟩, ⟨areaIndex (3,4,9),true,(8957/31250)⟩, ⟨areaIndex (3,4,7),true,(74839/250000)⟩,
   ⟨areaIndex (2,5,9),true,(62871/200000)⟩, ⟨areaIndex (2,4,5),true,(4794/15625)⟩, ⟨areaIndex (1,4,8),true,(74839/250000)⟩,
   ⟨areaIndex (1,2,4),true,(76213/250000)⟩, ⟨areaIndex (0,3,9),true,(2161/6250)⟩, ⟨areaIndex (0,3,5),true,(368813/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 28,[151, 2, 10, 120, 106],⟨areaIndex (3,8,9),true,(102071/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 5, 143, 133, 31],⟨areaIndex (1,3,9),true,(143211/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[159, 15, 13, 34, 104],⟨areaIndex (0,2,5),true,(113541/1000000)⟩⟩, .regular ⟨.polynomial 6,[35, 6, 144, 132, 82],⟨areaIndex (1,5,7),true,(91/800)⟩⟩,
   .regular ⟨.polynomial 30,[146, 28, 129, 21, 143, 156, 106],⟨areaIndex (0,4,7),true,(55509/500000)⟩⟩, .regular ⟨.polynomial 31,[7, 30, 11, 43, 137, 1, 84],⟨areaIndex (1,7,9),true,(21489/200000)⟩⟩,
   .regular ⟨.polynomial 8,[124, 38, 142, 19, 98, 135, 34],⟨areaIndex (1,3,7),true,(149451/1000000)⟩⟩, .regular ⟨.polynomial 32,[166, 136, 18, 32, 164, 29, 109],⟨areaIndex (0,2,7),true,(49981/500000)⟩⟩,
   .regular ⟨.polynomial 9,[10, 138, 14, 13, 140, 37, 87],⟨areaIndex (4,7,9),true,(15117/100000)⟩⟩, .regular ⟨.polynomial 11,[134, 23, 16, 8, 22, 123, 39],⟨areaIndex (5,8,9),true,(78581/500000)⟩⟩,
   .regular ⟨.polynomial 33,[133, 9, 124],⟨areaIndex (3,4,9),true,(288071/1000000)⟩⟩, .regular ⟨.polynomial 14,[131, 10, 1],⟨areaIndex (3,5,9),true,(352233/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(352233/1000000)⟩, ⟨areaIndex (3,4,9),true,(288071/1000000)⟩, ⟨areaIndex (5,8,9),true,(78581/500000)⟩,
   ⟨areaIndex (4,7,9),true,(15117/100000)⟩, ⟨areaIndex (0,2,7),true,(49981/500000)⟩, ⟨areaIndex (1,3,7),true,(149451/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(21489/200000)⟩, ⟨areaIndex (0,4,7),true,(55509/500000)⟩, ⟨areaIndex (1,5,7),true,(91/800)⟩,
   ⟨areaIndex (0,2,5),true,(113541/1000000)⟩, ⟨areaIndex (1,3,9),true,(143211/1000000)⟩, ⟨areaIndex (3,8,9),true,(102071/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.support 15 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [21, 109] ⟨areaIndex (1,2,5),true,(62521/500000)⟩, .regular ⟨.polynomial 17,[20],⟨areaIndex (2,3,4),false,(10831/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[90, 30, 161, 6, 164, 21, 129],⟨areaIndex (4,5,7),true,(24313/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[121, 135, 38, 166, 12, 94],⟨areaIndex (2,5,8),false,(24831/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[122, 136, 39, 167, 26, 4],⟨areaIndex (3,8,9),true,(51823/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[122, 8, 163, 12, 177, 26, 160],⟨areaIndex (1,2,7),true,(29801/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[121, 23, 156, 11, 175, 29, 168],⟨areaIndex (0,5,7),true,(123123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[122, 142, 27, 111, 176, 30, 169],⟨areaIndex (0,5,8),true,(47491/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[94, 35, 156, 16, 21, 33, 20],⟨areaIndex (2,3,7),true,(105759/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[95, 36, 157, 17, 164, 27, 35],⟨areaIndex (2,7,9),true,(64861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[122, 134, 16, 18, 30, 137, 136],⟨areaIndex (4,7,8),true,(5677/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[102, 26, 152, 2, 102],⟨areaIndex (3,5,7),false,(301241/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(301241/500000)⟩, ⟨areaIndex (4,7,8),true,(5677/50000)⟩, ⟨areaIndex (2,7,9),true,(64861/500000)⟩,
   ⟨areaIndex (2,3,7),true,(105759/500000)⟩, ⟨areaIndex (0,5,8),true,(47491/250000)⟩, ⟨areaIndex (0,5,7),true,(123123/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(29801/250000)⟩, ⟨areaIndex (3,8,9),true,(51823/500000)⟩, ⟨areaIndex (2,5,8),false,(24831/40000)⟩,
   ⟨areaIndex (4,5,7),true,(24313/200000)⟩, ⟨areaIndex (2,3,4),false,(10831/15625)⟩, ⟨areaIndex (1,2,5),true,(62521/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[121, 9, 153, 154, 156, 13, 12],⟨areaIndex (3,7,9),true,(163021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 40, 41, 154, 185, 182, 37],⟨areaIndex (0,1,7),true,(1257/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[122, 140, 9, 149, 5, 156, 4],⟨areaIndex (2,7,8),true,(3559/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[123, 141, 10, 150, 30, 12, 139],⟨areaIndex (5,7,8),true,(126731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 0, 146, 148, 160, 34, 6],⟨areaIndex (2,8,9),true,(132837/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 147],⟨areaIndex (2,3,5),true,(356869/500000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 177, 166],⟨areaIndex (0,1,8),true,(3117/10000)⟩⟩, .regular ⟨.polynomial 20,[182, 11, 151],⟨areaIndex (0,3,5),true,(93991/250000)⟩⟩,
   .regular ⟨.polynomial 21,[184, 178, 7],⟨areaIndex (0,3,9),true,(349021/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 171, 163],⟨areaIndex (1,2,4),true,(76301/250000)⟩⟩,
   .regular ⟨.polynomial 23,[172, 170, 11],⟨areaIndex (1,4,8),true,(14977/50000)⟩⟩, .regular ⟨.polynomial 24,[165, 164, 20],⟨areaIndex (2,4,5),true,(61513/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(61513/200000)⟩, ⟨areaIndex (1,4,8),true,(14977/50000)⟩, ⟨areaIndex (1,2,4),true,(76301/250000)⟩,
   ⟨areaIndex (0,3,9),true,(349021/1000000)⟩, ⟨areaIndex (0,3,5),true,(93991/250000)⟩, ⟨areaIndex (0,1,8),true,(3117/10000)⟩,
   ⟨areaIndex (2,3,5),true,(356869/500000)⟩, ⟨areaIndex (2,8,9),true,(132837/1000000)⟩, ⟨areaIndex (5,7,8),true,(126731/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(3559/31250)⟩, ⟨areaIndex (0,1,7),true,(1257/10000)⟩, ⟨areaIndex (3,7,9),true,(163021/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 25,[165, 14, 148],⟨areaIndex (2,5,9),true,(157861/500000)⟩⟩, .regular ⟨.polynomial 26,[160, 155, 14],⟨areaIndex (3,4,7),true,(14977/50000)⟩⟩,
   .regular ⟨.polynomial 35,[161, 21, 152],⟨areaIndex (3,4,9),true,(144823/500000)⟩⟩, .regular ⟨.polynomial 27,[159, 157, 11],⟨areaIndex (3,5,7),true,(312731/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[160, 23, 30],⟨areaIndex (3,5,9),true,(22113/62500)⟩⟩, .regular ⟨.polynomial 2,[7, 39, 184, 183, 142],⟨areaIndex (1,2,3),true,(15891/125000)⟩⟩,
   .regular ⟨.polynomial 28,[193, 1, 9, 162, 148],⟨areaIndex (3,8,9),true,(26091/250000)⟩⟩, .regular ⟨.polynomial 5,[1, 4, 185, 175, 29],⟨areaIndex (1,3,9),true,(146229/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[201, 14, 12, 31, 146],⟨areaIndex (0,2,5),true,(3593/31250)⟩⟩, .regular ⟨.polynomial 6,[32, 5, 186, 174, 124],⟨areaIndex (1,5,7),true,(114273/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[188, 27, 171, 20, 185, 198, 148],⟨areaIndex (0,4,7),true,(9/80)⟩⟩, .regular ⟨.polynomial 31,[6, 29, 10, 40, 179, 1, 126],⟨areaIndex (1,7,9),true,(689/6250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(689/6250)⟩, ⟨areaIndex (0,4,7),true,(9/80)⟩, ⟨areaIndex (1,5,7),true,(114273/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(3593/31250)⟩, ⟨areaIndex (1,3,9),true,(146229/1000000)⟩, ⟨areaIndex (3,8,9),true,(26091/250000)⟩,
   ⟨areaIndex (1,2,3),true,(15891/125000)⟩, ⟨areaIndex (3,5,9),true,(22113/62500)⟩, ⟨areaIndex (3,5,7),true,(312731/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(144823/500000)⟩, ⟨areaIndex (3,4,7),true,(14977/50000)⟩, ⟨areaIndex (2,5,9),true,(157861/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 8,[166, 35, 184, 18, 140, 177, 32],⟨areaIndex (1,3,7),true,(29997/200000)⟩⟩, .regular ⟨.polynomial 32,[208, 178, 17, 31, 206, 28, 151],⟨areaIndex (0,2,7),true,(25379/250000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 180, 13, 12, 182, 35, 129],⟨areaIndex (4,7,9),true,(153011/1000000)⟩⟩, .regular ⟨.polynomial 11,[176, 22, 15, 8, 21, 165, 37],⟨areaIndex (5,8,9),true,(31977/200000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 204, 31],⟨areaIndex (0,2,3),true,(203017/500000)⟩⟩, .regular ⟨.polynomial 33,[176, 10, 167],⟨areaIndex (3,4,9),true,(72591/250000)⟩⟩,
   .regular ⟨.polynomial 14,[174, 11, 2],⟨areaIndex (3,5,9),true,(357249/1000000)⟩⟩, .regular ⟨.polynomial 38,[13],⟨areaIndex (1,2,5),true,(15891/125000)⟩⟩,
   .regular ⟨.polynomial 17,[20],⟨areaIndex (2,3,4),false,(138487/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[133, 30, 204, 7, 207, 21, 172],⟨areaIndex (4,5,7),true,(24333/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[164, 178, 38, 209, 5, 28],⟨areaIndex (2,3,8),true,(166277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[165, 179, 39, 210, 14, 138],⟨areaIndex (2,5,8),false,(310281/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(310281/500000)⟩, ⟨areaIndex (2,3,8),true,(166277/1000000)⟩, ⟨areaIndex (4,5,7),true,(24333/200000)⟩,
   ⟨areaIndex (2,3,4),false,(138487/200000)⟩, ⟨areaIndex (1,2,5),true,(15891/125000)⟩, ⟨areaIndex (3,5,9),true,(357249/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(72591/250000)⟩, ⟨areaIndex (0,2,3),true,(203017/500000)⟩, ⟨areaIndex (5,8,9),true,(31977/200000)⟩,
   ⟨areaIndex (4,7,9),true,(153011/1000000)⟩, ⟨areaIndex (0,2,7),true,(25379/250000)⟩, ⟨areaIndex (1,3,7),true,(29997/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[166, 180, 40, 211, 27, 5],⟨areaIndex (3,8,9),true,(839/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[166, 10, 207, 14, 221, 27, 204],⟨areaIndex (1,2,7),true,(119247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[165, 24, 200, 13, 219, 30, 212],⟨areaIndex (0,5,7),true,(1936/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[166, 186, 28, 155, 220, 31, 213],⟨areaIndex (0,5,8),true,(192539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[138, 36, 200, 18, 22, 34, 5],⟨areaIndex (2,3,7),true,(106999/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[139, 37, 201, 19, 208, 28, 36],⟨areaIndex (2,7,9),true,(65091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[166, 178, 18, 20, 31, 181, 180],⟨areaIndex (4,7,8),true,(56779/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[146, 27, 196, 2, 146],⟨areaIndex (3,5,7),false,(300001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[165, 10, 197, 198, 200, 14, 13],⟨areaIndex (3,7,9),true,(164147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 41, 42, 198, 229, 226, 38],⟨areaIndex (0,1,7),true,(5031/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[166, 184, 9, 193, 5, 200, 4],⟨areaIndex (2,7,8),true,(28571/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[167, 185, 10, 194, 31, 13, 183],⟨areaIndex (5,7,8),true,(31729/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(31729/250000)⟩, ⟨areaIndex (2,7,8),true,(28571/250000)⟩, ⟨areaIndex (0,1,7),true,(5031/40000)⟩,
   ⟨areaIndex (3,7,9),true,(164147/1000000)⟩, ⟨areaIndex (3,5,7),false,(300001/500000)⟩, ⟨areaIndex (4,7,8),true,(56779/500000)⟩,
   ⟨areaIndex (2,7,9),true,(65091/500000)⟩, ⟨areaIndex (2,3,7),true,(106999/500000)⟩, ⟨areaIndex (0,5,8),true,(192539/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(1936/15625)⟩, ⟨areaIndex (1,2,7),true,(119247/1000000)⟩, ⟨areaIndex (3,8,9),true,(839/8000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 0, 190, 192, 204, 35, 6],⟨areaIndex (2,8,9),true,(33321/250000)⟩⟩, .regular ⟨.polynomial 18,[2, 191],⟨areaIndex (2,3,5),true,(357067/500000)⟩⟩,
   .regular ⟨.polynomial 19,[4, 221, 210],⟨areaIndex (0,1,8),true,(12471/40000)⟩⟩, .regular ⟨.polynomial 20,[226, 11, 195],⟨areaIndex (0,3,5),true,(378539/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[228, 222, 7],⟨areaIndex (0,3,9),true,(350147/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 215, 207],⟨areaIndex (1,2,4),true,(305247/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[216, 214, 11],⟨areaIndex (1,4,8),true,(149779/500000)⟩⟩, .regular ⟨.polynomial 24,[209, 208, 21],⟨areaIndex (2,4,5),true,(61533/200000)⟩⟩,
   .regular ⟨.polynomial 25,[209, 14, 192],⟨areaIndex (2,5,9),true,(158091/500000)⟩⟩, .regular ⟨.polynomial 26,[204, 199, 14],⟨areaIndex (3,4,7),true,(149779/500000)⟩⟩,
   .regular ⟨.polynomial 35,[205, 21, 196],⟨areaIndex (3,4,9),true,(2327/8000)⟩⟩, .regular ⟨.polynomial 27,[203, 201, 11],⟨areaIndex (3,5,7),true,(78229/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(78229/250000)⟩, ⟨areaIndex (3,4,9),true,(2327/8000)⟩, ⟨areaIndex (3,4,7),true,(149779/500000)⟩,
   ⟨areaIndex (2,5,9),true,(158091/500000)⟩, ⟨areaIndex (2,4,5),true,(61533/200000)⟩, ⟨areaIndex (1,4,8),true,(149779/500000)⟩,
   ⟨areaIndex (1,2,4),true,(305247/1000000)⟩, ⟨areaIndex (0,3,9),true,(350147/1000000)⟩, ⟨areaIndex (0,3,5),true,(378539/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(12471/40000)⟩, ⟨areaIndex (2,3,5),true,(357067/500000)⟩, ⟨areaIndex (2,8,9),true,(33321/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 36,[204, 23, 32],⟨areaIndex (3,5,9),true,(1118/3125)⟩⟩, .regular ⟨.polynomial 2,[7, 41, 228, 227, 186],⟨areaIndex (1,2,3),true,(128217/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[237, 1, 9, 206, 192],⟨areaIndex (3,8,9),true,(52559/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 4, 229, 219, 30],⟨areaIndex (1,3,9),true,(147071/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[245, 14, 12, 32, 190],⟨areaIndex (0,2,5),true,(116141/1000000)⟩⟩, .regular ⟨.polynomial 6,[33, 5, 230, 218, 168],⟨areaIndex (1,5,7),true,(115019/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[232, 27, 215, 20, 229, 242, 192],⟨areaIndex (0,4,7),true,(113057/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 29, 10, 42, 223, 1, 170],⟨areaIndex (1,7,9),true,(55557/500000)⟩⟩,
   .regular ⟨.polynomial 8,[210, 36, 228, 18, 184, 221, 32],⟨areaIndex (1,3,7),true,(18801/125000)⟩⟩, .regular ⟨.polynomial 32,[252, 222, 17, 31, 250, 28, 195],⟨areaIndex (0,2,7),true,(102077/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 224, 13, 12, 226, 36, 173],⟨areaIndex (4,7,9),true,(9599/62500)⟩⟩, .regular ⟨.polynomial 11,[220, 22, 15, 8, 21, 209, 38],⟨areaIndex (5,8,9),true,(160521/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(160521/1000000)⟩, ⟨areaIndex (4,7,9),true,(9599/62500)⟩, ⟨areaIndex (0,2,7),true,(102077/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(18801/125000)⟩, ⟨areaIndex (1,7,9),true,(55557/500000)⟩, ⟨areaIndex (0,4,7),true,(113057/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(115019/1000000)⟩, ⟨areaIndex (0,2,5),true,(116141/1000000)⟩, ⟨areaIndex (1,3,9),true,(147071/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(52559/500000)⟩, ⟨areaIndex (1,2,3),true,(128217/1000000)⟩, ⟨areaIndex (3,5,9),true,(1118/3125)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 37,[2, 248, 31],⟨areaIndex (0,2,3),true,(16363/40000)⟩⟩, .regular ⟨.polynomial 33,[220, 10, 211],⟨areaIndex (3,4,9),true,(145559/500000)⟩⟩,
   .regular ⟨.polynomial 14,[218, 11, 2],⟨areaIndex (3,5,9),true,(358639/1000000)⟩⟩, .regular ⟨.polynomial 38,[13],⟨areaIndex (1,2,5),true,(128217/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[20],⟨areaIndex (2,3,4),false,(138467/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[177, 30, 248, 7, 251, 21, 216],⟨areaIndex (4,5,7),true,(60839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[208, 222, 38, 253, 5, 28],⟨areaIndex (2,3,8),true,(166787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[209, 223, 39, 254, 14, 182],⟨areaIndex (2,5,8),false,(620389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[210, 224, 40, 255, 27, 5],⟨areaIndex (3,8,9),true,(105249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[210, 10, 251, 14, 265, 27, 248],⟨areaIndex (1,2,7),true,(29813/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[209, 24, 244, 13, 263, 30, 256],⟨areaIndex (0,5,7),true,(24837/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[210, 230, 28, 199, 264, 31, 257],⟨areaIndex (0,5,8),true,(193451/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(193451/1000000)⟩, ⟨areaIndex (0,5,7),true,(24837/200000)⟩, ⟨areaIndex (1,2,7),true,(29813/250000)⟩,
   ⟨areaIndex (3,8,9),true,(105249/1000000)⟩, ⟨areaIndex (2,5,8),false,(620389/1000000)⟩, ⟨areaIndex (2,3,8),true,(166787/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(60839/500000)⟩, ⟨areaIndex (2,3,4),false,(138467/200000)⟩, ⟨areaIndex (1,2,5),true,(128217/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(358639/1000000)⟩, ⟨areaIndex (3,4,9),true,(145559/500000)⟩, ⟨areaIndex (0,2,3),true,(16363/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[182, 36, 244, 18, 22, 34, 5],⟨areaIndex (2,3,7),true,(214937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[183, 37, 245, 19, 252, 28, 36],⟨areaIndex (2,7,9),true,(32591/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[210, 222, 18, 20, 31, 225, 224],⟨areaIndex (4,7,8),true,(2839/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[190, 27, 240, 2, 190],⟨areaIndex (3,5,7),false,(599063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[209, 10, 241, 242, 244, 14, 13],⟨areaIndex (3,7,9),true,(82239/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 41, 42, 242, 273, 270, 38],⟨areaIndex (0,1,7),true,(25159/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[210, 228, 9, 237, 5, 244, 4],⟨areaIndex (2,7,8),true,(22887/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[211, 229, 10, 238, 31, 13, 227],⟨areaIndex (5,7,8),true,(63479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 0, 234, 236, 248, 35, 6],⟨areaIndex (2,8,9),true,(133447/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 235],⟨areaIndex (2,3,5),true,(142857/200000)⟩⟩,
   .regular ⟨.polynomial 20,[269, 10, 238],⟨areaIndex (0,3,5),true,(379451/1000000)⟩⟩, .regular ⟨.polynomial 21,[271, 265, 6],⟨areaIndex (0,3,9),true,(175239/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(175239/500000)⟩, ⟨areaIndex (0,3,5),true,(379451/1000000)⟩, ⟨areaIndex (2,3,5),true,(142857/200000)⟩,
   ⟨areaIndex (2,8,9),true,(133447/1000000)⟩, ⟨areaIndex (5,7,8),true,(63479/500000)⟩, ⟨areaIndex (2,7,8),true,(22887/200000)⟩,
   ⟨areaIndex (0,1,7),true,(25159/200000)⟩, ⟨areaIndex (3,7,9),true,(82239/500000)⟩, ⟨areaIndex (3,5,7),false,(599063/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(2839/25000)⟩, ⟨areaIndex (2,7,9),true,(32591/250000)⟩, ⟨areaIndex (2,3,7),true,(214937/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 22,[14, 258, 250],⟨areaIndex (1,2,4),true,(76313/250000)⟩⟩, .regular ⟨.polynomial 23,[259, 257, 10],⟨areaIndex (1,4,8),true,(7489/25000)⟩⟩,
   .regular ⟨.polynomial 24,[252, 251, 20],⟨areaIndex (2,4,5),true,(153839/500000)⟩⟩, .regular ⟨.polynomial 25,[252, 13, 235],⟨areaIndex (2,5,9),true,(79091/250000)⟩⟩,
   .regular ⟨.polynomial 26,[247, 242, 13],⟨areaIndex (3,4,7),true,(7489/25000)⟩⟩, .regular ⟨.polynomial 35,[248, 20, 239],⟨areaIndex (3,4,9),true,(291249/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[246, 244, 10],⟨areaIndex (3,5,7),true,(156479/500000)⟩⟩, .regular ⟨.polynomial 36,[247, 22, 31],⟨areaIndex (3,5,9),true,(35877/100000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 40, 271, 270, 229],⟨areaIndex (1,2,3),true,(128519/1000000)⟩⟩, .regular ⟨.polynomial 28,[280, 1, 9, 249, 235],⟨areaIndex (3,8,9),true,(105317/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 4, 272, 262, 29],⟨areaIndex (1,3,9),true,(18411/125000)⟩⟩, .regular ⟨.polynomial 6,[31, 4, 272, 260, 210],⟨areaIndex (1,5,7),true,(577/5000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(577/5000)⟩, ⟨areaIndex (1,3,9),true,(18411/125000)⟩, ⟨areaIndex (3,8,9),true,(105317/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(128519/1000000)⟩, ⟨areaIndex (3,5,9),true,(35877/100000)⟩, ⟨areaIndex (3,5,7),true,(156479/500000)⟩,
   ⟨areaIndex (3,4,9),true,(291249/1000000)⟩, ⟨areaIndex (3,4,7),true,(7489/25000)⟩, ⟨areaIndex (2,5,9),true,(79091/250000)⟩,
   ⟨areaIndex (2,4,5),true,(153839/500000)⟩, ⟨areaIndex (1,4,8),true,(7489/25000)⟩, ⟨areaIndex (1,2,4),true,(76313/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 30,[274, 25, 257, 18, 271, 284, 234],⟨areaIndex (0,4,7),true,(113257/1000000)⟩⟩, .regular ⟨.polynomial 32,[292, 262, 14, 27, 290, 24, 235],⟨areaIndex (0,2,7),true,(51139/500000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 264, 10, 9, 266, 32, 213],⟨areaIndex (4,7,9),true,(123/800)⟩⟩, .regular ⟨.polynomial 11,[260, 18, 12, 5, 17, 249, 34],⟨areaIndex (5,8,9),true,(160677/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 288, 27],⟨areaIndex (0,2,3),true,(82043/200000)⟩⟩, .regular ⟨.polynomial 33,[260, 7, 251],⟨areaIndex (3,4,9),true,(291317/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[258, 8, 2],⟨areaIndex (3,5,9),true,(179497/500000)⟩⟩, .regular ⟨.polynomial 38,[10],⟨areaIndex (1,2,5),true,(128519/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[17],⟨areaIndex (2,3,4),false,(346161/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[217, 26, 288, 7, 291, 18, 256],⟨areaIndex (4,5,7),true,(1521/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[248, 262, 34, 293, 5, 24],⟨areaIndex (2,3,8),true,(166979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[249, 263, 35, 294, 23, 4],⟨areaIndex (3,8,9),true,(105351/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(105351/1000000)⟩, ⟨areaIndex (2,3,8),true,(166979/1000000)⟩, ⟨areaIndex (4,5,7),true,(1521/12500)⟩,
   ⟨areaIndex (2,3,4),false,(346161/500000)⟩, ⟨areaIndex (1,2,5),true,(128519/1000000)⟩, ⟨areaIndex (3,5,9),true,(179497/500000)⟩,
   ⟨areaIndex (3,4,9),true,(291317/1000000)⟩, ⟨areaIndex (0,2,3),true,(82043/200000)⟩, ⟨areaIndex (5,8,9),true,(160677/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(123/800)⟩, ⟨areaIndex (0,2,7),true,(51139/500000)⟩, ⟨areaIndex (0,4,7),true,(113257/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[249, 9, 290, 11, 304, 23, 287],⟨areaIndex (1,2,7),true,(119253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[248, 268, 23, 237, 302, 26, 295],⟨areaIndex (0,5,8),true,(193773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[220, 30, 282, 14, 17, 28, 3],⟨areaIndex (2,3,7),true,(107611/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[221, 31, 283, 15, 290, 23, 30],⟨areaIndex (2,7,9),true,(3261/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[227, 21, 277, 1, 227],⟨areaIndex (3,5,7),false,(299389/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[246, 7, 278, 279, 281, 11, 10],⟨areaIndex (3,7,9),true,(164563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[246, 264, 6, 273, 3, 280, 2],⟨areaIndex (2,7,8),true,(114483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[247, 265, 7, 274, 24, 9, 263],⟨areaIndex (5,7,8),true,(126969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 270, 272, 284, 28, 4],⟨areaIndex (2,8,9),true,(133507/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 271],⟨areaIndex (2,3,5),true,(714333/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[305, 8, 274],⟨areaIndex (0,3,5),true,(379773/1000000)⟩⟩, .regular ⟨.polynomial 21,[307, 301, 5],⟨areaIndex (0,3,9),true,(350563/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(350563/1000000)⟩, ⟨areaIndex (0,3,5),true,(379773/1000000)⟩, ⟨areaIndex (2,3,5),true,(714333/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(133507/1000000)⟩, ⟨areaIndex (5,7,8),true,(126969/1000000)⟩, ⟨areaIndex (2,7,8),true,(114483/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(164563/1000000)⟩, ⟨areaIndex (3,5,7),false,(299389/500000)⟩, ⟨areaIndex (2,7,9),true,(3261/25000)⟩,
   ⟨areaIndex (2,3,7),true,(107611/500000)⟩, ⟨areaIndex (0,5,8),true,(193773/1000000)⟩, ⟨areaIndex (1,2,7),true,(119253/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 22,[11, 294, 286],⟨areaIndex (1,2,4),true,(305253/1000000)⟩⟩, .regular ⟨.polynomial 24,[287, 286, 15],⟨areaIndex (2,4,5),true,(1923/6250)⟩⟩,
   .regular ⟨.polynomial 25,[287, 10, 270],⟨areaIndex (2,5,9),true,(7911/25000)⟩⟩, .regular ⟨.polynomial 35,[282, 15, 273],⟨areaIndex (3,4,9),true,(291351/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[280, 278, 8],⟨areaIndex (3,5,7),true,(312969/1000000)⟩⟩, .regular ⟨.polynomial 36,[281, 17, 25],⟨areaIndex (3,5,9),true,(89757/250000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 31, 305, 304, 263],⟨areaIndex (1,2,3),true,(128597/1000000)⟩⟩, .regular ⟨.polynomial 28,[314, 1, 7, 283, 269],⟨areaIndex (3,8,9),true,(13171/125000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 4, 306, 296, 23],⟨areaIndex (1,3,9),true,(147343/1000000)⟩⟩, .regular ⟨.polynomial 6,[25, 4, 306, 294, 244],⟨areaIndex (1,5,7),true,(57753/500000)⟩⟩,
   .regular ⟨.polynomial 32,[325, 295, 11, 21, 323, 19, 268],⟨areaIndex (0,2,7),true,(12793/125000)⟩⟩, .regular ⟨.polynomial 11,[292, 14, 9, 3, 13, 281, 26],⟨areaIndex (5,8,9),true,(80359/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(80359/500000)⟩, ⟨areaIndex (0,2,7),true,(12793/125000)⟩, ⟨areaIndex (1,5,7),true,(57753/500000)⟩,
   ⟨areaIndex (1,3,9),true,(147343/1000000)⟩, ⟨areaIndex (3,8,9),true,(13171/125000)⟩, ⟨areaIndex (1,2,3),true,(128597/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(89757/250000)⟩, ⟨areaIndex (3,5,7),true,(312969/1000000)⟩, ⟨areaIndex (3,4,9),true,(291351/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(7911/25000)⟩, ⟨areaIndex (2,4,5),true,(1923/6250)⟩, ⟨areaIndex (1,2,4),true,(305253/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 37,[1, 320, 21],⟨areaIndex (0,2,3),true,(205283/500000)⟩⟩, .regular ⟨.polynomial 33,[292, 5, 283],⟨areaIndex (3,4,9),true,(36421/125000)⟩⟩,
   .regular ⟨.polynomial 14,[290, 6, 2],⟨areaIndex (3,5,9),true,(179543/500000)⟩⟩, .regular ⟨.polynomial 38,[8],⟨areaIndex (1,2,5),true,(128597/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14],⟨areaIndex (2,3,4),false,(4327/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[279, 293, 27, 324, 4, 19],⟨areaIndex (2,3,8),true,(83519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[280, 294, 28, 325, 18, 3],⟨areaIndex (3,8,9),true,(105377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[278, 298, 53, 267, 332, 20, 325],⟨areaIndex (0,5,8),true,(96943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[250, 24, 312, 10, 13, 22, 2],⟨areaIndex (2,3,7),true,(107649/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[251, 25, 313, 11, 320, 18, 24],⟨areaIndex (2,7,9),true,(65233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[257, 17, 307, 1, 6, 319],⟨areaIndex (1,5,7),true,(115533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[258, 18, 308, 2, 258],⟨areaIndex (3,5,7),false,(299351/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(299351/500000)⟩, ⟨areaIndex (1,5,7),true,(115533/1000000)⟩, ⟨areaIndex (2,7,9),true,(65233/500000)⟩,
   ⟨areaIndex (2,3,7),true,(107649/500000)⟩, ⟨areaIndex (0,5,8),true,(96943/500000)⟩, ⟨areaIndex (3,8,9),true,(105377/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(83519/500000)⟩, ⟨areaIndex (2,3,4),false,(4327/6250)⟩, ⟨areaIndex (1,2,5),true,(128597/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(179543/500000)⟩, ⟨areaIndex (3,4,9),true,(36421/125000)⟩, ⟨areaIndex (0,2,3),true,(205283/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[277, 38, 309, 310, 312, 10, 9],⟨areaIndex (3,7,9),true,(32917/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[277, 295, 6, 304, 4, 311, 3],⟨areaIndex (2,7,8),true,(114497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[278, 296, 7, 305, 21, 40, 294],⟨areaIndex (5,7,8),true,(126971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 301, 303, 315, 24, 5],⟨areaIndex (2,8,9),true,(16691/125000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 302],⟨areaIndex (2,3,5),true,(714347/1000000)⟩⟩, .regular ⟨.polynomial 20,[336, 9, 305],⟨areaIndex (0,3,5),true,(189943/500000)⟩⟩,
   .regular ⟨.polynomial 21,[338, 332, 5],⟨areaIndex (0,3,9),true,(70117/200000)⟩⟩, .regular ⟨.polynomial 25,[316, 9, 299],⟨areaIndex (2,5,9),true,(158233/500000)⟩⟩,
   .regular ⟨.polynomial 27,[308, 306, 5],⟨areaIndex (3,5,7),true,(312971/1000000)⟩⟩, .regular ⟨.polynomial 36,[309, 14, 21],⟨areaIndex (3,5,9),true,(71819/200000)⟩⟩,
   .regular ⟨.polynomial 2,[33, 25, 333, 332, 291],⟨areaIndex (1,2,3),true,(128617/1000000)⟩⟩, .regular ⟨.polynomial 28,[342, 1, 4, 311, 297],⟨areaIndex (3,8,9),true,(52691/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(52691/500000)⟩, ⟨areaIndex (1,2,3),true,(128617/1000000)⟩, ⟨areaIndex (3,5,9),true,(71819/200000)⟩,
   ⟨areaIndex (3,5,7),true,(312971/1000000)⟩, ⟨areaIndex (2,5,9),true,(158233/500000)⟩, ⟨areaIndex (0,3,9),true,(70117/200000)⟩,
   ⟨areaIndex (0,3,5),true,(189943/500000)⟩, ⟨areaIndex (2,3,5),true,(714347/1000000)⟩, ⟨areaIndex (2,8,9),true,(16691/125000)⟩,
   ⟨areaIndex (5,7,8),true,(126971/1000000)⟩, ⟨areaIndex (2,7,8),true,(114497/1000000)⟩, ⟨areaIndex (3,7,9),true,(32917/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 32,[351, 321, 6, 47, 349, 15, 294],⟨areaIndex (0,2,7),true,(20473/200000)⟩⟩, .regular ⟨.polynomial 11,[318, 9, 35, 1, 8, 307, 20],⟨areaIndex (5,8,9),true,(160729/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[1, 346, 17],⟨areaIndex (0,2,3),true,(410663/1000000)⟩⟩, .regular ⟨.polynomial 33,[318, 3, 309],⟨areaIndex (3,4,9),true,(145691/500000)⟩⟩,
   .regular ⟨.polynomial 14,[316, 4, 2],⟨areaIndex (3,5,9),true,(359111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[303, 317, 21, 348, 2, 12],⟨areaIndex (2,3,8),true,(33411/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,3,9, true⟩,[304, 318, 22, 349, 11, 1],⟨areaIndex (3,8,9),true,(13173/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[302, 322, 77, 291, 356, 13, 349],⟨areaIndex (0,5,8),true,(96963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[274, 17, 336, 21, 9, 15, 2],⟨areaIndex (2,3,7),true,(107659/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[275, 18, 337, 22, 344, 13, 17],⟨areaIndex (2,7,9),true,(5219/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[281, 13, 331, 1, 281],⟨areaIndex (3,5,7),false,(299341/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[300, 61, 332, 333, 335, 7, 6],⟨areaIndex (3,7,9),true,(164591/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(164591/1000000)⟩, ⟨areaIndex (3,5,7),false,(299341/500000)⟩, ⟨areaIndex (2,7,9),true,(5219/40000)⟩,
   ⟨areaIndex (2,3,7),true,(107659/500000)⟩, ⟨areaIndex (0,5,8),true,(96963/500000)⟩, ⟨areaIndex (3,8,9),true,(13173/125000)⟩,
   ⟨areaIndex (2,3,8),true,(33411/200000)⟩, ⟨areaIndex (3,5,9),true,(359111/1000000)⟩, ⟨areaIndex (3,4,9),true,(145691/500000)⟩,
   ⟨areaIndex (0,2,3),true,(410663/1000000)⟩, ⟨areaIndex (5,8,9),true,(160729/1000000)⟩, ⟨areaIndex (0,2,7),true,(20473/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[300, 318, 5, 327, 3, 334, 2],⟨areaIndex (2,7,8),true,(114501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[301, 319, 6, 328, 16, 63, 317],⟨areaIndex (5,7,8),true,(31743/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 324, 326, 338, 18, 4],⟨areaIndex (2,8,9),true,(66767/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 325],⟨areaIndex (2,3,5),true,(714351/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[359, 8, 328],⟨areaIndex (0,3,5),true,(189963/500000)⟩⟩, .regular ⟨.polynomial 21,[361, 355, 5],⟨areaIndex (0,3,9),true,(350591/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[330, 11, 16],⟨areaIndex (3,5,9),true,(359113/1000000)⟩⟩, .regular ⟨.polynomial 28,[362, 0, 1, 331, 317],⟨areaIndex (3,8,9),true,(21077/200000)⟩⟩,
   .regular ⟨.polynomial 11,[337, 5, 54, 0, 4, 326, 39],⟨areaIndex (5,8,9),true,(40183/250000)⟩⟩, .regular ⟨.polynomial 33,[336, 1, 327],⟨areaIndex (3,4,9),true,(58277/200000)⟩⟩,
   .regular ⟨.polynomial 14,[334, 2, 1],⟨areaIndex (3,5,9),true,(359117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[318, 338, 93, 307, 372, 6, 365],⟨areaIndex (0,5,8),true,(9697/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(9697/50000)⟩, ⟨areaIndex (3,5,9),true,(359117/1000000)⟩, ⟨areaIndex (3,4,9),true,(58277/200000)⟩,
   ⟨areaIndex (5,8,9),true,(40183/250000)⟩, ⟨areaIndex (3,8,9),true,(21077/200000)⟩, ⟨areaIndex (3,5,9),true,(359113/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(350591/1000000)⟩, ⟨areaIndex (0,3,5),true,(189963/500000)⟩, ⟨areaIndex (2,3,5),true,(714351/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(66767/500000)⟩, ⟨areaIndex (5,7,8),true,(31743/250000)⟩, ⟨areaIndex (2,7,8),true,(114501/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[313, 74, 345, 346, 348, 2, 1],⟨areaIndex (3,7,9),true,(164593/1000000)⟩⟩, .regular ⟨.polynomial 20,[368, 1, 337],⟨areaIndex (0,3,5),true,(18997/50000)⟩⟩,
   .regular ⟨.polynomial 21,[370, 364, 1],⟨areaIndex (0,3,9),true,(350593/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(350593/1000000)⟩, ⟨areaIndex (0,3,5),true,(18997/50000)⟩, ⟨areaIndex (3,7,9),true,(164593/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(18997/50000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(350593/1000000)⟩, ⟨areaIndex (1,2,4),true,(305253/1000000)⟩, ⟨areaIndex (1,4,8),true,(7489/25000)⟩,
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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmplhStage1
