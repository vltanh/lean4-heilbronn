module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmmppmmpmLmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmlmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(463351/1000000)), ((21139/200000),(201211/500000)), ((290357/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(458097/1000000)), ((614811/1000000),(1)), ((21133/200000),(675113/1000000)), ((119863/1000000),(774649/1000000)), ((154439/250000),(106281/125000)), ((212863/1000000),(545317/1000000)), ((39739/200000),(606731/1000000)), ((429431/1000000),(444261/500000)), ((221419/250000),(1)), ((119863/1000000),(579213/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) false,
   Bracket.fact (0,2,6) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false, Bracket.fact (6,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (2,4,6) true, Bracket.fact (0,8,9) false,
   Bracket.fact (0,3,6) false, Bracket.fact (3,5,6) true, Bracket.fact (0,6,9) true,
   Bracket.fact (4,6,9) true, Bracket.fact (5,6,9) true, Bracket.fact (0,6,7) true,
   Bracket.fact (0,6,8) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (4,6,7) true, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true,
   Bracket.fact (3,6,8) false, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(694423180047/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(15530420943/25000000000)⟩, ⟨areaIndex (1,5,9),false,(191104983607/200000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(20770435419/25000000000)⟩, ⟨areaIndex (0,2,3),false,(854461754473/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(127494104441/250000000000)⟩,
   ⟨areaIndex (0,1,8),false,(452227579743/1000000000000)⟩, ⟨areaIndex (0,1,7),false,(4269481827/10000000000)⟩, ⟨areaIndex (0,1,4),false,(17128762677/40000000000)⟩,
   ⟨areaIndex (0,1,2),false,(179752850291/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(9376942807/25000000000)⟩,
   ⟨areaIndex (1,6,9),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(244515923/400000000)⟩, ⟨areaIndex (1,3,4),true,(21883231/40000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(1169566547/12500000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(146984880471/500000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(26539945597/250000000000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(100551246343/250000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,2),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (694423180047/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (15530420943/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (191104983607/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (20770435419/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (854461754473/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (127494104441/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (452227579743/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (4269481827/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (17128762677/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (179752850291/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (9376942807/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (244515923/400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (21883231/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (1169566547/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (146984880471/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (26539945597/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (100551246343/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,2) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,6,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,4,6,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,3,6⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨6,0,1,2,3⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨6,0,1,2,7⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 6 1 2 4 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 2 0 4 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 0 5 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 4 0 2 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 4 0 7 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 4 3 5 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 9 0 1 3 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 6 7 0 1 2 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,3,6)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,6,7)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,1,6,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,4,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,5,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,7,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,4,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,7,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,3,6,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((1),[(0,1,7)]), ((-1),[(0,4,7)]), ((-93/125),[])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,4)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[(0,1,4)]), ((-1),[(1,4,7)]), ((-93/125),[])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,4)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[(0,1,4)]), ((-1),[(1,4,9)]), ((-93/91),[])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,4)) (ps := [6, 7, 8]) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[(0,1,2),(0,1,7)]), ((-1023/1000),[(0,1,2)]), ((1023/1000),[(1,2,7)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 7) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((1),[(0,1,7),(0,1,2)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,2,7)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 2) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((1),[(0,1,7),(0,1,8)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(1,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 8) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((1),[(0,1,7),(1,7,8)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 8) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((-1),[(0,1,7),(1,4,7)]), ((-20164/15625),[(0,1,7)]), ((20164/15625),[(0,1,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 7) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 7) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation43 : Relation := .fan (0,1,3) 6

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,1,7) 6

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,8,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (1,2,3) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,2,4) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,4,7) 8

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (2,3,6) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,4,9) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨0,1,2,6,7⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨1,0,2,6,7⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨1,0,6,7,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 0 7 1 2 4 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,1,2,6)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,2,3,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (0,1,9) 6

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,2,3) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨0,1,2,3,6⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 7 9 0 1 2 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (1,4,7,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 5 9 0 1 7 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (0,3,5) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 1 7 0 2 3 5

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,5,7,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨0,1,5,6,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 2 6 0 1 5 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,3,7,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 63, 59],⟨areaIndex (1,2,6),false,(86753/500000)⟩⟩, .regular ⟨.polynomial 1,[7, 55, 21],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 53, 21],⟨areaIndex (0,5,9),true,(55913/200000)⟩⟩, .regular ⟨.polynomial 3,[69, 56, 68, 61, 14],⟨areaIndex (0,2,4),true,(200839/500000)⟩⟩,
   .regular ⟨.polynomial 4,[67, 62, 65, 63, 19],⟨areaIndex (0,6,9),true,(24909/250000)⟩⟩, .regular ⟨.polynomial 5,[70, 0, 68, 58, 16],⟨areaIndex (0,4,6),true,(18401/125000)⟩⟩,
   .regular ⟨.polynomial 6,[72, 50, 69, 55, 5],⟨areaIndex (0,1,3),true,(29909/100000)⟩⟩, .regular ⟨.polynomial 7,[73, 48, 72, 54, 18],⟨areaIndex (1,2,4),true,(398951/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 40, 50, 46, 13],⟨areaIndex (3,4,8),true,(110533/1000000)⟩⟩, .regular ⟨.polynomial 9,[51, 40, 50, 41, 14],⟨areaIndex (4,8,9),true,(116627/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[73, 46, 69, 54, 9],⟨areaIndex (0,3,6),true,(199393/1000000)⟩⟩, .regular ⟨.polynomial 11,[74, 41, 70, 51, 10],⟨areaIndex (0,6,7),true,(6231/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(6231/62500)⟩, ⟨areaIndex (0,3,6),true,(199393/1000000)⟩, ⟨areaIndex (4,8,9),true,(116627/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(110533/1000000)⟩, ⟨areaIndex (1,2,4),true,(398951/1000000)⟩, ⟨areaIndex (0,1,3),true,(29909/100000)⟩,
   ⟨areaIndex (0,4,6),true,(18401/125000)⟩, ⟨areaIndex (0,6,9),true,(24909/250000)⟩, ⟨areaIndex (0,2,4),true,(200839/500000)⟩,
   ⟨areaIndex (0,5,9),true,(55913/200000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (1,2,6),false,(86753/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[73, 43, 65, 59, 15],⟨areaIndex (0,2,9),true,(15921/100000)⟩⟩, .regular ⟨.polynomial 13,[74, 34, 64, 54, 19],⟨areaIndex (1,7,9),true,(25703/250000)⟩⟩,
   .regular ⟨.polynomial 14,[67, 30, 65, 4, 12],⟨areaIndex (4,7,9),true,(108607/1000000)⟩⟩, .regular ⟨.polynomial 15,[46, 78, 56, 74, 62, 9, 20],⟨areaIndex (0,6,9),true,(2098/15625)⟩⟩,
   .regular ⟨.polynomial 16,[71, 63, 1, 82, 67, 8, 22],⟨areaIndex (1,2,7),true,(21529/200000)⟩⟩, .regular ⟨.polynomial 17,[36, 10, 68, 62, 14, 60, 21],⟨areaIndex (0,5,7),true,(157207/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[46, 83, 68, 10, 5, 60, 21],⟨areaIndex (0,2,8),true,(21749/125000)⟩⟩, .regular ⟨.polynomial 19,[35, 15, 69, 52, 70, 51, 19],⟨areaIndex (0,7,8),true,(51807/500000)⟩⟩,
   .regular ⟨.polynomial 20,[47, 51, 38, 58, 46, 52, 21],⟨areaIndex (3,8,9),true,(139687/1000000)⟩⟩, .regular ⟨.polynomial 21,[14, 40, 64, 18, 83, 47, 23],⟨areaIndex (0,3,7),true,(137783/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[88, 39, 69, 10, 9, 62, 33],⟨areaIndex (2,6,7),true,(98093/1000000)⟩⟩, .regular ⟨.polynomial 23,[86, 12, 67],⟨areaIndex (0,1,3),true,(385393/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(385393/1000000)⟩, ⟨areaIndex (2,6,7),true,(98093/1000000)⟩, ⟨areaIndex (0,3,7),true,(137783/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(139687/1000000)⟩, ⟨areaIndex (0,7,8),true,(51807/500000)⟩, ⟨areaIndex (0,2,8),true,(21749/125000)⟩,
   ⟨areaIndex (0,5,7),true,(157207/1000000)⟩, ⟨areaIndex (1,2,7),true,(21529/200000)⟩, ⟨areaIndex (0,6,9),true,(2098/15625)⟩,
   ⟨areaIndex (4,7,9),true,(108607/1000000)⟩, ⟨areaIndex (1,7,9),true,(25703/250000)⟩, ⟨areaIndex (0,2,9),true,(15921/100000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[87, 12, 64],⟨areaIndex (0,1,7),true,(4464/15625)⟩⟩, .regular ⟨.polynomial 25,[88, 9, 64],⟨areaIndex (0,1,9),true,(20017/62500)⟩⟩,
   .regular ⟨.polynomial 26,[32, 77, 11],⟨areaIndex (0,4,7),false,(67853/100000)⟩⟩, .regular ⟨.polynomial 27,[9, 78, 46],⟨areaIndex (0,5,9),true,(343207/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 79, 44],⟨areaIndex (0,8,9),true,(144807/500000)⟩⟩, .regular ⟨.polynomial 29,[12, 72, 64],⟨areaIndex (1,2,3),true,(58729/200000)⟩⟩,
   .regular ⟨.polynomial 30,[72, 33, 20],⟨areaIndex (1,8,9),false,(342339/500000)⟩⟩, .regular ⟨.polynomial 31,[17, 0, 47],⟨areaIndex (1,7,8),false,(244433/500000)⟩⟩,
   .regular ⟨.polynomial 32,[67, 9, 57],⟨areaIndex (2,3,6),true,(284093/1000000)⟩⟩, .regular ⟨.polynomial 33,[66, 62, 18],⟨areaIndex (2,4,9),true,(294607/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[61, 13, 52],⟨areaIndex (3,5,9),true,(325687/1000000)⟩⟩, .regular ⟨.polynomial 35,[48],⟨areaIndex (0,4,7),true,(317051/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(317051/1000000)⟩, ⟨areaIndex (3,5,9),true,(325687/1000000)⟩, ⟨areaIndex (2,4,9),true,(294607/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(284093/1000000)⟩, ⟨areaIndex (1,7,8),false,(244433/500000)⟩, ⟨areaIndex (1,8,9),false,(342339/500000)⟩,
   ⟨areaIndex (1,2,3),true,(58729/200000)⟩, ⟨areaIndex (0,8,9),true,(144807/500000)⟩, ⟨areaIndex (0,5,9),true,(343207/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(67853/100000)⟩, ⟨areaIndex (0,1,9),true,(20017/62500)⟩, ⟨areaIndex (0,1,7),true,(4464/15625)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[50],⟨areaIndex (1,4,7),true,(15789/50000)⟩⟩, .regular ⟨.polynomial 37,[40],⟨areaIndex (0,1,4),true,(127673/1000000)⟩⟩,
   .support 38 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [104, 51] ⟨areaIndex (1,2,7),true,(162559/1000000)⟩, .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [14, 54] ⟨areaIndex (0,2,7),true,(37059/200000)⟩,
   .support 40 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [15, 52] ⟨areaIndex (1,7,8),true,(159401/1000000)⟩, .support 41 ⟨areaIndex (0,1,7), areaIndex (1,7,8), areaIndex (0,1,8), (1023/1000)⟩ [16, 9] ⟨areaIndex (0,1,8),true,(149169/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, true⟩,[57, 90, 101, 105, 18, 102],⟨areaIndex (0,3,6),true,(101871/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[58, 91, 102, 106, 18, 3],⟨areaIndex (0,6,7),true,(121839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[57, 84, 0, 107, 110, 5],⟨areaIndex (1,2,6),true,(48091/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[58, 85, 1, 108, 32, 92, 74],⟨areaIndex (2,6,9),true,(53711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[55, 78, 100, 27, 33, 52],⟨areaIndex (0,8,9),false,(332637/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[55, 38, 101, 104, 113, 17, 39],⟨areaIndex (1,2,8),true,(36763/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(36763/125000)⟩, ⟨areaIndex (0,8,9),false,(332637/500000)⟩, ⟨areaIndex (2,6,9),true,(53711/500000)⟩,
   ⟨areaIndex (1,2,6),true,(48091/500000)⟩, ⟨areaIndex (0,6,7),true,(121839/1000000)⟩, ⟨areaIndex (0,3,6),true,(101871/500000)⟩,
   ⟨areaIndex (0,1,8),true,(149169/1000000)⟩, ⟨areaIndex (1,7,8),true,(159401/1000000)⟩, ⟨areaIndex (0,2,7),true,(37059/200000)⟩,
   ⟨areaIndex (1,2,7),true,(162559/1000000)⟩, ⟨areaIndex (0,1,4),true,(127673/1000000)⟩, ⟨areaIndex (1,4,7),true,(15789/50000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,2,6, true⟩,[55, 72, 99, 26, 107, 15, 2],⟨areaIndex (2,6,7),true,(59051/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,1, true⟩,[22, 71, 29, 103, 63, 62],⟨areaIndex (0,1,8),false,(369353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[56, 35, 101, 14, 12, 53],⟨areaIndex (1,4,7),false,(673699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[57, 36, 102, 15, 25, 92],⟨areaIndex (1,7,9),true,(28213/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[5, 68, 103, 32, 2, 63],⟨areaIndex (0,1,7),false,(104757/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[6, 69, 104, 33, 106, 43],⟨areaIndex (4,7,9),true,(113319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[59, 86, 96, 6, 28, 41, 60],⟨areaIndex (0,8,9),false,(76459/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,1,9, true⟩,[60, 87, 97, 7, 102, 58],⟨areaIndex (1,8,9),false,(668769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[61, 88, 98, 8, 97, 22],⟨areaIndex (4,8,9),true,(118497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[61, 81, 5, 100, 15, 114, 28],⟨areaIndex (0,7,8),true,(31599/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[7, 80, 17, 100, 72, 5],⟨areaIndex (0,1,8),false,(183919/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[62, 5, 7, 22, 123, 115, 31],⟨areaIndex (0,5,7),true,(45337/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(45337/250000)⟩, ⟨areaIndex (0,1,8),false,(183919/500000)⟩, ⟨areaIndex (0,7,8),true,(31599/250000)⟩,
   ⟨areaIndex (4,8,9),true,(118497/1000000)⟩, ⟨areaIndex (1,8,9),false,(668769/1000000)⟩, ⟨areaIndex (0,8,9),false,(76459/125000)⟩,
   ⟨areaIndex (4,7,9),true,(113319/1000000)⟩, ⟨areaIndex (0,1,7),false,(104757/250000)⟩, ⟨areaIndex (1,7,9),true,(28213/250000)⟩,
   ⟨areaIndex (1,4,7),false,(673699/1000000)⟩, ⟨areaIndex (0,1,8),false,(369353/1000000)⟩, ⟨areaIndex (2,6,7),true,(59051/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[63, 6, 8, 23, 63],⟨areaIndex (1,4,7),false,(334067/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,1, true⟩,[5, 77, 9, 20, 2, 72],⟨areaIndex (0,1,7),false,(207537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,4,9, true⟩,[6, 78, 10, 21, 103, 5],⟨areaIndex (4,7,9),true,(14563/125000)⟩⟩, .support 42 ⟨areaIndex (0,1,7), areaIndex (1,4,7), areaIndex (0,1,4), (20164/15625)⟩ [38, 2] ⟨areaIndex (0,1,4),true,(137781/1000000)⟩,
   .regular ⟨.polynomial 0,[127, 123, 19],⟨areaIndex (0,1,2),true,(141091/500000)⟩⟩, .regular ⟨.polynomial 43,[128, 22, 109],⟨areaIndex (0,1,3),true,(194871/500000)⟩⟩,
   .regular ⟨.polynomial 44,[129, 22, 106],⟨areaIndex (0,1,7),true,(307839/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 118, 86],⟨areaIndex (0,5,9),true,(91837/250000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 119, 84],⟨areaIndex (0,8,9),true,(78099/250000)⟩⟩, .regular ⟨.polynomial 46,[30, 112, 104],⟨areaIndex (1,2,3),true,(348559/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[22, 112, 102],⟨areaIndex (1,2,4),true,(60013/125000)⟩⟩, .regular ⟨.polynomial 48,[113, 30, 93],⟨areaIndex (1,4,7),true,(345401/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(345401/1000000)⟩, ⟨areaIndex (1,2,4),true,(60013/125000)⟩, ⟨areaIndex (1,2,3),true,(348559/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(78099/250000)⟩, ⟨areaIndex (0,5,9),true,(91837/250000)⟩, ⟨areaIndex (0,1,7),true,(307839/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(194871/500000)⟩, ⟨areaIndex (0,1,2),true,(141091/500000)⟩, ⟨areaIndex (0,1,4),true,(137781/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(14563/125000)⟩, ⟨areaIndex (0,1,7),false,(207537/500000)⟩, ⟨areaIndex (1,4,7),false,(334067/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 49,[107, 23, 97],⟨areaIndex (2,3,6),true,(152051/500000)⟩⟩, .regular ⟨.polynomial 50,[106, 102, 10],⟨areaIndex (2,4,9),true,(37813/125000)⟩⟩,
   .regular ⟨.polynomial 51,[137, 34, 7, 133, 89],⟨areaIndex (0,6,7),true,(7973/62500)⟩⟩, .regular ⟨.polynomial 5,[11, 59, 138, 128, 86],⟨areaIndex (0,4,6),true,(32567/200000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 116, 139, 37, 14],⟨areaIndex (1,2,6),true,(99647/1000000)⟩⟩, .regular ⟨.polynomial 53,[140, 25, 51, 117, 15],⟨areaIndex (1,6,9),true,(24261/250000)⟩⟩,
   .regular ⟨.polynomial 9,[120, 4, 119, 110, 83],⟨areaIndex (4,8,9),true,(29861/250000)⟩⟩, .regular ⟨.polynomial 10,[142, 6, 138, 123, 78],⟨areaIndex (0,3,6),true,(13303/62500)⟩⟩,
   .regular ⟨.polynomial 12,[54, 6, 133, 127, 83],⟨areaIndex (0,2,9),true,(180503/1000000)⟩⟩, .regular ⟨.polynomial 13,[55, 18, 132, 122, 87],⟨areaIndex (1,7,9),true,(57863/500000)⟩⟩,
   .regular ⟨.polynomial 14,[135, 98, 133, 3, 27],⟨areaIndex (4,7,9),true,(123677/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 146, 124, 142, 130, 7, 88],⟨areaIndex (0,6,9),true,(69481/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(69481/500000)⟩, ⟨areaIndex (4,7,9),true,(123677/1000000)⟩, ⟨areaIndex (1,7,9),true,(57863/500000)⟩,
   ⟨areaIndex (0,2,9),true,(180503/1000000)⟩, ⟨areaIndex (0,3,6),true,(13303/62500)⟩, ⟨areaIndex (4,8,9),true,(29861/250000)⟩,
   ⟨areaIndex (1,6,9),true,(24261/250000)⟩, ⟨areaIndex (1,2,6),true,(99647/1000000)⟩, ⟨areaIndex (0,4,6),true,(32567/200000)⟩,
   ⟨areaIndex (0,6,7),true,(7973/62500)⟩, ⟨areaIndex (2,4,9),true,(37813/125000)⟩, ⟨areaIndex (2,3,6),true,(152051/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[13, 135, 10, 17, 131, 48, 87],⟨areaIndex (0,2,7),true,(7481/40000)⟩⟩, .regular ⟨.polynomial 20,[112, 11, 103, 123, 50, 117, 86],⟨areaIndex (3,8,9),true,(30039/200000)⟩⟩,
   .regular ⟨.polynomial 21,[20, 105, 129, 18, 19, 51, 88],⟨areaIndex (0,3,7),true,(44653/250000)⟩⟩, .regular ⟨.polynomial 55,[150, 146, 10],⟨areaIndex (0,1,2),true,(285647/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[151, 8, 132],⟨areaIndex (0,1,3),true,(6232/15625)⟩⟩, .regular ⟨.polynomial 24,[152, 14, 129],⟨areaIndex (0,1,7),true,(9799/31250)⟩⟩,
   .regular ⟨.polynomial 25,[153, 6, 12],⟨areaIndex (0,1,9),true,(164503/500000)⟩⟩, .regular ⟨.polynomial 56,[6, 4, 126],⟨areaIndex (0,2,3),true,(458637/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[98, 143, 9],⟨areaIndex (0,4,7),false,(33173/50000)⟩⟩, .regular ⟨.polynomial 31,[11, 37, 109],⟨areaIndex (1,7,8),false,(460043/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[127, 123, 11],⟨areaIndex (2,4,9),true,(309677/1000000)⟩⟩, .regular ⟨.polynomial 34,[122, 9, 113],⟨areaIndex (3,5,9),true,(67239/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(67239/200000)⟩, ⟨areaIndex (2,4,9),true,(309677/1000000)⟩, ⟨areaIndex (1,7,8),false,(460043/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(33173/50000)⟩, ⟨areaIndex (0,2,3),true,(458637/1000000)⟩, ⟨areaIndex (0,1,9),true,(164503/500000)⟩,
   ⟨areaIndex (0,1,7),true,(9799/31250)⟩, ⟨areaIndex (0,1,3),true,(6232/15625)⟩, ⟨areaIndex (0,1,2),true,(285647/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(44653/250000)⟩, ⟨areaIndex (3,8,9),true,(30039/200000)⟩, ⟨areaIndex (0,2,7),true,(7481/40000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 35,[34],⟨areaIndex (0,4,7),true,(164463/500000)⟩⟩, .support 38 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [9, 35] ⟨areaIndex (1,2,7),true,(42437/250000)⟩,
   .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [8, 113] ⟨areaIndex (0,2,7),true,(203373/1000000)⟩, .support 40 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [9, 40] ⟨areaIndex (1,7,8),true,(200819/1000000)⟩,
   .support 41 ⟨areaIndex (0,1,7), areaIndex (1,7,8), areaIndex (0,1,8), (1023/1000)⟩ [10, 6] ⟨areaIndex (0,1,8),true,(43139/250000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, true⟩,[116, 24, 160, 164, 12, 9],⟨areaIndex (0,3,6),true,(221821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[117, 25, 161, 165, 12, 3],⟨areaIndex (0,6,7),true,(66863/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[41, 143, 0, 166, 15, 5],⟨areaIndex (1,2,6),true,(51017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,9, false⟩,[42, 144, 1, 167, 13, 22],⟨areaIndex (1,6,9),true,(19929/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[113, 96, 159, 162, 17, 35, 34],⟨areaIndex (1,2,8),true,(9829/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,0,1, true⟩,[13, 128, 48, 160, 120, 44],⟨areaIndex (0,1,8),false,(22897/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[113, 24, 158, 10, 43, 110],⟨areaIndex (1,4,7),false,(32739/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(32739/50000)⟩, ⟨areaIndex (0,1,8),false,(22897/62500)⟩, ⟨areaIndex (1,2,8),true,(9829/31250)⟩,
   ⟨areaIndex (1,6,9),true,(19929/200000)⟩, ⟨areaIndex (1,2,6),true,(51017/500000)⟩, ⟨areaIndex (0,6,7),true,(66863/500000)⟩,
   ⟨areaIndex (0,3,6),true,(221821/1000000)⟩, ⟨areaIndex (0,1,8),true,(43139/250000)⟩, ⟨areaIndex (1,7,8),true,(200819/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(203373/1000000)⟩, ⟨areaIndex (1,2,7),true,(42437/250000)⟩, ⟨areaIndex (0,4,7),true,(164463/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[114, 25, 159, 11, 17, 149],⟨areaIndex (1,7,9),true,(119563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[54, 125, 160, 51, 2, 120],⟨areaIndex (0,1,7),false,(205301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,8, false⟩,[55, 126, 161, 52, 9, 54],⟨areaIndex (1,7,8),false,(439171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,2, true⟩,[116, 143, 153, 5, 23, 120],⟨areaIndex (0,2,8),false,(59741/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[117, 144, 154, 6, 21, 31, 118],⟨areaIndex (0,8,9),false,(608073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[118, 145, 155, 7, 154, 18],⟨areaIndex (4,8,9),true,(7519/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[118, 138, 5, 157, 13, 171, 45],⟨areaIndex (0,7,8),true,(26499/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[7, 137, 15, 157, 129, 5],⟨areaIndex (0,1,8),false,(11403/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[119, 33, 7, 44, 180, 172, 48],⟨areaIndex (0,5,7),true,(198959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[120, 34, 8, 45, 120],⟨areaIndex (1,4,7),false,(130213/200000)⟩⟩,
   .support 42 ⟨areaIndex (0,1,7), areaIndex (1,4,7), areaIndex (0,1,4), (20164/15625)⟩ [28, 0] ⟨areaIndex (0,1,4),true,(15537/100000)⟩, .regular ⟨.polynomial 0,[182, 178, 15],⟨areaIndex (0,1,2),true,(144017/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(144017/500000)⟩, ⟨areaIndex (0,1,4),true,(15537/100000)⟩, ⟨areaIndex (1,4,7),false,(130213/200000)⟩,
   ⟨areaIndex (0,5,7),true,(198959/1000000)⟩, ⟨areaIndex (0,1,8),false,(11403/31250)⟩, ⟨areaIndex (0,7,8),true,(26499/200000)⟩,
   ⟨areaIndex (4,8,9),true,(7519/62500)⟩, ⟨areaIndex (0,8,9),false,(608073/1000000)⟩, ⟨areaIndex (0,2,8),false,(59741/100000)⟩,
   ⟨areaIndex (1,7,8),false,(439171/1000000)⟩, ⟨areaIndex (0,1,7),false,(205301/500000)⟩, ⟨areaIndex (1,7,9),true,(119563/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 43,[183, 18, 164],⟨areaIndex (0,1,3),true,(407821/1000000)⟩⟩, .regular ⟨.polynomial 44,[184, 18, 161],⟨areaIndex (0,1,7),true,(159863/500000)⟩⟩,
   .regular ⟨.polynomial 57,[185, 38, 17],⟨areaIndex (0,1,9),true,(331607/1000000)⟩⟩, .regular ⟨.polynomial 58,[24, 36, 158],⟨areaIndex (0,2,3),true,(94997/200000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 175, 143],⟨areaIndex (0,5,9),true,(384959/1000000)⟩⟩, .regular ⟨.polynomial 46,[27, 168, 160],⟨areaIndex (1,2,3),true,(88937/250000)⟩⟩,
   .regular ⟨.polynomial 47,[20, 168, 158],⟨areaIndex (1,2,4),true,(31283/62500)⟩⟩, .regular ⟨.polynomial 48,[169, 27, 149],⟨areaIndex (1,4,7),true,(386819/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 187, 191, 4, 143],⟨areaIndex (0,3,6),true,(228371/1000000)⟩⟩, .regular ⟨.polynomial 51,[192, 30, 7, 188, 144],⟨areaIndex (0,6,7),true,(135319/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 46, 193, 183, 141],⟨areaIndex (0,4,6),true,(33779/200000)⟩⟩, .regular ⟨.polynomial 52,[11, 171, 194, 33, 21],⟨areaIndex (1,2,6),true,(51843/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(51843/500000)⟩, ⟨areaIndex (0,4,6),true,(33779/200000)⟩, ⟨areaIndex (0,6,7),true,(135319/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(228371/1000000)⟩, ⟨areaIndex (1,4,7),true,(386819/1000000)⟩, ⟨areaIndex (1,2,4),true,(31283/62500)⟩,
   ⟨areaIndex (1,2,3),true,(88937/250000)⟩, ⟨areaIndex (0,5,9),true,(384959/1000000)⟩, ⟨areaIndex (0,2,3),true,(94997/200000)⟩,
   ⟨areaIndex (0,1,9),true,(331607/1000000)⟩, ⟨areaIndex (0,1,7),true,(159863/500000)⟩, ⟨areaIndex (0,1,3),true,(407821/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 53,[195, 23, 9, 172, 22],⟨areaIndex (1,6,9),true,(25547/250000)⟩⟩, .regular ⟨.polynomial 60,[14, 19, 186, 175, 136],⟨areaIndex (0,4,8),true,(9307/100000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 39, 187, 181, 137],⟨areaIndex (0,2,9),true,(186997/1000000)⟩⟩, .regular ⟨.polynomial 14,[188, 151, 186, 21, 22],⟨areaIndex (4,7,9),true,(124541/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[41, 199, 177, 195, 183, 5, 141],⟨areaIndex (0,6,9),true,(35137/250000)⟩⟩, .regular ⟨.polynomial 20,[164, 42, 155, 175, 41, 169, 138],⟨areaIndex (3,8,9),true,(76421/500000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 157, 181, 13, 16, 42, 140],⟨areaIndex (0,3,7),true,(189653/1000000)⟩⟩, .regular ⟨.polynomial 61,[19, 155, 33, 190, 38, 168, 27],⟨areaIndex (1,7,9),true,(15083/125000)⟩⟩,
   .regular ⟨.polynomial 55,[203, 199, 8],⟨areaIndex (0,1,2),true,(144843/500000)⟩⟩, .regular ⟨.polynomial 23,[204, 12, 185],⟨areaIndex (0,1,3),true,(414371/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[205, 12, 182],⟨areaIndex (0,1,7),true,(321319/1000000)⟩⟩, .regular ⟨.polynomial 25,[206, 6, 10],⟨areaIndex (0,1,9),true,(41967/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(41967/125000)⟩, ⟨areaIndex (0,1,7),true,(321319/1000000)⟩, ⟨areaIndex (0,1,3),true,(414371/1000000)⟩,
   ⟨areaIndex (0,1,2),true,(144843/500000)⟩, ⟨areaIndex (1,7,9),true,(15083/125000)⟩, ⟨areaIndex (0,3,7),true,(189653/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(76421/500000)⟩, ⟨areaIndex (0,6,9),true,(35137/250000)⟩, ⟨areaIndex (4,7,9),true,(124541/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(186997/1000000)⟩, ⟨areaIndex (0,4,8),true,(9307/100000)⟩, ⟨areaIndex (1,6,9),true,(25547/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 56,[45, 5, 179],⟨areaIndex (0,2,3),true,(243013/500000)⟩⟩, .regular ⟨.polynomial 62,[148, 5, 9],⟨areaIndex (1,4,7),false,(6491/10000)⟩⟩,
   .regular ⟨.polynomial 33,[179, 175, 10],⟨areaIndex (2,4,9),true,(310541/1000000)⟩⟩, .regular ⟨.polynomial 34,[174, 9, 165],⟨areaIndex (3,5,9),true,(169421/500000)⟩⟩,
   .regular ⟨.polynomial 35,[38],⟨areaIndex (0,4,7),true,(166699/500000)⟩⟩, .support 38 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [8, 39] ⟨areaIndex (1,2,7),true,(86707/500000)⟩,
   .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [7, 165] ⟨areaIndex (0,2,7),true,(521/2500)⟩, .support 40 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [8, 35] ⟨areaIndex (1,7,8),true,(206707/1000000)⟩,
   .support 41 ⟨areaIndex (0,1,7), areaIndex (1,7,8), areaIndex (0,1,8), (1023/1000)⟩ [9, 41] ⟨areaIndex (0,1,8),true,(183377/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, true⟩,[168, 21, 212, 216, 11, 8],⟨areaIndex (0,3,6),true,(116461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[169, 22, 213, 217, 11, 3],⟨areaIndex (0,6,7),true,(17129/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[45, 195, 0, 218, 14, 5],⟨areaIndex (1,2,6),true,(10489/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(10489/100000)⟩, ⟨areaIndex (0,6,7),true,(17129/125000)⟩, ⟨areaIndex (0,3,6),true,(116461/500000)⟩,
   ⟨areaIndex (0,1,8),true,(183377/1000000)⟩, ⟨areaIndex (1,7,8),true,(206707/1000000)⟩, ⟨areaIndex (0,2,7),true,(521/2500)⟩,
   ⟨areaIndex (1,2,7),true,(86707/500000)⟩, ⟨areaIndex (0,4,7),true,(166699/500000)⟩, ⟨areaIndex (3,5,9),true,(169421/500000)⟩,
   ⟨areaIndex (2,4,9),true,(310541/1000000)⟩, ⟨areaIndex (1,4,7),false,(6491/10000)⟩, ⟨areaIndex (0,2,3),true,(243013/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,1,9, false⟩,[46, 196, 1, 219, 12, 16],⟨areaIndex (1,6,9),true,(103373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[165, 148, 23, 214, 16, 31, 30],⟨areaIndex (1,2,8),true,(64153/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[164, 22, 209, 9, 14, 199],⟨areaIndex (1,7,9),true,(120839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[46, 175, 210, 44, 43, 170],⟨areaIndex (0,1,7),false,(409791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,8, false⟩,[47, 176, 211, 45, 7, 104],⟨areaIndex (1,7,8),false,(436157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,2, true⟩,[166, 193, 203, 3, 20, 170],⟨areaIndex (0,2,8),false,(298463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[167, 194, 204, 4, 18, 27, 168],⟨areaIndex (0,8,9),false,(75811/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[168, 195, 205, 5, 204, 16],⟨areaIndex (4,8,9),true,(120407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[18, 186, 12, 206, 178, 4],⟨areaIndex (0,1,8),false,(182113/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[168, 29, 6, 37, 229, 221, 40],⟨areaIndex (0,5,7),true,(109641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[169, 30, 7, 38, 169],⟨areaIndex (1,4,7),false,(25957/40000)⟩⟩, .support 42 ⟨areaIndex (0,1,7), areaIndex (1,4,7), areaIndex (0,1,4), (20164/15625)⟩ [24, 0] ⟨areaIndex (0,1,4),true,(159743/1000000)⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(159743/1000000)⟩, ⟨areaIndex (1,4,7),false,(25957/40000)⟩, ⟨areaIndex (0,5,7),true,(109641/500000)⟩,
   ⟨areaIndex (0,1,8),false,(182113/500000)⟩, ⟨areaIndex (4,8,9),true,(120407/1000000)⟩, ⟨areaIndex (0,8,9),false,(75811/125000)⟩,
   ⟨areaIndex (0,2,8),false,(298463/500000)⟩, ⟨areaIndex (1,7,8),false,(436157/1000000)⟩, ⟨areaIndex (0,1,7),false,(409791/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(120839/1000000)⟩, ⟨areaIndex (1,2,8),true,(64153/200000)⟩, ⟨areaIndex (1,6,9),true,(103373/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 0,[231, 227, 12],⟨areaIndex (0,1,2),true,(29089/100000)⟩⟩, .regular ⟨.polynomial 43,[232, 15, 213],⟨areaIndex (0,1,3),true,(209461/500000)⟩⟩,
   .regular ⟨.polynomial 44,[233, 15, 210],⟨areaIndex (0,1,7),true,(40379/125000)⟩⟩, .regular ⟨.polynomial 57,[234, 34, 14],⟨areaIndex (0,1,9),true,(336921/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[21, 33, 207],⟨areaIndex (0,2,3),true,(491053/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 224, 192],⟨areaIndex (0,5,9),true,(202641/500000)⟩⟩,
   .regular ⟨.polynomial 46,[24, 217, 209],⟨areaIndex (1,2,3),true,(179707/500000)⟩⟩, .regular ⟨.polynomial 47,[17, 217, 207],⟨areaIndex (1,2,4),true,(101353/200000)⟩⟩,
   .regular ⟨.polynomial 48,[218, 24, 198],⟨areaIndex (1,4,7),true,(392707/1000000)⟩⟩, .regular ⟨.polynomial 59,[7, 236, 240, 4, 192],⟨areaIndex (0,3,6),true,(1177/5000)⟩⟩,
   .regular ⟨.polynomial 51,[241, 27, 7, 237, 193],⟨areaIndex (0,6,7),true,(5499/40000)⟩⟩, .regular ⟨.polynomial 5,[11, 42, 242, 232, 190],⟨areaIndex (0,4,6),true,(170583/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,6),true,(170583/1000000)⟩, ⟨areaIndex (0,6,7),true,(5499/40000)⟩, ⟨areaIndex (0,3,6),true,(1177/5000)⟩,
   ⟨areaIndex (1,4,7),true,(392707/1000000)⟩, ⟨areaIndex (1,2,4),true,(101353/200000)⟩, ⟨areaIndex (1,2,3),true,(179707/500000)⟩,
   ⟨areaIndex (0,5,9),true,(202641/500000)⟩, ⟨areaIndex (0,2,3),true,(491053/1000000)⟩, ⟨areaIndex (0,1,9),true,(336921/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(40379/125000)⟩, ⟨areaIndex (0,1,3),true,(209461/500000)⟩, ⟨areaIndex (0,1,2),true,(29089/100000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 52,[11, 220, 243, 30, 20],⟨areaIndex (1,2,6),true,(105371/1000000)⟩⟩, .regular ⟨.polynomial 53,[244, 22, 9, 221, 21],⟨areaIndex (1,6,9),true,(51943/500000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 18, 235, 224, 185],⟨areaIndex (0,4,8),true,(93677/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 36, 236, 230, 186],⟨areaIndex (0,2,9),true,(189163/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[237, 200, 235, 20, 21],⟨areaIndex (4,7,9),true,(62441/500000)⟩⟩, .regular ⟨.polynomial 15,[38, 248, 226, 244, 232, 5, 190],⟨areaIndex (0,6,9),true,(70427/500000)⟩⟩,
   .regular ⟨.polynomial 20,[213, 39, 204, 224, 38, 218, 187],⟨areaIndex (3,8,9),true,(19171/125000)⟩⟩, .regular ⟨.polynomial 21,[17, 206, 230, 13, 16, 39, 189],⟨areaIndex (0,3,7),true,(19477/100000)⟩⟩,
   .regular ⟨.polynomial 63,[17, 206, 36, 14, 35, 207, 190],⟨areaIndex (0,7,8),true,(68481/500000)⟩⟩, .regular ⟨.polynomial 61,[20, 205, 31, 240, 36, 218, 27],⟨areaIndex (1,7,9),true,(15483/125000)⟩⟩,
   .regular ⟨.polynomial 55,[253, 249, 9],⟨areaIndex (0,1,2),true,(291371/1000000)⟩⟩, .regular ⟨.polynomial 23,[254, 13, 235],⟨areaIndex (0,1,3),true,(2107/5000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(2107/5000)⟩, ⟨areaIndex (0,1,2),true,(291371/1000000)⟩, ⟨areaIndex (1,7,9),true,(15483/125000)⟩,
   ⟨areaIndex (0,7,8),true,(68481/500000)⟩, ⟨areaIndex (0,3,7),true,(19477/100000)⟩, ⟨areaIndex (3,8,9),true,(19171/125000)⟩,
   ⟨areaIndex (0,6,9),true,(70427/500000)⟩, ⟨areaIndex (4,7,9),true,(62441/500000)⟩, ⟨areaIndex (0,2,9),true,(189163/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93677/1000000)⟩, ⟨areaIndex (1,6,9),true,(51943/500000)⟩, ⟨areaIndex (1,2,6),true,(105371/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 24,[255, 13, 232],⟨areaIndex (0,1,7),true,(12939/40000)⟩⟩, .regular ⟨.polynomial 25,[256, 7, 11],⟨areaIndex (0,1,9),true,(16887/50000)⟩⟩,
   .regular ⟨.polynomial 56,[43, 6, 229],⟨areaIndex (0,2,3),true,(49617/100000)⟩⟩, .regular ⟨.polynomial 62,[198, 5, 10],⟨areaIndex (1,4,7),false,(645559/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[229, 225, 11],⟨areaIndex (2,4,9),true,(155441/500000)⟩⟩, .regular ⟨.polynomial 34,[224, 10, 215],⟨areaIndex (3,5,9),true,(42421/125000)⟩⟩,
   .support 38 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [7, 38] ⟨areaIndex (1,2,7),true,(87327/500000)⟩, .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [6, 214] ⟨areaIndex (0,2,7),true,(104899/500000)⟩,
   .support 40 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [7, 35] ⟨areaIndex (1,7,8),true,(41661/200000)⟩, .support 41 ⟨areaIndex (0,1,7), areaIndex (1,7,8), areaIndex (0,1,8), (1023/1000)⟩ [8, 40] ⟨areaIndex (0,1,8),true,(185561/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, true⟩,[217, 21, 261, 265, 10, 7],⟨areaIndex (0,3,6),true,(59341/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[218, 22, 262, 266, 10, 3],⟨areaIndex (0,6,7),true,(137951/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(137951/1000000)⟩, ⟨areaIndex (0,3,6),true,(59341/250000)⟩, ⟨areaIndex (0,1,8),true,(185561/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(41661/200000)⟩, ⟨areaIndex (0,2,7),true,(104899/500000)⟩, ⟨areaIndex (1,2,7),true,(87327/500000)⟩,
   ⟨areaIndex (3,5,9),true,(42421/125000)⟩, ⟨areaIndex (2,4,9),true,(155441/500000)⟩, ⟨areaIndex (1,4,7),false,(645559/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(49617/100000)⟩, ⟨areaIndex (0,1,9),true,(16887/50000)⟩, ⟨areaIndex (0,1,7),true,(12939/40000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[44, 244, 0, 267, 13, 5],⟨areaIndex (1,2,6),true,(52881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,9, false⟩,[45, 245, 1, 268, 11, 15],⟨areaIndex (1,6,9),true,(52379/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[214, 197, 23, 263, 15, 31, 30],⟨areaIndex (1,2,8),true,(323233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[44, 223, 258, 18, 42, 218],⟨areaIndex (0,1,7),false,(409427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,8, false⟩,[45, 224, 259, 19, 6, 152],⟨areaIndex (1,7,8),false,(87043/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,2, true⟩,[214, 241, 251, 2, 18, 218],⟨areaIndex (0,2,8),false,(149181/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[215, 242, 252, 3, 16, 26, 216],⟨areaIndex (0,8,9),false,(151497/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[216, 243, 253, 4, 252, 14],⟨areaIndex (4,8,9),true,(1882/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[16, 234, 11, 254, 226, 4],⟨areaIndex (0,1,8),false,(363823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[216, 28, 23, 36, 277, 269, 39],⟨areaIndex (0,5,7),true,(230129/1000000)⟩⟩,
   .support 42 ⟨areaIndex (0,1,7), areaIndex (1,4,7), areaIndex (0,1,4), (20164/15625)⟩ [21, 18] ⟨areaIndex (0,1,4),true,(161659/1000000)⟩, .regular ⟨.polynomial 0,[278, 274, 10],⟨areaIndex (0,1,2),true,(145881/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(145881/500000)⟩, ⟨areaIndex (0,1,4),true,(161659/1000000)⟩, ⟨areaIndex (0,5,7),true,(230129/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(363823/1000000)⟩, ⟨areaIndex (4,8,9),true,(1882/15625)⟩, ⟨areaIndex (0,8,9),false,(151497/250000)⟩,
   ⟨areaIndex (0,2,8),false,(149181/250000)⟩, ⟨areaIndex (1,7,8),false,(87043/200000)⟩, ⟨areaIndex (0,1,7),false,(409427/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(323233/1000000)⟩, ⟨areaIndex (1,6,9),true,(52379/500000)⟩, ⟨areaIndex (1,2,6),true,(52881/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 43,[279, 13, 260],⟨areaIndex (0,1,3),true,(105841/250000)⟩⟩, .regular ⟨.polynomial 44,[280, 13, 257],⟨areaIndex (0,1,7),true,(323951/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[281, 32, 12],⟨areaIndex (0,1,9),true,(84653/250000)⟩⟩, .regular ⟨.polynomial 58,[19, 31, 254],⟨areaIndex (0,2,3),true,(15549/31250)⟩⟩,
   .regular ⟨.polynomial 2,[6, 271, 239],⟨areaIndex (0,5,9),true,(416129/1000000)⟩⟩, .regular ⟨.polynomial 46,[22, 264, 256],⟨areaIndex (1,2,3),true,(180327/500000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 264, 254],⟨areaIndex (1,2,4),true,(509233/1000000)⟩⟩, .regular ⟨.polynomial 48,[265, 22, 245],⟨areaIndex (1,4,7),true,(78861/200000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 283, 287, 4, 239],⟨areaIndex (0,3,6),true,(119117/500000)⟩⟩, .regular ⟨.polynomial 51,[288, 25, 7, 284, 240],⟨areaIndex (0,6,7),true,(69037/500000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 40, 289, 279, 237],⟨areaIndex (0,4,6),true,(21401/125000)⟩⟩, .regular ⟨.polynomial 52,[11, 267, 290, 28, 19],⟨areaIndex (1,2,6),true,(13243/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(13243/125000)⟩, ⟨areaIndex (0,4,6),true,(21401/125000)⟩, ⟨areaIndex (0,6,7),true,(69037/500000)⟩,
   ⟨areaIndex (0,3,6),true,(119117/500000)⟩, ⟨areaIndex (1,4,7),true,(78861/200000)⟩, ⟨areaIndex (1,2,4),true,(509233/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(180327/500000)⟩, ⟨areaIndex (0,5,9),true,(416129/1000000)⟩, ⟨areaIndex (0,2,3),true,(15549/31250)⟩,
   ⟨areaIndex (0,1,9),true,(84653/250000)⟩, ⟨areaIndex (0,1,7),true,(323951/1000000)⟩, ⟨areaIndex (0,1,3),true,(105841/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 53,[291, 38, 9, 268, 20],⟨areaIndex (1,6,9),true,(105049/1000000)⟩⟩, .regular ⟨.polynomial 60,[14, 17, 282, 271, 232],⟨areaIndex (0,4,8),true,(46971/500000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 33, 283, 277, 233],⟨areaIndex (0,2,9),true,(189879/1000000)⟩⟩, .regular ⟨.polynomial 14,[284, 247, 282, 19, 20],⟨areaIndex (4,7,9),true,(1953/15625)⟩⟩,
   .regular ⟨.polynomial 15,[35, 295, 273, 291, 279, 5, 237],⟨areaIndex (0,6,9),true,(14097/100000)⟩⟩, .regular ⟨.polynomial 20,[260, 36, 251, 271, 35, 265, 234],⟨areaIndex (3,8,9),true,(153497/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 253, 277, 13, 16, 36, 236],⟨areaIndex (0,3,7),true,(98381/500000)⟩⟩, .regular ⟨.polynomial 63,[17, 253, 34, 14, 33, 254, 237],⟨areaIndex (0,7,8),true,(70153/500000)⟩⟩,
   .regular ⟨.polynomial 61,[20, 252, 29, 287, 34, 265, 26],⟨areaIndex (1,7,9),true,(124767/1000000)⟩⟩, .regular ⟨.polynomial 55,[300, 296, 9],⟨areaIndex (0,1,2),true,(36493/125000)⟩⟩,
   .regular ⟨.polynomial 23,[301, 13, 282],⟨areaIndex (0,1,3),true,(212117/500000)⟩⟩, .regular ⟨.polynomial 24,[302, 13, 279],⟨areaIndex (0,1,7),true,(162037/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(162037/500000)⟩, ⟨areaIndex (0,1,3),true,(212117/500000)⟩, ⟨areaIndex (0,1,2),true,(36493/125000)⟩,
   ⟨areaIndex (1,7,9),true,(124767/1000000)⟩, ⟨areaIndex (0,7,8),true,(70153/500000)⟩, ⟨areaIndex (0,3,7),true,(98381/500000)⟩,
   ⟨areaIndex (3,8,9),true,(153497/1000000)⟩, ⟨areaIndex (0,6,9),true,(14097/100000)⟩, ⟨areaIndex (4,7,9),true,(1953/15625)⟩,
   ⟨areaIndex (0,2,9),true,(189879/1000000)⟩, ⟨areaIndex (0,4,8),true,(46971/500000)⟩, ⟨areaIndex (1,6,9),true,(105049/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 25,[303, 7, 11],⟨areaIndex (0,1,9),true,(339019/1000000)⟩⟩, .regular ⟨.polynomial 56,[41, 6, 276],⟨areaIndex (0,2,3),true,(12489/25000)⟩⟩,
   .regular ⟨.polynomial 62,[245, 5, 10],⟨areaIndex (1,4,7),false,(322273/500000)⟩⟩, .regular ⟨.polynomial 33,[276, 272, 11],⟨areaIndex (2,4,9),true,(19437/62500)⟩⟩,
   .regular ⟨.polynomial 34,[271, 10, 262],⟨areaIndex (3,5,9),true,(339497/1000000)⟩⟩, .support 38 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [7, 37] ⟨areaIndex (1,2,7),true,(175101/1000000)⟩,
   .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [6, 261] ⟨areaIndex (0,2,7),true,(105093/500000)⟩, .support 40 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [7, 34] ⟨areaIndex (1,7,8),true,(208819/1000000)⟩,
   .support 41 ⟨areaIndex (0,1,7), areaIndex (1,7,8), areaIndex (0,1,8), (1023/1000)⟩ [8, 39] ⟨areaIndex (0,1,8),true,(186203/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, true⟩,[264, 21, 308, 312, 10, 7],⟨areaIndex (0,3,6),true,(119487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[265, 22, 309, 313, 10, 3],⟨areaIndex (0,6,7),true,(69103/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[43, 291, 0, 314, 13, 5],⟨areaIndex (1,2,6),true,(106087/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(106087/1000000)⟩, ⟨areaIndex (0,6,7),true,(69103/500000)⟩, ⟨areaIndex (0,3,6),true,(119487/500000)⟩,
   ⟨areaIndex (0,1,8),true,(186203/1000000)⟩, ⟨areaIndex (1,7,8),true,(208819/1000000)⟩, ⟨areaIndex (0,2,7),true,(105093/500000)⟩,
   ⟨areaIndex (1,2,7),true,(175101/1000000)⟩, ⟨areaIndex (3,5,9),true,(339497/1000000)⟩, ⟨areaIndex (2,4,9),true,(19437/62500)⟩,
   ⟨areaIndex (1,4,7),false,(322273/500000)⟩, ⟨areaIndex (0,2,3),true,(12489/25000)⟩, ⟨areaIndex (0,1,9),true,(339019/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,1,9, false⟩,[44, 292, 1, 315, 11, 15],⟨areaIndex (1,6,9),true,(105347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[261, 244, 23, 310, 15, 31, 30],⟨areaIndex (1,2,8),true,(81029/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[43, 270, 305, 18, 41, 265],⟨areaIndex (0,1,7),false,(204641/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,8, false⟩,[44, 271, 306, 19, 6, 199],⟨areaIndex (1,7,8),false,(434923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,2, true⟩,[261, 288, 298, 2, 18, 265],⟨areaIndex (0,2,8),false,(119331/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[262, 289, 299, 3, 16, 26, 263],⟨areaIndex (0,8,9),false,(605749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[263, 290, 300, 4, 299, 14],⟨areaIndex (4,8,9),true,(120461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[16, 281, 11, 301, 273, 4],⟨areaIndex (0,1,8),false,(3637/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[263, 28, 23, 36, 324, 316, 39],⟨areaIndex (0,5,7),true,(235469/1000000)⟩⟩, .support 42 ⟨areaIndex (0,1,7), areaIndex (1,4,7), areaIndex (0,1,4), (20164/15625)⟩ [21, 18] ⟨areaIndex (0,1,4),true,(162213/1000000)⟩,
   .regular ⟨.polynomial 0,[325, 321, 10],⟨areaIndex (0,1,2),true,(292087/1000000)⟩⟩, .regular ⟨.polynomial 43,[326, 13, 307],⟨areaIndex (0,1,3),true,(212487/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(212487/500000)⟩, ⟨areaIndex (0,1,2),true,(292087/1000000)⟩, ⟨areaIndex (0,1,4),true,(162213/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(235469/1000000)⟩, ⟨areaIndex (0,1,8),false,(3637/10000)⟩, ⟨areaIndex (4,8,9),true,(120461/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(605749/1000000)⟩, ⟨areaIndex (0,2,8),false,(119331/200000)⟩, ⟨areaIndex (1,7,8),false,(434923/1000000)⟩,
   ⟨areaIndex (0,1,7),false,(204641/500000)⟩, ⟨areaIndex (1,2,8),true,(81029/250000)⟩, ⟨areaIndex (1,6,9),true,(105347/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 44,[327, 13, 304],⟨areaIndex (0,1,7),true,(162103/500000)⟩⟩, .regular ⟨.polynomial 57,[328, 32, 12],⟨areaIndex (0,1,9),true,(339317/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 31, 301],⟨areaIndex (0,2,3),true,(124987/250000)⟩⟩, .regular ⟨.polynomial 2,[6, 318, 286],⟨areaIndex (0,5,9),true,(421469/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 311, 303],⟨areaIndex (1,2,3),true,(361101/1000000)⟩⟩, .regular ⟨.polynomial 47,[15, 311, 301],⟨areaIndex (1,2,4),true,(127529/250000)⟩⟩,
   .regular ⟨.polynomial 48,[312, 22, 292],⟨areaIndex (1,4,7),true,(394819/1000000)⟩⟩, .regular ⟨.polynomial 59,[7, 330, 334, 4, 286],⟨areaIndex (0,3,6),true,(119633/500000)⟩⟩,
   .regular ⟨.polynomial 51,[335, 25, 7, 331, 287],⟨areaIndex (0,6,7),true,(138241/1000000)⟩⟩, .regular ⟨.polynomial 5,[11, 40, 336, 326, 284],⟨areaIndex (0,4,6),true,(85699/500000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 314, 337, 28, 19],⟨areaIndex (1,2,6),true,(106157/1000000)⟩⟩, .regular ⟨.polynomial 53,[338, 38, 9, 315, 20],⟨areaIndex (1,6,9),true,(26363/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(26363/250000)⟩, ⟨areaIndex (1,2,6),true,(106157/1000000)⟩, ⟨areaIndex (0,4,6),true,(85699/500000)⟩,
   ⟨areaIndex (0,6,7),true,(138241/1000000)⟩, ⟨areaIndex (0,3,6),true,(119633/500000)⟩, ⟨areaIndex (1,4,7),true,(394819/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(127529/250000)⟩, ⟨areaIndex (1,2,3),true,(361101/1000000)⟩, ⟨areaIndex (0,5,9),true,(421469/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(124987/250000)⟩, ⟨areaIndex (0,1,9),true,(339317/1000000)⟩, ⟨areaIndex (0,1,7),true,(162103/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 60,[14, 17, 329, 318, 279],⟨areaIndex (0,4,8),true,(94019/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 33, 330, 324, 280],⟨areaIndex (0,2,9),true,(95083/500000)⟩⟩,
   .regular ⟨.polynomial 14,[331, 294, 329, 19, 20],⟨areaIndex (4,7,9),true,(125043/1000000)⟩⟩, .regular ⟨.polynomial 15,[35, 342, 320, 338, 326, 5, 284],⟨areaIndex (0,6,9),true,(70503/500000)⟩⟩,
   .regular ⟨.polynomial 20,[307, 36, 298, 318, 35, 312, 281],⟨areaIndex (3,8,9),true,(153533/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 300, 324, 13, 16, 36, 283],⟨areaIndex (0,3,7),true,(197573/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[17, 300, 34, 14, 33, 301, 284],⟨areaIndex (0,7,8),true,(17723/125000)⟩⟩, .regular ⟨.polynomial 61,[20, 299, 29, 334, 34, 312, 26],⟨areaIndex (1,7,9),true,(12507/100000)⟩⟩,
   .regular ⟨.polynomial 55,[347, 343, 9],⟨areaIndex (0,1,2),true,(292157/1000000)⟩⟩, .regular ⟨.polynomial 23,[348, 13, 329],⟨areaIndex (0,1,3),true,(212633/500000)⟩⟩,
   .regular ⟨.polynomial 24,[349, 13, 326],⟨areaIndex (0,1,7),true,(324241/1000000)⟩⟩, .regular ⟨.polynomial 25,[350, 7, 11],⟨areaIndex (0,1,9),true,(169729/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(169729/500000)⟩, ⟨areaIndex (0,1,7),true,(324241/1000000)⟩, ⟨areaIndex (0,1,3),true,(212633/500000)⟩,
   ⟨areaIndex (0,1,2),true,(292157/1000000)⟩, ⟨areaIndex (1,7,9),true,(12507/100000)⟩, ⟨areaIndex (0,7,8),true,(17723/125000)⟩,
   ⟨areaIndex (0,3,7),true,(197573/1000000)⟩, ⟨areaIndex (3,8,9),true,(153533/1000000)⟩, ⟨areaIndex (0,6,9),true,(70503/500000)⟩,
   ⟨areaIndex (4,7,9),true,(125043/1000000)⟩, ⟨areaIndex (0,2,9),true,(95083/500000)⟩, ⟨areaIndex (0,4,8),true,(94019/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 56,[41, 6, 323],⟨areaIndex (0,2,3),true,(500759/1000000)⟩⟩, .regular ⟨.polynomial 62,[292, 5, 10],⟨areaIndex (1,4,7),false,(20131/31250)⟩⟩,
   .regular ⟨.polynomial 33,[323, 319, 11],⟨areaIndex (2,4,9),true,(311043/1000000)⟩⟩, .regular ⟨.polynomial 34,[318, 10, 309],⟨areaIndex (3,5,9),true,(339533/1000000)⟩⟩,
   .support 38 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [7, 37] ⟨areaIndex (1,2,7),true,(17527/100000)⟩, .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [6, 308] ⟨areaIndex (0,2,7),true,(42059/200000)⟩,
   .support 40 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [7, 34] ⟨areaIndex (1,7,8),true,(41793/200000)⟩, .support 41 ⟨areaIndex (0,1,7), areaIndex (1,7,8), areaIndex (0,1,8), (1023/1000)⟩ [8, 39] ⟨areaIndex (0,1,8),true,(186391/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, true⟩,[311, 21, 355, 359, 10, 7],⟨areaIndex (0,3,6),true,(3743/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[312, 22, 356, 360, 10, 3],⟨areaIndex (0,6,7),true,(69139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[43, 338, 0, 361, 13, 5],⟨areaIndex (1,2,6),true,(26553/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,9, false⟩,[44, 339, 1, 362, 11, 15],⟨areaIndex (1,6,9),true,(105553/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,6,9),true,(105553/1000000)⟩, ⟨areaIndex (1,2,6),true,(26553/250000)⟩, ⟨areaIndex (0,6,7),true,(69139/500000)⟩,
   ⟨areaIndex (0,3,6),true,(3743/15625)⟩, ⟨areaIndex (0,1,8),true,(186391/1000000)⟩, ⟨areaIndex (1,7,8),true,(41793/200000)⟩,
   ⟨areaIndex (0,2,7),true,(42059/200000)⟩, ⟨areaIndex (1,2,7),true,(17527/100000)⟩, ⟨areaIndex (3,5,9),true,(339533/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(311043/1000000)⟩, ⟨areaIndex (1,4,7),false,(20131/31250)⟩, ⟨areaIndex (0,2,3),true,(500759/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[308, 291, 23, 357, 15, 31, 30],⟨areaIndex (1,2,8),true,(324437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[43, 317, 352, 18, 41, 312],⟨areaIndex (0,1,7),false,(409223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,8, false⟩,[44, 318, 353, 19, 6, 246],⟨areaIndex (1,7,8),false,(217401/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,2, true⟩,[308, 335, 345, 2, 18, 312],⟨areaIndex (0,2,8),false,(596629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[309, 336, 346, 3, 16, 26, 310],⟨areaIndex (0,8,9),false,(302831/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[310, 337, 347, 4, 346, 14],⟨areaIndex (4,8,9),true,(30117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[16, 328, 11, 348, 320, 4],⟨areaIndex (0,1,8),false,(363657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[310, 28, 23, 36, 371, 363, 39],⟨areaIndex (0,5,7),true,(59503/250000)⟩⟩,
   .support 42 ⟨areaIndex (0,1,7), areaIndex (1,4,7), areaIndex (0,1,4), (20164/15625)⟩ [21, 18] ⟨areaIndex (0,1,4),true,(32477/200000)⟩, .regular ⟨.polynomial 0,[372, 368, 10],⟨areaIndex (0,1,2),true,(73053/250000)⟩⟩,
   .regular ⟨.polynomial 43,[373, 13, 354],⟨areaIndex (0,1,3),true,(26597/62500)⟩⟩, .regular ⟨.polynomial 44,[374, 13, 351],⟨areaIndex (0,1,7),true,(162139/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(162139/500000)⟩, ⟨areaIndex (0,1,3),true,(26597/62500)⟩, ⟨areaIndex (0,1,2),true,(73053/250000)⟩,
   ⟨areaIndex (0,1,4),true,(32477/200000)⟩, ⟨areaIndex (0,5,7),true,(59503/250000)⟩, ⟨areaIndex (0,1,8),false,(363657/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(30117/250000)⟩, ⟨areaIndex (0,8,9),false,(302831/500000)⟩, ⟨areaIndex (0,2,8),false,(596629/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(217401/500000)⟩, ⟨areaIndex (0,1,7),false,(409223/1000000)⟩, ⟨areaIndex (1,2,8),true,(324437/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 57,[375, 32, 12],⟨areaIndex (0,1,9),true,(339559/1000000)⟩⟩, .regular ⟨.polynomial 58,[19, 31, 348],⟨areaIndex (0,2,3),true,(125217/250000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 365, 333],⟨areaIndex (0,5,9),true,(106003/250000)⟩⟩, .regular ⟨.polynomial 46,[22, 358, 350],⟨areaIndex (1,2,3),true,(36127/100000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 358, 348],⟨areaIndex (1,2,4),true,(510437/1000000)⟩⟩, .regular ⟨.polynomial 48,[359, 22, 339],⟨areaIndex (1,4,7),true,(78993/200000)⟩⟩,
   .regular ⟨.polynomial 59,[7, 377, 381, 4, 333],⟨areaIndex (0,3,6),true,(119827/500000)⟩⟩, .regular ⟨.polynomial 51,[382, 25, 7, 378, 334],⟨areaIndex (0,6,7),true,(138287/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 40, 383, 373, 331],⟨areaIndex (0,4,6),true,(171457/1000000)⟩⟩, .regular ⟨.polynomial 52,[11, 361, 384, 28, 19],⟨areaIndex (1,2,6),true,(106239/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[385, 38, 9, 362, 20],⟨areaIndex (1,6,9),true,(105591/1000000)⟩⟩, .regular ⟨.polynomial 60,[14, 17, 376, 365, 326],⟨areaIndex (0,4,8),true,(23511/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(23511/250000)⟩, ⟨areaIndex (1,6,9),true,(105591/1000000)⟩, ⟨areaIndex (1,2,6),true,(106239/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(171457/1000000)⟩, ⟨areaIndex (0,6,7),true,(138287/1000000)⟩, ⟨areaIndex (0,3,6),true,(119827/500000)⟩,
   ⟨areaIndex (1,4,7),true,(78993/200000)⟩, ⟨areaIndex (1,2,4),true,(510437/1000000)⟩, ⟨areaIndex (1,2,3),true,(36127/100000)⟩,
   ⟨areaIndex (0,5,9),true,(106003/250000)⟩, ⟨areaIndex (0,2,3),true,(125217/250000)⟩, ⟨areaIndex (0,1,9),true,(339559/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 12,[11, 33, 377, 371, 327],⟨areaIndex (0,2,9),true,(19027/100000)⟩⟩, .regular ⟨.polynomial 14,[378, 341, 376, 19, 20],⟨areaIndex (4,7,9),true,(62531/500000)⟩⟩,
   .regular ⟨.polynomial 15,[35, 389, 367, 385, 373, 5, 331],⟨areaIndex (0,6,9),true,(141019/1000000)⟩⟩, .regular ⟨.polynomial 20,[354, 36, 345, 365, 35, 359, 328],⟨areaIndex (3,8,9),true,(76773/500000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 347, 371, 13, 16, 36, 330],⟨areaIndex (0,3,7),true,(98957/500000)⟩⟩, .regular ⟨.polynomial 63,[17, 347, 34, 14, 33, 348, 331],⟨areaIndex (0,7,8),true,(14243/100000)⟩⟩,
   .regular ⟨.polynomial 61,[20, 346, 29, 381, 34, 359, 26],⟨areaIndex (1,7,9),true,(62587/500000)⟩⟩, .regular ⟨.polynomial 55,[394, 390, 9],⟨areaIndex (0,1,2),true,(292239/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[395, 13, 376],⟨areaIndex (0,1,3),true,(212827/500000)⟩⟩, .regular ⟨.polynomial 24,[396, 13, 373],⟨areaIndex (0,1,7),true,(324287/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[397, 7, 11],⟨areaIndex (0,1,9),true,(33961/100000)⟩⟩, .regular ⟨.polynomial 56,[41, 6, 370],⟨areaIndex (0,2,3),true,(501209/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(501209/1000000)⟩, ⟨areaIndex (0,1,9),true,(33961/100000)⟩, ⟨areaIndex (0,1,7),true,(324287/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(212827/500000)⟩, ⟨areaIndex (0,1,2),true,(292239/1000000)⟩, ⟨areaIndex (1,7,9),true,(62587/500000)⟩,
   ⟨areaIndex (0,7,8),true,(14243/100000)⟩, ⟨areaIndex (0,3,7),true,(98957/500000)⟩, ⟨areaIndex (3,8,9),true,(76773/500000)⟩,
   ⟨areaIndex (0,6,9),true,(141019/1000000)⟩, ⟨areaIndex (4,7,9),true,(62531/500000)⟩, ⟨areaIndex (0,2,9),true,(19027/100000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 62,[339, 5, 10],⟨areaIndex (1,4,7),false,(644069/1000000)⟩⟩, .regular ⟨.polynomial 33,[370, 366, 11],⟨areaIndex (2,4,9),true,(155531/500000)⟩⟩,
   .regular ⟨.polynomial 34,[365, 10, 356],⟨areaIndex (3,5,9),true,(169773/500000)⟩⟩, .support 38 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [7, 37] ⟨areaIndex (1,2,7),true,(21917/125000)⟩,
   .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [6, 355] ⟨areaIndex (0,2,7),true,(8413/40000)⟩, .support 40 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [7, 34] ⟨areaIndex (1,7,8),true,(209009/1000000)⟩,
   .support 41 ⟨areaIndex (0,1,7), areaIndex (1,7,8), areaIndex (0,1,8), (1023/1000)⟩ [8, 39] ⟨areaIndex (0,1,8),true,(23307/125000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, true⟩,[358, 21, 402, 406, 10, 7],⟨areaIndex (0,3,6),true,(29971/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[359, 22, 403, 407, 10, 3],⟨areaIndex (0,6,7),true,(138297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[43, 385, 0, 408, 13, 5],⟨areaIndex (1,2,6),true,(106261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,9, false⟩,[44, 386, 1, 409, 11, 15],⟨areaIndex (1,6,9),true,(52813/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[355, 338, 23, 404, 15, 31, 30],⟨areaIndex (1,2,8),true,(162279/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(162279/500000)⟩, ⟨areaIndex (1,6,9),true,(52813/500000)⟩, ⟨areaIndex (1,2,6),true,(106261/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(138297/1000000)⟩, ⟨areaIndex (0,3,6),true,(29971/125000)⟩, ⟨areaIndex (0,1,8),true,(23307/125000)⟩,
   ⟨areaIndex (1,7,8),true,(209009/1000000)⟩, ⟨areaIndex (0,2,7),true,(8413/40000)⟩, ⟨areaIndex (1,2,7),true,(21917/125000)⟩,
   ⟨areaIndex (3,5,9),true,(169773/500000)⟩, ⟨areaIndex (2,4,9),true,(155531/500000)⟩, ⟨areaIndex (1,4,7),false,(644069/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[43, 364, 399, 18, 41, 359],⟨areaIndex (0,1,7),false,(204601/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,8, false⟩,[44, 365, 400, 19, 6, 293],⟨areaIndex (1,7,8),false,(434759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,2, true⟩,[355, 382, 392, 2, 18, 359],⟨areaIndex (0,2,8),false,(29831/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[356, 383, 393, 3, 16, 26, 357],⟨areaIndex (0,8,9),false,(605631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[357, 384, 394, 4, 393, 14],⟨areaIndex (4,8,9),true,(12047/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[16, 375, 11, 395, 367, 4],⟨areaIndex (0,1,8),false,(363641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[357, 28, 23, 36, 418, 410, 39],⟨areaIndex (0,5,7),true,(239189/1000000)⟩⟩, .support 42 ⟨areaIndex (0,1,7), areaIndex (1,4,7), areaIndex (0,1,4), (20164/15625)⟩ [21, 18] ⟨areaIndex (0,1,4),true,(162439/1000000)⟩,
   .regular ⟨.polynomial 0,[419, 415, 10],⟨areaIndex (0,1,2),true,(292261/1000000)⟩⟩, .regular ⟨.polynomial 43,[420, 13, 401],⟨areaIndex (0,1,3),true,(53221/125000)⟩⟩,
   .regular ⟨.polynomial 44,[421, 13, 398],⟨areaIndex (0,1,7),true,(324297/1000000)⟩⟩, .regular ⟨.polynomial 57,[422, 32, 12],⟨areaIndex (0,1,9),true,(67929/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(67929/200000)⟩, ⟨areaIndex (0,1,7),true,(324297/1000000)⟩, ⟨areaIndex (0,1,3),true,(53221/125000)⟩,
   ⟨areaIndex (0,1,2),true,(292261/1000000)⟩, ⟨areaIndex (0,1,4),true,(162439/1000000)⟩, ⟨areaIndex (0,5,7),true,(239189/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(363641/1000000)⟩, ⟨areaIndex (4,8,9),true,(12047/100000)⟩, ⟨areaIndex (0,8,9),false,(605631/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(29831/50000)⟩, ⟨areaIndex (1,7,8),false,(434759/1000000)⟩, ⟨areaIndex (0,1,7),false,(204601/500000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 58,[19, 31, 395],⟨areaIndex (0,2,3),true,(501239/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 412, 380],⟨areaIndex (0,5,9),true,(425189/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 405, 397],⟨areaIndex (1,2,3),true,(45167/125000)⟩⟩, .regular ⟨.polynomial 47,[15, 405, 395],⟨areaIndex (1,2,4),true,(255279/500000)⟩⟩,
   .regular ⟨.polynomial 48,[406, 22, 386],⟨areaIndex (1,4,7),true,(395009/1000000)⟩⟩, .regular ⟨.polynomial 59,[7, 424, 428, 4, 380],⟨areaIndex (0,3,6),true,(119903/500000)⟩⟩,
   .regular ⟨.polynomial 51,[429, 25, 7, 425, 381],⟨areaIndex (0,6,7),true,(1383/10000)⟩⟩, .regular ⟨.polynomial 5,[11, 40, 430, 420, 378],⟨areaIndex (0,4,6),true,(42869/250000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 408, 431, 28, 19],⟨areaIndex (1,2,6),true,(106271/1000000)⟩⟩, .regular ⟨.polynomial 53,[432, 38, 9, 409, 20],⟨areaIndex (1,6,9),true,(2641/25000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 17, 423, 412, 373],⟨areaIndex (0,4,8),true,(94051/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 33, 424, 418, 374],⟨areaIndex (0,2,9),true,(190307/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(190307/1000000)⟩, ⟨areaIndex (0,4,8),true,(94051/1000000)⟩, ⟨areaIndex (1,6,9),true,(2641/25000)⟩,
   ⟨areaIndex (1,2,6),true,(106271/1000000)⟩, ⟨areaIndex (0,4,6),true,(42869/250000)⟩, ⟨areaIndex (0,6,7),true,(1383/10000)⟩,
   ⟨areaIndex (0,3,6),true,(119903/500000)⟩, ⟨areaIndex (1,4,7),true,(395009/1000000)⟩, ⟨areaIndex (1,2,4),true,(255279/500000)⟩,
   ⟨areaIndex (1,2,3),true,(45167/125000)⟩, ⟨areaIndex (0,5,9),true,(425189/1000000)⟩, ⟨areaIndex (0,2,3),true,(501239/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 14,[425, 388, 423, 19, 20],⟨areaIndex (4,7,9),true,(125069/1000000)⟩⟩, .regular ⟨.polynomial 15,[35, 436, 414, 432, 420, 5, 378],⟨areaIndex (0,6,9),true,(4407/31250)⟩⟩,
   .regular ⟨.polynomial 20,[401, 36, 392, 412, 35, 406, 375],⟨areaIndex (3,8,9),true,(153551/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 394, 418, 13, 16, 36, 377],⟨areaIndex (0,3,7),true,(198061/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[17, 394, 34, 14, 33, 395, 378],⟨areaIndex (0,7,8),true,(28543/200000)⟩⟩, .regular ⟨.polynomial 61,[20, 393, 29, 428, 34, 406, 26],⟨areaIndex (1,7,9),true,(31303/250000)⟩⟩,
   .regular ⟨.polynomial 55,[441, 437, 9],⟨areaIndex (0,1,2),true,(292271/1000000)⟩⟩, .regular ⟨.polynomial 23,[442, 13, 423],⟨areaIndex (0,1,3),true,(212903/500000)⟩⟩,
   .regular ⟨.polynomial 24,[443, 13, 420],⟨areaIndex (0,1,7),true,(3243/10000)⟩⟩, .regular ⟨.polynomial 25,[444, 7, 11],⟨areaIndex (0,1,9),true,(21229/62500)⟩⟩,
   .regular ⟨.polynomial 56,[41, 6, 417],⟨areaIndex (0,2,3),true,(250693/500000)⟩⟩, .regular ⟨.polynomial 62,[386, 5, 10],⟨areaIndex (1,4,7),false,(80503/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(80503/125000)⟩, ⟨areaIndex (0,2,3),true,(250693/500000)⟩, ⟨areaIndex (0,1,9),true,(21229/62500)⟩,
   ⟨areaIndex (0,1,7),true,(3243/10000)⟩, ⟨areaIndex (0,1,3),true,(212903/500000)⟩, ⟨areaIndex (0,1,2),true,(292271/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(31303/250000)⟩, ⟨areaIndex (0,7,8),true,(28543/200000)⟩, ⟨areaIndex (0,3,7),true,(198061/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(153551/1000000)⟩, ⟨areaIndex (0,6,9),true,(4407/31250)⟩, ⟨areaIndex (4,7,9),true,(125069/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 31,[42, 6, 400],⟨areaIndex (1,8,9),true,(427221/1000000)⟩⟩, .regular ⟨.polynomial 33,[418, 414, 12],⟨areaIndex (2,4,9),true,(311069/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[413, 11, 404],⟨areaIndex (3,5,9),true,(339551/1000000)⟩⟩, .support 38 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [8, 38] ⟨areaIndex (1,2,7),true,(87681/500000)⟩,
   .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [7, 403] ⟨areaIndex (0,2,7),true,(210333/1000000)⟩, .support 40 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [8, 35] ⟨areaIndex (1,7,8),true,(104511/500000)⟩,
   .support 41 ⟨areaIndex (0,1,7), areaIndex (1,7,8), areaIndex (0,1,8), (1023/1000)⟩ [9, 40] ⟨areaIndex (0,1,8),true,(186477/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, true⟩,[406, 22, 450, 454, 11, 8],⟨areaIndex (0,3,6),true,(239853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[407, 23, 451, 455, 11, 3],⟨areaIndex (0,6,7),true,(138303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[44, 433, 0, 456, 14, 5],⟨areaIndex (1,2,6),true,(106279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,7), 6,1,9, false⟩,[45, 434, 1, 457, 12, 16],⟨areaIndex (1,6,9),true,(105653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[403, 386, 24, 452, 16, 32, 31],⟨areaIndex (1,2,8),true,(81151/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(81151/250000)⟩, ⟨areaIndex (1,6,9),true,(105653/1000000)⟩, ⟨areaIndex (1,2,6),true,(106279/1000000)⟩,
   ⟨areaIndex (0,6,7),true,(138303/1000000)⟩, ⟨areaIndex (0,3,6),true,(239853/1000000)⟩, ⟨areaIndex (0,1,8),true,(186477/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(104511/500000)⟩, ⟨areaIndex (0,2,7),true,(210333/1000000)⟩, ⟨areaIndex (1,2,7),true,(87681/500000)⟩,
   ⟨areaIndex (3,5,9),true,(339551/1000000)⟩, ⟨areaIndex (2,4,9),true,(311069/1000000)⟩, ⟨areaIndex (1,8,9),true,(427221/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[44, 412, 447, 19, 42, 407],⟨areaIndex (0,1,7),false,(204597/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,8, false⟩,[45, 413, 448, 20, 6, 341],⟨areaIndex (1,7,8),false,(54343/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,2, true⟩,[403, 430, 440, 2, 19, 407],⟨areaIndex (0,2,8),false,(74577/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[404, 431, 441, 3, 17, 27, 405],⟨areaIndex (0,8,9),false,(605621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,9, true⟩,[405, 432, 442, 4, 441, 14],⟨areaIndex (4,8,9),true,(120471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,1, true⟩,[17, 423, 11, 443, 415, 4],⟨areaIndex (0,1,8),false,(72727/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[405, 29, 24, 37, 466, 458, 40],⟨areaIndex (0,5,7),true,(9589/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[406, 2, 18, 445, 467, 459, 41],⟨areaIndex (0,5,8),true,(15943/125000)⟩⟩,
   .support 42 ⟨areaIndex (0,1,7), areaIndex (1,4,7), areaIndex (0,1,4), (20164/15625)⟩ [23, 20] ⟨areaIndex (0,1,4),true,(162457/1000000)⟩, .regular ⟨.polynomial 0,[468, 464, 11],⟨areaIndex (0,1,2),true,(292279/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[469, 14, 450],⟨areaIndex (0,1,3),true,(425853/1000000)⟩⟩, .regular ⟨.polynomial 44,[470, 14, 447],⟨areaIndex (0,1,7),true,(324303/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(324303/1000000)⟩, ⟨areaIndex (0,1,3),true,(425853/1000000)⟩, ⟨areaIndex (0,1,2),true,(292279/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(162457/1000000)⟩, ⟨areaIndex (0,5,8),true,(15943/125000)⟩, ⟨areaIndex (0,5,7),true,(9589/40000)⟩,
   ⟨areaIndex (0,1,8),false,(72727/200000)⟩, ⟨areaIndex (4,8,9),true,(120471/1000000)⟩, ⟨areaIndex (0,8,9),false,(605621/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(74577/125000)⟩, ⟨areaIndex (1,7,8),false,(54343/125000)⟩, ⟨areaIndex (0,1,7),false,(204597/500000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 57,[471, 34, 13],⟨areaIndex (0,1,9),true,(339677/1000000)⟩⟩, .regular ⟨.polynomial 58,[20, 33, 444],⟨areaIndex (0,2,3),true,(250697/500000)⟩⟩,
   .regular ⟨.polynomial 64,[467, 6, 437],⟨areaIndex (0,3,5),true,(39193/125000)⟩⟩, .regular ⟨.polynomial 2,[8, 462, 430],⟨areaIndex (0,5,9),true,(17029/40000)⟩⟩,
   .regular ⟨.polynomial 46,[24, 455, 447],⟨areaIndex (1,2,3),true,(180681/500000)⟩⟩, .regular ⟨.polynomial 47,[17, 455, 445],⟨areaIndex (1,2,4),true,(127651/250000)⟩⟩,
   .regular ⟨.polynomial 48,[456, 24, 436],⟨areaIndex (1,4,7),true,(197511/500000)⟩⟩, .regular ⟨.polynomial 59,[8, 474, 478, 5, 430],⟨areaIndex (0,3,6),true,(59967/250000)⟩⟩,
   .regular ⟨.polynomial 65,[10, 4, 480, 44, 427],⟨areaIndex (0,2,5),true,(278697/1000000)⟩⟩, .regular ⟨.polynomial 51,[480, 28, 9, 476, 432],⟨areaIndex (0,6,7),true,(2161/15625)⟩⟩,
   .regular ⟨.polynomial 5,[13, 44, 481, 471, 429],⟨areaIndex (0,4,6),true,(171483/1000000)⟩⟩, .regular ⟨.polynomial 52,[13, 459, 482, 31, 22],⟨areaIndex (1,2,6),true,(106283/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,6),true,(106283/1000000)⟩, ⟨areaIndex (0,4,6),true,(171483/1000000)⟩, ⟨areaIndex (0,6,7),true,(2161/15625)⟩,
   ⟨areaIndex (0,2,5),true,(278697/1000000)⟩, ⟨areaIndex (0,3,6),true,(59967/250000)⟩, ⟨areaIndex (1,4,7),true,(197511/500000)⟩,
   ⟨areaIndex (1,2,4),true,(127651/250000)⟩, ⟨areaIndex (1,2,3),true,(180681/500000)⟩, ⟨areaIndex (0,5,9),true,(17029/40000)⟩,
   ⟨areaIndex (0,3,5),true,(39193/125000)⟩, ⟨areaIndex (0,2,3),true,(250697/500000)⟩, ⟨areaIndex (0,1,9),true,(339677/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 53,[483, 42, 11, 460, 23],⟨areaIndex (1,6,9),true,(52829/500000)⟩⟩, .regular ⟨.polynomial 60,[16, 20, 474, 463, 424],⟨areaIndex (0,4,8),true,(47027/500000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 36, 475, 469, 425],⟨areaIndex (0,2,9),true,(2379/12500)⟩⟩, .regular ⟨.polynomial 14,[476, 439, 474, 22, 23],⟨areaIndex (4,7,9),true,(125071/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[38, 487, 465, 483, 471, 5, 429],⟨areaIndex (0,6,9),true,(5641/40000)⟩⟩, .regular ⟨.polynomial 66,[462, 17, 14, 37, 8, 468, 435],⟨areaIndex (1,5,7),true,(358083/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[453, 40, 444, 464, 39, 458, 427],⟨areaIndex (3,8,9),true,(153553/1000000)⟩⟩, .regular ⟨.polynomial 21,[20, 446, 470, 15, 19, 40, 429],⟨areaIndex (0,3,7),true,(317/1600)⟩⟩,
   .regular ⟨.polynomial 63,[20, 446, 38, 16, 37, 447, 430],⟨areaIndex (0,7,8),true,(142841/1000000)⟩⟩, .regular ⟨.polynomial 61,[23, 445, 33, 480, 38, 458, 30],⟨areaIndex (1,7,9),true,(125227/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[493, 489, 10],⟨areaIndex (0,1,2),true,(292283/1000000)⟩⟩, .regular ⟨.polynomial 23,[494, 15, 475],⟨areaIndex (0,1,3),true,(106467/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(106467/250000)⟩, ⟨areaIndex (0,1,2),true,(292283/1000000)⟩, ⟨areaIndex (1,7,9),true,(125227/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(142841/1000000)⟩, ⟨areaIndex (0,3,7),true,(317/1600)⟩, ⟨areaIndex (3,8,9),true,(153553/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(358083/1000000)⟩, ⟨areaIndex (0,6,9),true,(5641/40000)⟩, ⟨areaIndex (4,7,9),true,(125071/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(2379/12500)⟩, ⟨areaIndex (0,4,8),true,(47027/500000)⟩, ⟨areaIndex (1,6,9),true,(52829/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 24,[495, 14, 472],⟨areaIndex (0,1,7),true,(20269/62500)⟩⟩, .regular ⟨.polynomial 25,[496, 8, 12],⟨areaIndex (0,1,9),true,(339683/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[45, 6, 469],⟨areaIndex (0,2,3),true,(250729/500000)⟩⟩, .regular ⟨.polynomial 62,[438, 5, 11],⟨areaIndex (1,4,7),false,(644007/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[10, 6, 455],⟨areaIndex (1,5,9),true,(57631/100000)⟩⟩, .regular ⟨.polynomial 34,[464, 10, 455],⟨areaIndex (3,5,9),true,(339553/1000000)⟩⟩,
   .support 38 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [7, 41] ⟨areaIndex (1,2,7),true,(175371/1000000)⟩, .support 39 ⟨areaIndex (0,1,7), areaIndex (0,1,2), areaIndex (0,2,7), (1023/1000)⟩ [6, 454] ⟨areaIndex (0,2,7),true,(6573/31250)⟩,
   .support 40 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [7, 38] ⟨areaIndex (1,7,8),true,(209027/1000000)⟩, .support 41 ⟨areaIndex (0,1,7), areaIndex (1,7,8), areaIndex (0,1,8), (1023/1000)⟩ [8, 43] ⟨areaIndex (0,1,8),true,(46621/250000)⟩,
   .regular ⟨.barycentric ⟨(0,1,2), 6,0,3, true⟩,[457, 22, 501, 505, 10, 7],⟨areaIndex (0,3,6),true,(14993/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,2), 6,0,7, true⟩,[458, 23, 502, 506, 10, 3],⟨areaIndex (0,6,7),true,(27661/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,6,7),true,(27661/200000)⟩, ⟨areaIndex (0,3,6),true,(14993/62500)⟩, ⟨areaIndex (0,1,8),true,(46621/250000)⟩,
   ⟨areaIndex (1,7,8),true,(209027/1000000)⟩, ⟨areaIndex (0,2,7),true,(6573/31250)⟩, ⟨areaIndex (1,2,7),true,(175371/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(339553/1000000)⟩, ⟨areaIndex (1,5,9),true,(57631/100000)⟩, ⟨areaIndex (1,4,7),false,(644007/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(250729/500000)⟩, ⟨areaIndex (0,1,9),true,(339683/1000000)⟩, ⟨areaIndex (0,1,7),true,(20269/62500)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[47, 484, 0, 507, 13, 5],⟨areaIndex (1,2,6),true,(53143/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,2,9, false⟩,[48, 485, 1, 508, 22, 492, 474],⟨areaIndex (2,6,9),true,(57559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[454, 437, 24, 503, 15, 33, 32],⟨areaIndex (1,2,8),true,(162311/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,1, true⟩,[47, 463, 498, 18, 45, 458],⟨areaIndex (0,1,7),false,(51149/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,2, true⟩,[453, 480, 490, 1, 17, 457],⟨areaIndex (0,2,8),false,(298307/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,9, true⟩,[454, 481, 491, 2, 15, 26, 455],⟨areaIndex (0,8,9),false,(605617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[453, 26, 20, 35, 514, 506, 38],⟨areaIndex (0,5,7),true,(239967/1000000)⟩⟩, .support 42 ⟨areaIndex (0,1,7), areaIndex (1,4,7), areaIndex (0,1,4), (20164/15625)⟩ [18, 15] ⟨areaIndex (0,1,4),true,(162463/1000000)⟩,
   .regular ⟨.polynomial 0,[515, 511, 7],⟨areaIndex (0,1,2),true,(146143/500000)⟩⟩, .regular ⟨.polynomial 43,[516, 10, 497],⟨areaIndex (0,1,3),true,(13309/31250)⟩⟩,
   .regular ⟨.polynomial 44,[517, 10, 494],⟨areaIndex (0,1,7),true,(64861/200000)⟩⟩, .regular ⟨.polynomial 2,[4, 506, 474],⟨areaIndex (0,5,9),true,(425967/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(425967/1000000)⟩, ⟨areaIndex (0,1,7),true,(64861/200000)⟩, ⟨areaIndex (0,1,3),true,(13309/31250)⟩,
   ⟨areaIndex (0,1,2),true,(146143/500000)⟩, ⟨areaIndex (0,1,4),true,(162463/1000000)⟩, ⟨areaIndex (0,5,7),true,(239967/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(605617/1000000)⟩, ⟨areaIndex (0,2,8),false,(298307/500000)⟩, ⟨areaIndex (0,1,7),false,(51149/125000)⟩,
   ⟨areaIndex (1,2,8),true,(162311/500000)⟩, ⟨areaIndex (2,6,9),true,(57559/500000)⟩, ⟨areaIndex (1,2,6),true,(53143/500000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 46,[17, 499, 491],⟨areaIndex (1,2,3),true,(361371/1000000)⟩⟩, .regular ⟨.polynomial 47,[10, 499, 489],⟨areaIndex (1,2,4),true,(255311/500000)⟩⟩,
   .regular ⟨.polynomial 68,[522, 33, 521, 2, 469],⟨areaIndex (0,5,6),true,(103397/1000000)⟩⟩, .regular ⟨.polynomial 52,[6, 499, 522, 20, 11],⟨areaIndex (1,2,6),true,(106287/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[8, 59, 513, 502, 463],⟨areaIndex (0,4,8),true,(18811/200000)⟩⟩, .regular ⟨.polynomial 14,[514, 477, 512, 60, 11],⟨areaIndex (4,7,9),true,(7817/62500)⟩⟩,
   .regular ⟨.polynomial 69,[526, 16, 25, 521, 6, 2, 473],⟨areaIndex (2,5,6),true,(214867/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 482, 506, 7, 8, 25, 465],⟨areaIndex (0,3,7),true,(99077/500000)⟩⟩,
   .regular ⟨.polynomial 61,[11, 480, 17, 515, 22, 493, 15],⟨areaIndex (1,7,9),true,(7827/62500)⟩⟩, .regular ⟨.polynomial 55,[528, 524, 5],⟨areaIndex (0,1,2),true,(292287/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[481, 525, 6],⟨areaIndex (0,1,6),false,(160219/1000000)⟩⟩, .regular ⟨.polynomial 70,[3, 518, 491],⟨areaIndex (0,3,9),true,(192077/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(192077/500000)⟩, ⟨areaIndex (0,1,6),false,(160219/1000000)⟩, ⟨areaIndex (0,1,2),true,(292287/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(7827/62500)⟩, ⟨areaIndex (0,3,7),true,(99077/500000)⟩, ⟨areaIndex (2,5,6),true,(214867/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(7817/62500)⟩, ⟨areaIndex (0,4,8),true,(18811/200000)⟩, ⟨areaIndex (1,2,6),true,(106287/1000000)⟩,
   ⟨areaIndex (0,5,6),true,(103397/1000000)⟩, ⟨areaIndex (1,2,4),true,(255311/500000)⟩, ⟨areaIndex (1,2,3),true,(361371/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 31,[27, 3, 484],⟨areaIndex (1,8,9),true,(427259/1000000)⟩⟩, .regular ⟨.polynomial 33,[502, 498, 7],⟨areaIndex (2,4,9),true,(9721/31250)⟩⟩,
   .support 38 ⟨areaIndex (0,1,2), areaIndex (0,1,7), areaIndex (1,2,7), (1023/1000)⟩ [4, 22] ⟨areaIndex (1,2,7),true,(87687/500000)⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,1,2, false⟩,[23, 511, 27, 534, 5, 0],⟨areaIndex (1,2,6),true,(6643/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[480, 463, 11, 529, 6, 15, 14],⟨areaIndex (1,2,8),true,(81157/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[476, 72, 4, 515, 537, 529, 17],⟨areaIndex (0,5,8),true,(1021/8000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(1021/8000)⟩, ⟨areaIndex (1,2,8),true,(81157/250000)⟩, ⟨areaIndex (1,2,6),true,(6643/62500)⟩,
   ⟨areaIndex (1,2,7),true,(87687/500000)⟩, ⟨areaIndex (2,4,9),true,(9721/31250)⟩, ⟨areaIndex (1,8,9),true,(427259/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(292287/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,6),false,(160219/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(64861/200000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(192077/500000)⟩,
   ⟨areaIndex (0,4,8),true,(18811/200000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,5,6),true,(103397/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(1021/8000)⟩, ⟨areaIndex (0,5,9),true,(425967/1000000)⟩, ⟨areaIndex (1,2,6),true,(6643/62500)⟩,
   ⟨areaIndex (1,2,6),false,(86753/500000)⟩, ⟨areaIndex (1,2,7),true,(87687/500000)⟩, ⟨areaIndex (1,2,8),true,(81157/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(9721/31250)⟩,
   ⟨areaIndex (2,5,6),true,(214867/1000000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(7817/62500)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmlmmStage0
