module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmmHLp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhlpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(89649/250000)), ((21139/200000),(361109/1000000)), ((626163/1000000),(881577/1000000)), ((38039/50000),(907/1000)), ((25139/62500),(671769/1000000)), ((38039/50000),(1)), ((21133/200000),(254381/500000)), ((78091/500000),(774649/1000000)), ((649983/1000000),(86617/100000)), ((83277/200000),(667279/1000000)), ((64649/200000),(76051/125000)), ((420027/1000000),(192117/250000)), ((389051/500000),(1)), ((119863/1000000),(233637/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) true, Bracket.fact (1,3,6) true,
   Bracket.fact (0,2,6) true, Bracket.fact (0,6,9) false, Bracket.fact (0,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (1,4,6) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (4,6,7) true, Bracket.fact (5,7,9) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,6,7) false,
   Bracket.fact (1,6,7) false, Bracket.fact (6,7,9) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false, Bracket.fact (0,6,8) false,
   Bracket.fact (1,6,8) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(125864347437/250000000000)⟩, ⟨areaIndex (3,5,9),false,(403886757/500000000)⟩, ⟨areaIndex (3,4,9),false,(15349003791/31250000000)⟩,
   ⟨areaIndex (2,3,5),false,(941766841/1000000000)⟩, ⟨areaIndex (1,5,7),false,(166200610781/200000000000)⟩, ⟨areaIndex (1,4,5),false,(671769/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(33435583369/50000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,7,9),false,(68427/125000)⟩, ⟨areaIndex (0,5,8),false,(66935298987/125000000000)⟩, ⟨areaIndex (0,5,7),false,(76234826529/100000000000)⟩,
   ⟨areaIndex (0,4,5),false,(591248752353/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(317825391933/1000000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(25139/62500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(38039/50000)⟩, ⟨areaIndex (1,5,9),true,(360523542607/1000000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(16564416631/50000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(38039/50000)⟩, ⟨areaIndex (1,3,4),true,(17856119/50000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(5041194553/25000000000)⟩, ⟨areaIndex (0,5,8),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(347/500)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(68667405503/125000000000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(52716003483/200000000000)⟩, ⟨areaIndex (0,2,3),true,(521181511471/1000000000000)⟩,
   ⟨areaIndex (0,1,9),true,(46632820013/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(141237855527/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(37520944463/200000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (125864347437/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (403886757/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (15349003791/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (941766841/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (166200610781/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (671769/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (33435583369/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,7,9) false false
      [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12])] (68427/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (66935298987/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (76234826529/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (591248752353/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (317825391933/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (25139/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (38039/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (360523542607/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (16564416631/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (38039/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (17856119/50000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (5041194553/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (68667405503/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (52716003483/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (521181511471/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (46632820013/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (141237855527/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37520944463/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,0,1,3,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 3 2 5 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 6 1 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 3 0 5 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 3 5 2 4 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 5 7 0 1 4 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 5 8 0 2 3 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 9 1 2 3 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 9 1 2 3 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,5,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,5,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,3,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,4,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((-1),[(0,5,8),(0,1,5)]), ((1023/1000),[(0,5,8)]), ((-1023/1000),[(1,5,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 8) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-1),[(0,5,7),(0,1,5)]), ((84681/62500),[(0,5,7)]), ((-84681/62500),[(1,5,7)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 1)
        (c := 2) (d := 7) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,1,2) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := box_seed hbox hs (1,2,7) true true
          [((-1),[2, 9]), ((1),[1, 9])] (11036450979/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((83/250) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 7) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 2) (W 7) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (83/250))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation33 : Relation := .fan (0,5,8) 6

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,2,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,3,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (3,8,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (5,7,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 0 6 1 2 3 5

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 0 6 2 3 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 1 2 3 5 7 9

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,5,7,8)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 5 8 0 1 3 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,2,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,3,7,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 27, 21],⟨areaIndex (3,5,7),false,(217887/500000)⟩⟩, .regular ⟨.polynomial 1,[67, 51, 64, 59, 19],⟨areaIndex (0,1,7),true,(4591/40000)⟩⟩,
   .regular ⟨.polynomial 2,[50, 40, 49, 42, 13],⟨areaIndex (2,5,9),true,(12897/100000)⟩⟩, .regular ⟨.polynomial 3,[48, 42, 47, 43, 2],⟨areaIndex (1,2,3),true,(324721/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[49, 43, 48, 44, 15],⟨areaIndex (3,5,7),true,(203897/1000000)⟩⟩, .regular ⟨.polynomial 4,[68, 26, 55, 46, 9],⟨areaIndex (0,5,9),true,(332309/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[60, 1, 56, 39, 23],⟨areaIndex (4,5,7),true,(68983/500000)⟩⟩, .regular ⟨.polynomial 6,[63, 29, 56, 2, 21],⟨areaIndex (3,5,8),true,(159283/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[48, 29, 5, 3, 9],⟨areaIndex (2,5,7),true,(295323/1000000)⟩⟩, .regular ⟨.polynomial 8,[49, 29, 6, 1, 10],⟨areaIndex (2,5,8),true,(5651/50000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 30, 39, 32, 10],⟨areaIndex (3,5,8),true,(165861/1000000)⟩⟩, .regular ⟨.polynomial 10,[9, 6, 61, 55, 15],⟨areaIndex (0,3,7),true,(105829/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(105829/1000000)⟩, ⟨areaIndex (3,5,8),true,(165861/1000000)⟩, ⟨areaIndex (2,5,8),true,(5651/50000)⟩,
   ⟨areaIndex (2,5,7),true,(295323/1000000)⟩, ⟨areaIndex (3,5,8),true,(159283/1000000)⟩, ⟨areaIndex (4,5,7),true,(68983/500000)⟩,
   ⟨areaIndex (0,5,9),true,(332309/1000000)⟩, ⟨areaIndex (3,5,7),true,(203897/1000000)⟩, ⟨areaIndex (1,2,3),true,(324721/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(12897/100000)⟩, ⟨areaIndex (0,1,7),true,(4591/40000)⟩, ⟨areaIndex (3,5,7),false,(217887/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[69, 36, 64, 46, 24],⟨areaIndex (2,4,9),true,(54563/500000)⟩⟩, .regular ⟨.polynomial 12,[60, 42, 54, 51, 19],⟨areaIndex (2,5,9),true,(34829/250000)⟩⟩,
   .regular ⟨.polynomial 13,[5, 69, 36, 73, 4, 2, 31],⟨areaIndex (2,7,8),true,(19973/200000)⟩⟩, .regular ⟨.polynomial 14,[61, 66, 48, 77, 60, 68, 20],⟨areaIndex (0,3,6),true,(167637/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[66, 54, 37, 75, 10, 55, 19],⟨areaIndex (0,7,9),true,(255749/1000000)⟩⟩, .regular ⟨.polynomial 16,[41, 57, 51, 50, 4, 12, 18],⟨areaIndex (2,4,7),true,(62921/500000)⟩⟩,
   .regular ⟨.polynomial 17,[82, 40, 60, 68, 79, 11, 22],⟨areaIndex (0,4,8),true,(54457/500000)⟩⟩, .regular ⟨.polynomial 18,[78, 39, 57, 68, 76, 8, 35],⟨areaIndex (2,5,8),true,(114137/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[16, 41, 59, 61, 64, 6, 21],⟨areaIndex (1,2,7),true,(169703/1000000)⟩⟩, .regular ⟨.polynomial 20,[17, 42, 66, 55, 69, 48, 24],⟨areaIndex (1,7,9),true,(191239/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[41, 20, 72],⟨areaIndex (1,5,7),true,(490949/1000000)⟩⟩, .regular ⟨.polynomial 22,[78, 4, 54],⟨areaIndex (0,3,4),true,(147457/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(147457/500000)⟩, ⟨areaIndex (1,5,7),true,(490949/1000000)⟩, ⟨areaIndex (1,7,9),true,(191239/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(169703/1000000)⟩, ⟨areaIndex (2,5,8),true,(114137/1000000)⟩, ⟨areaIndex (0,4,8),true,(54457/500000)⟩,
   ⟨areaIndex (2,4,7),true,(62921/500000)⟩, ⟨areaIndex (0,7,9),true,(255749/1000000)⟩, ⟨areaIndex (0,3,6),true,(167637/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(19973/200000)⟩, ⟨areaIndex (2,5,9),true,(34829/250000)⟩, ⟨areaIndex (2,4,9),true,(54563/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[74, 7, 24],⟨areaIndex (0,5,9),true,(446291/1000000)⟩⟩, .regular ⟨.polynomial 24,[4, 69, 64],⟨areaIndex (1,2,3),true,(355703/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[70, 4, 53],⟨areaIndex (1,3,9),true,(377239/1000000)⟩⟩, .regular ⟨.polynomial 26,[66, 9, 59],⟨areaIndex (2,3,4),true,(155921/500000)⟩⟩,
   .regular ⟨.polynomial 27,[67, 13, 56],⟨areaIndex (2,3,8),true,(57173/200000)⟩⟩, .support 28 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [78, 48] ⟨areaIndex (1,5,8),true,(601/3125)⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (1,2,5),true,(355703/1000000)⟩⟩, .regular ⟨.polynomial 30,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (2,4,5),false,(344079/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,7, false⟩,[50, 22, 82, 88, 21, 83],⟨areaIndex (0,7,8),true,(106879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[51, 23, 83, 89, 99, 79],⟨areaIndex (1,3,8),true,(57871/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[52, 24, 84, 90, 33, 79, 12],⟨areaIndex (1,7,8),true,(8697/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(8697/62500)⟩, ⟨areaIndex (1,3,8),true,(57871/500000)⟩, ⟨areaIndex (0,7,8),true,(106879/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(344079/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(355703/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(601/3125)⟩, ⟨areaIndex (2,3,8),true,(57173/200000)⟩, ⟨areaIndex (2,3,4),true,(155921/500000)⟩,
   ⟨areaIndex (1,3,9),true,(377239/1000000)⟩, ⟨areaIndex (1,2,3),true,(355703/1000000)⟩, ⟨areaIndex (0,5,9),true,(446291/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[52, 63, 19, 24, 102, 10, 83],⟨areaIndex (1,2,7),true,(89177/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[51, 59, 3, 86, 13, 70, 69],⟨areaIndex (3,4,8),true,(117631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[49, 77, 82, 1, 47, 45],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[50, 78, 83, 2, 82, 76, 72],⟨areaIndex (4,5,7),true,(166369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[48, 2, 82, 5, 102, 24, 93],⟨areaIndex (0,6,8),true,(5169/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[2, 63, 5, 11, 88, 27, 75],⟨areaIndex (2,8,9),true,(12597/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[9, 67, 22, 78, 76, 66, 63],⟨areaIndex (7,8,9),true,(14767/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[45, 67, 70, 75, 14, 79, 1],⟨areaIndex (2,7,8),true,(13099/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[45, 65, 71, 39, 109, 107, 104],⟨areaIndex (0,1,7),true,(62871/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[46, 66, 72, 40, 19, 14, 92],⟨areaIndex (1,2,7),true,(213981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[46, 3, 66, 68, 79, 78, 76],⟨areaIndex (3,4,8),true,(63679/500000)⟩⟩, .support 32 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (84681/62500)⟩ [97, 66] ⟨areaIndex (1,5,7),true,(132801/250000)⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(132801/250000)⟩, ⟨areaIndex (3,4,8),true,(63679/500000)⟩, ⟨areaIndex (1,2,7),true,(213981/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(62871/500000)⟩, ⟨areaIndex (2,7,8),true,(13099/100000)⟩, ⟨areaIndex (7,8,9),true,(14767/125000)⟩,
   ⟨areaIndex (2,8,9),true,(12597/125000)⟩, ⟨areaIndex (0,6,8),true,(5169/50000)⟩, ⟨areaIndex (4,5,7),true,(166369/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (3,4,8),true,(117631/1000000)⟩, ⟨areaIndex (1,2,7),true,(89177/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 33,[99, 7, 71],⟨areaIndex (0,5,8),true,(14469/50000)⟩⟩, .regular ⟨.polynomial 34,[3, 93, 88],⟨areaIndex (1,2,3),true,(399981/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[89, 6, 78],⟨areaIndex (2,3,8),true,(31699/100000)⟩⟩, .regular ⟨.polynomial 36,[79, 78, 8],⟨areaIndex (3,8,9),true,(38017/125000)⟩⟩,
   .regular ⟨.polynomial 37,[74, 72, 9],⟨areaIndex (5,7,9),true,(38017/125000)⟩⟩, .regular ⟨.polynomial 2,[22, 91, 100, 93, 64],⟨areaIndex (2,5,9),true,(29923/200000)⟩⟩,
   .regular ⟨.polynomial 38,[119, 2, 109, 27, 70],⟨areaIndex (1,3,8),true,(117057/1000000)⟩⟩, .regular ⟨.polynomial 39,[109, 77, 6, 15, 69],⟨areaIndex (4,5,8),true,(97187/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[96, 76, 2, 45, 57],⟨areaIndex (2,5,8),true,(11831/100000)⟩⟩, .regular ⟨.polynomial 40,[7, 108, 97, 119, 26, 41, 64],⟨areaIndex (0,2,6),true,(169243/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[30, 109, 91, 0, 98, 111, 25],⟨areaIndex (0,3,6),true,(167829/1000000)⟩⟩, .regular ⟨.polynomial 42,[54, 106, 6, 9, 86, 28, 60],⟨areaIndex (1,2,7),true,(13439/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(13439/62500)⟩, ⟨areaIndex (0,3,6),true,(167829/1000000)⟩, ⟨areaIndex (0,2,6),true,(169243/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(11831/100000)⟩, ⟨areaIndex (4,5,8),true,(97187/1000000)⟩, ⟨areaIndex (1,3,8),true,(117057/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(29923/200000)⟩, ⟨areaIndex (5,7,9),true,(38017/125000)⟩, ⟨areaIndex (3,8,9),true,(38017/125000)⟩,
   ⟨areaIndex (2,3,8),true,(31699/100000)⟩, ⟨areaIndex (1,2,3),true,(399981/1000000)⟩, ⟨areaIndex (0,5,8),true,(14469/50000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[110, 98, 7, 119, 35, 99, 28],⟨areaIndex (0,7,9),true,(291683/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 8, 106, 95, 30, 88, 29],⟨areaIndex (1,7,9),true,(248601/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[112, 1, 62],⟨areaIndex (0,5,9),true,(19289/40000)⟩⟩, .regular ⟨.polynomial 24,[3, 107, 102],⟨areaIndex (1,2,3),true,(6266/15625)⟩⟩,
   .regular ⟨.polynomial 25,[108, 2, 91],⟨areaIndex (1,3,9),true,(434601/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 21, 87],⟨areaIndex (2,5,7),true,(3423/10000)⟩⟩,
   .support 28 ⟨areaIndex (0,5,8), areaIndex (0,1,5), areaIndex (1,5,8), (1023/1000)⟩ [17, 85] ⟨areaIndex (1,5,8),true,(7979/40000)⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(6266/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[85, 57, 19, 123, 23, 112, 20],⟨areaIndex (1,7,8),true,(145473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[77, 22, 111, 14, 131, 10, 122],⟨areaIndex (0,6,8),true,(51703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[31, 92, 1, 3, 117, 16, 104],⟨areaIndex (2,8,9),true,(102937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[39, 66, 5, 110, 137, 136, 134],⟨areaIndex (0,1,7),true,(128703/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(128703/1000000)⟩, ⟨areaIndex (2,8,9),true,(102937/1000000)⟩, ⟨areaIndex (0,6,8),true,(51703/500000)⟩,
   ⟨areaIndex (1,7,8),true,(145473/1000000)⟩, ⟨areaIndex (1,2,5),true,(6266/15625)⟩, ⟨areaIndex (1,5,8),true,(7979/40000)⟩,
   ⟨areaIndex (2,5,7),true,(3423/10000)⟩, ⟨areaIndex (1,3,9),true,(434601/1000000)⟩, ⟨areaIndex (1,2,3),true,(6266/15625)⟩,
   ⟨areaIndex (0,5,9),true,(19289/40000)⟩, ⟨areaIndex (1,7,9),true,(248601/1000000)⟩, ⟨areaIndex (0,7,9),true,(291683/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[39, 16, 15, 108, 106, 96, 19],⟨areaIndex (7,8,9),true,(121533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[75, 97, 100, 105, 22, 109, 2],⟨areaIndex (2,7,8),true,(34323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[75, 21, 101, 69, 10, 6, 121],⟨areaIndex (1,2,7),true,(244437/1000000)⟩⟩, .regular ⟨.polynomial 33,[126, 5, 98],⟨areaIndex (0,5,8),true,(144703/500000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 120, 115],⟨areaIndex (1,2,3),true,(430437/1000000)⟩⟩, .regular ⟨.polynomial 35,[116, 3, 105],⟨areaIndex (2,3,8),true,(80823/250000)⟩⟩,
   .regular ⟨.polynomial 36,[106, 105, 5],⟨areaIndex (3,8,9),true,(307533/1000000)⟩⟩, .regular ⟨.polynomial 37,[101, 99, 6],⟨areaIndex (5,7,9),true,(307533/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 118, 127, 120, 91],⟨areaIndex (2,5,9),true,(19461/125000)⟩⟩, .regular ⟨.polynomial 38,[146, 2, 136, 16, 97],⟨areaIndex (1,3,8),true,(31161/250000)⟩⟩,
   .regular ⟨.polynomial 39,[136, 104, 6, 42, 96],⟨areaIndex (4,5,8),true,(97193/1000000)⟩⟩, .regular ⟨.polynomial 8,[123, 103, 2, 72, 84],⟨areaIndex (2,5,8),true,(119557/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(119557/1000000)⟩, ⟨areaIndex (4,5,8),true,(97193/1000000)⟩, ⟨areaIndex (1,3,8),true,(31161/250000)⟩,
   ⟨areaIndex (2,5,9),true,(19461/125000)⟩, ⟨areaIndex (5,7,9),true,(307533/1000000)⟩, ⟨areaIndex (3,8,9),true,(307533/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(80823/250000)⟩, ⟨areaIndex (1,2,3),true,(430437/1000000)⟩, ⟨areaIndex (0,5,8),true,(144703/500000)⟩,
   ⟨areaIndex (1,2,7),true,(244437/1000000)⟩, ⟨areaIndex (2,7,8),true,(34323/250000)⟩, ⟨areaIndex (7,8,9),true,(121533/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 40,[7, 135, 124, 146, 16, 25, 91],⟨areaIndex (0,2,6),true,(89927/500000)⟩⟩, .regular ⟨.polynomial 41,[57, 136, 118, 0, 125, 138, 52],⟨areaIndex (0,3,6),true,(169263/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[136, 124, 6, 145, 23, 125, 54],⟨areaIndex (0,7,9),true,(7433/25000)⟩⟩, .regular ⟨.polynomial 44,[152, 107, 22, 11, 147, 76, 103],⟨areaIndex (1,5,8),true,(201607/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 8, 133, 122, 20, 115, 56],⟨areaIndex (1,7,9),true,(265073/1000000)⟩⟩, .regular ⟨.polynomial 23,[139, 2, 89],⟨areaIndex (0,5,9),true,(243931/500000)⟩⟩,
   .regular ⟨.polynomial 25,[134, 1, 117],⟨areaIndex (1,3,9),true,(451073/1000000)⟩⟩, .regular ⟨.polynomial 43,[7, 17, 113],⟨areaIndex (2,5,7),true,(349849/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[15],⟨areaIndex (1,2,5),true,(430437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[110, 82, 17, 148, 21, 137, 45],⟨areaIndex (1,7,8),true,(146031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,6, true⟩,[102, 47, 136, 12, 156, 8, 147],⟨areaIndex (0,6,8),true,(51803/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[56, 117, 1, 7, 142, 14, 129],⟨areaIndex (2,8,9),true,(20809/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(20809/200000)⟩, ⟨areaIndex (0,6,8),true,(51803/500000)⟩, ⟨areaIndex (1,7,8),true,(146031/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(430437/1000000)⟩, ⟨areaIndex (2,5,7),true,(349849/1000000)⟩, ⟨areaIndex (1,3,9),true,(451073/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(243931/500000)⟩, ⟨areaIndex (1,7,9),true,(265073/1000000)⟩, ⟨areaIndex (1,5,8),true,(201607/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(7433/25000)⟩, ⟨areaIndex (0,3,6),true,(169263/1000000)⟩, ⟨areaIndex (0,2,6),true,(89927/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[64, 91, 4, 135, 162, 161, 159],⟨areaIndex (0,1,7),true,(129491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[64, 14, 13, 133, 131, 121, 17],⟨areaIndex (7,8,9),true,(15249/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[100, 122, 125, 130, 20, 134, 2],⟨areaIndex (2,7,8),true,(27739/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[100, 19, 126, 94, 22, 6, 146],⟨areaIndex (1,2,7),true,(260317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[101, 120, 21, 89, 23, 7, 147],⟨areaIndex (1,2,8),true,(260317/1000000)⟩⟩, .regular ⟨.polynomial 33,[152, 6, 124],⟨areaIndex (0,5,8),true,(144803/500000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 146, 141],⟨areaIndex (1,2,3),true,(446317/1000000)⟩⟩, .regular ⟨.polynomial 35,[142, 4, 131],⟨areaIndex (2,3,8),true,(64939/200000)⟩⟩,
   .regular ⟨.polynomial 36,[132, 131, 6],⟨areaIndex (3,8,9),true,(38499/125000)⟩⟩, .regular ⟨.polynomial 37,[127, 125, 7],⟨areaIndex (5,7,9),true,(38499/125000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 144, 153, 146, 117],⟨areaIndex (2,5,9),true,(159629/1000000)⟩⟩, .regular ⟨.polynomial 39,[161, 129, 5, 67, 121],⟨areaIndex (4,5,8),true,(97237/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(97237/1000000)⟩, ⟨areaIndex (2,5,9),true,(159629/1000000)⟩, ⟨areaIndex (5,7,9),true,(38499/125000)⟩,
   ⟨areaIndex (3,8,9),true,(38499/125000)⟩, ⟨areaIndex (2,3,8),true,(64939/200000)⟩, ⟨areaIndex (1,2,3),true,(446317/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(144803/500000)⟩, ⟨areaIndex (1,2,8),true,(260317/1000000)⟩, ⟨areaIndex (1,2,7),true,(260317/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(27739/200000)⟩, ⟨areaIndex (7,8,9),true,(15249/125000)⟩, ⟨areaIndex (0,1,7),true,(129491/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 8,[148, 128, 1, 97, 109],⟨areaIndex (2,5,8),true,(60183/500000)⟩⟩, .regular ⟨.polynomial 40,[6, 160, 149, 171, 16, 23, 116],⟨areaIndex (0,2,6),true,(93477/500000)⟩⟩,
   .regular ⟨.polynomial 41,[82, 161, 143, 0, 150, 163, 77],⟨areaIndex (0,3,6),true,(170223/1000000)⟩⟩, .regular ⟨.polynomial 15,[161, 149, 5, 170, 21, 150, 79],⟨areaIndex (0,7,9),true,(298161/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[177, 132, 21, 10, 172, 101, 128],⟨areaIndex (1,5,8),true,(103889/500000)⟩⟩, .regular ⟨.polynomial 20,[10, 7, 158, 147, 20, 140, 81],⟨areaIndex (1,7,9),true,(273699/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[164, 2, 114],⟨areaIndex (0,5,9),true,(488703/1000000)⟩⟩, .regular ⟨.polynomial 25,[159, 1, 142],⟨areaIndex (1,3,9),true,(459699/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 17, 138],⟨areaIndex (2,5,7),true,(352061/1000000)⟩⟩, .regular ⟨.polynomial 29,[14],⟨areaIndex (1,2,5),true,(446317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[135, 107, 16, 173, 21, 162, 70],⟨areaIndex (1,7,8),true,(146179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,6, true⟩,[129, 155, 161, 18, 181, 9, 172],⟨areaIndex (0,6,8),true,(104261/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,6,8),true,(104261/1000000)⟩, ⟨areaIndex (1,7,8),true,(146179/1000000)⟩, ⟨areaIndex (1,2,5),true,(446317/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(352061/1000000)⟩, ⟨areaIndex (1,3,9),true,(459699/1000000)⟩, ⟨areaIndex (0,5,9),true,(488703/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(273699/1000000)⟩, ⟨areaIndex (1,5,8),true,(103889/500000)⟩, ⟨areaIndex (0,7,9),true,(298161/1000000)⟩,
   ⟨areaIndex (0,3,6),true,(170223/1000000)⟩, ⟨areaIndex (0,2,6),true,(93477/500000)⟩, ⟨areaIndex (2,5,8),true,(60183/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[81, 142, 1, 7, 167, 13, 154],⟨areaIndex (2,8,9),true,(6547/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[89, 116, 4, 160, 187, 186, 184],⟨areaIndex (0,1,7),true,(129721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[89, 14, 13, 158, 156, 146, 16],⟨areaIndex (7,8,9),true,(61027/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[125, 147, 150, 155, 19, 159, 2],⟨areaIndex (2,7,8),true,(27819/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[125, 18, 151, 119, 21, 6, 171],⟨areaIndex (1,2,7),true,(33549/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[126, 145, 20, 114, 22, 7, 172],⟨areaIndex (1,2,8),true,(33549/125000)⟩⟩,
   .regular ⟨.polynomial 33,[177, 6, 149],⟨areaIndex (0,5,8),true,(290261/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 171, 166],⟨areaIndex (1,2,3),true,(56799/125000)⟩⟩,
   .regular ⟨.polynomial 35,[167, 4, 156],⟨areaIndex (2,3,8),true,(65019/200000)⟩⟩, .regular ⟨.polynomial 36,[157, 156, 6],⟨areaIndex (3,8,9),true,(154027/500000)⟩⟩,
   .regular ⟨.polynomial 37,[152, 150, 7],⟨areaIndex (5,7,9),true,(154027/500000)⟩⟩, .regular ⟨.polynomial 2,[13, 169, 178, 171, 142],⟨areaIndex (2,5,9),true,(161757/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(161757/1000000)⟩, ⟨areaIndex (5,7,9),true,(154027/500000)⟩, ⟨areaIndex (3,8,9),true,(154027/500000)⟩,
   ⟨areaIndex (2,3,8),true,(65019/200000)⟩, ⟨areaIndex (1,2,3),true,(56799/125000)⟩, ⟨areaIndex (0,5,8),true,(290261/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(33549/125000)⟩, ⟨areaIndex (1,2,7),true,(33549/125000)⟩, ⟨areaIndex (2,7,8),true,(27819/200000)⟩,
   ⟨areaIndex (7,8,9),true,(61027/500000)⟩, ⟨areaIndex (0,1,7),true,(129721/1000000)⟩, ⟨areaIndex (2,8,9),true,(6547/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 39,[186, 154, 5, 92, 146],⟨areaIndex (4,5,8),true,(97379/1000000)⟩⟩, .regular ⟨.polynomial 8,[173, 153, 1, 122, 134],⟨areaIndex (2,5,8),true,(120803/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 185, 174, 196, 16, 23, 141],⟨areaIndex (0,2,6),true,(9543/50000)⟩⟩, .regular ⟨.polynomial 41,[107, 186, 168, 0, 175, 188, 102],⟨areaIndex (0,3,6),true,(170751/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[186, 174, 5, 195, 21, 175, 104],⟨areaIndex (0,7,9),true,(298283/1000000)⟩⟩, .regular ⟨.polynomial 44,[202, 157, 21, 10, 197, 126, 153],⟨areaIndex (1,5,8),true,(105667/500000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 7, 183, 172, 20, 165, 106],⟨areaIndex (1,7,9),true,(2781/10000)⟩⟩, .regular ⟨.polynomial 23,[189, 2, 139],⟨areaIndex (0,5,9),true,(19553/40000)⟩⟩,
   .regular ⟨.polynomial 25,[184, 1, 167],⟨areaIndex (1,3,9),true,(4641/10000)⟩⟩, .regular ⟨.polynomial 43,[7, 17, 163],⟨areaIndex (2,5,7),true,(176449/500000)⟩⟩,
   .regular ⟨.polynomial 29,[14],⟨areaIndex (1,2,5),true,(56799/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[160, 132, 16, 198, 21, 187, 95],⟨areaIndex (1,7,8),true,(146223/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(146223/1000000)⟩, ⟨areaIndex (1,2,5),true,(56799/125000)⟩, ⟨areaIndex (2,5,7),true,(176449/500000)⟩,
   ⟨areaIndex (1,3,9),true,(4641/10000)⟩, ⟨areaIndex (0,5,9),true,(19553/40000)⟩, ⟨areaIndex (1,7,9),true,(2781/10000)⟩,
   ⟨areaIndex (1,5,8),true,(105667/500000)⟩, ⟨areaIndex (0,7,9),true,(298283/1000000)⟩, ⟨areaIndex (0,3,6),true,(170751/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(9543/50000)⟩, ⟨areaIndex (2,5,8),true,(120803/1000000)⟩, ⟨areaIndex (4,5,8),true,(97379/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,0,6, true⟩,[154, 180, 186, 18, 206, 9, 197],⟨areaIndex (0,6,8),true,(104729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[106, 167, 1, 7, 192, 13, 179],⟨areaIndex (2,8,9),true,(105131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[114, 141, 4, 185, 212, 211, 209],⟨areaIndex (0,1,7),true,(129809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[114, 14, 13, 183, 181, 171, 16],⟨areaIndex (7,8,9),true,(122063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[150, 172, 175, 180, 19, 184, 2],⟨areaIndex (2,7,8),true,(69621/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[150, 18, 176, 144, 21, 6, 196],⟨areaIndex (1,2,7),true,(68107/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[151, 170, 20, 139, 22, 7, 197],⟨areaIndex (1,2,8),true,(68107/250000)⟩⟩, .regular ⟨.polynomial 33,[202, 6, 174],⟨areaIndex (0,5,8),true,(290729/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2, 196, 191],⟨areaIndex (1,2,3),true,(114607/250000)⟩⟩, .regular ⟨.polynomial 35,[192, 4, 181],⟨areaIndex (2,3,8),true,(162621/500000)⟩⟩,
   .regular ⟨.polynomial 36,[182, 181, 6],⟨areaIndex (3,8,9),true,(308063/1000000)⟩⟩, .regular ⟨.polynomial 37,[177, 175, 7],⟨areaIndex (5,7,9),true,(308063/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(308063/1000000)⟩, ⟨areaIndex (3,8,9),true,(308063/1000000)⟩, ⟨areaIndex (2,3,8),true,(162621/500000)⟩,
   ⟨areaIndex (1,2,3),true,(114607/250000)⟩, ⟨areaIndex (0,5,8),true,(290729/1000000)⟩, ⟨areaIndex (1,2,8),true,(68107/250000)⟩,
   ⟨areaIndex (1,2,7),true,(68107/250000)⟩, ⟨areaIndex (2,7,8),true,(69621/500000)⟩, ⟨areaIndex (7,8,9),true,(122063/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(129809/1000000)⟩, ⟨areaIndex (2,8,9),true,(105131/1000000)⟩, ⟨areaIndex (0,6,8),true,(104729/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 2,[13, 194, 203, 196, 167],⟨areaIndex (2,5,9),true,(4071/25000)⟩⟩, .regular ⟨.polynomial 39,[211, 179, 5, 117, 171],⟨areaIndex (4,5,8),true,(48741/500000)⟩⟩,
   .regular ⟨.polynomial 8,[198, 178, 1, 147, 159],⟨areaIndex (2,5,8),true,(4841/40000)⟩⟩, .regular ⟨.polynomial 40,[6, 210, 199, 221, 16, 23, 166],⟨areaIndex (0,2,6),true,(19287/100000)⟩⟩,
   .regular ⟨.polynomial 41,[132, 211, 193, 0, 200, 213, 127],⟨areaIndex (0,3,6),true,(85511/500000)⟩⟩, .regular ⟨.polynomial 15,[211, 199, 5, 220, 21, 200, 129],⟨areaIndex (0,7,9),true,(298301/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[227, 182, 21, 10, 222, 151, 178],⟨areaIndex (1,5,8),true,(213233/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 7, 208, 197, 20, 190, 131],⟨areaIndex (1,7,9),true,(280303/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[214, 2, 164],⟨areaIndex (0,5,9),true,(488843/1000000)⟩⟩, .regular ⟨.polynomial 25,[209, 1, 192],⟨areaIndex (1,3,9),true,(466303/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 17, 188],⟨areaIndex (2,5,7),true,(353267/1000000)⟩⟩, .regular ⟨.polynomial 29,[14],⟨areaIndex (1,2,5),true,(114607/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(114607/250000)⟩, ⟨areaIndex (2,5,7),true,(353267/1000000)⟩, ⟨areaIndex (1,3,9),true,(466303/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(488843/1000000)⟩, ⟨areaIndex (1,7,9),true,(280303/1000000)⟩, ⟨areaIndex (1,5,8),true,(213233/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(298301/1000000)⟩, ⟨areaIndex (0,3,6),true,(85511/500000)⟩, ⟨areaIndex (0,2,6),true,(19287/100000)⟩,
   ⟨areaIndex (2,5,8),true,(4841/40000)⟩, ⟨areaIndex (4,5,8),true,(48741/500000)⟩, ⟨areaIndex (2,5,9),true,(4071/25000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[185, 157, 16, 223, 21, 212, 120],⟨areaIndex (1,7,8),true,(146239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,6, true⟩,[179, 205, 211, 18, 231, 9, 222],⟨areaIndex (0,6,8),true,(10497/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[131, 192, 1, 7, 217, 13, 204],⟨areaIndex (2,8,9),true,(105323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[139, 166, 4, 210, 237, 236, 234],⟨areaIndex (0,1,7),true,(129847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[139, 14, 13, 208, 206, 196, 16],⟨areaIndex (7,8,9),true,(7629/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[175, 197, 200, 205, 19, 209, 2],⟨areaIndex (2,7,8),true,(139307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[175, 18, 201, 169, 21, 6, 221],⟨areaIndex (1,2,7),true,(68609/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[176, 195, 20, 164, 22, 7, 222],⟨areaIndex (1,2,8),true,(68609/250000)⟩⟩,
   .regular ⟨.polynomial 33,[227, 6, 199],⟨areaIndex (0,5,8),true,(29097/100000)⟩⟩, .regular ⟨.polynomial 34,[2, 221, 216],⟨areaIndex (1,2,3),true,(115109/250000)⟩⟩,
   .regular ⟨.polynomial 35,[217, 4, 206],⟨areaIndex (2,3,8),true,(325307/1000000)⟩⟩, .regular ⟨.polynomial 36,[207, 206, 6],⟨areaIndex (3,8,9),true,(9627/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(9627/31250)⟩, ⟨areaIndex (2,3,8),true,(325307/1000000)⟩, ⟨areaIndex (1,2,3),true,(115109/250000)⟩,
   ⟨areaIndex (0,5,8),true,(29097/100000)⟩, ⟨areaIndex (1,2,8),true,(68609/250000)⟩, ⟨areaIndex (1,2,7),true,(68609/250000)⟩,
   ⟨areaIndex (2,7,8),true,(139307/1000000)⟩, ⟨areaIndex (7,8,9),true,(7629/62500)⟩, ⟨areaIndex (0,1,7),true,(129847/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(105323/1000000)⟩, ⟨areaIndex (0,6,8),true,(10497/100000)⟩, ⟨areaIndex (1,7,8),true,(146239/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 37,[202, 200, 7],⟨areaIndex (5,7,9),true,(9627/31250)⟩⟩, .regular ⟨.polynomial 2,[13, 219, 228, 221, 192],⟨areaIndex (2,5,9),true,(8169/50000)⟩⟩,
   .regular ⟨.polynomial 8,[222, 202, 0, 171, 183],⟨areaIndex (2,5,8),true,(7571/62500)⟩⟩, .regular ⟨.polynomial 40,[5, 234, 223, 245, 15, 22, 190],⟨areaIndex (0,2,6),true,(4847/25000)⟩⟩,
   .regular ⟨.polynomial 41,[156, 235, 217, 0, 224, 237, 151],⟨areaIndex (0,3,6),true,(171159/1000000)⟩⟩, .regular ⟨.polynomial 15,[235, 223, 4, 244, 20, 224, 153],⟨areaIndex (0,7,9),true,(298303/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[251, 206, 20, 9, 246, 175, 202],⟨areaIndex (1,5,8),true,(214189/1000000)⟩⟩, .regular ⟨.polynomial 20,[9, 6, 232, 221, 19, 214, 155],⟨areaIndex (1,7,9),true,(1407/5000)⟩⟩,
   .regular ⟨.polynomial 23,[238, 2, 188],⟨areaIndex (0,5,9),true,(97769/200000)⟩⟩, .regular ⟨.polynomial 25,[233, 1, 216],⟨areaIndex (1,3,9),true,(2337/5000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 16, 212],⟨areaIndex (2,5,7),true,(353443/1000000)⟩⟩, .regular ⟨.polynomial 29,[13],⟨areaIndex (1,2,5),true,(115109/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(115109/250000)⟩, ⟨areaIndex (2,5,7),true,(353443/1000000)⟩, ⟨areaIndex (1,3,9),true,(2337/5000)⟩,
   ⟨areaIndex (0,5,9),true,(97769/200000)⟩, ⟨areaIndex (1,7,9),true,(1407/5000)⟩, ⟨areaIndex (1,5,8),true,(214189/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(298303/1000000)⟩, ⟨areaIndex (0,3,6),true,(171159/1000000)⟩, ⟨areaIndex (0,2,6),true,(4847/25000)⟩,
   ⟨areaIndex (2,5,8),true,(7571/62500)⟩, ⟨areaIndex (2,5,9),true,(8169/50000)⟩, ⟨areaIndex (5,7,9),true,(9627/31250)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[209, 181, 15, 247, 20, 236, 144],⟨areaIndex (1,7,8),true,(73123/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,6, true⟩,[203, 229, 235, 17, 255, 9, 246],⟨areaIndex (0,6,8),true,(105091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[155, 216, 1, 7, 241, 12, 228],⟨areaIndex (2,8,9),true,(105419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[163, 190, 4, 234, 261, 260, 258],⟨areaIndex (0,1,7),true,(25973/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[198, 220, 223, 228, 17, 232, 1],⟨areaIndex (2,7,8),true,(139337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[198, 16, 224, 192, 19, 5, 244],⟨areaIndex (1,2,7),true,(275433/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[249, 4, 221],⟨areaIndex (0,5,8),true,(291091/1000000)⟩⟩, .regular ⟨.polynomial 34,[1, 243, 238],⟨areaIndex (1,2,3),true,(461433/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[239, 3, 228],⟨areaIndex (2,3,8),true,(325337/1000000)⟩⟩, .regular ⟨.polynomial 2,[9, 239, 248, 241, 212],⟨areaIndex (2,5,9),true,(163649/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 253, 242, 264, 10, 17, 209],⟨areaIndex (0,2,6),true,(12149/62500)⟩⟩, .regular ⟨.polynomial 41,[175, 254, 236, 0, 243, 256, 170],⟨areaIndex (0,3,6),true,(171227/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,6),true,(171227/1000000)⟩, ⟨areaIndex (0,2,6),true,(12149/62500)⟩, ⟨areaIndex (2,5,9),true,(163649/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(325337/1000000)⟩, ⟨areaIndex (1,2,3),true,(461433/1000000)⟩, ⟨areaIndex (0,5,8),true,(291091/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(275433/1000000)⟩, ⟨areaIndex (2,7,8),true,(139337/1000000)⟩, ⟨areaIndex (0,1,7),true,(25973/200000)⟩,
   ⟨areaIndex (2,8,9),true,(105419/1000000)⟩, ⟨areaIndex (0,6,8),true,(105091/1000000)⟩, ⟨areaIndex (1,7,8),true,(73123/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 15,[254, 242, 23, 263, 15, 243, 172],⟨areaIndex (0,7,9),true,(4661/15625)⟩⟩, .regular ⟨.polynomial 44,[270, 225, 15, 6, 265, 194, 221],⟨areaIndex (1,5,8),true,(107333/500000)⟩⟩,
   .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(461433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[224, 196, 8, 262, 11, 251, 159],⟨areaIndex (1,7,8),true,(117/800)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[169, 230, 0, 2, 255, 6, 242],⟨areaIndex (2,8,9),true,(105467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[211, 233, 236, 241, 8, 245, 0],⟨areaIndex (2,7,8),true,(17419/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[211, 29, 237, 205, 10, 3, 257],⟨areaIndex (1,2,7),true,(275929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[212, 231, 31, 200, 11, 4, 258],⟨areaIndex (1,2,8),true,(275929/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 256, 251],⟨areaIndex (1,2,3),true,(461929/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 251, 260, 253, 224],⟨areaIndex (2,5,9),true,(163783/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[254, 234, 0, 203, 215],⟨areaIndex (2,5,8),true,(121219/1000000)⟩⟩, .regular ⟨.polynomial 40,[2, 266, 255, 277, 8, 11, 222],⟨areaIndex (0,2,6),true,(97317/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(97317/500000)⟩, ⟨areaIndex (2,5,8),true,(121219/1000000)⟩, ⟨areaIndex (2,5,9),true,(163783/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(461929/1000000)⟩, ⟨areaIndex (1,2,8),true,(275929/1000000)⟩, ⟨areaIndex (1,2,7),true,(275929/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(17419/125000)⟩, ⟨areaIndex (2,8,9),true,(105467/1000000)⟩, ⟨areaIndex (1,7,8),true,(117/800)⟩,
   ⟨areaIndex (1,2,5),true,(461433/1000000)⟩, ⟨areaIndex (1,5,8),true,(107333/500000)⟩, ⟨areaIndex (0,7,9),true,(4661/15625)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 43,[1, 6, 238],⟨areaIndex (2,5,7),true,(353571/1000000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (1,2,5),true,(461929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,6, true⟩,[228, 254, 260, 6, 280, 2, 271],⟨areaIndex (0,6,8),true,(52591/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[187, 214, 2, 258, 285, 284, 282],⟨areaIndex (0,1,7),true,(129879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[221, 39, 247, 215, 7, 2, 267],⟨areaIndex (1,2,7),true,(11047/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[222, 241, 41, 210, 8, 3, 268],⟨areaIndex (1,2,8),true,(11047/40000)⟩⟩,
   .regular ⟨.polynomial 33,[273, 3, 245],⟨areaIndex (0,5,8),true,(145591/500000)⟩⟩, .regular ⟨.polynomial 34,[2, 267, 262],⟨areaIndex (1,2,3),true,(18487/40000)⟩⟩,
   .regular ⟨.polynomial 45,[2, 266, 260],⟨areaIndex (1,2,4),true,(18487/40000)⟩⟩, .regular ⟨.polynomial 10,[5, 220, 275, 269, 186],⟨areaIndex (0,3,7),true,(10983/100000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 21, 253],⟨areaIndex (0,3,9),true,(250567/500000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(18487/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(18487/40000)⟩, ⟨areaIndex (0,3,9),true,(250567/500000)⟩, ⟨areaIndex (0,3,7),true,(10983/100000)⟩,
   ⟨areaIndex (1,2,4),true,(18487/40000)⟩, ⟨areaIndex (1,2,3),true,(18487/40000)⟩, ⟨areaIndex (0,5,8),true,(145591/500000)⟩,
   ⟨areaIndex (1,2,8),true,(11047/40000)⟩, ⟨areaIndex (1,2,7),true,(11047/40000)⟩, ⟨areaIndex (0,1,7),true,(129879/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(52591/500000)⟩, ⟨areaIndex (1,2,5),true,(461929/1000000)⟩, ⟨areaIndex (2,5,7),true,(353571/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 6,1,2, false⟩,[243, 254, 279, 281, 294, 3, 0],⟨areaIndex (1,2,6),true,(104569/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,8,5), 6,3,9, true⟩,[242, 252, 10, 280, 2, 258, 49],⟨areaIndex (3,6,9),true,(208701/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(208701/500000)⟩, ⟨areaIndex (1,2,6),true,(104569/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,6),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(145591/500000)⟩, ⟨areaIndex (0,7,9),true,(4661/15625)⟩,
   ⟨areaIndex (1,2,6),true,(104569/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,6,9),true,(208701/500000)⟩, ⟨areaIndex (3,8,9),true,(9627/31250)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(9627/31250)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state19.contains) = true := by decide +kernel
  intro e he
  exact hb20 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhlpStage0
