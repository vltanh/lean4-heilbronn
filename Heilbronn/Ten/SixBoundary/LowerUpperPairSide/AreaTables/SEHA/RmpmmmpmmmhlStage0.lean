module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmmHL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhlStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(89649/250000)), ((21139/200000),(361109/1000000)), ((626163/1000000),(881577/1000000)), ((38039/50000),(907/1000)), ((25139/62500),(671769/1000000)), ((38039/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((649983/1000000),(86617/100000)), ((83277/200000),(667279/1000000)), ((64649/200000),(76051/125000)), ((420027/1000000),(192117/250000)), ((389051/500000),(1)), ((119863/1000000),(233637/1000000))]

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
   Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,7,9) false,
   Bracket.fact (6,8,9) false, Bracket.fact (0,2,6) true, Bracket.fact (1,4,6) true,
   Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(125864347437/250000000000)⟩, ⟨areaIndex (3,5,9),false,(403886757/500000000)⟩, ⟨areaIndex (3,4,9),false,(15349003791/31250000000)⟩,
   ⟨areaIndex (2,5,7),false,(657832420477/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(941766841/1000000000)⟩, ⟨areaIndex (2,3,4),false,(576949673/1000000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(33435583369/50000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,7,9),false,(68427/125000)⟩,
   ⟨areaIndex (0,5,7),false,(76234826529/100000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(293205544871/500000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,1,5),false,(317825391933/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(5906380417/12500000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,6,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(25139/62500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(38039/50000)⟩,
   ⟨areaIndex (1,5,9),true,(360523542607/1000000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(16564416631/50000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(38039/50000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(5041194553/25000000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(68667405503/125000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(1263812947/7812500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(50273/125000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(521181511471/1000000000000)⟩, ⟨areaIndex (0,1,9),true,(46632820013/500000000000)⟩, ⟨areaIndex (0,1,7),true,(109249805119/1000000000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(141237855527/1000000000000)⟩,
   ⟨areaIndex (0,1,3),true,(37520944463/200000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (657832420477/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (576949673/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (76234826529/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (293205544871/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (5906380417/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (25139/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (5041194553/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (68667405503/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (1263812947/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (50273/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (109249805119/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation1 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 3 2 5 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 4 0 3 5 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 6 3 5 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 2 4 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 5 9 1 2 3 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 9 1 2 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,3,4,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,6,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((1),[(0,1,5)]), ((-1),[(1,5,7)]), ((-93/125),[])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,7,5)) (ps := [6, 8]) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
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

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,3,4) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,3,6) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,3,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (3,8,9) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (5,7,9) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 1 2 3 5 7 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (3,5,7,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (1,3,5,7)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,6) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨1,0,2,4,6⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 5 6 0 2 3 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 7 9 2 3 5 6

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (3,6,7,9)

def clause45 : Clause := [(relation45.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 27, 20],⟨areaIndex (3,5,7),false,(217887/500000)⟩⟩, .regular ⟨.polynomial 1,[53, 42, 52, 45, 11],⟨areaIndex (2,5,9),true,(12897/100000)⟩⟩,
   .regular ⟨.polynomial 2,[71, 44, 65, 51, 12],⟨areaIndex (0,3,7),true,(94981/1000000)⟩⟩, .regular ⟨.polynomial 3,[53, 45, 52, 47, 2],⟨areaIndex (1,2,3),true,(324721/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[54, 46, 53, 48, 14],⟨areaIndex (3,5,7),true,(203897/1000000)⟩⟩, .regular ⟨.polynomial 4,[49, 26, 41, 0, 8],⟨areaIndex (3,5,8),true,(136379/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[50, 26, 4, 1, 7],⟨areaIndex (2,5,7),true,(295323/1000000)⟩⟩, .regular ⟨.polynomial 6,[51, 26, 5, 1, 8],⟨areaIndex (2,5,8),true,(109363/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 27, 38, 29, 8],⟨areaIndex (3,5,8),true,(165861/1000000)⟩⟩, .regular ⟨.polynomial 8,[70, 32, 64, 43, 20],⟨areaIndex (2,4,9),true,(54563/500000)⟩⟩,
   .regular ⟨.polynomial 9,[61, 40, 55, 51, 16],⟨areaIndex (2,5,9),true,(34829/250000)⟩⟩, .regular ⟨.polynomial 10,[4, 69, 32, 74, 3, 8, 25],⟨areaIndex (2,7,8),true,(49039/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(49039/500000)⟩, ⟨areaIndex (2,5,9),true,(34829/250000)⟩, ⟨areaIndex (2,4,9),true,(54563/500000)⟩,
   ⟨areaIndex (3,5,8),true,(165861/1000000)⟩, ⟨areaIndex (2,5,8),true,(109363/1000000)⟩, ⟨areaIndex (2,5,7),true,(295323/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(136379/1000000)⟩, ⟨areaIndex (3,5,7),true,(203897/1000000)⟩, ⟨areaIndex (1,2,3),true,(324721/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(94981/1000000)⟩, ⟨areaIndex (2,5,9),true,(12897/100000)⟩, ⟨areaIndex (3,5,7),false,(217887/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[71, 58, 3, 80, 70, 60, 20],⟨areaIndex (0,5,8),true,(137037/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 48, 33, 56, 40, 50, 14],⟨areaIndex (2,6,7),true,(130547/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[37, 58, 48, 47, 4, 9, 15],⟨areaIndex (2,4,7),true,(62921/500000)⟩⟩, .regular ⟨.polynomial 14,[11, 35, 57, 60, 64, 4, 16],⟨areaIndex (1,2,7),true,(169703/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 36, 66, 50, 68, 43, 20],⟨areaIndex (1,7,9),true,(191239/1000000)⟩⟩, .regular ⟨.polynomial 16,[1, 66, 59],⟨areaIndex (1,2,3),true,(355703/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[67, 1, 45],⟨areaIndex (1,3,9),true,(377239/1000000)⟩⟩, .regular ⟨.polynomial 18,[61, 4, 51],⟨areaIndex (2,3,4),true,(155921/500000)⟩⟩,
   .regular ⟨.polynomial 19,[62, 6, 49],⟨areaIndex (2,3,6),true,(316547/1000000)⟩⟩, .regular ⟨.polynomial 20,[63, 9, 49],⟨areaIndex (2,3,8),true,(142039/500000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 10, 43],⟨areaIndex (2,5,7),true,(300441/1000000)⟩⟩, .regular ⟨.polynomial 22,[40],⟨areaIndex (1,5,7),true,(213087/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(213087/500000)⟩, ⟨areaIndex (2,5,7),true,(300441/1000000)⟩, ⟨areaIndex (2,3,8),true,(142039/500000)⟩,
   ⟨areaIndex (2,3,6),true,(316547/1000000)⟩, ⟨areaIndex (2,3,4),true,(155921/500000)⟩, ⟨areaIndex (1,3,9),true,(377239/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(355703/1000000)⟩, ⟨areaIndex (1,7,9),true,(191239/1000000)⟩, ⟨areaIndex (1,2,7),true,(169703/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(62921/500000)⟩, ⟨areaIndex (2,6,7),true,(130547/1000000)⟩, ⟨areaIndex (0,5,8),true,(137037/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[6],⟨areaIndex (1,2,5),true,(355703/1000000)⟩⟩, .regular ⟨.polynomial 24,[58],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 25,[6],⟨areaIndex (2,4,5),false,(344079/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[41, 18, 14, 85, 96, 77],⟨areaIndex (1,3,8),true,(57871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[42, 19, 15, 86, 93, 77, 4],⟨areaIndex (1,7,8),true,(131267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[41, 50, 82, 16, 89, 62, 61],⟨areaIndex (3,4,8),true,(11569/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[40, 72, 79, 14, 39, 37],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[41, 73, 80, 15, 79, 71, 64],⟨areaIndex (4,5,7),true,(166369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[40, 2, 78, 4, 99, 91, 89],⟨areaIndex (0,5,8),true,(147901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,5, true⟩,[41, 3, 79, 5, 83, 81],⟨areaIndex (1,5,8),true,(20393/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[3, 55, 5, 0, 85, 23, 68],⟨areaIndex (2,8,9),true,(20067/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[40, 67, 20, 77, 10, 85, 83],⟨areaIndex (1,5,7),true,(214451/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(214451/500000)⟩, ⟨areaIndex (2,8,9),true,(20067/200000)⟩, ⟨areaIndex (1,5,8),true,(20393/125000)⟩,
   ⟨areaIndex (0,5,8),true,(147901/1000000)⟩, ⟨areaIndex (4,5,7),true,(166369/1000000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩,
   ⟨areaIndex (3,4,8),true,(11569/100000)⟩, ⟨areaIndex (1,7,8),true,(131267/1000000)⟩, ⟨areaIndex (1,3,8),true,(57871/500000)⟩,
   ⟨areaIndex (2,4,5),false,(344079/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(355703/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[10, 31, 13, 78, 10],⟨areaIndex (2,5,7),false,(610103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[10, 62, 29, 75, 71, 60, 57],⟨areaIndex (7,8,9),true,(14767/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[40, 61, 65, 70, 17, 77, 73],⟨areaIndex (2,6,7),true,(34109/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[41, 62, 66, 71, 17, 77, 4],⟨areaIndex (2,7,8),true,(16321/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[41, 60, 67, 35, 109, 107, 104],⟨areaIndex (0,1,7),true,(62871/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[42, 61, 68, 36, 23, 16, 92],⟨areaIndex (1,2,7),true,(213981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[42, 4, 61, 63, 75, 74, 73],⟨areaIndex (3,4,8),true,(63679/500000)⟩⟩, .regular ⟨.polynomial 26,[101, 99, 0],⟨areaIndex (0,3,4),true,(156679/500000)⟩⟩,
   .regular ⟨.polynomial 27,[102, 11, 35],⟨areaIndex (0,3,5),true,(203381/500000)⟩⟩, .regular ⟨.polynomial 28,[3, 94, 87],⟨areaIndex (1,2,3),true,(399981/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[88, 7, 75],⟨areaIndex (2,3,6),true,(71309/200000)⟩⟩, .regular ⟨.polynomial 30,[89, 7, 75],⟨areaIndex (2,3,8),true,(39571/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(39571/125000)⟩, ⟨areaIndex (2,3,6),true,(71309/200000)⟩, ⟨areaIndex (1,2,3),true,(399981/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(203381/500000)⟩, ⟨areaIndex (0,3,4),true,(156679/500000)⟩, ⟨areaIndex (3,4,8),true,(63679/500000)⟩,
   ⟨areaIndex (1,2,7),true,(213981/1000000)⟩, ⟨areaIndex (0,1,7),true,(62871/500000)⟩, ⟨areaIndex (2,7,8),true,(16321/125000)⟩,
   ⟨areaIndex (2,6,7),true,(34109/200000)⟩, ⟨areaIndex (7,8,9),true,(14767/125000)⟩, ⟨areaIndex (2,5,7),false,(610103/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[76, 75, 10],⟨areaIndex (3,8,9),true,(38017/125000)⟩⟩, .regular ⟨.polynomial 32,[70, 68, 11],⟨areaIndex (5,7,9),true,(38017/125000)⟩⟩,
   .regular ⟨.polynomial 1,[25, 91, 101, 94, 60],⟨areaIndex (2,5,9),true,(29923/200000)⟩⟩, .regular ⟨.polynomial 33,[120, 2, 109, 32, 64],⟨areaIndex (1,3,8),true,(117057/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[27, 82, 102, 1, 26],⟨areaIndex (1,5,9),true,(12427/31250)⟩⟩, .regular ⟨.polynomial 35,[103, 72, 0, 44, 54],⟨areaIndex (1,5,8),true,(84621/500000)⟩⟩,
   .regular ⟨.polynomial 6,[98, 73, 3, 45, 55],⟨areaIndex (2,5,8),true,(11831/100000)⟩⟩, .regular ⟨.polynomial 36,[95, 76, 0, 23, 18],⟨areaIndex (4,5,8),true,(46787/500000)⟩⟩,
   .regular ⟨.polynomial 37,[51, 107, 6, 10, 83, 31, 57],⟨areaIndex (1,2,7),true,(13439/62500)⟩⟩, .regular ⟨.polynomial 15,[11, 7, 107, 91, 32, 84, 31],⟨areaIndex (1,7,9),true,(248601/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 107, 100],⟨areaIndex (1,2,3),true,(6266/15625)⟩⟩, .regular ⟨.polynomial 17,[108, 1, 86],⟨areaIndex (1,3,9),true,(434601/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(434601/1000000)⟩, ⟨areaIndex (1,2,3),true,(6266/15625)⟩, ⟨areaIndex (1,7,9),true,(248601/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(13439/62500)⟩, ⟨areaIndex (4,5,8),true,(46787/500000)⟩, ⟨areaIndex (2,5,8),true,(11831/100000)⟩,
   ⟨areaIndex (1,5,8),true,(84621/500000)⟩, ⟨areaIndex (1,5,9),true,(12427/31250)⟩, ⟨areaIndex (1,3,8),true,(117057/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(29923/200000)⟩, ⟨areaIndex (5,7,9),true,(38017/125000)⟩, ⟨areaIndex (3,8,9),true,(38017/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[61, 87, 10],⟨areaIndex (3,5,7),false,(205319/500000)⟩⟩, .regular ⟨.polynomial 23,[2],⟨areaIndex (1,2,5),true,(6266/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[78, 99, 116, 124, 18, 42, 95],⟨areaIndex (3,4,6),true,(72821/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[77, 54, 30, 121, 22, 112, 27],⟨areaIndex (1,7,8),true,(134663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[72, 21, 110, 12, 131, 19, 121],⟨areaIndex (0,5,8),true,(148673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[34, 86, 1, 11, 116, 14, 99],⟨areaIndex (2,8,9),true,(102199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[39, 10, 11, 104, 100, 89, 16],⟨areaIndex (7,8,9),true,(121533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[69, 90, 94, 99, 19, 105, 1],⟨areaIndex (2,7,8),true,(137073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[69, 18, 95, 63, 137, 135, 132],⟨areaIndex (0,1,7),true,(64343/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[70, 19, 96, 64, 10, 7, 120],⟨areaIndex (1,2,7),true,(244437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[71, 20, 97, 65, 23, 107, 105],⟨areaIndex (2,6,7),true,(192227/1000000)⟩⟩, .regular ⟨.polynomial 27,[129, 6, 62],⟨areaIndex (0,3,5),true,(203767/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(203767/500000)⟩, ⟨areaIndex (2,6,7),true,(192227/1000000)⟩, ⟨areaIndex (1,2,7),true,(244437/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(64343/500000)⟩, ⟨areaIndex (2,7,8),true,(137073/1000000)⟩, ⟨areaIndex (7,8,9),true,(121533/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(102199/1000000)⟩, ⟨areaIndex (0,5,8),true,(148673/1000000)⟩, ⟨areaIndex (1,7,8),true,(134663/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(72821/500000)⟩, ⟨areaIndex (1,2,5),true,(6266/15625)⟩, ⟨areaIndex (3,5,7),false,(205319/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 28,[2, 121, 114],⟨areaIndex (1,2,3),true,(430437/1000000)⟩⟩, .regular ⟨.polynomial 29,[115, 2, 102],⟨areaIndex (2,3,6),true,(378227/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[116, 6, 102],⟨areaIndex (2,3,8),true,(323073/1000000)⟩⟩, .regular ⟨.polynomial 31,[103, 102, 8],⟨areaIndex (3,8,9),true,(307533/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[97, 95, 9],⟨areaIndex (5,7,9),true,(307533/1000000)⟩⟩, .regular ⟨.polynomial 1,[15, 118, 128, 121, 87],⟨areaIndex (2,5,9),true,(19461/125000)⟩⟩,
   .regular ⟨.polynomial 33,[147, 2, 136, 18, 91],⟨areaIndex (1,3,8),true,(31161/250000)⟩⟩, .regular ⟨.polynomial 34,[17, 109, 129, 1, 53],⟨areaIndex (1,5,9),true,(109359/250000)⟩⟩,
   .regular ⟨.polynomial 35,[130, 99, 0, 71, 81],⟨areaIndex (1,5,8),true,(2772/15625)⟩⟩, .regular ⟨.polynomial 6,[125, 100, 3, 72, 82],⟨areaIndex (2,5,8),true,(119557/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[122, 103, 0, 50, 45],⟨areaIndex (4,5,8),true,(46957/500000)⟩⟩, .regular ⟨.polynomial 15,[10, 6, 133, 117, 21, 110, 57],⟨areaIndex (1,7,9),true,(265073/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(265073/1000000)⟩, ⟨areaIndex (4,5,8),true,(46957/500000)⟩, ⟨areaIndex (2,5,8),true,(119557/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(2772/15625)⟩, ⟨areaIndex (1,5,9),true,(109359/250000)⟩, ⟨areaIndex (1,3,8),true,(31161/250000)⟩,
   ⟨areaIndex (2,5,9),true,(19461/125000)⟩, ⟨areaIndex (5,7,9),true,(307533/1000000)⟩, ⟨areaIndex (3,8,9),true,(307533/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(323073/1000000)⟩, ⟨areaIndex (2,3,6),true,(378227/1000000)⟩, ⟨areaIndex (1,2,3),true,(430437/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 39,[134, 133, 23],⟨areaIndex (1,5,7),true,(221571/500000)⟩⟩, .regular ⟨.polynomial 17,[134, 1, 112],⟨areaIndex (1,3,9),true,(451073/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 18, 107],⟨areaIndex (2,5,7),true,(34963/100000)⟩⟩, .regular ⟨.polynomial 38,[88, 114, 10],⟨areaIndex (3,5,7),false,(407241/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[15],⟨areaIndex (1,2,5),true,(430437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[103, 80, 24, 147, 20, 138, 4],⟨areaIndex (1,7,8),true,(68361/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[100, 132, 139, 20, 1, 64],⟨areaIndex (2,5,7),false,(606233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[99, 48, 137, 12, 158, 19, 148],⟨areaIndex (0,5,8),true,(149561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[61, 113, 2, 11, 143, 14, 126],⟨areaIndex (2,8,9),true,(103341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[67, 88, 6, 135, 163, 162, 160],⟨areaIndex (0,1,7),true,(32367/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[67, 11, 12, 132, 128, 117, 17],⟨areaIndex (7,8,9),true,(15249/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[97, 118, 122, 127, 20, 133, 2],⟨areaIndex (2,7,8),true,(138521/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(138521/1000000)⟩, ⟨areaIndex (7,8,9),true,(15249/125000)⟩, ⟨areaIndex (0,1,7),true,(32367/250000)⟩,
   ⟨areaIndex (2,8,9),true,(103341/1000000)⟩, ⟨areaIndex (0,5,8),true,(149561/1000000)⟩, ⟨areaIndex (2,5,7),false,(606233/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(68361/500000)⟩, ⟨areaIndex (1,2,5),true,(430437/1000000)⟩, ⟨areaIndex (3,5,7),false,(407241/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(34963/100000)⟩, ⟨areaIndex (1,3,9),true,(451073/1000000)⟩, ⟨areaIndex (1,5,7),true,(221571/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[97, 19, 123, 91, 23, 7, 147],⟨areaIndex (1,2,7),true,(260317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[98, 20, 124, 92, 23, 134, 132],⟨areaIndex (2,6,7),true,(20159/100000)⟩⟩,
   .regular ⟨.polynomial 27,[156, 6, 89],⟨areaIndex (0,3,5),true,(204211/500000)⟩⟩, .regular ⟨.polynomial 28,[2, 148, 141],⟨areaIndex (1,2,3),true,(446317/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[142, 2, 129],⟨areaIndex (2,3,6),true,(38759/100000)⟩⟩, .regular ⟨.polynomial 30,[143, 5, 129],⟨areaIndex (2,3,8),true,(324521/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[130, 129, 7],⟨areaIndex (3,8,9),true,(38499/125000)⟩⟩, .regular ⟨.polynomial 32,[124, 122, 8],⟨areaIndex (5,7,9),true,(38499/125000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 145, 155, 148, 114],⟨areaIndex (2,5,9),true,(159629/1000000)⟩⟩, .regular ⟨.polynomial 33,[174, 2, 163, 19, 118],⟨areaIndex (1,3,8),true,(1267/10000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 136, 156, 1, 80],⟨areaIndex (1,5,9),true,(463247/1000000)⟩⟩, .regular ⟨.polynomial 35,[157, 126, 0, 98, 108],⟨areaIndex (1,5,8),true,(45677/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(45677/250000)⟩, ⟨areaIndex (1,5,9),true,(463247/1000000)⟩, ⟨areaIndex (1,3,8),true,(1267/10000)⟩,
   ⟨areaIndex (2,5,9),true,(159629/1000000)⟩, ⟨areaIndex (5,7,9),true,(38499/125000)⟩, ⟨areaIndex (3,8,9),true,(38499/125000)⟩,
   ⟨areaIndex (2,3,8),true,(324521/1000000)⟩, ⟨areaIndex (2,3,6),true,(38759/100000)⟩, ⟨areaIndex (1,2,3),true,(446317/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(204211/500000)⟩, ⟨areaIndex (2,6,7),true,(20159/100000)⟩, ⟨areaIndex (1,2,7),true,(260317/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 6,[152, 127, 3, 99, 109],⟨areaIndex (2,5,8),true,(60183/500000)⟩⟩, .regular ⟨.polynomial 36,[149, 130, 0, 77, 18],⟨areaIndex (4,5,8),true,(18947/200000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 6, 160, 144, 21, 137, 84],⟨areaIndex (1,7,9),true,(273699/1000000)⟩⟩, .regular ⟨.polynomial 39,[161, 160, 23],⟨areaIndex (1,5,7),true,(446539/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[161, 1, 139],⟨areaIndex (1,3,9),true,(459699/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 17, 134],⟨areaIndex (2,5,7),true,(351887/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[115, 141, 10],⟨areaIndex (3,5,7),false,(203391/500000)⟩⟩, .regular ⟨.polynomial 23,[15],⟨areaIndex (1,2,5),true,(446317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[130, 107, 24, 174, 22, 165, 4],⟨areaIndex (1,7,8),true,(137229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[127, 159, 166, 20, 1, 91],⟨areaIndex (2,5,7),false,(120821/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[126, 75, 164, 12, 185, 19, 175],⟨areaIndex (0,5,8),true,(18737/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[88, 140, 2, 11, 170, 14, 153],⟨areaIndex (2,8,9),true,(3251/31250)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(3251/31250)⟩, ⟨areaIndex (0,5,8),true,(18737/125000)⟩, ⟨areaIndex (2,5,7),false,(120821/200000)⟩,
   ⟨areaIndex (1,7,8),true,(137229/1000000)⟩, ⟨areaIndex (1,2,5),true,(446317/1000000)⟩, ⟨areaIndex (3,5,7),false,(203391/500000)⟩,
   ⟨areaIndex (2,5,7),true,(351887/1000000)⟩, ⟨areaIndex (1,3,9),true,(459699/1000000)⟩, ⟨areaIndex (1,5,7),true,(446539/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(273699/1000000)⟩, ⟨areaIndex (4,5,8),true,(18947/200000)⟩, ⟨areaIndex (2,5,8),true,(60183/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[94, 115, 6, 162, 190, 189, 187],⟨areaIndex (0,1,7),true,(129703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[94, 11, 12, 159, 155, 144, 17],⟨areaIndex (7,8,9),true,(61027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[124, 145, 149, 154, 20, 160, 2],⟨areaIndex (2,7,8),true,(69463/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[124, 19, 150, 118, 23, 7, 174],⟨areaIndex (1,2,7),true,(33549/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[125, 20, 151, 119, 23, 161, 159],⟨areaIndex (2,6,7),true,(102661/500000)⟩⟩, .regular ⟨.polynomial 27,[183, 6, 116],⟨areaIndex (0,3,5),true,(408757/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 175, 168],⟨areaIndex (1,2,3),true,(56799/125000)⟩⟩, .regular ⟨.polynomial 29,[169, 2, 156],⟨areaIndex (2,3,6),true,(195661/500000)⟩⟩,
   .regular ⟨.polynomial 30,[170, 5, 156],⟨areaIndex (2,3,8),true,(162463/500000)⟩⟩, .regular ⟨.polynomial 31,[157, 156, 7],⟨areaIndex (3,8,9),true,(154027/500000)⟩⟩,
   .regular ⟨.polynomial 32,[151, 149, 8],⟨areaIndex (5,7,9),true,(154027/500000)⟩⟩, .regular ⟨.polynomial 1,[15, 172, 182, 175, 141],⟨areaIndex (2,5,9),true,(161757/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(161757/1000000)⟩, ⟨areaIndex (5,7,9),true,(154027/500000)⟩, ⟨areaIndex (3,8,9),true,(154027/500000)⟩,
   ⟨areaIndex (2,3,8),true,(162463/500000)⟩, ⟨areaIndex (2,3,6),true,(195661/500000)⟩, ⟨areaIndex (1,2,3),true,(56799/125000)⟩,
   ⟨areaIndex (0,3,5),true,(408757/1000000)⟩, ⟨areaIndex (2,6,7),true,(102661/500000)⟩, ⟨areaIndex (1,2,7),true,(33549/125000)⟩,
   ⟨areaIndex (2,7,8),true,(69463/500000)⟩, ⟨areaIndex (7,8,9),true,(61027/500000)⟩, ⟨areaIndex (0,1,7),true,(129703/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 33,[201, 2, 190, 19, 145],⟨areaIndex (1,3,8),true,(63867/500000)⟩⟩, .regular ⟨.polynomial 34,[17, 163, 183, 1, 107],⟨areaIndex (1,5,9),true,(477183/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[184, 153, 0, 125, 135],⟨areaIndex (1,5,8),true,(18557/100000)⟩⟩, .regular ⟨.polynomial 6,[179, 154, 3, 126, 136],⟨areaIndex (2,5,8),true,(120803/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[176, 157, 0, 104, 18],⟨areaIndex (4,5,8),true,(95189/1000000)⟩⟩, .regular ⟨.polynomial 15,[10, 6, 187, 171, 21, 164, 111],⟨areaIndex (1,7,9),true,(2781/10000)⟩⟩,
   .regular ⟨.polynomial 39,[188, 187, 23],⟨areaIndex (1,5,7),true,(223499/500000)⟩⟩, .regular ⟨.polynomial 17,[188, 1, 166],⟨areaIndex (1,3,9),true,(4641/10000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 17, 161],⟨areaIndex (2,5,7),true,(352729/1000000)⟩⟩, .regular ⟨.polynomial 38,[142, 168, 10],⟨areaIndex (3,5,7),false,(1271/3125)⟩⟩,
   .regular ⟨.polynomial 23,[15],⟨areaIndex (1,2,5),true,(56799/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[157, 134, 24, 201, 22, 192, 4],⟨areaIndex (1,7,8),true,(137321/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(137321/1000000)⟩, ⟨areaIndex (1,2,5),true,(56799/125000)⟩, ⟨areaIndex (3,5,7),false,(1271/3125)⟩,
   ⟨areaIndex (2,5,7),true,(352729/1000000)⟩, ⟨areaIndex (1,3,9),true,(4641/10000)⟩, ⟨areaIndex (1,5,7),true,(223499/500000)⟩,
   ⟨areaIndex (1,7,9),true,(2781/10000)⟩, ⟨areaIndex (4,5,8),true,(95189/1000000)⟩, ⟨areaIndex (2,5,8),true,(120803/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(18557/100000)⟩, ⟨areaIndex (1,5,9),true,(477183/1000000)⟩, ⟨areaIndex (1,3,8),true,(63867/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[154, 186, 193, 20, 1, 118],⟨areaIndex (2,5,7),false,(603023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[153, 102, 191, 12, 212, 19, 202],⟨areaIndex (0,5,8),true,(150049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[115, 167, 2, 11, 197, 14, 180],⟨areaIndex (2,8,9),true,(13049/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[121, 142, 6, 189, 217, 216, 214],⟨areaIndex (0,1,7),true,(129791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[121, 11, 12, 186, 182, 171, 17],⟨areaIndex (7,8,9),true,(122063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[151, 172, 176, 181, 20, 187, 2],⟨areaIndex (2,7,8),true,(13907/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[151, 19, 177, 145, 23, 7, 201],⟨areaIndex (1,2,7),true,(68107/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[152, 20, 178, 146, 23, 188, 186],⟨areaIndex (2,6,7),true,(12923/62500)⟩⟩,
   .regular ⟨.polynomial 27,[210, 6, 143],⟨areaIndex (0,3,5),true,(40891/100000)⟩⟩, .regular ⟨.polynomial 28,[2, 202, 195],⟨areaIndex (1,2,3),true,(114607/250000)⟩⟩,
   .regular ⟨.polynomial 29,[196, 2, 183],⟨areaIndex (2,3,6),true,(6137/15625)⟩⟩, .regular ⟨.polynomial 30,[197, 5, 183],⟨areaIndex (2,3,8),true,(32507/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(32507/100000)⟩, ⟨areaIndex (2,3,6),true,(6137/15625)⟩, ⟨areaIndex (1,2,3),true,(114607/250000)⟩,
   ⟨areaIndex (0,3,5),true,(40891/100000)⟩, ⟨areaIndex (2,6,7),true,(12923/62500)⟩, ⟨areaIndex (1,2,7),true,(68107/250000)⟩,
   ⟨areaIndex (2,7,8),true,(13907/100000)⟩, ⟨areaIndex (7,8,9),true,(122063/1000000)⟩, ⟨areaIndex (0,1,7),true,(129791/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(13049/125000)⟩, ⟨areaIndex (0,5,8),true,(150049/1000000)⟩, ⟨areaIndex (2,5,7),false,(603023/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 31,[184, 183, 7],⟨areaIndex (3,8,9),true,(308063/1000000)⟩⟩, .regular ⟨.polynomial 32,[178, 176, 8],⟨areaIndex (5,7,9),true,(308063/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 199, 209, 202, 168],⟨areaIndex (2,5,9),true,(4071/25000)⟩⟩, .regular ⟨.polynomial 33,[228, 2, 217, 19, 172],⟨areaIndex (1,3,8),true,(2004/15625)⟩⟩,
   .regular ⟨.polynomial 34,[17, 190, 210, 1, 134],⟨areaIndex (1,5,9),true,(48427/100000)⟩⟩, .regular ⟨.polynomial 35,[211, 180, 0, 152, 162],⟨areaIndex (1,5,8),true,(7481/40000)⟩⟩,
   .regular ⟨.polynomial 6,[206, 181, 3, 153, 163],⟨areaIndex (2,5,8),true,(4841/40000)⟩⟩, .regular ⟨.polynomial 36,[203, 184, 0, 131, 18],⟨areaIndex (4,5,8),true,(95421/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 6, 214, 198, 21, 191, 138],⟨areaIndex (1,7,9),true,(280303/1000000)⟩⟩, .regular ⟨.polynomial 39,[215, 214, 23],⟨areaIndex (1,5,7),true,(22353/50000)⟩⟩,
   .regular ⟨.polynomial 17,[215, 1, 193],⟨areaIndex (1,3,9),true,(466303/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 17, 188],⟨areaIndex (2,5,7),true,(70619/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(70619/200000)⟩, ⟨areaIndex (1,3,9),true,(466303/1000000)⟩, ⟨areaIndex (1,5,7),true,(22353/50000)⟩,
   ⟨areaIndex (1,7,9),true,(280303/1000000)⟩, ⟨areaIndex (4,5,8),true,(95421/1000000)⟩, ⟨areaIndex (2,5,8),true,(4841/40000)⟩,
   ⟨areaIndex (1,5,8),true,(7481/40000)⟩, ⟨areaIndex (1,5,9),true,(48427/100000)⟩, ⟨areaIndex (1,3,8),true,(2004/15625)⟩,
   ⟨areaIndex (2,5,9),true,(4071/25000)⟩, ⟨areaIndex (5,7,9),true,(308063/1000000)⟩, ⟨areaIndex (3,8,9),true,(308063/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 38,[169, 195, 10],⟨areaIndex (3,5,7),false,(406711/1000000)⟩⟩, .regular ⟨.polynomial 23,[15],⟨areaIndex (1,2,5),true,(114607/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[184, 161, 24, 228, 22, 219, 4],⟨areaIndex (1,7,8),true,(27469/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[179, 128, 217, 11, 238, 18, 228],⟨areaIndex (0,5,8),true,(37531/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[141, 193, 1, 10, 223, 13, 206],⟨areaIndex (2,8,9),true,(52287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[147, 168, 5, 215, 243, 242, 240],⟨areaIndex (0,1,7),true,(129829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[147, 10, 11, 212, 208, 197, 16],⟨areaIndex (7,8,9),true,(7629/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[177, 198, 202, 207, 19, 213, 2],⟨areaIndex (2,7,8),true,(34783/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[177, 18, 203, 171, 22, 6, 227],⟨areaIndex (1,2,7),true,(68609/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[178, 19, 204, 172, 22, 214, 212],⟨areaIndex (2,6,7),true,(207323/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[236, 6, 169],⟨areaIndex (0,3,5),true,(81797/200000)⟩⟩, .regular ⟨.polynomial 28,[2, 228, 221],⟨areaIndex (1,2,3),true,(115109/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(115109/250000)⟩, ⟨areaIndex (0,3,5),true,(81797/200000)⟩, ⟨areaIndex (2,6,7),true,(207323/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(68609/250000)⟩, ⟨areaIndex (2,7,8),true,(34783/250000)⟩, ⟨areaIndex (7,8,9),true,(7629/62500)⟩,
   ⟨areaIndex (0,1,7),true,(129829/1000000)⟩, ⟨areaIndex (2,8,9),true,(52287/500000)⟩, ⟨areaIndex (0,5,8),true,(37531/250000)⟩,
   ⟨areaIndex (1,7,8),true,(27469/200000)⟩, ⟨areaIndex (1,2,5),true,(114607/250000)⟩, ⟨areaIndex (3,5,7),false,(406711/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 29,[222, 2, 209],⟨areaIndex (2,3,6),true,(393323/1000000)⟩⟩, .regular ⟨.polynomial 30,[223, 5, 209],⟨areaIndex (2,3,8),true,(81283/250000)⟩⟩,
   .regular ⟨.polynomial 31,[210, 209, 7],⟨areaIndex (3,8,9),true,(9627/31250)⟩⟩, .regular ⟨.polynomial 32,[204, 202, 8],⟨areaIndex (5,7,9),true,(9627/31250)⟩⟩,
   .regular ⟨.polynomial 1,[14, 225, 235, 228, 194],⟨areaIndex (2,5,9),true,(8169/50000)⟩⟩, .regular ⟨.polynomial 33,[254, 2, 243, 18, 198],⟨areaIndex (1,3,8),true,(32129/250000)⟩⟩,
   .regular ⟨.polynomial 34,[16, 216, 236, 1, 160],⟨areaIndex (1,5,9),true,(487811/1000000)⟩⟩, .regular ⟨.polynomial 35,[237, 206, 0, 178, 188],⟨areaIndex (1,5,8),true,(23469/125000)⟩⟩,
   .regular ⟨.polynomial 6,[232, 207, 3, 179, 189],⟨areaIndex (2,5,8),true,(7571/62500)⟩⟩, .regular ⟨.polynomial 15,[9, 5, 239, 223, 19, 216, 163],⟨areaIndex (1,7,9),true,(1407/5000)⟩⟩,
   .regular ⟨.polynomial 39,[240, 239, 21],⟨areaIndex (1,5,7),true,(447069/1000000)⟩⟩, .regular ⟨.polynomial 17,[240, 1, 218],⟨areaIndex (1,3,9),true,(2337/5000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(2337/5000)⟩, ⟨areaIndex (1,5,7),true,(447069/1000000)⟩, ⟨areaIndex (1,7,9),true,(1407/5000)⟩,
   ⟨areaIndex (2,5,8),true,(7571/62500)⟩, ⟨areaIndex (1,5,8),true,(23469/125000)⟩, ⟨areaIndex (1,5,9),true,(487811/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(32129/250000)⟩, ⟨areaIndex (2,5,9),true,(8169/50000)⟩, ⟨areaIndex (5,7,9),true,(9627/31250)⟩,
   ⟨areaIndex (3,8,9),true,(9627/31250)⟩, ⟨areaIndex (2,3,8),true,(81283/250000)⟩, ⟨areaIndex (2,3,6),true,(393323/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 21,[3, 16, 213],⟨areaIndex (2,5,7),true,(88317/250000)⟩⟩, .regular ⟨.polynomial 38,[194, 220, 9],⟨areaIndex (3,5,7),false,(40671/100000)⟩⟩,
   .regular ⟨.polynomial 23,[14],⟨areaIndex (1,2,5),true,(115109/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[209, 186, 23, 253, 21, 244, 4],⟨areaIndex (1,7,8),true,(137353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[204, 153, 242, 10, 263, 17, 253],⟨areaIndex (0,5,8),true,(150161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[166, 218, 1, 9, 248, 12, 231],⟨areaIndex (2,8,9),true,(13083/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[172, 193, 5, 240, 268, 267, 265],⟨areaIndex (0,1,7),true,(129847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[201, 222, 226, 231, 17, 237, 1],⟨areaIndex (2,7,8),true,(139161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[201, 16, 227, 195, 20, 5, 251],⟨areaIndex (1,2,7),true,(275433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[202, 17, 228, 196, 20, 238, 236],⟨areaIndex (2,6,7),true,(41507/200000)⟩⟩,
   .regular ⟨.polynomial 27,[260, 5, 193],⟨areaIndex (0,3,5),true,(204511/500000)⟩⟩, .regular ⟨.polynomial 28,[2, 252, 245],⟨areaIndex (1,2,3),true,(461433/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(461433/1000000)⟩, ⟨areaIndex (0,3,5),true,(204511/500000)⟩, ⟨areaIndex (2,6,7),true,(41507/200000)⟩,
   ⟨areaIndex (1,2,7),true,(275433/1000000)⟩, ⟨areaIndex (2,7,8),true,(139161/1000000)⟩, ⟨areaIndex (0,1,7),true,(129847/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(13083/125000)⟩, ⟨areaIndex (0,5,8),true,(150161/1000000)⟩, ⟨areaIndex (1,7,8),true,(137353/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(115109/250000)⟩, ⟨areaIndex (3,5,7),false,(40671/100000)⟩, ⟨areaIndex (2,5,7),true,(88317/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 29,[246, 2, 233],⟨areaIndex (2,3,6),true,(78707/200000)⟩⟩, .regular ⟨.polynomial 30,[247, 5, 233],⟨areaIndex (2,3,8),true,(325161/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 247, 257, 250, 216],⟨areaIndex (2,5,9),true,(163649/1000000)⟩⟩, .regular ⟨.polynomial 33,[276, 24, 265, 15, 220],⟨areaIndex (1,3,8),true,(64323/500000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 238, 258, 1, 182],⟨areaIndex (1,5,9),true,(489573/1000000)⟩⟩, .regular ⟨.polynomial 35,[259, 228, 0, 200, 210],⟨areaIndex (1,5,8),true,(94057/500000)⟩⟩,
   .regular ⟨.polynomial 6,[254, 229, 3, 201, 211],⟨areaIndex (2,5,8),true,(121191/1000000)⟩⟩, .regular ⟨.polynomial 39,[261, 260, 17],⟨areaIndex (1,5,7),true,(44707/100000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 12, 233],⟨areaIndex (2,5,7),true,(44169/125000)⟩⟩, .regular ⟨.polynomial 23,[9],⟨areaIndex (1,2,5),true,(461433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[228, 205, 17, 272, 15, 263, 2],⟨areaIndex (1,7,8),true,(34339/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[223, 172, 261, 7, 282, 12, 272],⟨areaIndex (0,5,8),true,(150179/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(150179/1000000)⟩, ⟨areaIndex (1,7,8),true,(34339/250000)⟩, ⟨areaIndex (1,2,5),true,(461433/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(44169/125000)⟩, ⟨areaIndex (1,5,7),true,(44707/100000)⟩, ⟨areaIndex (2,5,8),true,(121191/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(94057/500000)⟩, ⟨areaIndex (1,5,9),true,(489573/1000000)⟩, ⟨areaIndex (1,3,8),true,(64323/500000)⟩,
   ⟨areaIndex (2,5,9),true,(163649/1000000)⟩, ⟨areaIndex (2,3,8),true,(325161/1000000)⟩, ⟨areaIndex (2,3,6),true,(78707/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[185, 237, 1, 6, 267, 9, 250],⟨areaIndex (2,8,9),true,(104709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[191, 212, 4, 259, 287, 286, 284],⟨areaIndex (0,1,7),true,(2029/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[220, 241, 245, 250, 12, 256, 1],⟨areaIndex (2,7,8),true,(5567/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[220, 35, 246, 214, 15, 5, 270],⟨areaIndex (1,2,7),true,(275929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[221, 36, 247, 215, 15, 257, 255],⟨areaIndex (2,6,7),true,(3244/15625)⟩⟩, .regular ⟨.polynomial 28,[1, 270, 263],⟨areaIndex (1,2,3),true,(461929/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[264, 1, 251],⟨areaIndex (2,3,6),true,(24601/62500)⟩⟩, .regular ⟨.polynomial 30,[265, 4, 251],⟨areaIndex (2,3,8),true,(13007/40000)⟩⟩,
   .regular ⟨.polynomial 1,[10, 265, 275, 268, 234],⟨areaIndex (2,5,9),true,(163783/1000000)⟩⟩, .regular ⟨.polynomial 34,[11, 255, 275, 0, 199],⟨areaIndex (1,5,9),true,(490449/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[276, 245, 0, 217, 227],⟨areaIndex (1,5,8),true,(188293/1000000)⟩⟩, .regular ⟨.polynomial 6,[271, 246, 2, 218, 228],⟨areaIndex (2,5,8),true,(121219/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(121219/1000000)⟩, ⟨areaIndex (1,5,8),true,(188293/1000000)⟩, ⟨areaIndex (1,5,9),true,(490449/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(163783/1000000)⟩, ⟨areaIndex (2,3,8),true,(13007/40000)⟩, ⟨areaIndex (2,3,6),true,(24601/62500)⟩,
   ⟨areaIndex (1,2,3),true,(461929/1000000)⟩, ⟨areaIndex (2,6,7),true,(3244/15625)⟩, ⟨areaIndex (1,2,7),true,(275929/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(5567/40000)⟩, ⟨areaIndex (0,1,7),true,(2029/15625)⟩, ⟨areaIndex (2,8,9),true,(104709/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 23,[6],⟨areaIndex (1,2,5),true,(461929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[243, 220, 13, 287, 11, 278, 17],⟨areaIndex (1,7,8),true,(68679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[240, 272, 279, 10, 1, 204],⟨areaIndex (2,5,7),false,(602013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[200, 252, 1, 4, 282, 6, 265],⟨areaIndex (2,8,9),true,(104731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,0,2, true⟩,[1, 253, 13, 4, 248, 247],⟨areaIndex (0,2,8),false,(617889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[235, 256, 260, 265, 9, 271, 1],⟨areaIndex (2,7,8),true,(69591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[235, 50, 261, 229, 11, 271, 269],⟨areaIndex (2,6,7),true,(207647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[236, 254, 52, 226, 13, 6, 286],⟨areaIndex (1,2,8),true,(11047/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,6, true⟩,[237, 255, 53, 227, 13, 273, 271],⟨areaIndex (2,6,8),true,(12761/100000)⟩⟩, .regular ⟨.polynomial 40,[1, 283, 275],⟨areaIndex (1,2,4),true,(18487/40000)⟩⟩,
   .regular ⟨.polynomial 29,[280, 3, 267],⟨areaIndex (2,3,6),true,(393647/1000000)⟩⟩, .regular ⟨.polynomial 30,[281, 5, 267],⟨areaIndex (2,3,8),true,(162591/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(162591/500000)⟩, ⟨areaIndex (2,3,6),true,(393647/1000000)⟩, ⟨areaIndex (1,2,4),true,(18487/40000)⟩,
   ⟨areaIndex (2,6,8),true,(12761/100000)⟩, ⟨areaIndex (1,2,8),true,(11047/40000)⟩, ⟨areaIndex (2,6,7),true,(207647/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(69591/500000)⟩, ⟨areaIndex (0,2,8),false,(617889/1000000)⟩, ⟨areaIndex (2,8,9),true,(104731/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(602013/1000000)⟩, ⟨areaIndex (1,7,8),true,(68679/500000)⟩, ⟨areaIndex (1,2,5),true,(461929/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 41,[278, 3, 264],⟨areaIndex (2,4,6),true,(31361/100000)⟩⟩, .regular ⟨.polynomial 42,[311, 288, 307, 3, 259],⟨areaIndex (1,2,6),true,(10927/100000)⟩⟩,
   .regular ⟨.polynomial 43,[305, 264, 2, 296, 300, 279, 9],⟨areaIndex (3,5,6),true,(28277/200000)⟩⟩, .regular ⟨.polynomial 44,[0, 277, 280, 270, 4, 59, 217],⟨areaIndex (6,7,9),true,(31547/200000)⟩⟩,
   .regular ⟨.polynomial 45,[273, 271, 0],⟨areaIndex (3,6,9),true,(68747/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,6,9),true,(68747/200000)⟩, ⟨areaIndex (6,7,9),true,(31547/200000)⟩, ⟨areaIndex (3,5,6),true,(28277/200000)⟩,
   ⟨areaIndex (1,2,6),true,(10927/100000)⟩, ⟨areaIndex (2,4,6),true,(31361/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(10927/100000)⟩,
   ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(393647/1000000)⟩, ⟨areaIndex (2,4,6),true,(31361/100000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(72821/500000)⟩, ⟨areaIndex (3,6,9),true,(68747/200000)⟩,
   ⟨areaIndex (4,5,6),true,(93/1000)⟩]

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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhlStage0
