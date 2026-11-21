module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpmpppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(506137/1000000)), ((21139/200000),(122937/250000)), ((87679/125000),(881577/1000000)), ((778707/1000000),(907/1000)), ((87679/125000),(881577/1000000)), ((778707/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((478521/1000000),(775747/1000000)), ((194147/500000),(609497/1000000)), ((285671/1000000),(522541/1000000)), ((287343/500000),(742213/1000000)), ((26357/31250),(1)), ((119863/1000000),(9111/40000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(78373271787/250000000000)⟩, ⟨areaIndex (4,5,9),false,(200528679247/250000000000)⟩, ⟨areaIndex (4,5,7),false,(269632970181/500000000000)⟩,
   ⟨areaIndex (3,8,9),false,(562274786073/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(100212321/125000000)⟩, ⟨areaIndex (3,4,9),false,(31196935977/125000000000)⟩,
   ⟨areaIndex (3,4,5),false,(221293/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(116845853/125000000)⟩,
   ⟨areaIndex (2,3,4),false,(37321/125000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,8),false,(141035770169/250000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(430400427941/1000000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,7),false,(494477544147/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(13062585481/31250000000)⟩, ⟨areaIndex (0,2,9),false,(19430311601/62500000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(859528600951/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(87679/125000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(62177304717/200000000000)⟩, ⟨areaIndex (2,3,5),true,(778707/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,9),true,(20799684591/62500000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(569599572059/1000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(778707/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(718412749/3125000000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(2389866503/12500000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(2389866503/12500000000)⟩,
   ⟨areaIndex (0,2,4),true,(87679/125000)⟩, ⟨areaIndex (0,2,3),true,(18187414519/31250000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) false false
      [((-1),[10, 13]), ((1),[5, 10]), ((1),[11, 12]), ((-1),[5, 12])] (78373271787/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (200528679247/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (269632970181/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (562274786073/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (100212321/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (31196935977/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (221293/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (116845853/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (37321/125000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (141035770169/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (430400427941/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,7) false false
      [((-1),[4, 9]), ((1),[0, 4]), ((1),[8]), ((-1),[0, 8])] (494477544147/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (13062585481/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (19430311601/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (859528600951/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (87679/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (62177304717/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (778707/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (20799684591/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (569599572059/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (778707/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (718412749/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (2389866503/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (2389866503/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (87679/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (18187414519/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 3 2 5 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 4 2 5 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 5 7 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 5 7 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 4 3 5 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 7 2 3 5 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 9 0 2 4 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 0 4 5 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 2 3 5 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (3,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,5,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (3,7,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (4,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (4,5,7,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,3,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,4,5) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (3,8,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (4,5,7) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (4,8,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨8,0,5,7,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 0 8 2 4 7 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 7 0 3 4 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 7 9 0 3 4 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,4,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[20, 51, 36],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[59, 52, 58, 54, 19],⟨areaIndex (0,2,8),true,(57109/200000)⟩⟩,
   .regular ⟨.polynomial 2,[49, 46, 48, 47, 15],⟨areaIndex (1,5,7),true,(291339/1000000)⟩⟩, .regular ⟨.polynomial 3,[62, 42, 61, 51, 22],⟨areaIndex (1,2,3),true,(100961/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 33, 51, 43, 12],⟨areaIndex (1,3,9),true,(113693/500000)⟩⟩, .regular ⟨.polynomial 5,[51, 34, 0, 36, 17],⟨areaIndex (3,7,9),true,(129253/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[58, 42, 57, 44, 26],⟨areaIndex (4,5,8),true,(134503/1000000)⟩⟩, .regular ⟨.polynomial 7,[0, 30, 33, 31, 9],⟨areaIndex (5,8,9),true,(893/6250)⟩⟩,
   .regular ⟨.polynomial 8,[61, 44, 59, 48, 7],⟨areaIndex (3,4,8),true,(13457/125000)⟩⟩, .regular ⟨.polynomial 9,[39, 31, 37, 33, 9],⟨areaIndex (3,7,8),true,(27589/250000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 32, 35, 34, 10],⟨areaIndex (4,7,8),true,(30667/250000)⟩⟩, .regular ⟨.polynomial 11,[59, 40, 54, 50, 21],⟨areaIndex (2,5,9),true,(135653/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(135653/1000000)⟩, ⟨areaIndex (4,7,8),true,(30667/250000)⟩, ⟨areaIndex (3,7,8),true,(27589/250000)⟩,
   ⟨areaIndex (3,4,8),true,(13457/125000)⟩, ⟨areaIndex (5,8,9),true,(893/6250)⟩, ⟨areaIndex (4,5,8),true,(134503/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(129253/1000000)⟩, ⟨areaIndex (1,3,9),true,(113693/500000)⟩, ⟨areaIndex (1,2,3),true,(100961/500000)⟩,
   ⟨areaIndex (1,5,7),true,(291339/1000000)⟩, ⟨areaIndex (0,2,8),true,(57109/200000)⟩, ⟨areaIndex (0,2,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[51, 38, 0, 44, 16],⟨areaIndex (2,4,9),true,(48121/500000)⟩⟩, .regular ⟨.polynomial 13,[42, 35, 7, 5, 16],⟨areaIndex (5,7,9),true,(147631/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 72, 48, 69, 2, 68, 31],⟨areaIndex (2,5,7),true,(158147/1000000)⟩⟩, .regular ⟨.polynomial 15,[0, 66, 39, 72, 50, 67, 31],⟨areaIndex (2,5,8),true,(1581/8000)⟩⟩,
   .regular ⟨.polynomial 16,[40, 66, 38, 68, 2, 67, 32],⟨areaIndex (5,8,9),true,(777/4000)⟩⟩, .regular ⟨.polynomial 16,[41, 67, 39, 69, 3, 68, 17],⟨areaIndex (0,4,7),true,(306393/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[42, 13, 40, 65, 1, 64, 29],⟨areaIndex (5,7,9),true,(98939/500000)⟩⟩, .regular ⟨.polynomial 18,[50, 6, 0, 61, 48, 56, 26],⟨areaIndex (3,7,9),true,(130251/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[49, 57, 8, 53, 59, 47, 28],⟨areaIndex (4,7,9),true,(110299/1000000)⟩⟩, .regular ⟨.polynomial 20,[78, 2, 58, 70, 3, 9, 22],⟨areaIndex (0,2,7),true,(251511/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[74, 44, 71, 11, 72, 46, 23],⟨areaIndex (0,7,8),true,(137789/1000000)⟩⟩, .regular ⟨.polynomial 22,[64, 45, 11, 13, 62, 47, 27],⟨areaIndex (2,7,8),true,(59897/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(59897/500000)⟩, ⟨areaIndex (0,7,8),true,(137789/1000000)⟩, ⟨areaIndex (0,2,7),true,(251511/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(110299/1000000)⟩, ⟨areaIndex (3,7,9),true,(130251/1000000)⟩, ⟨areaIndex (5,7,9),true,(98939/500000)⟩,
   ⟨areaIndex (0,4,7),true,(306393/1000000)⟩, ⟨areaIndex (5,8,9),true,(777/4000)⟩, ⟨areaIndex (2,5,8),true,(1581/8000)⟩,
   ⟨areaIndex (2,5,7),true,(158147/1000000)⟩, ⟨areaIndex (5,7,9),true,(147631/1000000)⟩, ⟨areaIndex (2,4,9),true,(48121/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[77, 75, 15],⟨areaIndex (0,3,4),true,(36707/125000)⟩⟩, .regular ⟨.polynomial 24,[76, 2, 14],⟨areaIndex (0,4,7),true,(353457/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[63, 2, 15],⟨areaIndex (2,4,8),true,(167731/500000)⟩⟩, .regular ⟨.polynomial 26,[57, 17, 51],⟨areaIndex (3,5,7),true,(74089/250000)⟩⟩,
   .regular ⟨.polynomial 27,[32, 8, 9],⟨areaIndex (3,5,7),false,(47357/100000)⟩⟩, .regular ⟨.polynomial 28,[19, 9, 51],⟨areaIndex (3,8,9),true,(333607/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[23, 19, 54],⟨areaIndex (4,5,7),true,(350171/1000000)⟩⟩, .regular ⟨.polynomial 30,[32, 10, 12],⟨areaIndex (4,5,7),false,(246969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[52, 69, 6, 10, 88, 39],⟨areaIndex (2,5,7),false,(414951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[53, 70, 7, 11, 83, 20],⟨areaIndex (4,7,9),true,(55899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,5,9, true⟩,[54, 71, 8, 12, 83, 22, 35],⟨areaIndex (5,7,9),false,(15863/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,0,2, true⟩,[55, 8, 86, 33, 55],⟨areaIndex (0,2,8),false,(90623/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(90623/200000)⟩, ⟨areaIndex (5,7,9),false,(15863/50000)⟩, ⟨areaIndex (4,7,9),true,(55899/500000)⟩,
   ⟨areaIndex (2,5,7),false,(414951/1000000)⟩, ⟨areaIndex (4,5,7),false,(246969/500000)⟩, ⟨areaIndex (4,5,7),true,(350171/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(333607/1000000)⟩, ⟨areaIndex (3,5,7),false,(47357/100000)⟩, ⟨areaIndex (3,5,7),true,(74089/250000)⟩,
   ⟨areaIndex (2,4,8),true,(167731/500000)⟩, ⟨areaIndex (0,4,7),true,(353457/1000000)⟩, ⟨areaIndex (0,3,4),true,(36707/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[56, 9, 87, 34, 11, 78],⟨areaIndex (3,4,8),true,(31059/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[57, 10, 88, 35, 89, 75],⟨areaIndex (4,5,8),true,(36687/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,5,9, true⟩,[58, 11, 89, 36, 87, 26, 39],⟨areaIndex (5,8,9),false,(310483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[57, 2, 90, 92, 60, 48],⟨areaIndex (2,3,8),false,(543489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[58, 3, 91, 93, 60, 82],⟨areaIndex (2,4,8),false,(57869/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[59, 4, 92, 94, 58, 46],⟨areaIndex (3,8,9),false,(49241/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[54, 14, 39, 88, 38, 83],⟨areaIndex (2,3,7),true,(133573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[55, 15, 40, 89, 91, 82, 31],⟨areaIndex (2,7,9),true,(48503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[4, 34, 20, 1, 85, 28],⟨areaIndex (2,5,7),true,(22021/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[52, 14, 0, 82, 84, 77, 74],⟨areaIndex (3,7,9),true,(156401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[53, 8, 30, 19, 55, 52],⟨areaIndex (3,4,8),false,(202233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[6, 36, 23, 84, 56, 0],⟨areaIndex (3,4,7),false,(100979/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(100979/500000)⟩, ⟨areaIndex (3,4,8),false,(202233/1000000)⟩, ⟨areaIndex (3,7,9),true,(156401/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(22021/100000)⟩, ⟨areaIndex (2,7,9),true,(48503/500000)⟩, ⟨areaIndex (2,3,7),true,(133573/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(49241/100000)⟩, ⟨areaIndex (2,4,8),false,(57869/125000)⟩, ⟨areaIndex (2,3,8),false,(543489/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(310483/1000000)⟩, ⟨areaIndex (4,5,8),true,(36687/250000)⟩, ⟨areaIndex (3,4,8),true,(31059/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[19, 72, 38, 78, 54, 0],⟨areaIndex (3,4,8),false,(174039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[53, 32, 19, 79, 90, 37],⟨areaIndex (2,5,8),true,(40883/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[8, 72, 4, 40, 91, 0, 38],⟨areaIndex (2,5,7),true,(55789/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[9, 73, 5, 41, 2, 56],⟨areaIndex (3,4,7),false,(178447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[20, 76, 41, 14, 58, 0],⟨areaIndex (3,4,8),false,(83449/500000)⟩⟩, .regular ⟨.polynomial 31,[30, 29],⟨areaIndex (0,2,4),true,(764433/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[31, 76],⟨areaIndex (0,4,9),true,(737639/1000000)⟩⟩, .regular ⟨.polynomial 33,[108, 106, 18],⟨areaIndex (0,3,4),true,(77559/250000)⟩⟩,
   .regular ⟨.polynomial 34,[93, 5, 25],⟨areaIndex (2,4,5),true,(180529/250000)⟩⟩, .regular ⟨.polynomial 35,[47, 11, 79],⟨areaIndex (3,8,9),true,(359757/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 47, 82],⟨areaIndex (4,5,7),true,(22651/62500)⟩⟩, .regular ⟨.polynomial 37,[48, 25, 81],⟨areaIndex (4,8,9),true,(163733/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(163733/500000)⟩, ⟨areaIndex (4,5,7),true,(22651/62500)⟩, ⟨areaIndex (3,8,9),true,(359757/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(180529/250000)⟩, ⟨areaIndex (0,3,4),true,(77559/250000)⟩, ⟨areaIndex (0,4,9),true,(737639/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(764433/1000000)⟩, ⟨areaIndex (3,4,8),false,(83449/500000)⟩, ⟨areaIndex (3,4,7),false,(178447/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(55789/200000)⟩, ⟨areaIndex (2,5,8),true,(40883/200000)⟩, ⟨areaIndex (3,4,8),false,(174039/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[119, 47, 6, 108, 74],⟨areaIndex (0,2,9),true,(103163/1000000)⟩⟩, .regular ⟨.polynomial 6,[113, 34, 112, 4, 81],⟨areaIndex (4,5,8),true,(14893/100000)⟩⟩,
   .regular ⟨.polynomial 39,[99, 43, 18, 3, 29],⟨areaIndex (4,7,9),true,(129073/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 85, 0, 87, 28],⟨areaIndex (4,7,8),true,(18009/125000)⟩⟩,
   .regular ⟨.polynomial 41,[117, 2, 115, 94, 11],⟨areaIndex (0,5,8),true,(134809/1000000)⟩⟩, .regular ⟨.polynomial 42,[118, 5, 116, 7, 12],⟨areaIndex (0,8,9),true,(191469/500000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 88, 0, 90, 27],⟨areaIndex (0,7,8),true,(77541/500000)⟩⟩, .regular ⟨.polynomial 44,[6, 99, 12, 106, 84],⟨areaIndex (2,4,9),true,(4967/50000)⟩⟩,
   .regular ⟨.polynomial 45,[105, 2, 24, 119, 0, 1, 32],⟨areaIndex (4,7,9),true,(66253/500000)⟩⟩, .regular ⟨.polynomial 46,[13, 45, 120, 26, 122, 106, 16],⟨areaIndex (0,2,7),true,(348929/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 92, 121, 24, 123, 1, 17],⟨areaIndex (0,7,9),true,(166929/500000)⟩⟩, .regular ⟨.polynomial 24,[122, 4, 7],⟨areaIndex (0,4,7),true,(196077/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(196077/500000)⟩, ⟨areaIndex (0,7,9),true,(166929/500000)⟩, ⟨areaIndex (0,2,7),true,(348929/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(66253/500000)⟩, ⟨areaIndex (2,4,9),true,(4967/50000)⟩, ⟨areaIndex (0,7,8),true,(77541/500000)⟩,
   ⟨areaIndex (0,8,9),true,(191469/500000)⟩, ⟨areaIndex (0,5,8),true,(134809/1000000)⟩, ⟨areaIndex (4,7,8),true,(18009/125000)⟩,
   ⟨areaIndex (4,7,9),true,(129073/1000000)⟩, ⟨areaIndex (4,5,8),true,(14893/100000)⟩, ⟨areaIndex (0,2,9),true,(103163/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[0, 87, 1],⟨areaIndex (4,7,9),false,(1233/8000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(1233/8000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def zeroTest : BaryTest := ⟨(0,2,4), 7,7,9, true⟩

def zeroInputs : List Endpoint := [⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(196077/500000)⟩,
   ⟨areaIndex (0,2,7),true,(348929/1000000)⟩, ⟨areaIndex (0,7,9),true,(166929/500000)⟩, ⟨areaIndex (2,7,9),true,(48503/500000)⟩,
   ⟨areaIndex (4,7,9),false,(1233/8000)⟩]

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hsub : zeroInputs.all (state6.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb7 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-2663796683/293859000000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpppmStage1
