module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rpmppmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmppmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(559463/1000000)), ((6543/10000),(881577/1000000)), ((133081/250000),(907/1000)), ((6543/10000),(881577/1000000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((205241/500000),(788577/1000000)), ((38217/100000),(24503/31250)), ((136257/1000000),(536943/1000000)), ((61317/125000),(844767/1000000)), ((802521/1000000),(1)), ((119863/1000000),(548263/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) true, Bracket.fact (1,4,7) false,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) true, Bracket.fact (1,3,7) true,
   Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(7044284809/10000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(2721132609/10000000000)⟩,
   ⟨areaIndex (2,3,5),false,(9391501/10000000)⟩, ⟨areaIndex (2,3,4),false,(3457/10000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(30113469599/50000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(6102637677/10000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(835827777/1000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(2955715191/10000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(110436862223/200000000000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(328660838577/1000000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(3322947609/10000000000)⟩,
   ⟨areaIndex (0,2,4),true,(6543/10000)⟩, ⟨areaIndex (0,2,3),true,(3897362323/10000000000)⟩, ⟨areaIndex (0,1,9),true,(96192574623/1000000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(34290488223/200000000000)⟩, ⟨areaIndex (0,1,3),true,(32691613079/200000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (7044284809/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (2721132609/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (9391501/10000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (3457/10000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (30113469599/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (6102637677/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (835827777/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (2955715191/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (110436862223/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (328660838577/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (3322947609/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (6543/10000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (3897362323/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (96192574623/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (34290488223/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (32691613079/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 1 2 4 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 4 2 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 4 2 5 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 4 3 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 5 1 3 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,5,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (1,2,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,5,8,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,4,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,5,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,5,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,7,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (4,5,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,3,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,2,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,3,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,3,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,5,9) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (2,5,9) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (3,5,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (3,8,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (4,5,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 0 3 2 5 8 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 4 7 0 1 3 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 5 9 1 2 4 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 7 8 2 3 4 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (0,4,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,5,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def terms47 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 4 7 2 3 5 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 5 0 3 8 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,5,8,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,5,9) 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (1,5,7) 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 1 7 2 3 5 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,4,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (0,3,4,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,3,5,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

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
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   clause47_holds S hs,
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 33, 22],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[66, 37, 57, 49, 14],⟨areaIndex (1,2,5),true,(22297/125000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 39, 49, 40, 2],⟨areaIndex (1,2,3),true,(28793/250000)⟩⟩, .regular ⟨.polynomial 3,[42, 35, 40, 39, 6],⟨areaIndex (2,4,9),true,(3247/31250)⟩⟩,
   .regular ⟨.polynomial 4,[62, 32, 57, 42, 15],⟨areaIndex (2,3,7),true,(114513/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 34, 51, 42, 9],⟨areaIndex (1,3,9),true,(106039/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 41, 63, 48, 13],⟨areaIndex (0,4,7),true,(98977/1000000)⟩⟩, .regular ⟨.polynomial 7,[50, 42, 49, 43, 14],⟨areaIndex (4,5,7),true,(37343/250000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 35, 62, 41, 11],⟨areaIndex (0,5,8),true,(101629/1000000)⟩⟩, .regular ⟨.polynomial 9,[47, 25, 42, 35, 9],⟨areaIndex (3,5,8),true,(128457/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 26, 43, 31, 10],⟨areaIndex (4,5,8),true,(26129/200000)⟩⟩, .regular ⟨.polynomial 11,[59, 64, 46, 75, 53, 69, 23],⟨areaIndex (1,2,7),true,(6341/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(6341/50000)⟩, ⟨areaIndex (4,5,8),true,(26129/200000)⟩, ⟨areaIndex (3,5,8),true,(128457/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(101629/1000000)⟩, ⟨areaIndex (4,5,7),true,(37343/250000)⟩, ⟨areaIndex (0,4,7),true,(98977/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(106039/1000000)⟩, ⟨areaIndex (2,3,7),true,(114513/1000000)⟩, ⟨areaIndex (2,4,9),true,(3247/31250)⟩,
   ⟨areaIndex (1,2,3),true,(28793/250000)⟩, ⟨areaIndex (1,2,5),true,(22297/125000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 63, 30, 69, 45, 5, 21],⟨areaIndex (2,7,8),true,(7733/62500)⟩⟩, .regular ⟨.polynomial 13,[46, 63, 29, 70, 45, 64, 22],⟨areaIndex (2,8,9),true,(151257/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[32, 53, 39, 50, 4, 49, 13],⟨areaIndex (3,5,7),true,(125797/1000000)⟩⟩, .regular ⟨.polynomial 15,[59, 47, 38, 13, 9, 48, 18],⟨areaIndex (1,8,9),true,(18297/125000)⟩⟩,
   .regular ⟨.polynomial 16,[7, 65, 34],⟨areaIndex (0,5,7),true,(287629/1000000)⟩⟩, .regular ⟨.polynomial 17,[5, 59, 52],⟨areaIndex (1,2,4),true,(15641/50000)⟩⟩,
   .regular ⟨.polynomial 18,[58, 2, 34],⟨areaIndex (1,5,9),true,(41547/125000)⟩⟩, .regular ⟨.polynomial 19,[14, 6, 44],⟨areaIndex (2,3,8),true,(331241/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[55, 7, 40],⟨areaIndex (2,4,8),true,(9679/31250)⟩⟩, .regular ⟨.polynomial 21,[54, 8, 39],⟨areaIndex (2,5,7),true,(9679/31250)⟩⟩,
   .regular ⟨.polynomial 22,[55, 8, 38],⟨areaIndex (2,5,9),true,(337257/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 47, 40],⟨areaIndex (3,5,9),true,(311797/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(311797/1000000)⟩, ⟨areaIndex (2,5,9),true,(337257/1000000)⟩, ⟨areaIndex (2,5,7),true,(9679/31250)⟩,
   ⟨areaIndex (2,4,8),true,(9679/31250)⟩, ⟨areaIndex (2,3,8),true,(331241/1000000)⟩, ⟨areaIndex (1,5,9),true,(41547/125000)⟩,
   ⟨areaIndex (1,2,4),true,(15641/50000)⟩, ⟨areaIndex (0,5,7),true,(287629/1000000)⟩, ⟨areaIndex (1,8,9),true,(18297/125000)⟩,
   ⟨areaIndex (3,5,7),true,(125797/1000000)⟩, ⟨areaIndex (2,8,9),true,(151257/1000000)⟩, ⟨areaIndex (2,7,8),true,(7733/62500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[16, 43, 41],⟨areaIndex (4,5,9),true,(83843/250000)⟩⟩, .regular ⟨.polynomial 25,[61],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(166157/250000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (4,5,9),false,(662743/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[59],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 27,[67],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 28,[66],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[42, 16, 14, 84, 95, 76],⟨areaIndex (1,3,7),true,(48347/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[43, 17, 15, 85, 90, 70],⟨areaIndex (2,3,7),true,(32259/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[44, 23, 24, 85, 92, 27, 14],⟨areaIndex (1,8,9),true,(86099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[45, 24, 25, 86, 89, 71, 11],⟨areaIndex (2,8,9),true,(42607/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[44, 24, 26, 86, 100, 17, 33],⟨areaIndex (1,2,8),true,(5281/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(5281/40000)⟩, ⟨areaIndex (2,8,9),true,(42607/250000)⟩, ⟨areaIndex (1,8,9),true,(86099/500000)⟩,
   ⟨areaIndex (2,3,7),true,(32259/250000)⟩, ⟨areaIndex (1,3,7),true,(48347/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (4,5,9),false,(662743/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(166157/250000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,9),true,(83843/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[45, 25, 27, 87, 97, 78, 77],⟨areaIndex (1,7,8),true,(115293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[43, 67, 79, 5, 97, 89, 88],⟨areaIndex (0,7,8),true,(121721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[9, 28, 71, 18, 36, 83],⟨areaIndex (1,5,8),true,(48211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 29, 72, 19, 10],⟨areaIndex (2,3,8),false,(685543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[11, 30, 73, 20, 79, 41],⟨areaIndex (2,4,8),false,(130837/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[1, 66, 28, 8, 77, 72, 30],⟨areaIndex (4,5,7),true,(11351/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[43, 0, 20, 77, 107, 105, 104],⟨areaIndex (0,1,7),true,(120563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[44, 32, 76, 22, 108, 106, 105],⟨areaIndex (0,1,8),true,(25319/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[3, 64, 31, 79, 81, 73, 67],⟨areaIndex (3,7,9),true,(59721/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[18, 61, 10, 78, 16, 82],⟨areaIndex (2,3,8),false,(320079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[19, 62, 11, 79, 47, 42],⟨areaIndex (2,4,8),false,(155081/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[20, 63, 12, 80, 85, 23],⟨areaIndex (3,5,8),true,(140739/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(140739/1000000)⟩, ⟨areaIndex (2,4,8),false,(155081/250000)⟩, ⟨areaIndex (2,3,8),false,(320079/500000)⟩,
   ⟨areaIndex (3,7,9),true,(59721/500000)⟩, ⟨areaIndex (0,1,8),true,(25319/250000)⟩, ⟨areaIndex (0,1,7),true,(120563/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(11351/62500)⟩, ⟨areaIndex (2,4,8),false,(130837/200000)⟩, ⟨areaIndex (2,3,8),false,(685543/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(48211/500000)⟩, ⟨areaIndex (0,7,8),true,(121721/1000000)⟩, ⟨areaIndex (1,7,8),true,(115293/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[21, 64, 13, 81, 22, 20],⟨areaIndex (4,8,9),false,(520089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[0, 64, 68, 69, 31, 13, 96],⟨areaIndex (1,2,7),true,(27857/200000)⟩⟩,
   .regular ⟨.polynomial 29,[103, 12, 75],⟨areaIndex (0,3,8),true,(307721/1000000)⟩⟩, .regular ⟨.polynomial 30,[1, 93, 86],⟨areaIndex (1,2,4),true,(65057/200000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 94, 82],⟨areaIndex (1,3,4),true,(141347/500000)⟩⟩, .regular ⟨.polynomial 32,[21, 16, 78],⟨areaIndex (1,3,8),true,(304987/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 20, 70],⟨areaIndex (1,5,9),true,(18081/50000)⟩⟩, .regular ⟨.polynomial 34,[88, 20, 71],⟨areaIndex (2,5,9),true,(89107/250000)⟩⟩,
   .regular ⟨.polynomial 35,[41, 11, 73],⟨areaIndex (3,5,9),true,(338239/1000000)⟩⟩, .regular ⟨.polynomial 36,[82, 12, 72],⟨areaIndex (3,8,9),true,(152721/500000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 77, 75],⟨areaIndex (4,5,9),true,(5744/15625)⟩⟩, .regular ⟨.polynomial 1,[124, 95, 115, 7, 72],⟨areaIndex (1,2,5),true,(97911/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(97911/500000)⟩, ⟨areaIndex (4,5,9),true,(5744/15625)⟩, ⟨areaIndex (3,8,9),true,(152721/500000)⟩,
   ⟨areaIndex (3,5,9),true,(338239/1000000)⟩, ⟨areaIndex (2,5,9),true,(89107/250000)⟩, ⟨areaIndex (1,5,9),true,(18081/50000)⟩,
   ⟨areaIndex (1,3,8),true,(304987/1000000)⟩, ⟨areaIndex (1,3,4),true,(141347/500000)⟩, ⟨areaIndex (1,2,4),true,(65057/200000)⟩,
   ⟨areaIndex (0,3,8),true,(307721/1000000)⟩, ⟨areaIndex (1,2,7),true,(27857/200000)⟩, ⟨areaIndex (4,8,9),false,(520089/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[8, 97, 107, 99, 34],⟨areaIndex (1,2,3),true,(33713/250000)⟩⟩, .regular ⟨.polynomial 3,[100, 5, 98, 97, 32],⟨areaIndex (2,4,9),true,(117697/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[120, 4, 11, 99, 16],⟨areaIndex (0,3,9),true,(230661/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 92, 10, 100, 32],⟨areaIndex (1,3,9),true,(126901/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[120, 16, 118, 97, 35],⟨areaIndex (0,5,8),true,(122721/1000000)⟩⟩, .regular ⟨.polynomial 40,[5, 17, 110, 98, 36],⟨areaIndex (1,5,8),true,(20309/200000)⟩⟩,
   .regular ⟨.polynomial 9,[104, 82, 99, 9, 39],⟨areaIndex (3,5,8),true,(144439/1000000)⟩⟩, .regular ⟨.polynomial 10,[103, 83, 100, 8, 40],⟨areaIndex (4,5,8),true,(148549/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[101, 5, 84, 126, 12, 17, 79],⟨areaIndex (2,8,9),true,(190171/1000000)⟩⟩, .regular ⟨.polynomial 12,[47, 120, 87, 126, 102, 62, 78],⟨areaIndex (2,7,8),true,(127411/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[88, 109, 95, 106, 3, 105, 23],⟨areaIndex (3,5,7),true,(71727/500000)⟩⟩, .regular ⟨.polynomial 15,[17, 15, 13, 11, 7, 104, 42],⟨areaIndex (1,8,9),true,(198809/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(198809/1000000)⟩, ⟨areaIndex (3,5,7),true,(71727/500000)⟩, ⟨areaIndex (2,7,8),true,(127411/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(190171/1000000)⟩, ⟨areaIndex (4,5,8),true,(148549/1000000)⟩, ⟨areaIndex (3,5,8),true,(144439/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(20309/200000)⟩, ⟨areaIndex (0,5,8),true,(122721/1000000)⟩, ⟨areaIndex (1,3,9),true,(126901/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(230661/1000000)⟩, ⟨areaIndex (2,4,9),true,(117697/1000000)⟩, ⟨areaIndex (1,2,3),true,(33713/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 42,[136, 30, 126, 114, 134, 102, 77],⟨areaIndex (0,4,7),true,(51949/500000)⟩⟩, .regular ⟨.polynomial 43,[21, 90, 108, 18, 115, 17, 45],⟨areaIndex (1,2,7),true,(73203/500000)⟩⟩,
   .regular ⟨.polynomial 44,[113, 92, 105, 4, 110, 99, 45],⟨areaIndex (4,7,8),true,(48183/500000)⟩⟩, .regular ⟨.polynomial 45,[126, 10, 7],⟨areaIndex (0,4,5),true,(36427/100000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 38, 94],⟨areaIndex (0,5,7),true,(168721/500000)⟩⟩, .regular ⟨.polynomial 17,[3, 119, 112],⟨areaIndex (1,2,4),true,(166203/500000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 41, 96],⟨areaIndex (1,5,7),true,(154919/500000)⟩⟩, .regular ⟨.polynomial 18,[13, 7, 95],⟨areaIndex (1,5,9),true,(196677/500000)⟩⟩,
   .regular ⟨.polynomial 19,[47, 10, 105],⟨areaIndex (2,3,8),true,(349447/1000000)⟩⟩, .regular ⟨.polynomial 21,[114, 11, 99],⟨areaIndex (2,5,7),true,(313411/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[115, 13, 98],⟨areaIndex (2,5,9),true,(376171/1000000)⟩⟩, .regular ⟨.polynomial 23,[12, 38, 100],⟨areaIndex (3,5,9),true,(44487/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(44487/125000)⟩, ⟨areaIndex (2,5,9),true,(376171/1000000)⟩, ⟨areaIndex (2,5,7),true,(313411/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(349447/1000000)⟩, ⟨areaIndex (1,5,9),true,(196677/500000)⟩, ⟨areaIndex (1,5,7),true,(154919/500000)⟩,
   ⟨areaIndex (1,2,4),true,(166203/500000)⟩, ⟨areaIndex (0,5,7),true,(168721/500000)⟩, ⟨areaIndex (0,4,5),true,(36427/100000)⟩,
   ⟨areaIndex (4,7,8),true,(48183/500000)⟩, ⟨areaIndex (1,2,7),true,(73203/500000)⟩, ⟨areaIndex (0,4,7),true,(51949/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[25],⟨areaIndex (2,5,9),false,(9881/15625)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (4,5,9),false,(623829/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[10],⟨areaIndex (0,2,5),true,(36427/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[98, 16, 10, 140, 151, 132],⟨areaIndex (1,3,7),true,(99973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[99, 17, 11, 141, 146, 126],⟨areaIndex (2,3,7),true,(27371/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[100, 22, 24, 38, 148, 25, 9],⟨areaIndex (1,8,9),true,(20437/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[101, 23, 25, 39, 145, 127, 7],⟨areaIndex (2,8,9),true,(48001/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,2, false⟩,[100, 23, 26, 142, 156, 13, 31],⟨areaIndex (1,2,8),true,(143189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[101, 24, 27, 143, 49, 134, 13],⟨areaIndex (1,7,8),true,(124267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[99, 123, 135, 5, 49, 42, 144],⟨areaIndex (0,7,8),true,(63717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[65, 27, 127, 13, 34, 139],⟨areaIndex (1,5,8),true,(12793/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[49, 120, 25, 6, 131, 126, 27],⟨areaIndex (4,5,7),true,(96093/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(96093/500000)⟩, ⟨areaIndex (1,5,8),true,(12793/125000)⟩, ⟨areaIndex (0,7,8),true,(63717/500000)⟩,
   ⟨areaIndex (1,7,8),true,(124267/1000000)⟩, ⟨areaIndex (1,2,8),true,(143189/1000000)⟩, ⟨areaIndex (2,8,9),true,(48001/250000)⟩,
   ⟨areaIndex (1,8,9),true,(20437/100000)⟩, ⟨areaIndex (2,3,7),true,(27371/200000)⟩, ⟨areaIndex (1,3,7),true,(99973/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(36427/100000)⟩, ⟨areaIndex (4,5,9),false,(623829/1000000)⟩, ⟨areaIndex (2,5,9),false,(9881/15625)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[97, 0, 14, 131, 161, 159, 158],⟨areaIndex (0,1,7),true,(12089/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[50, 22, 27, 132, 134, 126, 39],⟨areaIndex (3,7,9),true,(124849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[13, 114, 7, 131, 69, 135],⟨areaIndex (2,3,8),false,(78319/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[14, 115, 8, 132, 100, 37],⟨areaIndex (2,4,8),false,(24199/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[15, 116, 9, 133, 138, 16],⟨areaIndex (3,5,8),true,(193/1250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[16, 117, 10, 134, 75, 15],⟨areaIndex (4,8,9),false,(485347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[0, 117, 121, 27, 24, 10, 149],⟨areaIndex (1,2,7),true,(14849/100000)⟩⟩, .regular ⟨.polynomial 48,[28, 121],⟨areaIndex (2,4,5),true,(87027/125000)⟩⟩,
   .regular ⟨.polynomial 29,[157, 10, 129],⟨areaIndex (0,3,8),true,(156717/500000)⟩⟩, .regular ⟨.polynomial 30,[2, 147, 140],⟨areaIndex (1,2,4),true,(33449/100000)⟩⟩,
   .regular ⟨.polynomial 31,[18, 148, 136],⟨areaIndex (1,3,4),true,(285973/1000000)⟩⟩, .regular ⟨.polynomial 32,[19, 14, 132],⟨areaIndex (1,3,8),true,(7931/25000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(7931/25000)⟩, ⟨areaIndex (1,3,4),true,(285973/1000000)⟩, ⟨areaIndex (1,2,4),true,(33449/100000)⟩,
   ⟨areaIndex (0,3,8),true,(156717/500000)⟩, ⟨areaIndex (2,4,5),true,(87027/125000)⟩, ⟨areaIndex (1,2,7),true,(14849/100000)⟩,
   ⟨areaIndex (4,8,9),false,(485347/1000000)⟩, ⟨areaIndex (3,5,8),true,(193/1250)⟩, ⟨areaIndex (2,4,8),false,(24199/40000)⟩,
   ⟨areaIndex (2,3,8),false,(78319/125000)⟩, ⟨areaIndex (3,7,9),true,(124849/1000000)⟩, ⟨areaIndex (0,1,7),true,(12089/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[13, 18, 124],⟨areaIndex (1,5,9),true,(199857/500000)⟩⟩, .regular ⟨.polynomial 34,[142, 18, 125],⟨areaIndex (2,5,9),true,(94501/250000)⟩⟩,
   .regular ⟨.polynomial 35,[39, 12, 127],⟨areaIndex (3,5,9),true,(361303/1000000)⟩⟩, .regular ⟨.polynomial 36,[136, 13, 126],⟨areaIndex (3,8,9),true,(310849/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[16, 131, 129],⟨areaIndex (4,5,9),true,(189093/500000)⟩⟩, .regular ⟨.polynomial 1,[178, 9, 26, 7, 126],⟨areaIndex (1,2,5),true,(211657/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 151, 161, 153, 88],⟨areaIndex (1,2,3),true,(2753/20000)⟩⟩, .regular ⟨.polynomial 3,[154, 5, 152, 11, 86],⟨areaIndex (2,4,9),true,(120741/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[174, 4, 11, 153, 17],⟨areaIndex (0,3,9),true,(239881/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 146, 10, 154, 86],⟨areaIndex (1,3,9),true,(32187/250000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 147, 2, 149, 32],⟨areaIndex (2,3,4),true,(121791/1000000)⟩⟩, .regular ⟨.polynomial 8,[32, 18, 173, 152, 90],⟨areaIndex (0,5,8),true,(13317/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(13317/100000)⟩, ⟨areaIndex (2,3,4),true,(121791/1000000)⟩, ⟨areaIndex (1,3,9),true,(32187/250000)⟩,
   ⟨areaIndex (0,3,9),true,(239881/1000000)⟩, ⟨areaIndex (2,4,9),true,(120741/1000000)⟩, ⟨areaIndex (1,2,3),true,(2753/20000)⟩,
   ⟨areaIndex (1,2,5),true,(211657/1000000)⟩, ⟨areaIndex (4,5,9),true,(189093/500000)⟩, ⟨areaIndex (3,8,9),true,(310849/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(361303/1000000)⟩, ⟨areaIndex (2,5,9),true,(94501/250000)⟩, ⟨areaIndex (1,5,9),true,(199857/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[6, 19, 165, 153, 91],⟨areaIndex (1,5,8),true,(10719/100000)⟩⟩, .regular ⟨.polynomial 9,[159, 137, 154, 10, 36],⟨areaIndex (3,5,8),true,(31039/200000)⟩⟩,
   .regular ⟨.polynomial 10,[18, 138, 155, 9, 37],⟨areaIndex (4,5,8),true,(39501/250000)⟩⟩, .regular ⟨.polynomial 41,[156, 6, 139, 181, 13, 18, 134],⟨areaIndex (2,8,9),true,(201143/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[42, 175, 142, 181, 157, 51, 133],⟨areaIndex (2,7,8),true,(64221/500000)⟩⟩, .regular ⟨.polynomial 14,[143, 6, 150, 21, 3, 160, 25],⟨areaIndex (3,5,7),true,(29921/200000)⟩⟩,
   .regular ⟨.polynomial 15,[18, 16, 14, 12, 8, 159, 97],⟨areaIndex (1,8,9),true,(108977/500000)⟩⟩, .regular ⟨.polynomial 42,[191, 31, 181, 169, 189, 157, 132],⟨areaIndex (0,4,7),true,(105643/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 163, 18, 158, 165, 32, 99],⟨areaIndex (4,7,9),true,(95511/1000000)⟩⟩, .regular ⟨.polynomial 43,[23, 146, 164, 20, 171, 19, 43],⟨areaIndex (1,2,7),true,(165807/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 148, 161, 5, 26, 155, 101],⟨areaIndex (4,7,8),true,(24261/250000)⟩⟩, .regular ⟨.polynomial 45,[182, 11, 8],⟨areaIndex (0,4,5),true,(192087/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(192087/500000)⟩, ⟨areaIndex (4,7,8),true,(24261/250000)⟩, ⟨areaIndex (1,2,7),true,(165807/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(95511/1000000)⟩, ⟨areaIndex (0,4,7),true,(105643/1000000)⟩, ⟨areaIndex (1,8,9),true,(108977/500000)⟩,
   ⟨areaIndex (3,5,7),true,(29921/200000)⟩, ⟨areaIndex (2,7,8),true,(64221/500000)⟩, ⟨areaIndex (2,8,9),true,(201143/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(39501/250000)⟩, ⟨areaIndex (3,5,8),true,(31039/200000)⟩, ⟨areaIndex (1,5,8),true,(10719/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 16,[12, 38, 150],⟨areaIndex (0,5,7),true,(88401/250000)⟩⟩, .regular ⟨.polynomial 17,[3, 175, 168],⟨areaIndex (1,2,4),true,(351807/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 41, 152],⟨areaIndex (1,5,7),true,(324457/1000000)⟩⟩, .regular ⟨.polynomial 19,[46, 10, 160],⟨areaIndex (2,3,8),true,(358297/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[171, 11, 5],⟨areaIndex (2,4,8),true,(159243/500000)⟩⟩, .regular ⟨.polynomial 21,[170, 12, 155],⟨areaIndex (2,5,7),true,(157221/500000)⟩⟩,
   .regular ⟨.polynomial 22,[171, 14, 154],⟨areaIndex (2,5,9),true,(387143/1000000)⟩⟩, .regular ⟨.polynomial 23,[13, 41, 156],⟨areaIndex (3,5,9),true,(183727/500000)⟩⟩,
   .regular ⟨.polynomial 24,[44, 11, 157],⟨areaIndex (4,5,9),true,(380697/1000000)⟩⟩, .regular ⟨.polynomial 25,[37],⟨areaIndex (2,4,9),false,(37973/125000)⟩⟩,
   .regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(619303/1000000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (4,5,9),false,(612857/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(612857/1000000)⟩, ⟨areaIndex (2,5,9),false,(619303/1000000)⟩, ⟨areaIndex (2,4,9),false,(37973/125000)⟩,
   ⟨areaIndex (4,5,9),true,(380697/1000000)⟩, ⟨areaIndex (3,5,9),true,(183727/500000)⟩, ⟨areaIndex (2,5,9),true,(387143/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(157221/500000)⟩, ⟨areaIndex (2,4,8),true,(159243/500000)⟩, ⟨areaIndex (2,3,8),true,(358297/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(324457/1000000)⟩, ⟨areaIndex (1,2,4),true,(351807/1000000)⟩, ⟨areaIndex (0,5,7),true,(88401/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 47,[12],⟨areaIndex (0,2,5),true,(192087/500000)⟩⟩, .regular ⟨.polynomial 28,[26],⟨areaIndex (2,4,5),false,(878209/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[42],⟨areaIndex (2,3,4),false,(37973/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[158, 21, 14, 200, 211, 192],⟨areaIndex (1,3,7),true,(25279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[159, 22, 15, 201, 206, 186],⟨areaIndex (2,3,7),true,(69789/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[158, 26, 29, 200, 52, 191, 14],⟨areaIndex (1,7,8),true,(126421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[156, 180, 192, 2, 106, 45, 201],⟨areaIndex (0,7,8),true,(32079/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[122, 29, 184, 15, 37, 196],⟨areaIndex (1,5,8),true,(6711/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[53, 177, 27, 3, 48, 183, 29],⟨areaIndex (4,5,7),true,(197017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[7, 0, 15, 188, 218, 216, 215],⟨areaIndex (0,1,7),true,(121089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 31, 187, 17, 219, 217, 216],⟨areaIndex (0,1,8),true,(101307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[55, 24, 30, 190, 192, 184, 43],⟨areaIndex (3,7,9),true,(15811/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(15811/125000)⟩, ⟨areaIndex (0,1,8),true,(101307/1000000)⟩, ⟨areaIndex (0,1,7),true,(121089/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(197017/1000000)⟩, ⟨areaIndex (1,5,8),true,(6711/62500)⟩, ⟨areaIndex (0,7,8),true,(32079/250000)⟩,
   ⟨areaIndex (1,7,8),true,(126421/1000000)⟩, ⟨areaIndex (2,3,7),true,(69789/500000)⟩, ⟨areaIndex (1,3,7),true,(25279/250000)⟩,
   ⟨areaIndex (2,3,4),false,(37973/125000)⟩, ⟨areaIndex (2,4,5),false,(878209/1000000)⟩, ⟨areaIndex (0,2,5),true,(192087/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[13, 172, 32, 189, 127, 193],⟨areaIndex (2,3,8),false,(620629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[14, 173, 33, 190, 11, 41],⟨areaIndex (2,4,8),false,(596319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[15, 174, 34, 191, 196, 18],⟨areaIndex (3,5,8),true,(159397/1000000)⟩⟩, .regular ⟨.polynomial 48,[28, 177],⟨areaIndex (2,4,5),true,(348447/500000)⟩⟩,
   .regular ⟨.polynomial 29,[213, 9, 185],⟨areaIndex (0,3,8),true,(78579/250000)⟩⟩, .regular ⟨.polynomial 31,[13, 203, 191],⟨areaIndex (1,3,4),true,(71779/250000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 12, 187],⟨areaIndex (1,3,8),true,(320537/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 36, 179],⟨areaIndex (1,5,9),true,(41833/100000)⟩⟩,
   .regular ⟨.polynomial 35,[38, 8, 181],⟨areaIndex (3,5,9),true,(369093/1000000)⟩⟩, .regular ⟨.polynomial 36,[190, 9, 180],⟨areaIndex (3,8,9),true,(39061/125000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 37, 183],⟨areaIndex (4,5,9),true,(48191/125000)⟩⟩, .regular ⟨.polynomial 1,[232, 7, 22, 33, 180],⟨areaIndex (1,2,5),true,(226827/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(226827/1000000)⟩, ⟨areaIndex (4,5,9),true,(48191/125000)⟩, ⟨areaIndex (3,8,9),true,(39061/125000)⟩,
   ⟨areaIndex (3,5,9),true,(369093/1000000)⟩, ⟨areaIndex (1,5,9),true,(41833/100000)⟩, ⟨areaIndex (1,3,8),true,(320537/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(71779/250000)⟩, ⟨areaIndex (0,3,8),true,(78579/250000)⟩, ⟨areaIndex (2,4,5),true,(348447/500000)⟩,
   ⟨areaIndex (3,5,8),true,(159397/1000000)⟩, ⟨areaIndex (2,4,8),false,(596319/1000000)⟩, ⟨areaIndex (2,3,8),false,(620629/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 38,[34, 205, 215, 49, 26],⟨areaIndex (1,2,3),true,(72493/500000)⟩⟩, .regular ⟨.polynomial 3,[50, 30, 206, 9, 140],⟨areaIndex (2,4,9),true,(123441/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[228, 4, 9, 207, 13],⟨areaIndex (0,3,9),true,(60833/250000)⟩⟩, .regular ⟨.polynomial 5,[2, 200, 9, 208, 24],⟨areaIndex (1,3,9),true,(132283/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 201, 2, 203, 28],⟨areaIndex (2,3,4),true,(31121/250000)⟩⟩, .regular ⟨.polynomial 8,[28, 14, 227, 206, 144],⟨areaIndex (0,5,8),true,(69337/500000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 15, 219, 207, 145],⟨areaIndex (1,5,8),true,(55511/500000)⟩⟩, .regular ⟨.polynomial 9,[213, 191, 208, 10, 32],⟨areaIndex (3,5,8),true,(159643/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 192, 209, 9, 33],⟨areaIndex (4,5,8),true,(81273/500000)⟩⟩, .regular ⟨.polynomial 41,[210, 6, 193, 235, 38, 16, 188],⟨areaIndex (2,8,9),true,(4103/20000)⟩⟩,
   .regular ⟨.polynomial 12,[40, 229, 196, 235, 211, 50, 187],⟨areaIndex (2,7,8),true,(5151/40000)⟩⟩, .regular ⟨.polynomial 14,[197, 6, 204, 19, 3, 214, 21],⟨areaIndex (3,5,7),true,(38249/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(38249/250000)⟩, ⟨areaIndex (2,7,8),true,(5151/40000)⟩, ⟨areaIndex (2,8,9),true,(4103/20000)⟩,
   ⟨areaIndex (4,5,8),true,(81273/500000)⟩, ⟨areaIndex (3,5,8),true,(159643/1000000)⟩, ⟨areaIndex (1,5,8),true,(55511/500000)⟩,
   ⟨areaIndex (0,5,8),true,(69337/500000)⟩, ⟨areaIndex (2,3,4),true,(31121/250000)⟩, ⟨areaIndex (1,3,9),true,(132283/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(60833/250000)⟩, ⟨areaIndex (2,4,9),true,(123441/1000000)⟩, ⟨areaIndex (1,2,3),true,(72493/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 15,[17, 41, 14, 12, 8, 213, 151],⟨areaIndex (1,8,9),true,(228529/1000000)⟩⟩, .regular ⟨.polynomial 42,[245, 28, 235, 223, 243, 211, 186],⟨areaIndex (0,4,7),true,(106441/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 217, 43, 212, 219, 29, 153],⟨areaIndex (4,7,9),true,(48871/500000)⟩⟩, .regular ⟨.polynomial 43,[49, 200, 218, 19, 225, 44, 39],⟨areaIndex (1,2,7),true,(35123/200000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 202, 215, 5, 24, 209, 155],⟨areaIndex (4,7,8),true,(6089/62500)⟩⟩, .regular ⟨.polynomial 45,[236, 11, 8],⟨areaIndex (0,4,5),true,(19711/50000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 35, 204],⟨areaIndex (0,5,7),true,(35999/100000)⟩⟩, .regular ⟨.polynomial 17,[3, 229, 222],⟨areaIndex (1,2,4),true,(72323/200000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 38, 206],⟨areaIndex (1,5,7),true,(330443/1000000)⟩⟩, .regular ⟨.polynomial 19,[40, 10, 214],⟨areaIndex (2,3,8),true,(361353/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[225, 11, 5],⟨areaIndex (2,4,8),true,(319199/1000000)⟩⟩, .regular ⟨.polynomial 21,[224, 12, 209],⟨areaIndex (2,5,7),true,(12591/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(12591/40000)⟩, ⟨areaIndex (2,4,8),true,(319199/1000000)⟩, ⟨areaIndex (2,3,8),true,(361353/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(330443/1000000)⟩, ⟨areaIndex (1,2,4),true,(72323/200000)⟩, ⟨areaIndex (0,5,7),true,(35999/100000)⟩,
   ⟨areaIndex (0,4,5),true,(19711/50000)⟩, ⟨areaIndex (4,7,8),true,(6089/62500)⟩, ⟨areaIndex (1,2,7),true,(35123/200000)⟩,
   ⟨areaIndex (4,7,9),true,(48871/500000)⟩, ⟨areaIndex (0,4,7),true,(106441/1000000)⟩, ⟨areaIndex (1,8,9),true,(228529/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 22,[225, 14, 208],⟨areaIndex (2,5,9),true,(7823/20000)⟩⟩, .regular ⟨.polynomial 23,[13, 37, 210],⟨areaIndex (3,5,9),true,(93121/250000)⟩⟩,
   .regular ⟨.polynomial 24,[41, 11, 211],⟨areaIndex (4,5,9),true,(387759/1000000)⟩⟩, .regular ⟨.polynomial 25,[35],⟨areaIndex (2,4,9),false,(151553/500000)⟩⟩,
   .regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(612241/1000000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (4,5,9),false,(12177/20000)⟩⟩,
   .regular ⟨.polynomial 47,[12],⟨areaIndex (0,2,5),true,(19711/50000)⟩⟩, .regular ⟨.polynomial 28,[26],⟨areaIndex (2,4,5),false,(218879/250000)⟩⟩,
   .regular ⟨.polynomial 28,[40],⟨areaIndex (2,3,4),false,(151553/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[212, 21, 14, 254, 265, 246],⟨areaIndex (1,3,7),true,(50873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[213, 22, 15, 255, 260, 240],⟨areaIndex (2,3,7),true,(3527/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[212, 26, 29, 254, 49, 245, 14],⟨areaIndex (1,7,8),true,(7959/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(7959/62500)⟩, ⟨areaIndex (2,3,7),true,(3527/25000)⟩, ⟨areaIndex (1,3,7),true,(50873/500000)⟩,
   ⟨areaIndex (2,3,4),false,(151553/500000)⟩, ⟨areaIndex (2,4,5),false,(218879/250000)⟩, ⟨areaIndex (0,2,5),true,(19711/50000)⟩,
   ⟨areaIndex (4,5,9),false,(12177/20000)⟩, ⟨areaIndex (2,5,9),false,(612241/1000000)⟩, ⟨areaIndex (2,4,9),false,(151553/500000)⟩,
   ⟨areaIndex (4,5,9),true,(387759/1000000)⟩, ⟨areaIndex (3,5,9),true,(93121/250000)⟩, ⟨areaIndex (2,5,9),true,(7823/20000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[210, 234, 246, 2, 49, 43, 255],⟨areaIndex (0,7,8),true,(128457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[176, 29, 238, 15, 37, 250],⟨areaIndex (1,5,8),true,(27771/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[49, 231, 27, 3, 46, 237, 29],⟨areaIndex (4,5,7),true,(199301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[7, 0, 15, 242, 272, 270, 269],⟨areaIndex (0,1,7),true,(60603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 31, 241, 17, 273, 271, 270],⟨areaIndex (0,1,8),true,(101333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[51, 24, 30, 244, 246, 238, 43],⟨areaIndex (3,7,9),true,(12723/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[13, 226, 32, 243, 181, 247],⟨areaIndex (2,3,8),false,(24693/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[14, 227, 33, 244, 11, 41],⟨areaIndex (2,4,8),false,(295391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[15, 228, 34, 245, 250, 18],⟨areaIndex (3,5,8),true,(161999/1000000)⟩⟩, .regular ⟨.polynomial 48,[28, 231],⟨areaIndex (2,4,5),true,(348637/500000)⟩⟩,
   .regular ⟨.polynomial 29,[267, 9, 239],⟨areaIndex (0,3,8),true,(314457/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 257, 245],⟨areaIndex (1,3,4),true,(143873/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(143873/500000)⟩, ⟨areaIndex (0,3,8),true,(314457/1000000)⟩, ⟨areaIndex (2,4,5),true,(348637/500000)⟩,
   ⟨areaIndex (3,5,8),true,(161999/1000000)⟩, ⟨areaIndex (2,4,8),false,(295391/500000)⟩, ⟨areaIndex (2,3,8),false,(24693/40000)⟩,
   ⟨areaIndex (3,7,9),true,(12723/100000)⟩, ⟨areaIndex (0,1,8),true,(101333/1000000)⟩, ⟨areaIndex (0,1,7),true,(60603/500000)⟩,
   ⟨areaIndex (4,5,7),true,(199301/1000000)⟩, ⟨areaIndex (1,5,8),true,(27771/250000)⟩, ⟨areaIndex (0,7,8),true,(128457/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 32,[14, 12, 241],⟨areaIndex (1,3,8),true,(32209/100000)⟩⟩, .regular ⟨.polynomial 33,[11, 36, 233],⟨areaIndex (1,5,9),true,(432613/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[38, 8, 235],⟨areaIndex (3,5,9),true,(186613/500000)⟩⟩, .regular ⟨.polynomial 36,[244, 9, 234],⟨areaIndex (3,8,9),true,(31323/100000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 37, 237],⟨areaIndex (4,5,9),true,(390043/1000000)⟩⟩, .regular ⟨.polynomial 1,[286, 7, 22, 33, 234],⟨areaIndex (1,2,5),true,(117631/500000)⟩⟩,
   .regular ⟨.polynomial 38,[34, 259, 269, 49, 26],⟨areaIndex (1,2,3),true,(74573/500000)⟩⟩, .regular ⟨.polynomial 3,[50, 30, 260, 9, 194],⟨areaIndex (2,4,9),true,(6259/50000)⟩⟩,
   .regular ⟨.polynomial 39,[282, 4, 9, 261, 13],⟨areaIndex (0,3,9),true,(61281/250000)⟩⟩, .regular ⟨.polynomial 5,[2, 254, 9, 262, 24],⟨areaIndex (1,3,9),true,(4189/31250)⟩⟩,
   .regular ⟨.polynomial 49,[12, 255, 2, 257, 28],⟨areaIndex (2,3,4),true,(125627/1000000)⟩⟩, .regular ⟨.polynomial 8,[28, 14, 281, 260, 198],⟨areaIndex (0,5,8),true,(141571/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(141571/1000000)⟩, ⟨areaIndex (2,3,4),true,(125627/1000000)⟩, ⟨areaIndex (1,3,9),true,(4189/31250)⟩,
   ⟨areaIndex (0,3,9),true,(61281/250000)⟩, ⟨areaIndex (2,4,9),true,(6259/50000)⟩, ⟨areaIndex (1,2,3),true,(74573/500000)⟩,
   ⟨areaIndex (1,2,5),true,(117631/500000)⟩, ⟨areaIndex (4,5,9),true,(390043/1000000)⟩, ⟨areaIndex (3,8,9),true,(31323/100000)⟩,
   ⟨areaIndex (3,5,9),true,(186613/500000)⟩, ⟨areaIndex (1,5,9),true,(432613/1000000)⟩, ⟨areaIndex (1,3,8),true,(32209/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 40,[6, 15, 273, 261, 199],⟨areaIndex (1,5,8),true,(113179/1000000)⟩⟩, .regular ⟨.polynomial 9,[267, 245, 262, 10, 32],⟨areaIndex (3,5,8),true,(2533/15625)⟩⟩,
   .regular ⟨.polynomial 10,[16, 246, 263, 9, 33],⟨areaIndex (4,5,8),true,(41291/250000)⟩⟩, .regular ⟨.polynomial 41,[264, 6, 247, 289, 38, 16, 242],⟨areaIndex (2,8,9),true,(206833/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[40, 283, 250, 289, 265, 50, 241],⟨areaIndex (2,7,8),true,(12891/100000)⟩⟩, .regular ⟨.polynomial 14,[251, 6, 258, 19, 3, 268, 21],⟨areaIndex (3,5,7),true,(155059/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[17, 41, 14, 12, 8, 267, 205],⟨areaIndex (1,8,9),true,(46779/200000)⟩⟩, .regular ⟨.polynomial 42,[299, 28, 289, 277, 297, 265, 240],⟨areaIndex (0,4,7),true,(53409/500000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 271, 43, 266, 273, 29, 207],⟨areaIndex (4,7,9),true,(98811/1000000)⟩⟩, .regular ⟨.polynomial 43,[49, 254, 272, 19, 279, 44, 39],⟨areaIndex (1,2,7),true,(90531/500000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 256, 269, 5, 24, 263, 209],⟨areaIndex (4,7,8),true,(48797/500000)⟩⟩, .regular ⟨.polynomial 45,[290, 11, 8],⟨areaIndex (0,4,5),true,(79947/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(79947/200000)⟩, ⟨areaIndex (4,7,8),true,(48797/500000)⟩, ⟨areaIndex (1,2,7),true,(90531/500000)⟩,
   ⟨areaIndex (4,7,9),true,(98811/1000000)⟩, ⟨areaIndex (0,4,7),true,(53409/500000)⟩, ⟨areaIndex (1,8,9),true,(46779/200000)⟩,
   ⟨areaIndex (3,5,7),true,(155059/1000000)⟩, ⟨areaIndex (2,7,8),true,(12891/100000)⟩, ⟨areaIndex (2,8,9),true,(206833/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(41291/250000)⟩, ⟨areaIndex (3,5,8),true,(2533/15625)⟩, ⟨areaIndex (1,5,8),true,(113179/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 16,[12, 35, 258],⟨areaIndex (0,5,7),true,(90757/250000)⟩⟩, .regular ⟨.polynomial 17,[3, 283, 276],⟨areaIndex (1,2,4),true,(183531/500000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 38, 260],⟨areaIndex (1,5,7),true,(333523/1000000)⟩⟩, .regular ⟨.polynomial 19,[40, 10, 268],⟨areaIndex (2,3,8),true,(36299/100000)⟩⟩,
   .regular ⟨.polynomial 20,[279, 11, 5],⟨areaIndex (2,4,8),true,(19969/62500)⟩⟩, .regular ⟨.polynomial 21,[278, 12, 263],⟨areaIndex (2,5,7),true,(31491/100000)⟩⟩,
   .regular ⟨.polynomial 22,[279, 14, 262],⟨areaIndex (2,5,9),true,(392833/1000000)⟩⟩, .regular ⟨.polynomial 23,[13, 37, 264],⟨areaIndex (3,5,9),true,(375289/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[41, 11, 265],⟨areaIndex (4,5,9),true,(48889/125000)⟩⟩, .regular ⟨.polynomial 25,[35],⟨areaIndex (2,4,9),false,(151363/500000)⟩⟩,
   .regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(76111/125000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (4,5,9),false,(607167/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(607167/1000000)⟩, ⟨areaIndex (2,5,9),false,(76111/125000)⟩, ⟨areaIndex (2,4,9),false,(151363/500000)⟩,
   ⟨areaIndex (4,5,9),true,(48889/125000)⟩, ⟨areaIndex (3,5,9),true,(375289/1000000)⟩, ⟨areaIndex (2,5,9),true,(392833/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(31491/100000)⟩, ⟨areaIndex (2,4,8),true,(19969/62500)⟩, ⟨areaIndex (2,3,8),true,(36299/100000)⟩,
   ⟨areaIndex (1,5,7),true,(333523/1000000)⟩, ⟨areaIndex (1,2,4),true,(183531/500000)⟩, ⟨areaIndex (0,5,7),true,(90757/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 47,[12],⟨areaIndex (0,2,5),true,(79947/200000)⟩⟩, .regular ⟨.polynomial 28,[26],⟨areaIndex (2,4,5),false,(874373/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[40],⟨areaIndex (2,3,4),false,(151363/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[266, 21, 14, 308, 319, 300],⟨areaIndex (1,3,7),true,(102129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[267, 22, 15, 309, 314, 294],⟨areaIndex (2,3,7),true,(141993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[266, 26, 29, 308, 49, 299, 14],⟨areaIndex (1,7,8),true,(127833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[264, 288, 300, 2, 49, 43, 309],⟨areaIndex (0,7,8),true,(128483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[230, 29, 292, 15, 37, 304],⟨areaIndex (1,5,8),true,(113209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[49, 285, 27, 3, 46, 291, 29],⟨areaIndex (4,5,7),true,(25079/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[7, 0, 15, 296, 326, 324, 323],⟨areaIndex (0,1,7),true,(24251/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 31, 295, 17, 327, 325, 324],⟨areaIndex (0,1,8),true,(3167/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[51, 24, 30, 298, 300, 292, 43],⟨areaIndex (3,7,9),true,(31917/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(31917/250000)⟩, ⟨areaIndex (0,1,8),true,(3167/31250)⟩, ⟨areaIndex (0,1,7),true,(24251/200000)⟩,
   ⟨areaIndex (4,5,7),true,(25079/125000)⟩, ⟨areaIndex (1,5,8),true,(113209/1000000)⟩, ⟨areaIndex (0,7,8),true,(128483/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(127833/1000000)⟩, ⟨areaIndex (2,3,7),true,(141993/1000000)⟩, ⟨areaIndex (1,3,7),true,(102129/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(151363/500000)⟩, ⟨areaIndex (2,4,5),false,(874373/1000000)⟩, ⟨areaIndex (0,2,5),true,(79947/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[13, 280, 32, 297, 235, 301],⟨areaIndex (2,3,8),false,(61573/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[14, 281, 33, 298, 11, 41],⟨areaIndex (2,4,8),false,(117631/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[15, 282, 34, 299, 304, 18],⟨areaIndex (3,5,8),true,(4083/25000)⟩⟩, .regular ⟨.polynomial 48,[28, 285],⟨areaIndex (2,4,5),true,(174361/250000)⟩⟩,
   .regular ⟨.polynomial 29,[321, 9, 293],⟨areaIndex (0,3,8),true,(314483/1000000)⟩⟩, .regular ⟨.polynomial 31,[13, 311, 299],⟨areaIndex (1,3,4),true,(288129/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 12, 295],⟨areaIndex (1,3,8),true,(161481/500000)⟩⟩, .regular ⟨.polynomial 33,[11, 36, 287],⟨areaIndex (1,5,9),true,(55013/125000)⟩⟩,
   .regular ⟨.polynomial 35,[38, 8, 289],⟨areaIndex (3,5,9),true,(375727/1000000)⟩⟩, .regular ⟨.polynomial 36,[298, 9, 288],⟨areaIndex (3,8,9),true,(78417/250000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 37, 291],⟨areaIndex (4,5,9),true,(392443/1000000)⟩⟩, .regular ⟨.polynomial 1,[340, 7, 22, 33, 288],⟨areaIndex (1,2,5),true,(60003/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(60003/250000)⟩, ⟨areaIndex (4,5,9),true,(392443/1000000)⟩, ⟨areaIndex (3,8,9),true,(78417/250000)⟩,
   ⟨areaIndex (3,5,9),true,(375727/1000000)⟩, ⟨areaIndex (1,5,9),true,(55013/125000)⟩, ⟨areaIndex (1,3,8),true,(161481/500000)⟩,
   ⟨areaIndex (1,3,4),true,(288129/1000000)⟩, ⟨areaIndex (0,3,8),true,(314483/1000000)⟩, ⟨areaIndex (2,4,5),true,(174361/250000)⟩,
   ⟨areaIndex (3,5,8),true,(4083/25000)⟩, ⟨areaIndex (2,4,8),false,(117631/200000)⟩, ⟨areaIndex (2,3,8),false,(61573/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 38,[34, 313, 323, 49, 26],⟨areaIndex (1,2,3),true,(75679/500000)⟩⟩, .regular ⟨.polynomial 3,[50, 30, 314, 9, 248],⟨areaIndex (2,4,9),true,(125923/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[336, 4, 9, 315, 13],⟨areaIndex (0,3,9),true,(6151/25000)⟩⟩, .regular ⟨.polynomial 5,[2, 308, 9, 316, 24],⟨areaIndex (1,3,9),true,(67507/500000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 309, 2, 311, 28],⟨areaIndex (2,3,4),true,(25223/200000)⟩⟩, .regular ⟨.polynomial 8,[28, 14, 335, 314, 252],⟨areaIndex (0,5,8),true,(71569/500000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 15, 327, 315, 253],⟨areaIndex (1,5,8),true,(114377/1000000)⟩⟩, .regular ⟨.polynomial 9,[321, 299, 316, 10, 32],⟨areaIndex (3,5,8),true,(163387/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 300, 317, 9, 33],⟨areaIndex (4,5,8),true,(83233/500000)⟩⟩, .regular ⟨.polynomial 41,[318, 6, 301, 343, 38, 16, 296],⟨areaIndex (2,8,9),true,(207543/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[40, 337, 304, 343, 319, 50, 295],⟨areaIndex (2,7,8),true,(32243/250000)⟩⟩, .regular ⟨.polynomial 14,[305, 6, 312, 19, 3, 322, 21],⟨areaIndex (3,5,7),true,(156057/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(156057/1000000)⟩, ⟨areaIndex (2,7,8),true,(32243/250000)⟩, ⟨areaIndex (2,8,9),true,(207543/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(83233/500000)⟩, ⟨areaIndex (3,5,8),true,(163387/1000000)⟩, ⟨areaIndex (1,5,8),true,(114377/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(71569/500000)⟩, ⟨areaIndex (2,3,4),true,(25223/200000)⟩, ⟨areaIndex (1,3,9),true,(67507/500000)⟩,
   ⟨areaIndex (0,3,9),true,(6151/25000)⟩, ⟨areaIndex (2,4,9),true,(125923/1000000)⟩, ⟨areaIndex (1,2,3),true,(75679/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 15,[17, 41, 14, 12, 8, 321, 259],⟨areaIndex (1,8,9),true,(118363/500000)⟩⟩, .regular ⟨.polynomial 42,[353, 28, 343, 331, 351, 319, 294],⟨areaIndex (0,4,7),true,(53519/500000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 325, 43, 320, 327, 29, 261],⟨areaIndex (4,7,9),true,(6211/62500)⟩⟩, .regular ⟨.polynomial 43,[49, 308, 326, 19, 333, 44, 39],⟨areaIndex (1,2,7),true,(45951/250000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 310, 323, 5, 24, 317, 263],⟨areaIndex (4,7,8),true,(24417/250000)⟩⟩, .regular ⟨.polynomial 45,[344, 11, 8],⟨areaIndex (0,4,5),true,(100651/250000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 35, 312],⟨areaIndex (0,5,7),true,(364621/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 337, 330],⟨areaIndex (1,2,4),true,(92451/250000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 38, 314],⟨areaIndex (1,5,7),true,(33521/100000)⟩⟩, .regular ⟨.polynomial 19,[40, 10, 322],⟨areaIndex (2,3,8),true,(72793/200000)⟩⟩,
   .regular ⟨.polynomial 20,[333, 11, 5],⟨areaIndex (2,4,8),true,(7991/25000)⟩⟩, .regular ⟨.polynomial 21,[332, 12, 317],⟨areaIndex (2,5,7),true,(78743/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(78743/250000)⟩, ⟨areaIndex (2,4,8),true,(7991/25000)⟩, ⟨areaIndex (2,3,8),true,(72793/200000)⟩,
   ⟨areaIndex (1,5,7),true,(33521/100000)⟩, ⟨areaIndex (1,2,4),true,(92451/250000)⟩, ⟨areaIndex (0,5,7),true,(364621/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(100651/250000)⟩, ⟨areaIndex (4,7,8),true,(24417/250000)⟩, ⟨areaIndex (1,2,7),true,(45951/250000)⟩,
   ⟨areaIndex (4,7,9),true,(6211/62500)⟩, ⟨areaIndex (0,4,7),true,(53519/500000)⟩, ⟨areaIndex (1,8,9),true,(118363/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 22,[333, 14, 316],⟨areaIndex (2,5,9),true,(393543/1000000)⟩⟩, .regular ⟨.polynomial 23,[13, 37, 318],⟨areaIndex (3,5,9),true,(15069/40000)⟩⟩,
   .regular ⟨.polynomial 24,[41, 11, 319],⟨areaIndex (4,5,9),true,(24563/62500)⟩⟩, .regular ⟨.polynomial 25,[35],⟨areaIndex (2,4,9),false,(75639/250000)⟩⟩,
   .regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(37937/62500)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (4,5,9),false,(606457/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[12],⟨areaIndex (0,2,5),true,(100651/250000)⟩⟩, .regular ⟨.polynomial 28,[26],⟨areaIndex (2,4,5),false,(174777/200000)⟩⟩,
   .regular ⟨.polynomial 28,[40],⟨areaIndex (2,3,4),false,(75639/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[320, 21, 14, 362, 373, 354],⟨areaIndex (1,3,7),true,(51157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[321, 22, 15, 363, 368, 348],⟨areaIndex (2,3,7),true,(28487/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[320, 26, 29, 362, 49, 353, 14],⟨areaIndex (1,7,8),true,(128093/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(128093/1000000)⟩, ⟨areaIndex (2,3,7),true,(28487/200000)⟩, ⟨areaIndex (1,3,7),true,(51157/500000)⟩,
   ⟨areaIndex (2,3,4),false,(75639/250000)⟩, ⟨areaIndex (2,4,5),false,(174777/200000)⟩, ⟨areaIndex (0,2,5),true,(100651/250000)⟩,
   ⟨areaIndex (4,5,9),false,(606457/1000000)⟩, ⟨areaIndex (2,5,9),false,(37937/62500)⟩, ⟨areaIndex (2,4,9),false,(75639/250000)⟩,
   ⟨areaIndex (4,5,9),true,(24563/62500)⟩, ⟨areaIndex (3,5,9),true,(15069/40000)⟩, ⟨areaIndex (2,5,9),true,(393543/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[318, 342, 354, 2, 49, 43, 363],⟨areaIndex (0,7,8),true,(16061/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[284, 29, 346, 15, 37, 358],⟨areaIndex (1,5,8),true,(22879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[49, 339, 27, 3, 46, 345, 29],⟨areaIndex (4,5,7),true,(20129/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[7, 0, 15, 350, 380, 378, 377],⟨areaIndex (0,1,7),true,(30319/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 31, 349, 17, 381, 379, 378],⟨areaIndex (0,1,8),true,(101349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[51, 24, 30, 352, 354, 346, 43],⟨areaIndex (3,7,9),true,(31973/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[13, 334, 32, 351, 289, 355],⟨areaIndex (2,3,8),false,(30741/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[14, 335, 33, 352, 11, 41],⟨areaIndex (2,4,8),false,(73351/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[15, 336, 34, 353, 358, 18],⟨areaIndex (3,5,8),true,(3281/20000)⟩⟩, .regular ⟨.polynomial 48,[28, 339],⟨areaIndex (2,4,5),true,(348759/500000)⟩⟩,
   .regular ⟨.polynomial 29,[375, 9, 347],⟨areaIndex (0,3,8),true,(39311/125000)⟩⟩, .regular ⟨.polynomial 31,[13, 365, 353],⟨areaIndex (1,3,4),true,(144157/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(144157/500000)⟩, ⟨areaIndex (0,3,8),true,(39311/125000)⟩, ⟨areaIndex (2,4,5),true,(348759/500000)⟩,
   ⟨areaIndex (3,5,8),true,(3281/20000)⟩, ⟨areaIndex (2,4,8),false,(73351/125000)⟩, ⟨areaIndex (2,3,8),false,(30741/50000)⟩,
   ⟨areaIndex (3,7,9),true,(31973/250000)⟩, ⟨areaIndex (0,1,8),true,(101349/1000000)⟩, ⟨areaIndex (0,1,7),true,(30319/250000)⟩,
   ⟨areaIndex (4,5,7),true,(20129/100000)⟩, ⟨areaIndex (1,5,8),true,(22879/200000)⟩, ⟨areaIndex (0,7,8),true,(16061/125000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 32,[14, 12, 349],⟨areaIndex (1,3,8),true,(323407/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 36, 341],⟨areaIndex (1,5,9),true,(444121/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[38, 8, 343],⟨areaIndex (3,5,9),true,(376949/1000000)⟩⟩, .regular ⟨.polynomial 36,[352, 9, 342],⟨areaIndex (3,8,9),true,(78473/250000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 37, 345],⟨areaIndex (4,5,9),true,(196833/500000)⟩⟩, .regular ⟨.polynomial 1,[394, 7, 22, 33, 342],⟨areaIndex (1,2,5),true,(242467/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[34, 367, 377, 49, 26],⟨areaIndex (1,2,3),true,(38109/250000)⟩⟩, .regular ⟨.polynomial 3,[50, 30, 368, 9, 302],⟨areaIndex (2,4,9),true,(126241/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[390, 4, 9, 369, 13],⟨areaIndex (0,3,9),true,(246547/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 362, 9, 370, 24],⟨areaIndex (1,3,9),true,(67739/500000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 363, 2, 365, 28],⟨areaIndex (2,3,4),true,(126323/1000000)⟩⟩, .regular ⟨.polynomial 8,[28, 14, 389, 368, 306],⟨areaIndex (0,5,8),true,(143979/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(143979/1000000)⟩, ⟨areaIndex (2,3,4),true,(126323/1000000)⟩, ⟨areaIndex (1,3,9),true,(67739/500000)⟩,
   ⟨areaIndex (0,3,9),true,(246547/1000000)⟩, ⟨areaIndex (2,4,9),true,(126241/1000000)⟩, ⟨areaIndex (1,2,3),true,(38109/250000)⟩,
   ⟨areaIndex (1,2,5),true,(242467/1000000)⟩, ⟨areaIndex (4,5,9),true,(196833/500000)⟩, ⟨areaIndex (3,8,9),true,(78473/250000)⟩,
   ⟨areaIndex (3,5,9),true,(376949/1000000)⟩, ⟨areaIndex (1,5,9),true,(444121/1000000)⟩, ⟨areaIndex (1,3,8),true,(323407/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 40,[6, 15, 381, 369, 307],⟨areaIndex (1,5,8),true,(23003/200000)⟩⟩, .regular ⟨.polynomial 9,[375, 353, 370, 10, 32],⟨areaIndex (3,5,8),true,(41021/250000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 354, 371, 9, 33],⟨areaIndex (4,5,8),true,(33437/200000)⟩⟩, .regular ⟨.polynomial 41,[372, 6, 355, 397, 38, 16, 350],⟨areaIndex (2,8,9),true,(51963/250000)⟩⟩,
   .regular ⟨.polynomial 12,[40, 391, 358, 397, 373, 50, 349],⟨areaIndex (2,7,8),true,(25801/200000)⟩⟩, .regular ⟨.polynomial 14,[359, 6, 366, 19, 3, 376, 21],⟨areaIndex (3,5,7),true,(15657/100000)⟩⟩,
   .regular ⟨.polynomial 51,[19, 41, 14, 35, 9, 375, 313],⟨areaIndex (0,8,9),true,(150533/500000)⟩⟩, .regular ⟨.polynomial 15,[18, 42, 15, 13, 9, 376, 314],⟨areaIndex (1,8,9),true,(14883/62500)⟩⟩,
   .regular ⟨.polynomial 42,[408, 29, 398, 386, 406, 374, 349],⟨areaIndex (0,4,7),true,(53573/500000)⟩⟩, .regular ⟨.polynomial 50,[18, 380, 44, 375, 382, 30, 316],⟨areaIndex (4,7,9),true,(49821/500000)⟩⟩,
   .regular ⟨.polynomial 43,[50, 363, 381, 20, 388, 45, 40],⟨areaIndex (1,2,7),true,(46291/250000)⟩⟩, .regular ⟨.polynomial 44,[12, 365, 378, 6, 25, 372, 318],⟨areaIndex (4,7,8),true,(977/10000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(977/10000)⟩, ⟨areaIndex (1,2,7),true,(46291/250000)⟩, ⟨areaIndex (4,7,9),true,(49821/500000)⟩,
   ⟨areaIndex (0,4,7),true,(53573/500000)⟩, ⟨areaIndex (1,8,9),true,(14883/62500)⟩, ⟨areaIndex (0,8,9),true,(150533/500000)⟩,
   ⟨areaIndex (3,5,7),true,(15657/100000)⟩, ⟨areaIndex (2,7,8),true,(25801/200000)⟩, ⟨areaIndex (2,8,9),true,(51963/250000)⟩,
   ⟨areaIndex (4,5,8),true,(33437/200000)⟩, ⟨areaIndex (3,5,8),true,(41021/250000)⟩, ⟨areaIndex (1,5,8),true,(23003/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 45,[399, 12, 9],⟨areaIndex (0,4,5),true,(101041/250000)⟩⟩, .regular ⟨.polynomial 16,[13, 36, 367],⟨areaIndex (0,5,7),true,(365467/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[14, 7, 366],⟨areaIndex (0,5,9),true,(107609/200000)⟩⟩, .regular ⟨.polynomial 17,[4, 393, 386],⟨areaIndex (1,2,4),true,(92791/250000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 40, 370],⟨areaIndex (1,5,7),true,(84027/250000)⟩⟩, .regular ⟨.polynomial 19,[42, 12, 378],⟨areaIndex (2,3,8),true,(9111/25000)⟩⟩,
   .regular ⟨.polynomial 20,[389, 13, 6],⟨areaIndex (2,4,8),true,(63941/200000)⟩⟩, .regular ⟨.polynomial 21,[388, 14, 373],⟨areaIndex (2,5,7),true,(63001/200000)⟩⟩,
   .regular ⟨.polynomial 22,[389, 16, 372],⟨areaIndex (2,5,9),true,(98463/250000)⟩⟩, .regular ⟨.polynomial 23,[15, 39, 374],⟨areaIndex (3,5,9),true,(188731/500000)⟩⟩,
   .regular ⟨.polynomial 24,[43, 12, 375],⟨areaIndex (4,5,9),true,(98483/250000)⟩⟩, .regular ⟨.polynomial 25,[37],⟨areaIndex (2,4,9),false,(151241/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(151241/500000)⟩, ⟨areaIndex (4,5,9),true,(98483/250000)⟩, ⟨areaIndex (3,5,9),true,(188731/500000)⟩,
   ⟨areaIndex (2,5,9),true,(98463/250000)⟩, ⟨areaIndex (2,5,7),true,(63001/200000)⟩, ⟨areaIndex (2,4,8),true,(63941/200000)⟩,
   ⟨areaIndex (2,3,8),true,(9111/25000)⟩, ⟨areaIndex (1,5,7),true,(84027/250000)⟩, ⟨areaIndex (1,2,4),true,(92791/250000)⟩,
   ⟨areaIndex (0,5,9),true,(107609/200000)⟩, ⟨areaIndex (0,5,7),true,(365467/1000000)⟩, ⟨areaIndex (0,4,5),true,(101041/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(151517/250000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (4,5,9),false,(151537/250000)⟩⟩,
   .regular ⟨.polynomial 47,[13],⟨areaIndex (0,2,5),true,(101041/250000)⟩⟩, .regular ⟨.polynomial 28,[28],⟨areaIndex (2,4,5),false,(873677/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[42],⟨areaIndex (2,3,4),false,(151241/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[376, 23, 15, 418, 429, 410],⟨areaIndex (1,3,7),true,(102409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[377, 24, 16, 419, 424, 404],⟨areaIndex (2,3,7),true,(142663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[376, 28, 31, 418, 51, 409, 14],⟨areaIndex (1,7,8),true,(128231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[374, 398, 410, 2, 51, 45, 419],⟨areaIndex (0,7,8),true,(12849/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[340, 31, 402, 15, 39, 414],⟨areaIndex (1,5,8),true,(7189/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[51, 395, 29, 3, 48, 401, 31],⟨areaIndex (4,5,7),true,(40331/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[7, 0, 15, 406, 436, 434, 433],⟨areaIndex (0,1,7),true,(60643/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(60643/500000)⟩, ⟨areaIndex (4,5,7),true,(40331/200000)⟩, ⟨areaIndex (1,5,8),true,(7189/62500)⟩,
   ⟨areaIndex (0,7,8),true,(12849/100000)⟩, ⟨areaIndex (1,7,8),true,(128231/1000000)⟩, ⟨areaIndex (2,3,7),true,(142663/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(102409/1000000)⟩, ⟨areaIndex (2,3,4),false,(151241/500000)⟩, ⟨areaIndex (2,4,5),false,(873677/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(101041/250000)⟩, ⟨areaIndex (4,5,9),false,(151537/250000)⟩, ⟨areaIndex (2,5,9),false,(151517/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[8, 33, 405, 17, 437, 435, 434],⟨areaIndex (0,1,8),true,(101351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[53, 25, 32, 408, 410, 402, 45],⟨areaIndex (3,7,9),true,(128007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[13, 390, 34, 407, 11, 23],⟨areaIndex (0,5,8),true,(7229/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[14, 391, 35, 408, 346, 412],⟨areaIndex (2,3,8),false,(983/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[15, 392, 36, 409, 12, 44],⟨areaIndex (2,4,8),false,(293089/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[16, 393, 37, 410, 415, 19],⟨areaIndex (3,5,8),true,(164413/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[30, 396],⟨areaIndex (2,4,5),true,(13951/20000)⟩⟩, .regular ⟨.polynomial 29,[432, 10, 404],⟨areaIndex (0,3,8),true,(31449/100000)⟩⟩,
   .regular ⟨.polynomial 53,[5, 37, 396],⟨areaIndex (0,5,9),true,(269323/500000)⟩⟩, .regular ⟨.polynomial 31,[15, 423, 411],⟨areaIndex (1,3,4),true,(288409/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 14, 407],⟨areaIndex (1,3,8),true,(8091/25000)⟩⟩, .regular ⟨.polynomial 54,[13, 15, 401],⟨areaIndex (1,5,7),true,(67251/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(67251/200000)⟩, ⟨areaIndex (1,3,8),true,(8091/25000)⟩, ⟨areaIndex (1,3,4),true,(288409/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(269323/500000)⟩, ⟨areaIndex (0,3,8),true,(31449/100000)⟩, ⟨areaIndex (2,4,5),true,(13951/20000)⟩,
   ⟨areaIndex (3,5,8),true,(164413/1000000)⟩, ⟨areaIndex (2,4,8),false,(293089/500000)⟩, ⟨areaIndex (2,3,8),false,(983/1600)⟩,
   ⟨areaIndex (0,5,8),true,(7229/50000)⟩, ⟨areaIndex (3,7,9),true,(128007/1000000)⟩, ⟨areaIndex (0,1,8),true,(101351/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 33,[14, 40, 400],⟨areaIndex (1,5,9),true,(55769/125000)⟩⟩, .regular ⟨.polynomial 35,[43, 11, 402],⟨areaIndex (3,5,9),true,(377577/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[411, 12, 401],⟨areaIndex (3,8,9),true,(314007/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 41, 404],⟨areaIndex (4,5,9),true,(394297/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[453, 9, 25, 36, 401],⟨areaIndex (1,2,5),true,(60937/250000)⟩⟩, .regular ⟨.polynomial 38,[37, 426, 436, 54, 29],⟨areaIndex (1,2,3),true,(30591/200000)⟩⟩,
   .regular ⟨.polynomial 3,[55, 33, 427, 11, 361],⟨areaIndex (2,4,9),true,(126377/1000000)⟩⟩, .regular ⟨.polynomial 39,[449, 4, 11, 428, 15],⟨areaIndex (0,3,9),true,(246799/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 421, 10, 429, 27],⟨areaIndex (1,3,9),true,(1357/10000)⟩⟩, .regular ⟨.polynomial 49,[14, 422, 2, 424, 31],⟨areaIndex (2,3,4),true,(126413/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[31, 410, 13, 427, 33],⟨areaIndex (0,5,8),true,(4521/31250)⟩⟩, .regular ⟨.polynomial 40,[6, 17, 440, 428, 366],⟨areaIndex (1,5,8),true,(7209/62500)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(7209/62500)⟩, ⟨areaIndex (0,5,8),true,(4521/31250)⟩, ⟨areaIndex (2,3,4),true,(126413/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(1357/10000)⟩, ⟨areaIndex (0,3,9),true,(246799/1000000)⟩, ⟨areaIndex (2,4,9),true,(126377/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(30591/200000)⟩, ⟨areaIndex (1,2,5),true,(60937/250000)⟩, ⟨areaIndex (4,5,9),true,(394297/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(314007/1000000)⟩, ⟨areaIndex (3,5,9),true,(377577/1000000)⟩, ⟨areaIndex (1,5,9),true,(55769/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 9,[434, 412, 429, 10, 35],⟨areaIndex (3,5,8),true,(164431/1000000)⟩⟩, .regular ⟨.polynomial 10,[18, 413, 430, 9, 36],⟨areaIndex (4,5,8),true,(167541/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[431, 6, 414, 456, 41, 18, 409],⟨areaIndex (2,8,9),true,(20799/100000)⟩⟩, .regular ⟨.polynomial 12,[43, 450, 417, 456, 432, 54, 408],⟨areaIndex (2,7,8),true,(64511/500000)⟩⟩,
   .regular ⟨.polynomial 56,[14, 53, 43, 34, 437, 16, 371],⟨areaIndex (1,7,9),true,(15603/100000)⟩⟩, .regular ⟨.polynomial 14,[419, 7, 426, 22, 4, 436, 24],⟨areaIndex (3,5,7),true,(156813/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[22, 45, 15, 39, 10, 435, 373],⟨areaIndex (0,8,9),true,(301791/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 46, 16, 14, 10, 436, 374],⟨areaIndex (1,8,9),true,(59709/250000)⟩⟩,
   .regular ⟨.polynomial 42,[468, 33, 458, 446, 466, 434, 409],⟨areaIndex (0,4,7),true,(53603/500000)⟩⟩, .regular ⟨.polynomial 50,[19, 440, 48, 435, 442, 34, 376],⟨areaIndex (4,7,9),true,(3991/40000)⟩⟩,
   .regular ⟨.polynomial 43,[54, 423, 441, 21, 448, 49, 44],⟨areaIndex (1,2,7),true,(92913/500000)⟩⟩, .regular ⟨.polynomial 44,[13, 425, 438, 7, 28, 432, 378],⟨areaIndex (4,7,8),true,(19543/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(19543/200000)⟩, ⟨areaIndex (1,2,7),true,(92913/500000)⟩, ⟨areaIndex (4,7,9),true,(3991/40000)⟩,
   ⟨areaIndex (0,4,7),true,(53603/500000)⟩, ⟨areaIndex (1,8,9),true,(59709/250000)⟩, ⟨areaIndex (0,8,9),true,(301791/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(156813/1000000)⟩, ⟨areaIndex (1,7,9),true,(15603/100000)⟩, ⟨areaIndex (2,7,8),true,(64511/500000)⟩,
   ⟨areaIndex (2,8,9),true,(20799/100000)⟩, ⟨areaIndex (4,5,8),true,(167541/1000000)⟩, ⟨areaIndex (3,5,8),true,(164431/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 45,[459, 13, 10],⟨areaIndex (0,4,5),true,(405213/1000000)⟩⟩, .regular ⟨.polynomial 16,[14, 40, 427],⟨areaIndex (0,5,7),true,(183081/500000)⟩⟩,
   .regular ⟨.polynomial 52,[15, 7, 426],⟨areaIndex (0,5,9),true,(539463/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 453, 446],⟨areaIndex (1,2,4),true,(185913/500000)⟩⟩,
   .regular ⟨.polynomial 57,[454, 11, 6],⟨areaIndex (1,4,9),true,(69761/200000)⟩⟩, .regular ⟨.polynomial 46,[17, 45, 431],⟨areaIndex (1,5,7),true,(13463/40000)⟩⟩,
   .regular ⟨.polynomial 19,[47, 14, 439],⟨areaIndex (2,3,8),true,(72937/200000)⟩⟩, .regular ⟨.polynomial 21,[448, 15, 433],⟨areaIndex (2,5,7),true,(157511/500000)⟩⟩,
   .regular ⟨.polynomial 22,[449, 17, 432],⟨areaIndex (2,5,9),true,(39399/100000)⟩⟩, .regular ⟨.polynomial 24,[46, 11, 434],⟨areaIndex (4,5,9),true,(39443/100000)⟩⟩,
   .regular ⟨.polynomial 25,[39],⟨areaIndex (2,4,9),false,(6049/20000)⟩⟩, .regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(60557/100000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(60557/100000)⟩, ⟨areaIndex (2,4,9),false,(6049/20000)⟩, ⟨areaIndex (4,5,9),true,(39443/100000)⟩,
   ⟨areaIndex (2,5,9),true,(39399/100000)⟩, ⟨areaIndex (2,5,7),true,(157511/500000)⟩, ⟨areaIndex (2,3,8),true,(72937/200000)⟩,
   ⟨areaIndex (1,5,7),true,(13463/40000)⟩, ⟨areaIndex (1,4,9),true,(69761/200000)⟩, ⟨areaIndex (1,2,4),true,(185913/500000)⟩,
   ⟨areaIndex (0,5,9),true,(539463/1000000)⟩, ⟨areaIndex (0,5,7),true,(183081/500000)⟩, ⟨areaIndex (0,4,5),true,(405213/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(60601/100000)⟩⟩, .regular ⟨.polynomial 47,[12],⟨areaIndex (0,2,5),true,(405213/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[28],⟨areaIndex (2,4,5),false,(873587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,1,3, false⟩,[434, 21, 13, 476, 487, 468],⟨areaIndex (1,3,7),true,(51227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[435, 22, 14, 477, 482, 462],⟨areaIndex (2,3,7),true,(14277/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[434, 27, 30, 476, 53, 467, 11],⟨areaIndex (1,7,8),true,(64151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[432, 456, 468, 2, 53, 46, 477],⟨areaIndex (0,7,8),true,(128491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[398, 30, 460, 12, 38, 472],⟨areaIndex (1,5,8),true,(115349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[52, 453, 28, 3, 49, 459, 30],⟨areaIndex (4,5,7),true,(100917/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[52, 21, 29, 464, 466, 458, 42],⟨areaIndex (3,7,9),true,(128063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[10, 446, 31, 463, 8, 19],⟨areaIndex (0,5,8),true,(145077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[11, 447, 32, 464, 402, 468],⟨areaIndex (2,3,8),false,(307067/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(307067/500000)⟩, ⟨areaIndex (0,5,8),true,(145077/1000000)⟩, ⟨areaIndex (3,7,9),true,(128063/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(100917/500000)⟩, ⟨areaIndex (1,5,8),true,(115349/1000000)⟩, ⟨areaIndex (0,7,8),true,(128491/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(64151/500000)⟩, ⟨areaIndex (2,3,7),true,(14277/100000)⟩, ⟨areaIndex (1,3,7),true,(51227/500000)⟩,
   ⟨areaIndex (2,4,5),false,(873587/1000000)⟩, ⟨areaIndex (0,2,5),true,(405213/1000000)⟩, ⟨areaIndex (4,5,9),false,(60601/100000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[12, 448, 33, 465, 9, 41],⟨areaIndex (2,4,8),false,(292929/500000)⟩⟩, .regular ⟨.polynomial 48,[25, 451],⟨areaIndex (2,4,5),true,(139513/200000)⟩⟩,
   .regular ⟨.polynomial 29,[487, 7, 459],⟨areaIndex (0,3,8),true,(314491/1000000)⟩⟩, .regular ⟨.polynomial 53,[4, 32, 451],⟨areaIndex (0,5,9),true,(134967/250000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 10, 461],⟨areaIndex (1,3,8),true,(80939/250000)⟩⟩, .regular ⟨.polynomial 33,[9, 33, 453],⟨areaIndex (1,5,9),true,(89437/200000)⟩⟩,
   .regular ⟨.polynomial 35,[36, 8, 455],⟨areaIndex (3,5,9),true,(94469/250000)⟩⟩, .regular ⟨.polynomial 36,[464, 9, 454],⟨areaIndex (3,8,9),true,(314063/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 34, 457],⟨areaIndex (4,5,9),true,(394609/1000000)⟩⟩, .regular ⟨.polynomial 1,[506, 7, 19, 29, 454],⟨areaIndex (1,2,5),true,(15281/62500)⟩⟩,
   .regular ⟨.polynomial 3,[48, 25, 479, 8, 413],⟨areaIndex (2,4,9),true,(126437/1000000)⟩⟩, .regular ⟨.polynomial 39,[501, 3, 8, 480, 11],⟨areaIndex (0,3,9),true,(61733/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(61733/250000)⟩, ⟨areaIndex (2,4,9),true,(126437/1000000)⟩, ⟨areaIndex (1,2,5),true,(15281/62500)⟩,
   ⟨areaIndex (4,5,9),true,(394609/1000000)⟩, ⟨areaIndex (3,8,9),true,(314063/1000000)⟩, ⟨areaIndex (3,5,9),true,(94469/250000)⟩,
   ⟨areaIndex (1,5,9),true,(89437/200000)⟩, ⟨areaIndex (1,3,8),true,(80939/250000)⟩, ⟨areaIndex (0,5,9),true,(134967/250000)⟩,
   ⟨areaIndex (0,3,8),true,(314491/1000000)⟩, ⟨areaIndex (2,4,5),true,(139513/200000)⟩, ⟨areaIndex (2,4,8),false,(292929/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 49,[10, 473, 1, 475, 23],⟨areaIndex (2,3,4),true,(126453/1000000)⟩⟩, .regular ⟨.polynomial 55,[23, 461, 9, 478, 25],⟨areaIndex (0,5,8),true,(7257/50000)⟩⟩,
   .regular ⟨.polynomial 9,[484, 462, 479, 7, 26],⟨areaIndex (3,5,8),true,(41153/250000)⟩⟩, .regular ⟨.polynomial 10,[13, 463, 480, 6, 27],⟨areaIndex (4,5,8),true,(167729/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[495, 477, 35, 485, 29],⟨areaIndex (1,3,9),true,(2717/20000)⟩⟩, .regular ⟨.polynomial 41,[482, 5, 465, 507, 32, 14, 460],⟨areaIndex (2,8,9),true,(104027/500000)⟩⟩,
   .regular ⟨.polynomial 12,[34, 501, 468, 507, 483, 45, 459],⟨areaIndex (2,7,8),true,(16129/125000)⟩⟩, .regular ⟨.polynomial 14,[469, 6, 476, 17, 4, 486, 18],⟨areaIndex (3,5,7),true,(19617/125000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 35, 12, 30, 8, 485, 423],⟨areaIndex (0,8,9),true,(302241/1000000)⟩⟩, .regular ⟨.polynomial 15,[16, 36, 13, 11, 4, 486, 424],⟨areaIndex (1,8,9),true,(9569/40000)⟩⟩,
   .regular ⟨.polynomial 42,[518, 25, 508, 496, 516, 484, 459],⟨areaIndex (0,4,7),true,(26809/250000)⟩⟩, .regular ⟨.polynomial 50,[16, 490, 38, 485, 492, 26, 426],⟨areaIndex (4,7,9),true,(99839/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(99839/1000000)⟩, ⟨areaIndex (0,4,7),true,(26809/250000)⟩, ⟨areaIndex (1,8,9),true,(9569/40000)⟩,
   ⟨areaIndex (0,8,9),true,(302241/1000000)⟩, ⟨areaIndex (3,5,7),true,(19617/125000)⟩, ⟨areaIndex (2,7,8),true,(16129/125000)⟩,
   ⟨areaIndex (2,8,9),true,(104027/500000)⟩, ⟨areaIndex (1,3,9),true,(2717/20000)⟩, ⟨areaIndex (4,5,8),true,(167729/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(41153/250000)⟩, ⟨areaIndex (0,5,8),true,(7257/50000)⟩, ⟨areaIndex (2,3,4),true,(126453/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 43,[44, 473, 491, 18, 498, 39, 35],⟨areaIndex (1,2,7),true,(3723/20000)⟩⟩, .regular ⟨.polynomial 44,[12, 475, 488, 6, 23, 482, 428],⟨areaIndex (4,7,8),true,(97721/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[509, 12, 10],⟨areaIndex (0,4,5),true,(405869/1000000)⟩⟩, .regular ⟨.polynomial 16,[13, 32, 477],⟨areaIndex (0,5,7),true,(366631/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[14, 7, 476],⟨areaIndex (0,5,9),true,(540381/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 503, 496],⟨areaIndex (1,2,4),true,(7443/20000)⟩⟩,
   .regular ⟨.polynomial 19,[37, 11, 487],⟨areaIndex (2,3,8),true,(182401/500000)⟩⟩, .regular ⟨.polynomial 20,[498, 12, 5],⟨areaIndex (2,4,8),true,(319753/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[497, 13, 482],⟨areaIndex (2,5,7),true,(39379/125000)⟩⟩, .regular ⟨.polynomial 22,[498, 15, 481],⟨areaIndex (2,5,9),true,(197027/500000)⟩⟩,
   .regular ⟨.polynomial 24,[37, 10, 483],⟨areaIndex (4,5,9),true,(394673/1000000)⟩⟩, .regular ⟨.polynomial 25,[33],⟨areaIndex (2,4,9),false,(60487/200000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(60487/200000)⟩, ⟨areaIndex (4,5,9),true,(394673/1000000)⟩, ⟨areaIndex (2,5,9),true,(197027/500000)⟩,
   ⟨areaIndex (2,5,7),true,(39379/125000)⟩, ⟨areaIndex (2,4,8),true,(319753/1000000)⟩, ⟨areaIndex (2,3,8),true,(182401/500000)⟩,
   ⟨areaIndex (1,2,4),true,(7443/20000)⟩, ⟨areaIndex (0,5,9),true,(540381/1000000)⟩, ⟨areaIndex (0,5,7),true,(366631/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(405869/1000000)⟩, ⟨areaIndex (4,7,8),true,(97721/1000000)⟩, ⟨areaIndex (1,2,7),true,(3723/20000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(605327/1000000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (4,5,9),false,(302973/500000)⟩⟩,
   .regular ⟨.polynomial 47,[11],⟨areaIndex (0,2,5),true,(405869/1000000)⟩⟩, .regular ⟨.polynomial 28,[26],⟨areaIndex (2,4,5),false,(873547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[483, 20, 12, 525, 530, 510],⟨areaIndex (2,3,7),true,(5713/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,2,5, false⟩,[481, 489, 20, 27, 2, 4],⟨areaIndex (2,5,8),false,(18163/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[445, 27, 507, 11, 32, 519],⟨areaIndex (1,5,8),true,(115533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[43, 500, 24, 2, 41, 506, 27],⟨areaIndex (4,5,7),true,(20193/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[4, 28, 509, 12, 533, 5],⟨areaIndex (0,2,8),true,(109111/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[44, 19, 26, 512, 514, 506, 37],⟨areaIndex (3,7,9),true,(128091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[9, 494, 28, 511, 536, 489, 34],⟨areaIndex (0,3,8),false,(511881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[10, 495, 29, 512, 8, 18],⟨areaIndex (0,5,8),true,(72689/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(72689/500000)⟩, ⟨areaIndex (0,3,8),false,(511881/1000000)⟩, ⟨areaIndex (3,7,9),true,(128091/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(109111/500000)⟩, ⟨areaIndex (4,5,7),true,(20193/100000)⟩, ⟨areaIndex (1,5,8),true,(115533/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(18163/62500)⟩, ⟨areaIndex (2,3,7),true,(5713/40000)⟩, ⟨areaIndex (2,4,5),false,(873547/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(405869/1000000)⟩, ⟨areaIndex (4,5,9),false,(302973/500000)⟩, ⟨areaIndex (2,5,9),false,(605327/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[11, 496, 30, 513, 451, 517],⟨areaIndex (2,3,8),false,(614017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[12, 497, 31, 514, 9, 38],⟨areaIndex (2,4,8),false,(292853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[13, 498, 32, 515, 13],⟨areaIndex (2,8,9),false,(419327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,9, false⟩,[14, 499, 33, 516, 15, 13],⟨areaIndex (4,8,9),false,(466221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,9, true⟩,[0, 499, 28, 26, 16, 1],⟨areaIndex (2,7,9),false,(154059/500000)⟩⟩, .regular ⟨.polynomial 48,[27, 503],⟨areaIndex (2,4,5),true,(697571/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 539, 511],⟨areaIndex (0,7,8),false,(325881/1000000)⟩⟩, .regular ⟨.polynomial 53,[7, 34, 503],⟨areaIndex (0,5,9),true,(540619/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[13, 34, 504],⟨areaIndex (1,5,9),true,(223879/500000)⟩⟩, .regular ⟨.polynomial 35,[37, 11, 506],⟨areaIndex (3,5,9),true,(378027/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[515, 12, 505],⟨areaIndex (3,8,9),true,(314091/1000000)⟩⟩, .regular ⟨.polynomial 37,[15, 35, 508],⟨areaIndex (4,5,9),true,(394769/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(394769/1000000)⟩, ⟨areaIndex (3,8,9),true,(314091/1000000)⟩, ⟨areaIndex (3,5,9),true,(378027/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(223879/500000)⟩, ⟨areaIndex (0,5,9),true,(540619/1000000)⟩, ⟨areaIndex (0,7,8),false,(325881/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(697571/1000000)⟩, ⟨areaIndex (2,7,9),false,(154059/500000)⟩, ⟨areaIndex (4,8,9),false,(466221/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(419327/1000000)⟩, ⟨areaIndex (2,4,8),false,(292853/500000)⟩, ⟨areaIndex (2,3,8),false,(614017/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 3,[47, 26, 529, 6, 463],⟨areaIndex (2,4,9),true,(1976/15625)⟩⟩, .regular ⟨.polynomial 39,[551, 2, 58, 530, 12],⟨areaIndex (0,3,9),true,(61749/250000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 523, 1, 525, 24],⟨areaIndex (2,3,4),true,(15809/125000)⟩⟩, .regular ⟨.polynomial 55,[24, 511, 7, 528, 26],⟨areaIndex (0,5,8),true,(72707/500000)⟩⟩,
   .regular ⟨.polynomial 59,[467, 26, 30, 527, 10],⟨areaIndex (3,5,9),false,(183833/250000)⟩⟩, .regular ⟨.polynomial 9,[535, 513, 530, 7, 28],⟨areaIndex (3,5,8),true,(164701/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 514, 531, 6, 29],⟨areaIndex (4,5,8),true,(83911/500000)⟩⟩, .regular ⟨.polynomial 41,[532, 5, 515, 557, 33, 64, 510],⟨areaIndex (2,8,9),true,(52021/250000)⟩⟩,
   .regular ⟨.polynomial 12,[35, 551, 518, 557, 533, 45, 509],⟨areaIndex (2,7,8),true,(32259/250000)⟩⟩, .regular ⟨.polynomial 14,[519, 6, 526, 15, 3, 536, 19],⟨areaIndex (3,5,7),true,(31399/200000)⟩⟩,
   .regular ⟨.polynomial 51,[67, 36, 11, 31, 8, 535, 473],⟨areaIndex (0,8,9),true,(30251/100000)⟩⟩, .regular ⟨.polynomial 42,[567, 27, 557, 545, 565, 533, 508],⟨areaIndex (0,4,7),true,(26813/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(26813/250000)⟩, ⟨areaIndex (0,8,9),true,(30251/100000)⟩, ⟨areaIndex (3,5,7),true,(31399/200000)⟩,
   ⟨areaIndex (2,7,8),true,(32259/250000)⟩, ⟨areaIndex (2,8,9),true,(52021/250000)⟩, ⟨areaIndex (4,5,8),true,(83911/500000)⟩,
   ⟨areaIndex (3,5,8),true,(164701/1000000)⟩, ⟨areaIndex (3,5,9),false,(183833/250000)⟩, ⟨areaIndex (0,5,8),true,(72707/500000)⟩,
   ⟨areaIndex (2,3,4),true,(15809/125000)⟩, ⟨areaIndex (0,3,9),true,(61749/250000)⟩, ⟨areaIndex (2,4,9),true,(1976/15625)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 50,[14, 539, 38, 534, 541, 28, 475],⟨areaIndex (4,7,9),true,(99871/1000000)⟩⟩, .regular ⟨.polynomial 43,[43, 522, 540, 16, 547, 39, 35],⟨areaIndex (1,2,7),true,(186317/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 524, 537, 5, 20, 531, 477],⟨areaIndex (4,7,8),true,(24431/250000)⟩⟩, .regular ⟨.polynomial 60,[560, 3, 537],⟨areaIndex (0,3,4),true,(73313/250000)⟩⟩,
   .regular ⟨.polynomial 61,[519, 561, 6],⟨areaIndex (0,5,7),false,(315071/500000)⟩⟩, .regular ⟨.polynomial 45,[560, 13, 10],⟨areaIndex (0,4,5),true,(101559/250000)⟩⟩,
   .regular ⟨.polynomial 16,[14, 83, 528],⟨areaIndex (0,5,7),true,(73381/200000)⟩⟩, .regular ⟨.polynomial 52,[15, 8, 527],⟨areaIndex (0,5,9),true,(135231/250000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 554, 547],⟨areaIndex (1,2,4),true,(372317/1000000)⟩⟩, .regular ⟨.polynomial 19,[40, 12, 538],⟨areaIndex (2,3,8),true,(364861/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[549, 13, 7],⟨areaIndex (2,4,8),true,(3997/12500)⟩⟩, .regular ⟨.polynomial 21,[548, 14, 533],⟨areaIndex (2,5,7),true,(78759/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(78759/250000)⟩, ⟨areaIndex (2,4,8),true,(3997/12500)⟩, ⟨areaIndex (2,3,8),true,(364861/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(372317/1000000)⟩, ⟨areaIndex (0,5,9),true,(135231/250000)⟩, ⟨areaIndex (0,5,7),true,(73381/200000)⟩,
   ⟨areaIndex (0,4,5),true,(101559/250000)⟩, ⟨areaIndex (0,5,7),false,(315071/500000)⟩, ⟨areaIndex (0,3,4),true,(73313/250000)⟩,
   ⟨areaIndex (4,7,8),true,(24431/250000)⟩, ⟨areaIndex (1,2,7),true,(186317/1000000)⟩, ⟨areaIndex (4,7,9),true,(99871/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 22,[549, 16, 532],⟨areaIndex (2,5,9),true,(98521/250000)⟩⟩, .regular ⟨.polynomial 23,[15, 39, 534],⟨areaIndex (3,5,9),true,(189043/500000)⟩⟩,
   .regular ⟨.polynomial 24,[42, 13, 535],⟨areaIndex (4,5,9),true,(394801/1000000)⟩⟩, .regular ⟨.polynomial 24,[43, 49, 14],⟨areaIndex (5,7,9),false,(60829/200000)⟩⟩,
   .regular ⟨.polynomial 26,[1],⟨areaIndex (2,5,9),false,(605199/1000000)⟩⟩, .regular ⟨.polynomial 47,[11],⟨areaIndex (0,2,5),true,(101559/250000)⟩⟩,
   .regular ⟨.polynomial 28,[27],⟨areaIndex (2,4,5),false,(109191/125000)⟩⟩, .regular ⟨.polynomial 28,[37],⟨areaIndex (2,3,4),false,(302429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[535, 22, 13, 577, 582, 562],⟨areaIndex (2,3,7),true,(142851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,5, false⟩,[46, 550, 98, 578, 3, 496, 51],⟨areaIndex (2,5,7),false,(27821/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,2,8, false⟩,[47, 551, 99, 579, 49, 45],⟨areaIndex (2,7,8),false,(175629/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[18, 545, 100, 31, 19, 558, 557],⟨areaIndex (3,4,8),true,(61277/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(61277/500000)⟩, ⟨areaIndex (2,7,8),false,(175629/500000)⟩, ⟨areaIndex (2,5,7),false,(27821/50000)⟩,
   ⟨areaIndex (2,3,7),true,(142851/1000000)⟩, ⟨areaIndex (2,3,4),false,(302429/1000000)⟩, ⟨areaIndex (2,4,5),false,(109191/125000)⟩,
   ⟨areaIndex (0,2,5),true,(101559/250000)⟩, ⟨areaIndex (2,5,9),false,(605199/1000000)⟩, ⟨areaIndex (5,7,9),false,(60829/200000)⟩,
   ⟨areaIndex (4,5,9),true,(394801/1000000)⟩, ⟨areaIndex (3,5,9),true,(189043/500000)⟩, ⟨areaIndex (2,5,9),true,(98521/250000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,2,5, false⟩,[536, 544, 25, 32, 6, 7],⟨areaIndex (2,5,8),false,(145157/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[48, 554, 28, 4, 43, 560, 30],⟨areaIndex (4,5,7),true,(25247/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[48, 23, 29, 565, 567, 559, 39],⟨areaIndex (3,7,9),true,(25621/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,7,9, false⟩,[5, 549, 30, 564, 46, 11],⟨areaIndex (7,8,9),false,(127849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,3, true⟩,[11, 548, 32, 565, 590, 543, 38],⟨areaIndex (0,3,8),false,(511793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[12, 549, 33, 566, 11, 21],⟨areaIndex (0,5,8),true,(36387/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[13, 550, 34, 567, 505, 571],⟨areaIndex (2,3,8),false,(122791/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[14, 551, 35, 568, 12, 42],⟨areaIndex (2,4,8),false,(146407/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[15, 552, 36, 569, 15],⟨areaIndex (2,8,9),false,(419199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[16, 553, 37, 570, 575, 19],⟨areaIndex (3,5,8),true,(32949/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,9, false⟩,[17, 554, 38, 571, 540, 41],⟨areaIndex (3,8,9),false,(551153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[18, 555, 39, 572, 53, 20],⟨areaIndex (4,5,8),true,(167863/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(167863/1000000)⟩, ⟨areaIndex (3,8,9),false,(551153/1000000)⟩, ⟨areaIndex (3,5,8),true,(32949/200000)⟩,
   ⟨areaIndex (2,8,9),false,(419199/1000000)⟩, ⟨areaIndex (2,4,8),false,(146407/250000)⟩, ⟨areaIndex (2,3,8),false,(122791/200000)⟩,
   ⟨areaIndex (0,5,8),true,(36387/250000)⟩, ⟨areaIndex (0,3,8),false,(511793/1000000)⟩, ⟨areaIndex (7,8,9),false,(127849/500000)⟩,
   ⟨areaIndex (3,7,9),true,(25621/200000)⟩, ⟨areaIndex (4,5,7),true,(25247/125000)⟩, ⟨areaIndex (2,5,8),false,(145157/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,2,3, true⟩,[1, 555, 9, 565, 5, 577],⟨areaIndex (2,3,7),false,(391069/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(391069/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(3897362323/10000000000)⟩, ⟨areaIndex (0,2,3),false,(835827777/1000000000)⟩,
   ⟨areaIndex (0,2,4),true,(6543/10000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(314491/1000000)⟩, ⟨areaIndex (0,3,8),false,(511793/1000000)⟩, ⟨areaIndex (0,3,9),true,(61749/250000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,5,7),true,(73381/200000)⟩, ⟨areaIndex (0,5,8),true,(36387/250000)⟩,
   ⟨areaIndex (0,5,9),true,(135231/250000)⟩, ⟨areaIndex (0,7,8),true,(128491/1000000)⟩, ⟨areaIndex (0,7,8),false,(325881/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(372317/1000000)⟩, ⟨areaIndex (2,3,4),true,(15809/125000)⟩, ⟨areaIndex (2,3,4),false,(302429/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),false,(391069/1000000)⟩, ⟨areaIndex (2,3,8),true,(364861/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(122791/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(2721132609/10000000000)⟩,
   ⟨areaIndex (2,4,5),true,(697571/1000000)⟩, ⟨areaIndex (2,4,5),false,(109191/125000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(3997/12500)⟩, ⟨areaIndex (2,4,8),false,(146407/250000)⟩, ⟨areaIndex (2,5,7),true,(78759/250000)⟩,
   ⟨areaIndex (2,5,7),false,(27821/50000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),false,(145157/500000)⟩,
   ⟨areaIndex (2,5,9),true,(98521/250000)⟩, ⟨areaIndex (2,5,9),false,(605199/1000000)⟩, ⟨areaIndex (2,7,8),true,(32259/250000)⟩,
   ⟨areaIndex (2,7,8),false,(175629/500000)⟩, ⟨areaIndex (2,8,9),true,(52021/250000)⟩, ⟨areaIndex (2,8,9),false,(419199/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(61277/500000)⟩, ⟨areaIndex (3,5,8),true,(32949/200000)⟩, ⟨areaIndex (3,5,9),true,(189043/500000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(314091/1000000)⟩, ⟨areaIndex (4,5,7),true,(25247/125000)⟩,
   ⟨areaIndex (4,5,8),true,(167863/1000000)⟩, ⟨areaIndex (4,7,9),true,(99871/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),false,(127849/500000)⟩]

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
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hsub : exported.all (state45.contains) = true := by decide +kernel
  intro e he
  exact hb46 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RpmppmmpStage0
