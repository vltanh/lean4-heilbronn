module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpppppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpppppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(135693/200000)), ((21139/200000),(49111/100000)), ((87767/125000),(881577/1000000)), ((778707/1000000),(907/1000)), ((87767/125000),(881577/1000000)), ((778707/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((408381/1000000),(788577/1000000)), ((69621/200000),(161653/250000)), ((184663/1000000),(261633/500000)), ((272607/500000),(889451/1000000)), ((168807/200000),(1)), ((119863/1000000),(9111/40000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(200528679247/250000000000)⟩, ⟨areaIndex (4,5,7),false,(114939127683/200000000000)⟩, ⟨areaIndex (3,5,9),false,(160328349/200000000)⟩,
   ⟨areaIndex (3,4,9),false,(15560282523/62500000000)⟩, ⟨areaIndex (3,4,5),false,(221293/1000000)⟩, ⟨areaIndex (2,5,9),false,(2288965137/5000000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(29307471921/125000000000)⟩, ⟨areaIndex (2,3,5),false,(116837669/125000000)⟩,
   ⟨areaIndex (2,3,4),false,(37233/125000)⟩, ⟨areaIndex (1,5,9),false,(7347037429/8000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,8),false,(733947542179/1000000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(429852218213/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(87767/125000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(778707/1000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(66738217181/200000000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(570147781787/1000000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(778707/1000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(82163711691/500000000000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(24012760061/200000000000)⟩,
   ⟨areaIndex (0,2,4),true,(87767/125000)⟩, ⟨areaIndex (0,2,3),true,(18201909087/31250000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (200528679247/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (114939127683/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (160328349/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (15560282523/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (2288965137/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (29307471921/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (116837669/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (37233/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (7347037429/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (733947542179/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (429852218213/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (87767/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (66738217181/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (570147781787/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (82163711691/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (24012760061/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (87767/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (18201909087/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,5,9) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 5 7 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 7 0 1 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 7 2 3 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 9 0 2 4 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 5 9 0 3 4 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 5 9 1 2 4 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 9 0 2 4 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 8 9 2 3 5 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (1,2,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (3,7,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (4,7,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,4,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (3,5,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (3,5,9) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (4,5,7) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 2 3 5 7 8 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 5 0 3 4 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 5 8 1 3 4 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 7 8 2 3 5 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,3,5,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,4,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,3,4,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,3,5,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,3,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (3,5,7,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (4,5,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (1,3,4) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (1,5,7,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (4,5,7,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (1,3,7,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 29, 20],⟨areaIndex (3,8,9),false,(307821/500000)⟩⟩, .regular ⟨.polynomial 1,[47, 44, 46, 45, 16],⟨areaIndex (1,5,7),true,(291829/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[51, 41, 50, 42, 7],⟨areaIndex (1,2,3),true,(23947/125000)⟩⟩, .regular ⟨.polynomial 3,[61, 31, 58, 42, 11],⟨areaIndex (0,3,9),true,(460227/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 34, 49, 44, 18],⟨areaIndex (2,3,7),true,(63559/500000)⟩⟩, .regular ⟨.polynomial 5,[2, 33, 51, 44, 13],⟨areaIndex (1,3,9),true,(5493/25000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 34, 0, 36, 20],⟨areaIndex (3,7,9),true,(127093/1000000)⟩⟩, .regular ⟨.polynomial 7,[66, 45, 60, 56, 18],⟨areaIndex (0,2,5),true,(31519/250000)⟩⟩,
   .regular ⟨.polynomial 8,[67, 32, 61, 50, 19],⟨areaIndex (0,5,9),true,(178817/1000000)⟩⟩, .regular ⟨.polynomial 9,[34, 30, 33, 31, 10],⟨areaIndex (5,8,9),true,(31839/250000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 38, 52, 49, 22],⟨areaIndex (2,5,9),true,(135771/1000000)⟩⟩, .regular ⟨.polynomial 11,[50, 35, 0, 42, 13],⟨areaIndex (2,4,9),true,(96263/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(96263/1000000)⟩, ⟨areaIndex (2,5,9),true,(135771/1000000)⟩, ⟨areaIndex (5,8,9),true,(31839/250000)⟩,
   ⟨areaIndex (0,5,9),true,(178817/1000000)⟩, ⟨areaIndex (0,2,5),true,(31519/250000)⟩, ⟨areaIndex (3,7,9),true,(127093/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(5493/25000)⟩, ⟨areaIndex (2,3,7),true,(63559/500000)⟩, ⟨areaIndex (0,3,9),true,(460227/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(23947/125000)⟩, ⟨areaIndex (1,5,7),true,(291829/1000000)⟩, ⟨areaIndex (3,8,9),false,(307821/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34, 6, 31, 58, 2, 57, 25],⟨areaIndex (5,7,9),true,(2853/20000)⟩⟩, .regular ⟨.polynomial 13,[73, 39, 68, 56, 72, 46, 27],⟨areaIndex (0,4,7),true,(113553/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[42, 51, 3, 47, 53, 40, 22],⟨areaIndex (4,7,9),true,(110319/1000000)⟩⟩, .regular ⟨.polynomial 15,[72, 2, 52, 6, 1, 4, 15],⟨areaIndex (0,2,7),true,(82411/500000)⟩⟩,
   .regular ⟨.polynomial 16,[72, 3, 49, 7, 70, 40, 18],⟨areaIndex (0,4,7),true,(61311/500000)⟩⟩, .regular ⟨.polynomial 17,[67, 4, 54, 59, 60, 6, 17],⟨areaIndex (1,2,7),true,(104049/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[75, 5, 71, 54, 10, 3, 24],⟨areaIndex (0,7,9),true,(158823/1000000)⟩⟩, .regular ⟨.polynomial 19,[59, 38, 49, 54, 14, 9, 18],⟨areaIndex (2,5,7),true,(7443/40000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 63, 57],⟨areaIndex (1,2,4),true,(290049/1000000)⟩⟩, .regular ⟨.polynomial 21,[23, 14, 8],⟨areaIndex (3,5,7),false,(531899/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[49, 15, 41],⟨areaIndex (3,8,9),true,(313093/1000000)⟩⟩, .regular ⟨.polynomial 23,[46, 8, 42],⟨areaIndex (4,8,9),true,(296319/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(296319/1000000)⟩, ⟨areaIndex (3,8,9),true,(313093/1000000)⟩, ⟨areaIndex (3,5,7),false,(531899/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(290049/1000000)⟩, ⟨areaIndex (2,5,7),true,(7443/40000)⟩, ⟨areaIndex (0,7,9),true,(158823/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(104049/1000000)⟩, ⟨areaIndex (0,4,7),true,(61311/500000)⟩, ⟨areaIndex (0,2,7),true,(82411/500000)⟩,
   ⟨areaIndex (4,7,9),true,(110319/1000000)⟩, ⟨areaIndex (0,4,7),true,(113553/1000000)⟩, ⟨areaIndex (5,7,9),true,(2853/20000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[21],⟨areaIndex (1,2,5),true,(23947/125000)⟩⟩, .regular ⟨.polynomial 25,[78],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 26,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[45, 64, 10, 11, 23, 66, 58],⟨areaIndex (3,7,9),true,(131739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[45, 0, 9, 82, 80, 60, 4],⟨areaIndex (4,7,8),true,(58511/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[45, 54, 80, 81, 83, 62, 59],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[44, 60, 28, 75, 78, 69, 19],⟨areaIndex (2,7,9),true,(97017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[4, 61, 11, 26, 40, 35],⟨areaIndex (3,4,7),false,(9041/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[38, 58, 12, 69, 71, 63, 60],⟨areaIndex (3,7,9),true,(156401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[11, 55, 3, 62, 79, 31],⟨areaIndex (1,5,8),true,(93589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[12, 56, 4, 63, 74, 14],⟨areaIndex (2,5,8),true,(168687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[13, 57, 5, 64, 39, 3],⟨areaIndex (3,4,8),false,(4637/25000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(4637/25000)⟩, ⟨areaIndex (2,5,8),true,(168687/1000000)⟩, ⟨areaIndex (1,5,8),true,(93589/500000)⟩,
   ⟨areaIndex (3,7,9),true,(156401/1000000)⟩, ⟨areaIndex (3,4,7),false,(9041/40000)⟩, ⟨areaIndex (2,7,9),true,(97017/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(115293/1000000)⟩, ⟨areaIndex (4,7,8),true,(58511/500000)⟩, ⟨areaIndex (3,7,9),true,(131739/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(23947/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[14, 58, 6, 65, 64, 23],⟨areaIndex (5,8,9),true,(36571/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[39, 24, 4, 67, 41, 37],⟨areaIndex (4,5,7),false,(271133/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[40, 1, 15, 67, 11, 77],⟨areaIndex (2,3,8),false,(625479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[41, 2, 16, 68, 80, 45, 27],⟨areaIndex (2,4,8),false,(73207/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[42, 3, 17, 69, 42],⟨areaIndex (3,8,9),false,(281179/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[43, 4, 18, 70, 75, 65],⟨areaIndex (4,5,8),true,(48741/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 61, 9, 12, 88, 8, 84],⟨areaIndex (1,5,7),true,(315039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 62, 10, 13, 83, 8, 32],⟨areaIndex (2,5,7),true,(251251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[3, 63, 11, 14, 8, 47],⟨areaIndex (3,4,7),false,(23767/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[4, 64, 12, 15, 73, 8],⟨areaIndex (5,7,9),true,(77727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[8, 68, 17, 4, 70, 0],⟨areaIndex (5,8,9),true,(18371/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[47, 1, 32, 73, 26, 22, 95],⟨areaIndex (1,2,7),true,(72373/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(72373/500000)⟩, ⟨areaIndex (5,8,9),true,(18371/125000)⟩, ⟨areaIndex (5,7,9),true,(77727/500000)⟩,
   ⟨areaIndex (3,4,7),false,(23767/125000)⟩, ⟨areaIndex (2,5,7),true,(251251/1000000)⟩, ⟨areaIndex (1,5,7),true,(315039/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(48741/500000)⟩, ⟨areaIndex (3,8,9),false,(281179/500000)⟩, ⟨areaIndex (2,4,8),false,(73207/125000)⟩,
   ⟨areaIndex (2,3,8),false,(625479/1000000)⟩, ⟨areaIndex (4,5,7),false,(271133/500000)⟩, ⟨areaIndex (5,8,9),true,(36571/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[100, 99, 6],⟨areaIndex (0,4,5),true,(141741/500000)⟩⟩, .regular ⟨.polynomial 28,[1, 92, 86],⟨areaIndex (1,2,4),true,(165373/500000)⟩⟩,
   .regular ⟨.polynomial 29,[79, 20, 72],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩, .regular ⟨.polynomial 30,[53, 18, 5],⟨areaIndex (3,5,7),false,(489787/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[54, 1, 19],⟨areaIndex (5,7,9),false,(85987/250000)⟩⟩, .regular ⟨.polynomial 31,[11, 24, 75],⟨areaIndex (4,5,7),true,(19219/62500)⟩⟩,
   .regular ⟨.polynomial 2,[29, 93, 102, 94, 59],⟨areaIndex (1,2,3),true,(197111/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 4, 100, 95, 69],⟨areaIndex (2,3,7),true,(33279/250000)⟩⟩,
   .regular ⟨.polynomial 32,[103, 5, 101, 90, 70],⟨areaIndex (3,4,7),true,(9363/100000)⟩⟩, .regular ⟨.polynomial 33,[114, 89, 109, 98, 17],⟨areaIndex (0,3,4),true,(130301/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[98, 80, 14, 87, 6],⟨areaIndex (2,5,8),true,(97783/500000)⟩⟩, .regular ⟨.polynomial 35,[93, 12, 88, 83, 61],⟨areaIndex (4,5,8),true,(48781/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(48781/500000)⟩, ⟨areaIndex (2,5,8),true,(97783/500000)⟩, ⟨areaIndex (0,3,4),true,(130301/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(9363/100000)⟩, ⟨areaIndex (2,3,7),true,(33279/250000)⟩, ⟨areaIndex (1,2,3),true,(197111/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(19219/62500)⟩, ⟨areaIndex (5,7,9),false,(85987/250000)⟩, ⟨areaIndex (3,5,7),false,(489787/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(301293/1000000)⟩, ⟨areaIndex (1,2,4),true,(165373/500000)⟩, ⟨areaIndex (0,4,5),true,(141741/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[89, 14, 88, 82, 8],⟨areaIndex (5,8,9),true,(161293/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 80, 28, 83, 8],⟨areaIndex (3,7,8),true,(24751/200000)⟩⟩,
   .regular ⟨.polynomial 38,[84, 101, 81, 102, 1, 6, 23],⟨areaIndex (5,7,9),true,(163937/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 4, 95, 37, 115, 103, 69],⟨areaIndex (0,3,8),true,(28097/200000)⟩⟩,
   .regular ⟨.polynomial 14,[92, 101, 53, 7, 103, 10, 37],⟨areaIndex (4,7,9),true,(23341/200000)⟩⟩, .regular ⟨.polynomial 40,[112, 87, 108, 94, 110, 5, 20],⟨areaIndex (1,5,8),true,(229673/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[106, 85, 55, 4, 105, 88, 68],⟨areaIndex (2,7,8),true,(15261/125000)⟩⟩, .regular ⟨.polynomial 18,[124, 4, 18, 36, 41, 2, 73],⟨areaIndex (0,7,9),true,(198699/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 119, 97],⟨areaIndex (0,3,5),true,(65297/200000)⟩⟩, .regular ⟨.polynomial 43,[121, 120, 9],⟨areaIndex (0,4,5),true,(141781/500000)⟩⟩,
   .regular ⟨.polynomial 44,[115, 113, 13],⟨areaIndex (1,3,4),true,(27963/100000)⟩⟩, .regular ⟨.polynomial 45,[44, 78, 99],⟨areaIndex (2,5,9),false,(22373/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(22373/50000)⟩, ⟨areaIndex (1,3,4),true,(27963/100000)⟩, ⟨areaIndex (0,4,5),true,(141781/500000)⟩,
   ⟨areaIndex (0,3,5),true,(65297/200000)⟩, ⟨areaIndex (0,7,9),true,(198699/1000000)⟩, ⟨areaIndex (2,7,8),true,(15261/125000)⟩,
   ⟨areaIndex (1,5,8),true,(229673/1000000)⟩, ⟨areaIndex (4,7,9),true,(23341/200000)⟩, ⟨areaIndex (0,3,8),true,(28097/200000)⟩,
   ⟨areaIndex (5,7,9),true,(163937/1000000)⟩, ⟨areaIndex (3,7,8),true,(24751/200000)⟩, ⟨areaIndex (5,8,9),true,(161293/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[16, 5, 10],⟨areaIndex (2,3,8),true,(378959/1000000)⟩⟩, .regular ⟨.polynomial 47,[102, 11, 95],⟨areaIndex (3,5,7),true,(61951/200000)⟩⟩,
   .regular ⟨.polynomial 21,[76, 41, 11],⟨areaIndex (3,5,7),false,(60163/125000)⟩⟩, .regular ⟨.polynomial 21,[1, 77, 42],⟨areaIndex (5,7,9),false,(167743/500000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 43, 95],⟨areaIndex (3,8,9),true,(93289/250000)⟩⟩, .regular ⟨.polynomial 48,[17, 48, 99],⟨areaIndex (4,5,7),true,(4806/15625)⟩⟩,
   .regular ⟨.polynomial 23,[49, 13, 97],⟨areaIndex (4,8,9),true,(326727/1000000)⟩⟩, .regular ⟨.polynomial 24,[24],⟨areaIndex (1,2,5),true,(197111/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10],⟨areaIndex (0,2,5),true,(141781/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[98, 48, 13, 135, 133, 113, 2],⟨areaIndex (4,7,8),true,(60307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[96, 8, 39, 127, 96],⟨areaIndex (1,5,7),false,(73427/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[97, 9, 40, 128, 12, 117],⟨areaIndex (3,4,7),true,(96211/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(96211/1000000)⟩, ⟨areaIndex (1,5,7),false,(73427/125000)⟩, ⟨areaIndex (4,7,8),true,(60307/500000)⟩,
   ⟨areaIndex (0,2,5),true,(141781/500000)⟩, ⟨areaIndex (1,2,5),true,(197111/1000000)⟩, ⟨areaIndex (4,8,9),true,(326727/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(4806/15625)⟩, ⟨areaIndex (3,8,9),true,(93289/250000)⟩, ⟨areaIndex (5,7,9),false,(167743/500000)⟩,
   ⟨areaIndex (3,5,7),false,(60163/125000)⟩, ⟨areaIndex (3,5,7),true,(61951/200000)⟩, ⟨areaIndex (2,3,8),true,(378959/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[57, 113, 25, 11, 3, 15],⟨areaIndex (0,5,8),true,(99471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[10, 107, 23, 114, 125, 41],⟨areaIndex (2,5,8),true,(199013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[11, 108, 24, 115, 90, 41],⟨areaIndex (3,4,8),false,(86257/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[12, 109, 25, 116, 115, 24],⟨areaIndex (5,8,9),true,(82887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[90, 0, 11, 117, 61, 127],⟨areaIndex (2,3,8),false,(603427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[91, 1, 12, 118, 91],⟨areaIndex (3,8,9),false,(135717/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[92, 2, 13, 119, 124, 114],⟨areaIndex (4,5,8),true,(3117/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 110, 58, 29, 137, 25, 133],⟨areaIndex (1,5,7),true,(347441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 111, 59, 30, 132, 6, 81],⟨areaIndex (2,5,7),true,(264133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[3, 112, 60, 31, 6, 96],⟨areaIndex (3,4,7),false,(184289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[4, 113, 61, 32, 122, 6],⟨areaIndex (5,7,9),true,(3333/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[95, 0, 30, 17, 45, 15, 143],⟨areaIndex (1,2,7),true,(78771/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(78771/500000)⟩, ⟨areaIndex (5,7,9),true,(3333/20000)⟩, ⟨areaIndex (3,4,7),false,(184289/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(264133/1000000)⟩, ⟨areaIndex (1,5,7),true,(347441/1000000)⟩, ⟨areaIndex (4,5,8),true,(3117/31250)⟩,
   ⟨areaIndex (3,8,9),false,(135717/250000)⟩, ⟨areaIndex (2,3,8),false,(603427/1000000)⟩, ⟨areaIndex (5,8,9),true,(82887/500000)⟩,
   ⟨areaIndex (3,4,8),false,(86257/500000)⟩, ⟨areaIndex (2,5,8),true,(199013/1000000)⟩, ⟨areaIndex (0,5,8),true,(99471/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[148, 11, 5],⟨areaIndex (0,4,5),true,(58443/200000)⟩⟩, .regular ⟨.polynomial 28,[1, 140, 134],⟨areaIndex (1,2,4),true,(171771/500000)⟩⟩,
   .regular ⟨.polynomial 49,[143, 141, 14],⟨areaIndex (1,3,4),true,(282211/1000000)⟩⟩, .regular ⟨.polynomial 30,[101, 66, 4],⟨areaIndex (3,5,7),false,(478591/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 18, 122],⟨areaIndex (4,5,7),true,(156679/500000)⟩⟩, .regular ⟨.polynomial 2,[21, 140, 149, 141, 29],⟨areaIndex (1,2,3),true,(202813/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 28, 147, 142, 116],⟨areaIndex (2,3,7),true,(17073/125000)⟩⟩, .regular ⟨.polynomial 36,[132, 8, 131, 125, 3],⟨areaIndex (5,8,9),true,(167241/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[149, 3, 147, 30, 21],⟨areaIndex (3,4,7),true,(98651/1000000)⟩⟩, .regular ⟨.polynomial 37,[31, 124, 72, 127, 29],⟨areaIndex (3,7,8),true,(129223/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[128, 145, 125, 146, 2, 3, 17],⟨areaIndex (5,7,9),true,(172201/1000000)⟩⟩, .regular ⟨.polynomial 14,[135, 144, 96, 2, 146, 6, 80],⟨areaIndex (4,7,9),true,(118057/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(118057/1000000)⟩, ⟨areaIndex (5,7,9),true,(172201/1000000)⟩, ⟨areaIndex (3,7,8),true,(129223/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(98651/1000000)⟩, ⟨areaIndex (5,8,9),true,(167241/1000000)⟩, ⟨areaIndex (2,3,7),true,(17073/125000)⟩,
   ⟨areaIndex (1,2,3),true,(202813/1000000)⟩, ⟨areaIndex (4,5,7),true,(156679/500000)⟩, ⟨areaIndex (3,5,7),false,(478591/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(282211/1000000)⟩, ⟨areaIndex (1,2,4),true,(171771/500000)⟩, ⟨areaIndex (0,4,5),true,(58443/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 40,[9, 130, 151, 137, 153, 17, 14],⟨areaIndex (1,5,8),true,(119841/500000)⟩⟩, .regular ⟨.polynomial 18,[166, 2, 12, 78, 28, 1, 115],⟨areaIndex (0,7,9),true,(207281/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[155, 153, 5],⟨areaIndex (1,3,4),true,(284651/1000000)⟩⟩, .regular ⟨.polynomial 47,[140, 5, 133],⟨areaIndex (3,5,7),true,(315223/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[114, 79, 5],⟨areaIndex (3,5,7),false,(5913/12500)⟩⟩, .regular ⟨.polynomial 21,[1, 115, 80],⟨areaIndex (5,7,9),false,(165009/500000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 81, 133],⟨areaIndex (3,8,9),true,(5916/15625)⟩⟩, .regular ⟨.polynomial 23,[33, 7, 134],⟨areaIndex (4,8,9),true,(331671/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[14],⟨areaIndex (1,2,5),true,(202813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[134, 84, 7, 171, 169, 149, 1],⟨areaIndex (4,7,8),true,(60599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[132, 6, 26, 163, 132],⟨areaIndex (1,5,7),false,(145487/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[133, 7, 27, 164, 17, 159],⟨areaIndex (2,3,7),true,(17213/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(17213/125000)⟩, ⟨areaIndex (1,5,7),false,(145487/250000)⟩, ⟨areaIndex (4,7,8),true,(60599/500000)⟩,
   ⟨areaIndex (1,2,5),true,(202813/1000000)⟩, ⟨areaIndex (4,8,9),true,(331671/1000000)⟩, ⟨areaIndex (3,8,9),true,(5916/15625)⟩,
   ⟨areaIndex (5,7,9),false,(165009/500000)⟩, ⟨areaIndex (3,5,7),false,(5913/12500)⟩, ⟨areaIndex (3,5,7),true,(315223/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(284651/1000000)⟩, ⟨areaIndex (0,7,9),true,(207281/1000000)⟩, ⟨areaIndex (1,5,8),true,(119841/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[134, 8, 28, 165, 9, 154],⟨areaIndex (3,4,7),true,(49677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,9, true⟩,[94, 9, 28, 1, 169, 133, 131],⟨areaIndex (1,7,9),false,(31527/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[9, 144, 16, 151, 162, 29],⟨areaIndex (2,5,8),true,(205023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[10, 145, 17, 152, 127, 29],⟨areaIndex (3,4,8),false,(10657/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[11, 146, 18, 153, 152, 17],⟨areaIndex (5,8,9),true,(34059/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[127, 0, 10, 154, 98, 164],⟨areaIndex (2,3,8),false,(74789/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[128, 1, 11, 155, 128],⟨areaIndex (3,8,9),false,(538347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[129, 2, 12, 156, 161, 151],⟨areaIndex (4,5,8),true,(25067/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 147, 95, 22, 174, 19, 170],⟨areaIndex (1,5,7),true,(88841/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 148, 96, 23, 169, 6, 118],⟨areaIndex (2,5,7),true,(133479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[3, 149, 97, 24, 6, 133],⟨areaIndex (3,4,7),false,(45791/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[131, 24, 23, 30, 33, 14, 179],⟨areaIndex (1,2,7),true,(162949/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(162949/1000000)⟩, ⟨areaIndex (3,4,7),false,(45791/250000)⟩, ⟨areaIndex (2,5,7),true,(133479/500000)⟩,
   ⟨areaIndex (1,5,7),true,(88841/250000)⟩, ⟨areaIndex (4,5,8),true,(25067/250000)⟩, ⟨areaIndex (3,8,9),false,(538347/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(74789/125000)⟩, ⟨areaIndex (5,8,9),true,(34059/200000)⟩, ⟨areaIndex (3,4,8),false,(10657/62500)⟩,
   ⟨areaIndex (2,5,8),true,(205023/1000000)⟩, ⟨areaIndex (1,7,9),false,(31527/62500)⟩, ⟨areaIndex (3,4,7),true,(49677/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[0, 175, 169],⟨areaIndex (1,2,4),true,(348949/1000000)⟩⟩, .regular ⟨.polynomial 49,[178, 176, 12],⟨areaIndex (1,3,4),true,(142677/500000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 16, 156],⟨areaIndex (4,5,7),true,(157233/500000)⟩⟩, .regular ⟨.polynomial 2,[18, 174, 183, 175, 63],⟨areaIndex (1,2,3),true,(101999/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 24, 181, 176, 150],⟨areaIndex (2,3,7),true,(138081/1000000)⟩⟩, .regular ⟨.polynomial 50,[182, 2, 180, 25, 18],⟨areaIndex (3,4,7),true,(100629/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 157, 105, 160, 24],⟨areaIndex (3,7,8),true,(16613/125000)⟩⟩, .regular ⟨.polynomial 51,[4, 158, 31, 161, 25],⟨areaIndex (4,7,8),true,(60943/500000)⟩⟩,
   .regular ⟨.polynomial 38,[162, 179, 159, 180, 15, 3, 14],⟨areaIndex (5,7,9),true,(174797/1000000)⟩⟩, .regular ⟨.polynomial 14,[169, 178, 130, 3, 180, 6, 114],⟨areaIndex (4,7,9),true,(118467/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 164, 185, 171, 187, 14, 11],⟨areaIndex (1,5,8),true,(30377/125000)⟩⟩, .regular ⟨.polynomial 44,[188, 186, 5],⟨areaIndex (1,3,4),true,(286629/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(286629/1000000)⟩, ⟨areaIndex (1,5,8),true,(30377/125000)⟩, ⟨areaIndex (4,7,9),true,(118467/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(174797/1000000)⟩, ⟨areaIndex (4,7,8),true,(60943/500000)⟩, ⟨areaIndex (3,7,8),true,(16613/125000)⟩,
   ⟨areaIndex (3,4,7),true,(100629/1000000)⟩, ⟨areaIndex (2,3,7),true,(138081/1000000)⟩, ⟨areaIndex (1,2,3),true,(101999/500000)⟩,
   ⟨areaIndex (4,5,7),true,(157233/500000)⟩, ⟨areaIndex (1,3,4),true,(142677/500000)⟩, ⟨areaIndex (1,2,4),true,(348949/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 52,[25, 22, 3],⟨areaIndex (1,5,9),false,(911583/1000000)⟩⟩, .regular ⟨.polynomial 47,[174, 6, 167],⟨areaIndex (3,5,7),true,(39863/125000)⟩⟩,
   .regular ⟨.polynomial 21,[148, 113, 5],⟨areaIndex (3,5,7),false,(117611/250000)⟩⟩, .regular ⟨.polynomial 21,[1, 149, 114],⟨areaIndex (5,7,9),false,(326337/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 115, 167],⟨areaIndex (3,8,9),true,(76461/200000)⟩⟩, .regular ⟨.polynomial 48,[21, 9, 171],⟨areaIndex (4,5,7),true,(157577/500000)⟩⟩,
   .regular ⟨.polynomial 24,[14],⟨areaIndex (1,2,5),true,(101999/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[165, 5, 22, 196, 165],⟨areaIndex (1,5,7),false,(578267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[166, 6, 23, 197, 16, 192],⟨areaIndex (2,3,7),true,(3471/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[167, 7, 24, 198, 9, 187],⟨areaIndex (3,4,7),true,(101049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,9, true⟩,[127, 8, 24, 1, 202, 166, 9],⟨areaIndex (1,7,9),false,(497253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[8, 177, 16, 184, 195, 25],⟨areaIndex (2,5,8),true,(25839/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(25839/125000)⟩, ⟨areaIndex (1,7,9),false,(497253/1000000)⟩, ⟨areaIndex (3,4,7),true,(101049/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(3471/25000)⟩, ⟨areaIndex (1,5,7),false,(578267/1000000)⟩, ⟨areaIndex (1,2,5),true,(101999/500000)⟩,
   ⟨areaIndex (4,5,7),true,(157577/500000)⟩, ⟨areaIndex (3,8,9),true,(76461/200000)⟩, ⟨areaIndex (5,7,9),false,(326337/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(117611/250000)⟩, ⟨areaIndex (3,5,7),true,(39863/125000)⟩, ⟨areaIndex (1,5,9),false,(911583/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[9, 178, 17, 185, 160, 25],⟨areaIndex (3,4,8),false,(17001/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[10, 179, 18, 186, 185, 16],⟨areaIndex (5,8,9),true,(42937/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[160, 0, 9, 187, 131, 197],⟨areaIndex (2,3,8),false,(149167/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[161, 1, 10, 188, 161],⟨areaIndex (3,8,9),false,(268447/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[162, 2, 11, 189, 194, 184],⟨areaIndex (4,5,8),true,(100437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 180, 128, 22, 207, 18, 203],⟨areaIndex (1,5,7),true,(358253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 181, 129, 23, 202, 6, 151],⟨areaIndex (2,5,7),true,(53561/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[3, 182, 130, 24, 6, 166],⟨areaIndex (3,4,7),false,(4571/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[164, 23, 22, 14, 31, 13, 212],⟨areaIndex (1,2,7),true,(16517/100000)⟩⟩, .regular ⟨.polynomial 28,[0, 208, 202],⟨areaIndex (1,2,4),true,(35117/100000)⟩⟩,
   .regular ⟨.polynomial 49,[211, 209, 12],⟨areaIndex (1,3,4),true,(287049/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 27, 189],⟨areaIndex (4,5,7),true,(315323/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(315323/1000000)⟩, ⟨areaIndex (1,3,4),true,(287049/1000000)⟩, ⟨areaIndex (1,2,4),true,(35117/100000)⟩,
   ⟨areaIndex (1,2,7),true,(16517/100000)⟩, ⟨areaIndex (3,4,7),false,(4571/25000)⟩, ⟨areaIndex (2,5,7),true,(53561/200000)⟩,
   ⟨areaIndex (1,5,7),true,(358253/1000000)⟩, ⟨areaIndex (4,5,8),true,(100437/1000000)⟩, ⟨areaIndex (3,8,9),false,(268447/500000)⟩,
   ⟨areaIndex (2,3,8),false,(149167/250000)⟩, ⟨areaIndex (5,8,9),true,(42937/250000)⟩, ⟨areaIndex (3,4,8),false,(17001/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 2,[17, 207, 216, 208, 96],⟨areaIndex (1,2,3),true,(40849/200000)⟩⟩, .regular ⟨.polynomial 4,[0, 23, 214, 209, 183],⟨areaIndex (2,3,7),true,(138919/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[215, 2, 213, 24, 18],⟨areaIndex (3,4,7),true,(101999/1000000)⟩⟩, .regular ⟨.polynomial 37,[25, 190, 138, 193, 23],⟨areaIndex (3,7,8),true,(135453/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[4, 191, 30, 194, 24],⟨areaIndex (4,7,8),true,(61811/500000)⟩⟩, .regular ⟨.polynomial 38,[195, 212, 192, 213, 15, 3, 14],⟨areaIndex (5,7,9),true,(10991/62500)⟩⟩,
   .regular ⟨.polynomial 14,[202, 211, 163, 3, 213, 6, 147],⟨areaIndex (4,7,9),true,(2969/25000)⟩⟩, .regular ⟨.polynomial 40,[8, 197, 218, 204, 220, 14, 11],⟨areaIndex (1,5,8),true,(48879/200000)⟩⟩,
   .regular ⟨.polynomial 44,[221, 219, 5],⟨areaIndex (1,3,4),true,(287999/1000000)⟩⟩, .regular ⟨.polynomial 52,[25, 22, 3],⟨areaIndex (1,5,9),false,(56229/62500)⟩⟩,
   .regular ⟨.polynomial 47,[207, 6, 200],⟨areaIndex (3,5,7),true,(321453/1000000)⟩⟩, .regular ⟨.polynomial 21,[181, 146, 5],⟨areaIndex (3,5,7),false,(93877/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(93877/200000)⟩, ⟨areaIndex (3,5,7),true,(321453/1000000)⟩, ⟨areaIndex (1,5,9),false,(56229/62500)⟩,
   ⟨areaIndex (1,3,4),true,(287999/1000000)⟩, ⟨areaIndex (1,5,8),true,(48879/200000)⟩, ⟨areaIndex (4,7,9),true,(2969/25000)⟩,
   ⟨areaIndex (5,7,9),true,(10991/62500)⟩, ⟨areaIndex (4,7,8),true,(61811/500000)⟩, ⟨areaIndex (3,7,8),true,(135453/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(101999/1000000)⟩, ⟨areaIndex (2,3,7),true,(138919/1000000)⟩, ⟨areaIndex (1,2,3),true,(40849/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 21,[1, 182, 6],⟨areaIndex (3,7,9),false,(304333/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 183, 148],⟨areaIndex (5,7,9),false,(80947/250000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 149, 201],⟨areaIndex (3,8,9),true,(192427/500000)⟩⟩, .regular ⟨.polynomial 53,[183, 8, 9],⟨areaIndex (4,5,7),false,(507499/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[15],⟨areaIndex (1,2,5),true,(40849/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[199, 6, 23, 230, 199],⟨areaIndex (1,5,7),false,(287859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[200, 7, 24, 231, 17, 226],⟨areaIndex (2,3,7),true,(27889/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[201, 8, 25, 232, 10, 221],⟨areaIndex (3,4,7),true,(12779/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,9, true⟩,[161, 9, 25, 1, 236, 200, 10],⟨areaIndex (1,7,9),false,(490061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[9, 211, 17, 218, 229, 26],⟨areaIndex (2,5,8),true,(207347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[10, 212, 18, 219, 194, 26],⟨areaIndex (3,4,8),false,(16983/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[11, 213, 19, 220, 219, 17],⟨areaIndex (5,8,9),true,(34469/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(34469/200000)⟩, ⟨areaIndex (3,4,8),false,(16983/100000)⟩, ⟨areaIndex (2,5,8),true,(207347/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(490061/1000000)⟩, ⟨areaIndex (3,4,7),true,(12779/125000)⟩, ⟨areaIndex (2,3,7),true,(27889/200000)⟩,
   ⟨areaIndex (1,5,7),false,(287859/500000)⟩, ⟨areaIndex (1,2,5),true,(40849/200000)⟩, ⟨areaIndex (4,5,7),false,(507499/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(192427/500000)⟩, ⟨areaIndex (5,7,9),false,(80947/250000)⟩, ⟨areaIndex (3,7,9),false,(304333/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[194, 0, 9, 221, 165, 231],⟨areaIndex (2,3,8),false,(595993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[195, 1, 10, 222, 195],⟨areaIndex (3,8,9),false,(536297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[196, 2, 11, 223, 228, 218],⟨areaIndex (4,5,8),true,(50253/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[197, 3, 12, 224, 226, 195],⟨areaIndex (4,8,9),false,(25831/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[2, 215, 163, 24, 242, 20, 238],⟨areaIndex (1,5,7),true,(89901/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[3, 216, 164, 25, 237, 7, 186],⟨areaIndex (2,5,7),true,(268137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[4, 217, 165, 26, 7, 201],⟨areaIndex (3,4,7),false,(91357/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[15, 221, 26, 4, 33, 14, 34],⟨areaIndex (1,2,8),true,(208773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 219, 25, 27, 34, 0, 248],⟨areaIndex (1,2,7),true,(20761/125000)⟩⟩, .regular ⟨.polynomial 28,[0, 244, 238],⟨areaIndex (1,2,4),true,(44011/125000)⟩⟩,
   .regular ⟨.polynomial 49,[247, 245, 14],⟨areaIndex (1,3,4),true,(36029/125000)⟩⟩, .regular ⟨.polynomial 31,[8, 30, 225],⟨areaIndex (4,5,7),true,(39641/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(39641/125000)⟩, ⟨areaIndex (1,3,4),true,(36029/125000)⟩, ⟨areaIndex (1,2,4),true,(44011/125000)⟩,
   ⟨areaIndex (1,2,7),true,(20761/125000)⟩, ⟨areaIndex (1,2,8),true,(208773/1000000)⟩, ⟨areaIndex (3,4,7),false,(91357/500000)⟩,
   ⟨areaIndex (2,5,7),true,(268137/1000000)⟩, ⟨areaIndex (1,5,7),true,(89901/250000)⟩, ⟨areaIndex (4,8,9),false,(25831/50000)⟩,
   ⟨areaIndex (4,5,8),true,(50253/500000)⟩, ⟨areaIndex (3,8,9),false,(536297/1000000)⟩, ⟨areaIndex (2,3,8),false,(595993/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 2,[19, 243, 252, 244, 132],⟨areaIndex (1,2,3),true,(25537/125000)⟩⟩, .regular ⟨.polynomial 4,[0, 26, 250, 245, 219],⟨areaIndex (2,3,7),true,(69731/500000)⟩⟩,
   .regular ⟨.polynomial 50,[251, 2, 249, 27, 20],⟨areaIndex (3,4,7),true,(51577/500000)⟩⟩, .regular ⟨.polynomial 37,[28, 226, 174, 229, 25],⟨areaIndex (3,7,8),true,(137251/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[4, 227, 33, 230, 26],⟨areaIndex (4,7,8),true,(125197/1000000)⟩⟩, .regular ⟨.polynomial 38,[231, 248, 228, 249, 17, 3, 16],⟨areaIndex (5,7,9),true,(176351/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[238, 247, 199, 3, 249, 6, 183],⟨areaIndex (4,7,9),true,(59559/500000)⟩⟩, .regular ⟨.polynomial 40,[8, 233, 254, 240, 256, 16, 12],⟨areaIndex (1,5,8),true,(613/2500)⟩⟩,
   .regular ⟨.polynomial 44,[257, 255, 5],⟨areaIndex (1,3,4),true,(144577/500000)⟩⟩, .regular ⟨.polynomial 54,[258, 24, 32],⟨areaIndex (1,3,9),false,(350697/500000)⟩⟩,
   .regular ⟨.polynomial 52,[28, 25, 4],⟨areaIndex (1,5,9),false,(222357/250000)⟩⟩, .regular ⟨.polynomial 47,[244, 7, 237],⟨areaIndex (3,5,7),true,(323251/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(323251/1000000)⟩, ⟨areaIndex (1,5,9),false,(222357/250000)⟩, ⟨areaIndex (1,3,9),false,(350697/500000)⟩,
   ⟨areaIndex (1,3,4),true,(144577/500000)⟩, ⟨areaIndex (1,5,8),true,(613/2500)⟩, ⟨areaIndex (4,7,9),true,(59559/500000)⟩,
   ⟨areaIndex (5,7,9),true,(176351/1000000)⟩, ⟨areaIndex (4,7,8),true,(125197/1000000)⟩, ⟨areaIndex (3,7,8),true,(137251/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(51577/500000)⟩, ⟨areaIndex (2,3,7),true,(69731/500000)⟩, ⟨areaIndex (1,2,3),true,(25537/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[218, 183, 6],⟨areaIndex (3,5,7),false,(46889/100000)⟩⟩, .regular ⟨.polynomial 21,[1, 219, 7],⟨areaIndex (3,7,9),false,(7551/25000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 220, 185],⟨areaIndex (5,7,9),false,(32199/100000)⟩⟩, .regular ⟨.polynomial 22,[11, 186, 238],⟨areaIndex (3,8,9),true,(96663/250000)⟩⟩,
   .regular ⟨.polynomial 53,[220, 9, 10],⟨areaIndex (4,5,7),false,(253323/500000)⟩⟩, .regular ⟨.polynomial 24,[16],⟨areaIndex (1,2,5),true,(25537/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[236, 6, 25, 267, 236],⟨areaIndex (1,5,7),false,(3587/6250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[237, 7, 26, 268, 18, 263],⟨areaIndex (2,3,7),true,(139833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,9, true⟩,[197, 8, 26, 0, 272, 10, 9],⟨areaIndex (1,7,9),false,(483707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[8, 247, 17, 254, 265, 27],⟨areaIndex (2,5,8),true,(207631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[9, 248, 18, 255, 230, 27],⟨areaIndex (3,4,8),false,(679/4000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[10, 249, 19, 256, 255, 17],⟨areaIndex (5,8,9),true,(86313/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(86313/500000)⟩, ⟨areaIndex (3,4,8),false,(679/4000)⟩, ⟨areaIndex (2,5,8),true,(207631/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(483707/1000000)⟩, ⟨areaIndex (2,3,7),true,(139833/1000000)⟩, ⟨areaIndex (1,5,7),false,(3587/6250)⟩,
   ⟨areaIndex (1,2,5),true,(25537/125000)⟩, ⟨areaIndex (4,5,7),false,(253323/500000)⟩, ⟨areaIndex (3,8,9),true,(96663/250000)⟩,
   ⟨areaIndex (5,7,9),false,(32199/100000)⟩, ⟨areaIndex (3,7,9),false,(7551/25000)⟩, ⟨areaIndex (3,5,7),false,(46889/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[230, 0, 8, 257, 201, 267],⟨areaIndex (2,3,8),false,(23827/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[231, 1, 9, 258, 231],⟨areaIndex (3,8,9),false,(33501/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[232, 2, 10, 259, 264, 254],⟨areaIndex (4,5,8),true,(50269/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[233, 3, 11, 260, 262, 231],⟨areaIndex (4,8,9),false,(258153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[2, 251, 199, 24, 278, 20, 274],⟨areaIndex (1,5,7),true,(360423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[3, 252, 200, 25, 273, 7, 222],⟨areaIndex (2,5,7),true,(268289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[4, 253, 201, 26, 7, 237],⟨areaIndex (3,4,7),false,(2854/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[14, 257, 26, 4, 33, 13, 34],⟨areaIndex (1,2,8),true,(209671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 255, 25, 27, 34, 0, 284],⟨areaIndex (1,2,7),true,(33317/200000)⟩⟩, .regular ⟨.polynomial 28,[0, 280, 274],⟨areaIndex (1,2,4),true,(70517/200000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 29, 260],⟨areaIndex (4,5,7),true,(63747/200000)⟩⟩, .regular ⟨.polynomial 2,[17, 278, 287, 279, 167],⟨areaIndex (1,2,3),true,(204307/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(204307/1000000)⟩, ⟨areaIndex (4,5,7),true,(63747/200000)⟩, ⟨areaIndex (1,2,4),true,(70517/200000)⟩,
   ⟨areaIndex (1,2,7),true,(33317/200000)⟩, ⟨areaIndex (1,2,8),true,(209671/1000000)⟩, ⟨areaIndex (3,4,7),false,(2854/15625)⟩,
   ⟨areaIndex (2,5,7),true,(268289/1000000)⟩, ⟨areaIndex (1,5,7),true,(360423/1000000)⟩, ⟨areaIndex (4,8,9),false,(258153/500000)⟩,
   ⟨areaIndex (4,5,8),true,(50269/500000)⟩, ⟨areaIndex (3,8,9),false,(33501/62500)⟩, ⟨areaIndex (2,3,8),false,(23827/40000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 4,[0, 24, 285, 280, 254],⟨areaIndex (2,3,7),true,(34959/250000)⟩⟩, .regular ⟨.polynomial 50,[286, 2, 284, 25, 18],⟨areaIndex (3,4,7),true,(104029/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 261, 209, 264, 23],⟨areaIndex (3,7,8),true,(138537/1000000)⟩⟩, .regular ⟨.polynomial 51,[4, 262, 32, 265, 24],⟨areaIndex (4,7,8),true,(1976/15625)⟩⟩,
   .regular ⟨.polynomial 10,[292, 272, 286, 283, 30],⟨areaIndex (2,5,9),true,(17033/125000)⟩⟩, .regular ⟨.polynomial 38,[267, 284, 264, 285, 17, 4, 16],⟨areaIndex (5,7,9),true,(176619/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[274, 283, 1, 4, 285, 7, 219],⟨areaIndex (4,7,9),true,(11947/100000)⟩⟩, .regular ⟨.polynomial 40,[34, 269, 290, 276, 292, 16, 12],⟨areaIndex (1,5,8),true,(61441/250000)⟩⟩,
   .regular ⟨.polynomial 44,[293, 291, 6],⟨areaIndex (1,3,4),true,(290029/1000000)⟩⟩, .regular ⟨.polynomial 54,[294, 24, 31],⟨areaIndex (1,3,9),false,(692747/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[27, 25, 4],⟨areaIndex (1,5,9),false,(55063/62500)⟩⟩, .regular ⟨.polynomial 47,[280, 8, 273],⟨areaIndex (3,5,7),true,(324537/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(324537/1000000)⟩, ⟨areaIndex (1,5,9),false,(55063/62500)⟩, ⟨areaIndex (1,3,9),false,(692747/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(290029/1000000)⟩, ⟨areaIndex (1,5,8),true,(61441/250000)⟩, ⟨areaIndex (4,7,9),true,(11947/100000)⟩,
   ⟨areaIndex (5,7,9),true,(176619/1000000)⟩, ⟨areaIndex (2,5,9),true,(17033/125000)⟩, ⟨areaIndex (4,7,8),true,(1976/15625)⟩,
   ⟨areaIndex (3,7,8),true,(138537/1000000)⟩, ⟨areaIndex (3,4,7),true,(104029/1000000)⟩, ⟨areaIndex (2,3,7),true,(34959/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 21,[254, 219, 6],⟨areaIndex (3,5,7),false,(234311/500000)⟩⟩, .regular ⟨.polynomial 21,[1, 255, 7],⟨areaIndex (3,7,9),false,(150243/500000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 256, 221],⟨areaIndex (5,7,9),false,(5011/15625)⟩⟩, .regular ⟨.polynomial 22,[12, 222, 274],⟨areaIndex (3,8,9),true,(193969/500000)⟩⟩,
   .regular ⟨.polynomial 53,[256, 9, 10],⟨areaIndex (4,5,7),false,(253013/500000)⟩⟩, .support 55 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [19, 272] ⟨areaIndex (1,2,3),true,(204433/1000000)⟩,
   .regular ⟨.polynomial 24,[0],⟨areaIndex (1,2,5),true,(204433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[273, 7, 26, 304, 273],⟨areaIndex (1,5,7),false,(286317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[274, 8, 27, 305, 2, 300],⟨areaIndex (2,3,7),true,(140143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,9, true⟩,[234, 9, 27, 0, 309, 11, 10],⟨areaIndex (1,7,9),false,(59601/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[9, 284, 19, 291, 266, 27],⟨areaIndex (3,4,8),false,(169709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[10, 285, 20, 292, 291, 17],⟨areaIndex (5,8,9),true,(172777/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(172777/1000000)⟩, ⟨areaIndex (3,4,8),false,(169709/1000000)⟩, ⟨areaIndex (1,7,9),false,(59601/125000)⟩,
   ⟨areaIndex (2,3,7),true,(140143/1000000)⟩, ⟨areaIndex (1,5,7),false,(286317/500000)⟩, ⟨areaIndex (1,2,5),true,(204433/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(204433/1000000)⟩, ⟨areaIndex (4,5,7),false,(253013/500000)⟩, ⟨areaIndex (3,8,9),true,(193969/500000)⟩,
   ⟨areaIndex (5,7,9),false,(5011/15625)⟩, ⟨areaIndex (3,7,9),false,(150243/500000)⟩, ⟨areaIndex (3,5,7),false,(234311/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[266, 0, 8, 293, 237, 303],⟨areaIndex (2,3,8),false,(37219/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[267, 1, 9, 294, 267],⟨areaIndex (3,8,9),false,(107173/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[268, 2, 10, 295, 300, 290],⟨areaIndex (4,5,8),true,(25139/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[269, 3, 11, 296, 298, 267],⟨areaIndex (4,8,9),false,(516137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[2, 287, 235, 25, 314, 20, 310],⟨areaIndex (1,5,7),true,(90247/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[3, 288, 236, 26, 6, 272],⟨areaIndex (3,4,7),false,(1461/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[13, 292, 26, 3, 32, 11, 33],⟨areaIndex (1,2,8),true,(210227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[3, 290, 24, 27, 33, 0, 319],⟨areaIndex (1,2,7),true,(166907/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 315, 309],⟨areaIndex (1,2,4),true,(352907/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 29, 295],⟨areaIndex (4,5,7),true,(16001/50000)⟩⟩,
   .regular ⟨.polynomial 50,[319, 0, 317, 22, 14],⟨areaIndex (3,4,7),true,(2617/25000)⟩⟩, .regular ⟨.polynomial 37,[23, 294, 242, 297, 20],⟨areaIndex (3,7,8),true,(27893/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(27893/200000)⟩, ⟨areaIndex (3,4,7),true,(2617/25000)⟩, ⟨areaIndex (4,5,7),true,(16001/50000)⟩,
   ⟨areaIndex (1,2,4),true,(352907/1000000)⟩, ⟨areaIndex (1,2,7),true,(166907/1000000)⟩, ⟨areaIndex (1,2,8),true,(210227/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(1461/8000)⟩, ⟨areaIndex (1,5,7),true,(90247/250000)⟩, ⟨areaIndex (4,8,9),false,(516137/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(25139/250000)⟩, ⟨areaIndex (3,8,9),false,(107173/200000)⟩, ⟨areaIndex (2,3,8),false,(37219/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 51,[2, 295, 29, 298, 21],⟨areaIndex (4,7,8),true,(63723/500000)⟩⟩, .regular ⟨.polynomial 10,[325, 305, 319, 316, 27],⟨areaIndex (2,5,9),true,(27593/200000)⟩⟩,
   .regular ⟨.polynomial 38,[300, 317, 297, 318, 14, 17, 13],⟨areaIndex (5,7,9),true,(35359/200000)⟩⟩, .regular ⟨.polynomial 14,[307, 316, 1, 4, 318, 5, 252],⟨areaIndex (4,7,9),true,(14987/125000)⟩⟩,
   .regular ⟨.polynomial 40,[31, 302, 323, 309, 325, 13, 10],⟨areaIndex (1,5,8),true,(12313/50000)⟩⟩, .regular ⟨.polynomial 54,[326, 19, 27],⟨areaIndex (1,3,9),false,(342147/500000)⟩⟩,
   .regular ⟨.polynomial 47,[311, 6, 304],⟨areaIndex (3,5,7),true,(65093/200000)⟩⟩, .regular ⟨.polynomial 21,[285, 250, 4],⟨areaIndex (3,5,7),false,(234223/500000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 286, 251],⟨areaIndex (5,7,9),false,(9993/31250)⟩⟩, .regular ⟨.polynomial 22,[9, 252, 304],⟨areaIndex (3,8,9),true,(194433/500000)⟩⟩,
   .regular ⟨.polynomial 53,[286, 6, 7],⟨areaIndex (4,5,7),false,(31589/62500)⟩⟩, .support 55 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [14, 302] ⟨areaIndex (1,2,3),true,(204619/1000000)⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(204619/1000000)⟩, ⟨areaIndex (4,5,7),false,(31589/62500)⟩, ⟨areaIndex (3,8,9),true,(194433/500000)⟩,
   ⟨areaIndex (5,7,9),false,(9993/31250)⟩, ⟨areaIndex (3,5,7),false,(234223/500000)⟩, ⟨areaIndex (3,5,7),true,(65093/200000)⟩,
   ⟨areaIndex (1,3,9),false,(342147/500000)⟩, ⟨areaIndex (1,5,8),true,(12313/50000)⟩, ⟨areaIndex (4,7,9),true,(14987/125000)⟩,
   ⟨areaIndex (5,7,9),true,(35359/200000)⟩, ⟨areaIndex (2,5,9),true,(27593/200000)⟩, ⟨areaIndex (4,7,8),true,(63723/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 24,[0],⟨areaIndex (1,2,5),true,(204619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[303, 6, 20, 334, 303],⟨areaIndex (1,5,7),false,(285853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[304, 7, 21, 335, 2, 330],⟨areaIndex (2,3,7),true,(35099/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[7, 313, 15, 320, 319, 12],⟨areaIndex (5,8,9),true,(172877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[294, 0, 6, 321, 265, 331],⟨areaIndex (2,3,8),false,(595391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[295, 1, 7, 322, 295],⟨areaIndex (3,8,9),false,(107153/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[296, 2, 8, 323, 328, 318],⟨areaIndex (4,5,8),true,(12571/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[297, 3, 9, 324, 326, 295],⟨areaIndex (4,8,9),false,(258013/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[2, 315, 263, 20, 342, 15, 338],⟨areaIndex (1,5,7),true,(361443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[10, 319, 20, 2, 24, 8, 25],⟨areaIndex (1,2,8),true,(210641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[2, 317, 18, 21, 25, 0, 346],⟨areaIndex (1,2,7),true,(83587/500000)⟩⟩, .regular ⟨.polynomial 28,[0, 342, 336],⟨areaIndex (1,2,4),true,(176587/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(176587/500000)⟩, ⟨areaIndex (1,2,7),true,(83587/500000)⟩, ⟨areaIndex (1,2,8),true,(210641/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(361443/1000000)⟩, ⟨areaIndex (4,8,9),false,(258013/500000)⟩, ⟨areaIndex (4,5,8),true,(12571/125000)⟩,
   ⟨areaIndex (3,8,9),false,(107153/200000)⟩, ⟨areaIndex (2,3,8),false,(595391/1000000)⟩, ⟨areaIndex (5,8,9),true,(172877/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(35099/250000)⟩, ⟨areaIndex (1,5,7),false,(285853/500000)⟩, ⟨areaIndex (1,2,5),true,(204619/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 31,[5, 23, 322],⟨areaIndex (4,5,7),true,(160507/500000)⟩⟩, .regular ⟨.polynomial 50,[346, 0, 344, 18, 11],⟨areaIndex (3,4,7),true,(105163/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[19, 321, 269, 324, 17],⟨areaIndex (3,7,8),true,(7007/50000)⟩⟩, .regular ⟨.polynomial 51,[2, 322, 23, 325, 18],⟨areaIndex (4,7,8),true,(128229/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[352, 332, 346, 343, 22],⟨areaIndex (2,5,9),true,(139669/1000000)⟩⟩, .regular ⟨.polynomial 38,[327, 344, 324, 345, 13, 14, 12],⟨areaIndex (5,7,9),true,(7077/40000)⟩⟩,
   .regular ⟨.polynomial 14,[334, 343, 1, 4, 345, 5, 279],⟨areaIndex (4,7,9),true,(120269/1000000)⟩⟩, .regular ⟨.polynomial 47,[336, 4, 329],⟨areaIndex (3,5,7),true,(16307/50000)⟩⟩,
   .regular ⟨.polynomial 21,[310, 275, 2],⟨areaIndex (3,5,7),false,(117079/250000)⟩⟩, .regular ⟨.polynomial 21,[1, 311, 276],⟨areaIndex (5,7,9),false,(319101/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7, 277, 329],⟨areaIndex (3,8,9),true,(389541/1000000)⟩⟩, .support 55 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [11, 326] ⟨areaIndex (1,2,3),true,(102387/500000)⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(102387/500000)⟩, ⟨areaIndex (3,8,9),true,(389541/1000000)⟩, ⟨areaIndex (5,7,9),false,(319101/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(117079/250000)⟩, ⟨areaIndex (3,5,7),true,(16307/50000)⟩, ⟨areaIndex (4,7,9),true,(120269/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(7077/40000)⟩, ⟨areaIndex (2,5,9),true,(139669/1000000)⟩, ⟨areaIndex (4,7,8),true,(128229/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(7007/50000)⟩, ⟨areaIndex (3,4,7),true,(105163/1000000)⟩, ⟨areaIndex (4,5,7),true,(160507/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[326, 4, 15, 357, 0, 352],⟨areaIndex (2,3,7),true,(70293/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[4, 335, 10, 342, 341, 7],⟨areaIndex (5,8,9),true,(172951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[316, 0, 3, 343, 287, 353],⟨areaIndex (2,3,8),false,(595307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[317, 1, 4, 344, 349, 339],⟨areaIndex (4,5,8),true,(3143/31250)⟩⟩,
   .regular ⟨.polynomial 31,[0, 12, 338],⟨areaIndex (4,5,7),true,(64361/200000)⟩⟩, .regular ⟨.polynomial 37,[9, 336, 284, 339, 7],⟨areaIndex (3,7,8),true,(140633/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[1, 337, 11, 340, 8],⟨areaIndex (4,7,8),true,(128839/1000000)⟩⟩, .regular ⟨.polynomial 38,[341, 358, 338, 359, 5, 6, 4],⟨areaIndex (5,7,9),true,(177023/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(177023/1000000)⟩, ⟨areaIndex (4,7,8),true,(128839/1000000)⟩, ⟨areaIndex (3,7,8),true,(140633/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(64361/200000)⟩, ⟨areaIndex (4,5,8),true,(3143/31250)⟩, ⟨areaIndex (2,3,8),false,(595307/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(172951/1000000)⟩, ⟨areaIndex (2,3,7),true,(70293/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(140633/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,7,8),true,(128839/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(177023/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpppppmStage1
