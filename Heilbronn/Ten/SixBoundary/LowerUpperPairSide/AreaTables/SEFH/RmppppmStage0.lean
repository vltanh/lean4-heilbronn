module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmppppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(139803/250000)), ((470749/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((470749/1000000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((109363/500000),(788577/1000000)), ((15497/62500),(365703/500000)), ((21133/200000),(141631/250000)), ((92109/250000),(907/1000)), ((71/100),(1)), ((119863/1000000),(72123/250000))]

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(421329362903/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(443563044387/1000000000000)⟩,
   ⟨areaIndex (3,4,5),false,(72702751619/125000000000)⟩, ⟨areaIndex (2,5,9),false,(166264580127/250000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,4,9),false,(425274266199/500000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(74245531289/100000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(49756202253/100000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(52297248381/125000000000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,9),true,(16602976833/125000000000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(13279578009/31250000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(470749/1000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (421329362903/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (443563044387/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (72702751619/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (166264580127/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (425274266199/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (74245531289/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (49756202253/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440267532403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (52297248381/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (16602976833/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (13279578009/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (470749/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (4,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 2 4 5 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 7 3 4 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 5 7 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 7 0 4 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 2 4 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 9 0 2 4 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 8 9 2 4 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,5,7,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (4,7,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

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

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((-1),[(5,7,8)]), ((-1),[(7,8,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,4,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,3,5) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,4,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (3,5,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (3,8,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (4,8,9) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 0 2 1 4 5 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 7 2 3 4 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 3 0 4 5 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 5 0 1 3 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 7 3 4 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 3 8 0 4 5 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 4 9 1 2 3 5

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 7 9 0 2 3 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,1,3,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,2,4,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,3,5,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,3,9) 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (2,3,8) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (2,4,8) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 0 9 2 3 4 5

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 1 9 2 3 4 5

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 3 5 2 4 7 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 3 5 2 4 7 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 3 7 0 1 2 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 4 8 0 1 3 5

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,4,7,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def terms70 : SignedPoly := [((1),[(0,1,3),(1,3,4)]), ((-1156/625),[(0,1,3)]), ((1156/625),[(0,1,4)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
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
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation71 : Relation := .fan (0,4,5) 8

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 1 9 0 2 4 5

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,4,5,8)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (2,5,7,9)

def clause79 : Clause := [(relation79.index facts false).getD []]

def terms80 : SignedPoly := [((-1),[(0,1,3),(0,3,9)]), ((-1023/1000),[(0,1,3)]), ((1023/1000),[(0,1,9)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation81 : Relation := .fan (1,3,5) 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .plucker ⟨4,3,5,7,9⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (1,3,5,7)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 0 7 2 3 5 8

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 4 9 0 2 3 5

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 4 9 0 3 7 8

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .affine (2,3,7,8)

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .affine (3,7,8,9)

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .affine (4,5,7,9)

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .fan (0,2,4) 7

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .fan (0,4,9) 7

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .fan (2,4,5) 7

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .fan (4,5,9) 7

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .six 0 2 4 7 8 9

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .six 0 4 2 7 8 9

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .six 2 4 0 3 5 7

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .six 2 5 4 7 8 9

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .six 4 8 0 2 3 5

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .six 4 9 0 3 5 7

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 7 9 3 4 5 8

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .affine (2,4,5,7)

def clause108 : Clause := [(relation108.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   clause70_holds S hs,
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   clause80_holds S hs,
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 35, 24],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 25, 20],⟨areaIndex (4,8,9),false,(656659/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 26, 23],⟨areaIndex (5,8,9),false,(470659/1000000)⟩⟩, .regular ⟨.polynomial 2,[53, 39, 52, 41, 7],⟨areaIndex (1,2,4),true,(27513/250000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 40, 53, 42, 14],⟨areaIndex (2,5,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 3,[42, 28, 41, 30, 10],⟨areaIndex (4,7,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 4,[66, 44, 62, 56, 13],⟨areaIndex (0,2,5),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[67, 30, 63, 50, 14],⟨areaIndex (0,5,9),true,(115247/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[56, 32, 54, 37, 11],⟨areaIndex (1,5,8),true,(112559/1000000)⟩⟩, .regular ⟨.polynomial 7,[50, 33, 47, 38, 12],⟨areaIndex (2,5,8),true,(88933/500000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 33, 38, 34, 13],⟨areaIndex (5,8,9),true,(7779/50000)⟩⟩, .regular ⟨.polynomial 9,[40, 32, 37, 35, 8],⟨areaIndex (3,4,8),true,(55129/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(55129/500000)⟩, ⟨areaIndex (5,8,9),true,(7779/50000)⟩, ⟨areaIndex (2,5,8),true,(88933/500000)⟩,
   ⟨areaIndex (1,5,8),true,(112559/1000000)⟩, ⟨areaIndex (0,5,9),true,(115247/1000000)⟩, ⟨areaIndex (0,2,5),true,(25661/250000)⟩,
   ⟨areaIndex (4,7,9),true,(25661/250000)⟩, ⟨areaIndex (2,5,9),true,(23583/250000)⟩, ⟨areaIndex (1,2,4),true,(27513/250000)⟩,
   ⟨areaIndex (5,8,9),false,(470659/1000000)⟩, ⟨areaIndex (4,8,9),false,(656659/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[35, 30, 6, 1, 10],⟨areaIndex (5,7,9),true,(122607/1000000)⟩⟩, .regular ⟨.polynomial 11,[38, 71, 0, 72, 7, 6, 13],⟨areaIndex (0,2,7),true,(27947/250000)⟩⟩,
   .regular ⟨.polynomial 12,[46, 66, 37, 71, 44, 68, 15],⟨areaIndex (0,4,7),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 13,[35, 51, 33, 53, 4, 52, 14],⟨areaIndex (5,7,9),true,(15753/125000)⟩⟩,
   .regular ⟨.polynomial 14,[72, 43, 39, 73, 8, 47, 27],⟨areaIndex (3,5,7),true,(11499/100000)⟩⟩, .regular ⟨.polynomial 15,[55, 35, 12, 39, 53, 37, 17],⟨areaIndex (2,7,8),true,(24317/250000)⟩⟩,
   .regular ⟨.polynomial 16,[77, 2, 74, 52, 11, 12, 23],⟨areaIndex (0,7,9),true,(54339/500000)⟩⟩, .regular ⟨.polynomial 17,[57, 37, 44, 52, 56, 8, 17],⟨areaIndex (2,5,7),true,(39959/250000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 77, 60],⟨areaIndex (0,2,3),true,(74447/250000)⟩⟩, .regular ⟨.polynomial 19,[78, 2, 48],⟨areaIndex (0,3,9),true,(147339/500000)⟩⟩,
   .regular ⟨.polynomial 20,[67, 13, 46],⟨areaIndex (1,4,5),true,(298559/1000000)⟩⟩, .regular ⟨.polynomial 21,[28, 13, 47],⟨areaIndex (2,4,8),false,(610711/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(610711/1000000)⟩, ⟨areaIndex (1,4,5),true,(298559/1000000)⟩, ⟨areaIndex (0,3,9),true,(147339/500000)⟩,
   ⟨areaIndex (0,2,3),true,(74447/250000)⟩, ⟨areaIndex (2,5,7),true,(39959/250000)⟩, ⟨areaIndex (0,7,9),true,(54339/500000)⟩,
   ⟨areaIndex (2,7,8),true,(24317/250000)⟩, ⟨areaIndex (3,5,7),true,(11499/100000)⟩, ⟨areaIndex (5,7,9),true,(15753/125000)⟩,
   ⟨areaIndex (0,4,7),true,(4871/40000)⟩, ⟨areaIndex (0,2,7),true,(27947/250000)⟩, ⟨areaIndex (5,7,9),true,(122607/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[12, 53, 48],⟨areaIndex (3,4,5),true,(148129/500000)⟩⟩, .regular ⟨.polynomial 23,[8, 52, 9],⟨areaIndex (3,5,9),true,(167007/500000)⟩⟩,
   .regular ⟨.polynomial 24,[48, 20, 44],⟨areaIndex (4,8,9),true,(72161/250000)⟩⟩, .regular ⟨.polynomial 25,[83],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (2,3,5),false,(351871/500000)⟩⟩, .regular ⟨.polynomial 27,[67],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[47, 70, 87, 16, 83, 20, 59],⟨areaIndex (5,7,8),true,(101963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[47, 68, 16, 17, 9, 70, 61],⟨areaIndex (3,7,9),true,(4571/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[45, 0, 13, 89, 88, 7, 55],⟨areaIndex (4,5,7),true,(165207/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[46, 1, 14, 90, 88, 21, 6],⟨areaIndex (4,7,8),true,(59249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[46, 58, 87, 89, 91, 65, 17],⟨areaIndex (3,7,8),true,(19127/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[43, 18, 79, 82, 84, 74, 30],⟨areaIndex (2,7,9),true,(149/1600)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(149/1600)⟩, ⟨areaIndex (3,7,8),true,(19127/200000)⟩, ⟨areaIndex (4,7,8),true,(59249/500000)⟩,
   ⟨areaIndex (4,5,7),true,(165207/500000)⟩, ⟨areaIndex (3,7,9),true,(4571/40000)⟩, ⟨areaIndex (5,7,8),true,(101963/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(351871/500000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (4,8,9),true,(72161/250000)⟩, ⟨areaIndex (3,5,9),true,(167007/500000)⟩, ⟨areaIndex (3,4,5),true,(148129/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 19, 16, 76, 98, 97, 96],⟨areaIndex (0,1,7),true,(33811/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[42, 4, 17, 74, 73, 60],⟨areaIndex (4,7,9),true,(27017/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[14, 4, 20, 75, 77, 68, 64],⟨areaIndex (3,7,9),true,(30331/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[42, 63, 68, 27, 18, 98, 11],⟨areaIndex (0,2,8),true,(39083/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[43, 64, 69, 28, 88, 17],⟨areaIndex (1,5,8),true,(57843/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[44, 65, 70, 29, 11, 12],⟨areaIndex (2,3,8),false,(263809/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[45, 66, 71, 30, 84, 47],⟨areaIndex (2,4,8),false,(290359/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[46, 67, 72, 31, 45, 44],⟨areaIndex (3,8,9),false,(124937/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[47, 68, 73, 32, 74, 44],⟨areaIndex (4,8,9),false,(55831/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[48, 69, 74, 33, 19, 68],⟨areaIndex (5,8,9),true,(164377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[2, 64, 7, 11, 94, 5, 89],⟨areaIndex (1,5,7),true,(3287/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[47, 1, 20, 71, 22, 77],⟨areaIndex (3,4,8),true,(1746/15625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(1746/15625)⟩, ⟨areaIndex (1,5,7),true,(3287/20000)⟩, ⟨areaIndex (5,8,9),true,(164377/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(55831/100000)⟩, ⟨areaIndex (3,8,9),false,(124937/200000)⟩, ⟨areaIndex (2,4,8),false,(290359/500000)⟩,
   ⟨areaIndex (2,3,8),false,(263809/500000)⟩, ⟨areaIndex (1,5,8),true,(57843/500000)⟩, ⟨areaIndex (0,2,8),true,(39083/125000)⟩,
   ⟨areaIndex (3,7,9),true,(30331/250000)⟩, ⟨areaIndex (4,7,9),true,(27017/250000)⟩, ⟨areaIndex (0,1,7),true,(33811/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[48, 2, 21, 72, 48],⟨areaIndex (5,8,9),false,(92203/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[4, 67, 11, 15, 108, 9, 107],⟨areaIndex (0,2,7),true,(198441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[5, 68, 12, 16, 88, 40, 45],⟨areaIndex (2,5,7),true,(21039/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[6, 69, 13, 17, 74, 5],⟨areaIndex (5,7,9),true,(147419/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[34, 21],⟨areaIndex (2,4,5),true,(706081/1000000)⟩⟩, .regular ⟨.polynomial 29,[22, 71],⟨areaIndex (4,5,9),true,(701813/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 111, 101],⟨areaIndex (0,1,3),true,(80311/250000)⟩⟩, .regular ⟨.polynomial 31,[5, 112, 95],⟨areaIndex (0,2,3),true,(384441/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[101, 15, 80],⟨areaIndex (1,4,5),true,(150843/500000)⟩⟩, .regular ⟨.polynomial 33,[97, 6, 40],⟨areaIndex (2,3,5),true,(20919/50000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 87, 82],⟨areaIndex (3,4,5),true,(18609/62500)⟩⟩, .regular ⟨.polynomial 35,[42, 20, 7],⟨areaIndex (3,5,9),true,(383733/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(383733/1000000)⟩, ⟨areaIndex (3,4,5),true,(18609/62500)⟩, ⟨areaIndex (2,3,5),true,(20919/50000)⟩,
   ⟨areaIndex (1,4,5),true,(150843/500000)⟩, ⟨areaIndex (0,2,3),true,(384441/1000000)⟩, ⟨areaIndex (0,1,3),true,(80311/250000)⟩,
   ⟨areaIndex (4,5,9),true,(701813/1000000)⟩, ⟨areaIndex (2,4,5),true,(706081/1000000)⟩, ⟨areaIndex (5,7,9),true,(147419/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(21039/100000)⟩, ⟨areaIndex (0,2,7),true,(198441/1000000)⟩, ⟨areaIndex (5,8,9),false,(92203/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[25, 21, 78],⟨areaIndex (3,8,9),true,(309959/1000000)⟩⟩, .regular ⟨.polynomial 37,[27, 23, 79],⟨areaIndex (4,8,9),true,(159783/500000)⟩⟩,
   .regular ⟨.polynomial 38,[124, 9, 34, 58, 78],⟨areaIndex (1,2,5),true,(21863/200000)⟩⟩, .regular ⟨.polynomial 39,[35, 99, 121, 10, 79],⟨areaIndex (2,5,9),true,(51959/500000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 100, 113, 11, 68],⟨areaIndex (1,2,4),true,(57011/500000)⟩⟩, .regular ⟨.polynomial 40,[107, 1, 104, 12, 36],⟨areaIndex (2,4,9),true,(27699/250000)⟩⟩,
   .regular ⟨.polynomial 41,[1, 12, 9, 0, 71],⟨areaIndex (1,4,9),true,(128687/1000000)⟩⟩, .regular ⟨.polynomial 42,[37, 67, 1, 8, 14],⟨areaIndex (3,4,9),false,(318469/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[105, 14, 2, 35, 73],⟨areaIndex (4,7,9),true,(57781/500000)⟩⟩, .regular ⟨.polynomial 43,[41, 36, 125, 18, 74],⟨areaIndex (0,5,7),true,(10697/62500)⟩⟩,
   .regular ⟨.polynomial 44,[42, 16, 126, 6, 75],⟨areaIndex (0,5,9),true,(63749/250000)⟩⟩, .regular ⟨.polynomial 6,[119, 95, 14, 100, 74],⟨areaIndex (1,5,8),true,(58093/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(58093/500000)⟩, ⟨areaIndex (0,5,9),true,(63749/250000)⟩, ⟨areaIndex (0,5,7),true,(10697/62500)⟩,
   ⟨areaIndex (4,7,9),true,(57781/500000)⟩, ⟨areaIndex (3,4,9),false,(318469/1000000)⟩, ⟨areaIndex (1,4,9),true,(128687/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(27699/250000)⟩, ⟨areaIndex (1,2,4),true,(57011/500000)⟩, ⟨areaIndex (2,5,9),true,(51959/500000)⟩,
   ⟨areaIndex (1,2,5),true,(21863/200000)⟩, ⟨areaIndex (4,8,9),true,(159783/500000)⟩, ⟨areaIndex (3,8,9),true,(309959/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 7,[14, 96, 19, 101, 75],⟨areaIndex (2,5,8),true,(89899/500000)⟩⟩, .regular ⟨.polynomial 45,[44, 73, 9, 14, 20],⟨areaIndex (3,5,9),false,(796047/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[103, 20, 14, 98, 77],⟨areaIndex (5,8,9),true,(21697/125000)⟩⟩, .regular ⟨.polynomial 9,[104, 13, 14, 99, 26],⟨areaIndex (3,4,8),true,(126993/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[134, 22, 5, 10, 87],⟨areaIndex (2,5,9),true,(106257/1000000)⟩⟩, .regular ⟨.polynomial 47,[20, 135, 23, 139, 10, 49, 93],⟨areaIndex (1,5,9),true,(36647/250000)⟩⟩,
   .regular ⟨.polynomial 48,[120, 8, 19, 28, 25, 135, 49],⟨areaIndex (0,4,7),true,(206067/1000000)⟩⟩, .regular ⟨.polynomial 49,[90, 50, 135, 118, 8, 121, 25],⟨areaIndex (0,2,3),false,(401279/500000)⟩⟩,
   .regular ⟨.polynomial 49,[136, 119, 26, 24, 9, 122, 51],⟨areaIndex (0,4,9),true,(463167/1000000)⟩⟩, .regular ⟨.polynomial 13,[50, 15, 99, 28, 6, 118, 38],⟨areaIndex (5,7,9),true,(160327/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[27, 31, 129, 54, 139, 19, 53],⟨areaIndex (0,1,7),true,(73677/500000)⟩⟩, .regular ⟨.polynomial 51,[24, 47, 23, 120, 113, 32, 83],⟨areaIndex (2,3,7),true,(3939/40000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(3939/40000)⟩, ⟨areaIndex (0,1,7),true,(73677/500000)⟩, ⟨areaIndex (5,7,9),true,(160327/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(463167/1000000)⟩, ⟨areaIndex (0,2,3),false,(401279/500000)⟩, ⟨areaIndex (0,4,7),true,(206067/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(36647/250000)⟩, ⟨areaIndex (2,5,9),true,(106257/1000000)⟩, ⟨areaIndex (3,4,8),true,(126993/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(21697/125000)⟩, ⟨areaIndex (3,5,9),false,(796047/1000000)⟩, ⟨areaIndex (2,5,8),true,(89899/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 14,[140, 45, 30, 141, 13, 115, 95],⟨areaIndex (3,5,7),true,(3489/25000)⟩⟩, .regular ⟨.polynomial 52,[141, 24, 14, 9, 4, 114, 85],⟨areaIndex (0,3,8),true,(48043/250000)⟩⟩,
   .regular ⟨.polynomial 53,[137, 32, 134, 20, 23, 116, 57],⟨areaIndex (1,4,9),true,(87047/500000)⟩⟩, .regular ⟨.polynomial 15,[34, 105, 10, 53, 21, 56, 87],⟨areaIndex (2,7,8),true,(4251/40000)⟩⟩,
   .regular ⟨.polynomial 54,[32, 106, 2, 52, 48, 49, 46],⟨areaIndex (0,7,9),true,(173577/1000000)⟩⟩, .regular ⟨.polynomial 55,[6, 146, 136],⟨areaIndex (0,1,3),true,(166677/500000)⟩⟩,
   .regular ⟨.polynomial 18,[40, 147, 6],⟨areaIndex (0,2,3),true,(97479/250000)⟩⟩, .regular ⟨.polynomial 56,[41, 12, 128],⟨areaIndex (0,2,4),true,(124377/250000)⟩⟩,
   .regular ⟨.polynomial 19,[149, 3, 53],⟨areaIndex (0,3,9),true,(387901/1000000)⟩⟩, .regular ⟨.polynomial 20,[138, 21, 117],⟨areaIndex (1,4,5),true,(151093/500000)⟩⟩,
   .regular ⟨.polynomial 57,[10, 43, 9],⟨areaIndex (2,3,5),true,(17937/40000)⟩⟩, .regular ⟨.polynomial 22,[19, 124, 119],⟨areaIndex (3,4,5),true,(312993/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(312993/1000000)⟩, ⟨areaIndex (2,3,5),true,(17937/40000)⟩, ⟨areaIndex (1,4,5),true,(151093/500000)⟩,
   ⟨areaIndex (0,3,9),true,(387901/1000000)⟩, ⟨areaIndex (0,2,4),true,(124377/250000)⟩, ⟨areaIndex (0,2,3),true,(97479/250000)⟩,
   ⟨areaIndex (0,1,3),true,(166677/500000)⟩, ⟨areaIndex (0,7,9),true,(173577/1000000)⟩, ⟨areaIndex (2,7,8),true,(4251/40000)⟩,
   ⟨areaIndex (1,4,9),true,(87047/500000)⟩, ⟨areaIndex (0,3,8),true,(48043/250000)⟩, ⟨areaIndex (3,5,7),true,(3489/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 23,[11, 57, 14],⟨areaIndex (3,5,9),true,(421211/1000000)⟩⟩, .regular ⟨.polynomial 24,[63, 28, 115],⟨areaIndex (4,8,9),true,(16353/50000)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (2,3,5),false,(687007/1000000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (3,4,5),false,(22063/40000)⟩⟩,
   .regular ⟨.polynomial 27,[47],⟨areaIndex (2,3,4),false,(293919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[21, 17, 158, 51, 157, 48, 5],⟨areaIndex (4,5,7),true,(67379/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[22, 18, 159, 52, 155, 29, 131],⟨areaIndex (5,7,8),true,(51529/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[119, 140, 24, 53, 10, 142, 133],⟨areaIndex (3,7,9),true,(124109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[117, 0, 15, 161, 159, 28, 6],⟨areaIndex (4,7,8),true,(2563/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[117, 129, 158, 160, 162, 136, 20],⟨areaIndex (3,7,8),true,(4929/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[114, 21, 59, 153, 155, 145, 29],⟨areaIndex (2,7,9),true,(18849/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 22, 56, 23, 169, 17, 167],⟨areaIndex (0,1,7),true,(83303/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(83303/500000)⟩, ⟨areaIndex (2,7,9),true,(18849/200000)⟩, ⟨areaIndex (3,7,8),true,(4929/50000)⟩,
   ⟨areaIndex (4,7,8),true,(2563/20000)⟩, ⟨areaIndex (3,7,9),true,(124109/1000000)⟩, ⟨areaIndex (5,7,8),true,(51529/500000)⟩,
   ⟨areaIndex (4,5,7),true,(67379/200000)⟩, ⟨areaIndex (2,3,4),false,(293919/1000000)⟩, ⟨areaIndex (3,4,5),false,(22063/40000)⟩,
   ⟨areaIndex (2,3,5),false,(687007/1000000)⟩, ⟨areaIndex (4,8,9),true,(16353/50000)⟩, ⟨areaIndex (3,5,9),true,(421211/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[113, 6, 57, 145, 42, 54],⟨areaIndex (4,7,9),true,(14547/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[66, 4, 21, 146, 148, 139, 48],⟨areaIndex (3,7,9),true,(25549/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[10, 134, 139, 34, 19, 18, 82],⟨areaIndex (0,2,8),true,(334543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[11, 135, 140, 35, 159, 17],⟨areaIndex (1,5,8),true,(613/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[12, 136, 141, 36, 11, 13],⟨areaIndex (2,3,8),false,(100979/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[13, 137, 142, 37, 155, 118],⟨areaIndex (2,4,8),false,(70541/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[14, 138, 143, 38, 19, 61],⟨areaIndex (2,5,8),true,(194659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[15, 139, 144, 39, 47, 41],⟨areaIndex (3,8,9),false,(72663/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[16, 140, 145, 40, 146, 116],⟨areaIndex (4,8,9),false,(542821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[17, 141, 146, 41, 20, 63],⟨areaIndex (5,8,9),true,(3787/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[2, 136, 8, 12, 166, 6, 40],⟨areaIndex (1,5,7),true,(87519/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[119, 1, 21, 143, 23, 149],⟨areaIndex (3,4,8),true,(26349/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(26349/200000)⟩, ⟨areaIndex (1,5,7),true,(87519/500000)⟩, ⟨areaIndex (5,8,9),true,(3787/20000)⟩,
   ⟨areaIndex (4,8,9),false,(542821/1000000)⟩, ⟨areaIndex (3,8,9),false,(72663/125000)⟩, ⟨areaIndex (2,5,8),true,(194659/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(70541/125000)⟩, ⟨areaIndex (2,3,8),false,(100979/200000)⟩, ⟨areaIndex (1,5,8),true,(613/5000)⟩,
   ⟨areaIndex (0,2,8),true,(334543/1000000)⟩, ⟨areaIndex (3,7,9),true,(25549/200000)⟩, ⟨areaIndex (4,7,9),true,(14547/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[120, 2, 22, 144, 120],⟨areaIndex (5,8,9),false,(422599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[4, 139, 12, 16, 29, 10, 179],⟨areaIndex (0,2,7),true,(214087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[5, 140, 13, 17, 69, 7, 45],⟨areaIndex (2,5,7),true,(9119/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[6, 141, 14, 18, 69, 5],⟨areaIndex (5,7,9),true,(80417/500000)⟩⟩,
   .regular ⟨.polynomial 28,[36, 21],⟨areaIndex (2,4,5),true,(716183/1000000)⟩⟩, .regular ⟨.polynomial 29,[22, 143],⟨areaIndex (4,5,9),true,(175727/250000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 183, 173],⟨areaIndex (0,1,3),true,(176303/500000)⟩⟩, .regular ⟨.polynomial 31,[5, 184, 43],⟨areaIndex (0,2,3),true,(202781/500000)⟩⟩,
   .regular ⟨.polynomial 58,[185, 39, 18],⟨areaIndex (0,3,9),true,(197161/500000)⟩⟩, .regular ⟨.polynomial 32,[174, 17, 153],⟨areaIndex (1,4,5),true,(1543/5000)⟩⟩,
   .regular ⟨.polynomial 33,[46, 7, 45],⟨areaIndex (2,3,5),true,(46601/100000)⟩⟩, .regular ⟨.polynomial 59,[18, 43, 25],⟨areaIndex (2,3,7),false,(7501/25000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(7501/25000)⟩, ⟨areaIndex (2,3,5),true,(46601/100000)⟩, ⟨areaIndex (1,4,5),true,(1543/5000)⟩,
   ⟨areaIndex (0,3,9),true,(197161/500000)⟩, ⟨areaIndex (0,2,3),true,(202781/500000)⟩, ⟨areaIndex (0,1,3),true,(176303/500000)⟩,
   ⟨areaIndex (4,5,9),true,(175727/250000)⟩, ⟨areaIndex (2,4,5),true,(716183/1000000)⟩, ⟨areaIndex (5,7,9),true,(80417/500000)⟩,
   ⟨areaIndex (2,5,7),true,(9119/40000)⟩, ⟨areaIndex (0,2,7),true,(214087/1000000)⟩, ⟨areaIndex (5,8,9),false,(422599/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 60,[169, 44, 27],⟨areaIndex (2,4,8),true,(13097/40000)⟩⟩, .regular ⟨.polynomial 34,[13, 162, 157],⟨areaIndex (3,4,5),true,(63549/200000)⟩⟩,
   .regular ⟨.polynomial 35,[49, 24, 10],⟨areaIndex (3,5,9),true,(428139/1000000)⟩⟩, .regular ⟨.polynomial 36,[29, 25, 153],⟨areaIndex (3,8,9),true,(12773/40000)⟩⟩,
   .regular ⟨.polynomial 37,[31, 27, 154],⟨areaIndex (4,8,9),true,(168763/500000)⟩⟩, .regular ⟨.polynomial 61,[199, 176, 9, 186, 152],⟨areaIndex (1,2,3),true,(46593/500000)⟩⟩,
   .regular ⟨.polynomial 38,[200, 13, 110, 73, 154],⟨areaIndex (1,2,5),true,(111637/1000000)⟩⟩, .regular ⟨.polynomial 39,[111, 73, 197, 14, 155],⟨areaIndex (2,5,9),true,(13827/125000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 74, 189, 15, 144],⟨areaIndex (1,2,4),true,(118747/1000000)⟩⟩, .regular ⟨.polynomial 40,[183, 1, 180, 16, 42],⟨areaIndex (2,4,9),true,(116017/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[4, 7, 190, 181, 43],⟨areaIndex (1,3,9),true,(115597/1000000)⟩⟩, .regular ⟨.polynomial 42,[18, 173, 1, 9, 143],⟨areaIndex (2,3,4),true,(30697/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(30697/250000)⟩, ⟨areaIndex (1,3,9),true,(115597/1000000)⟩, ⟨areaIndex (2,4,9),true,(116017/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(118747/1000000)⟩, ⟨areaIndex (2,5,9),true,(13827/125000)⟩, ⟨areaIndex (1,2,5),true,(111637/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(46593/500000)⟩, ⟨areaIndex (4,8,9),true,(168763/500000)⟩, ⟨areaIndex (3,8,9),true,(12773/40000)⟩,
   ⟨areaIndex (3,5,9),true,(428139/1000000)⟩, ⟨areaIndex (3,4,5),true,(63549/200000)⟩, ⟨areaIndex (2,4,8),true,(13097/40000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 42,[43, 144, 2, 10, 19],⟨areaIndex (3,4,9),false,(18397/62500)⟩⟩, .regular ⟨.polynomial 43,[117, 43, 201, 22, 150],⟨areaIndex (0,5,7),true,(178769/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[118, 20, 202, 6, 151],⟨areaIndex (0,5,9),true,(128731/500000)⟩⟩, .regular ⟨.polynomial 6,[195, 171, 17, 176, 47],⟨areaIndex (1,5,8),true,(123681/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[17, 172, 23, 177, 48],⟨areaIndex (2,5,8),true,(199327/1000000)⟩⟩, .regular ⟨.polynomial 45,[50, 149, 9, 15, 24],⟨areaIndex (3,5,9),false,(379627/500000)⟩⟩,
   .regular ⟨.polynomial 8,[179, 24, 15, 174, 50],⟨areaIndex (5,8,9),true,(190703/1000000)⟩⟩, .regular ⟨.polynomial 9,[180, 14, 15, 175, 30],⟨areaIndex (3,4,8),true,(144551/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[22, 210, 26, 214, 65, 124, 168],⟨areaIndex (1,5,9),true,(161803/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 7, 19, 31, 28, 210, 54],⟨areaIndex (0,4,7),true,(227917/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[55, 165, 10, 7, 20, 212, 29],⟨areaIndex (0,3,9),false,(4743/6250)⟩⟩, .regular ⟨.polynomial 63,[11, 8, 21, 213, 30, 26, 56],⟨areaIndex (0,4,9),true,(500097/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(500097/1000000)⟩, ⟨areaIndex (0,3,9),false,(4743/6250)⟩, ⟨areaIndex (0,4,7),true,(227917/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(161803/1000000)⟩, ⟨areaIndex (3,4,8),true,(144551/1000000)⟩, ⟨areaIndex (5,8,9),true,(190703/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(379627/500000)⟩, ⟨areaIndex (2,5,8),true,(199327/1000000)⟩, ⟨areaIndex (1,5,8),true,(123681/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(128731/500000)⟩, ⟨areaIndex (0,5,7),true,(178769/1000000)⟩, ⟨areaIndex (3,4,9),false,(18397/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 64,[12, 3, 22, 205, 31, 13, 57],⟨areaIndex (1,4,9),true,(96219/500000)⟩⟩, .regular ⟨.polynomial 49,[168, 58, 213, 196, 10, 13, 31],⟨areaIndex (0,2,3),false,(778339/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[55, 16, 176, 33, 7, 195, 44],⟨areaIndex (5,7,9),true,(170639/1000000)⟩⟩, .regular ⟨.polynomial 50,[32, 36, 206, 131, 216, 20, 60],⟨areaIndex (0,1,7),true,(5309/31250)⟩⟩,
   .regular ⟨.polynomial 51,[26, 53, 25, 197, 190, 37, 160],⟨areaIndex (2,3,7),true,(107949/1000000)⟩⟩, .regular ⟨.polynomial 65,[198, 190, 73, 27, 28, 76, 62],⟨areaIndex (4,7,8),true,(2004/15625)⟩⟩,
   .regular ⟨.polynomial 66,[199, 27, 55, 28, 20, 77, 63],⟨areaIndex (4,7,9),true,(125113/1000000)⟩⟩, .regular ⟨.polynomial 67,[225, 53, 212, 220, 221, 210, 31],⟨areaIndex (0,1,9),true,(97247/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[220, 54, 38, 221, 17, 195, 175],⟨areaIndex (3,5,7),true,(35493/250000)⟩⟩, .regular ⟨.polynomial 52,[221, 29, 18, 13, 9, 194, 165],⟨areaIndex (0,3,8),true,(41017/200000)⟩⟩,
   .regular ⟨.polynomial 68,[39, 190, 214, 221, 226, 14, 180],⟨areaIndex (1,4,8),true,(48717/500000)⟩⟩, .regular ⟨.polynomial 15,[42, 185, 27, 5, 25, 64, 167],⟨areaIndex (2,7,8),true,(55033/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(55033/500000)⟩, ⟨areaIndex (1,4,8),true,(48717/500000)⟩, ⟨areaIndex (0,3,8),true,(41017/200000)⟩,
   ⟨areaIndex (3,5,7),true,(35493/250000)⟩, ⟨areaIndex (0,1,9),true,(97247/1000000)⟩, ⟨areaIndex (4,7,9),true,(125113/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(2004/15625)⟩, ⟨areaIndex (2,3,7),true,(107949/1000000)⟩, ⟨areaIndex (0,1,7),true,(5309/31250)⟩,
   ⟨areaIndex (5,7,9),true,(170639/1000000)⟩, ⟨areaIndex (0,2,3),false,(778339/1000000)⟩, ⟨areaIndex (1,4,9),true,(96219/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 54,[40, 186, 2, 61, 57, 58, 55],⟨areaIndex (0,7,9),true,(49407/250000)⟩⟩, .regular ⟨.polynomial 55,[9, 226, 216],⟨areaIndex (0,1,3),true,(22243/62500)⟩⟩,
   .regular ⟨.polynomial 18,[48, 227, 9],⟨areaIndex (0,2,3),true,(103759/250000)⟩⟩, .regular ⟨.polynomial 56,[49, 17, 208],⟨areaIndex (0,2,4),true,(133751/250000)⟩⟩,
   .regular ⟨.polynomial 69,[18, 3, 9],⟨areaIndex (0,4,9),true,(275329/500000)⟩⟩, .regular ⟨.polynomial 20,[6, 25, 197],⟨areaIndex (1,4,5),true,(62823/200000)⟩⟩,
   .regular ⟨.polynomial 57,[13, 51, 9],⟨areaIndex (2,3,5),true,(59737/125000)⟩⟩, .regular ⟨.polynomial 22,[23, 204, 199],⟨areaIndex (3,4,5),true,(330551/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 66, 17],⟨areaIndex (3,5,9),true,(110089/250000)⟩⟩, .regular ⟨.polynomial 24,[15, 14, 195],⟨areaIndex (4,8,9),true,(346369/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (2,3,5),false,(669449/1000000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (3,4,5),false,(65263/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(65263/125000)⟩, ⟨areaIndex (2,3,5),false,(669449/1000000)⟩, ⟨areaIndex (4,8,9),true,(346369/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(110089/250000)⟩, ⟨areaIndex (3,4,5),true,(330551/1000000)⟩, ⟨areaIndex (2,3,5),true,(59737/125000)⟩,
   ⟨areaIndex (1,4,5),true,(62823/200000)⟩, ⟨areaIndex (0,4,9),true,(275329/500000)⟩, ⟨areaIndex (0,2,4),true,(133751/250000)⟩,
   ⟨areaIndex (0,2,3),true,(103759/250000)⟩, ⟨areaIndex (0,1,3),true,(22243/62500)⟩, ⟨areaIndex (0,7,9),true,(49407/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 27,[36],⟨areaIndex (2,4,5),false,(219303/250000)⟩⟩, .regular ⟨.polynomial 27,[56],⟨areaIndex (2,3,4),false,(283817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[24, 21, 239, 60, 238, 57, 6],⟨areaIndex (4,5,7),true,(43177/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[25, 22, 240, 61, 236, 34, 212],⟨areaIndex (5,7,8),true,(13213/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[29, 74, 15, 241, 239, 32, 6],⟨areaIndex (4,7,8),true,(5499/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[197, 209, 238, 240, 242, 216, 20],⟨areaIndex (3,7,8),true,(98869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[194, 21, 67, 233, 235, 225, 46],⟨areaIndex (2,7,9),true,(47327/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 22, 64, 26, 249, 17, 247],⟨areaIndex (0,1,7),true,(45631/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[9, 23, 65, 27, 9],⟨areaIndex (2,5,7),false,(52441/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[75, 4, 21, 226, 228, 219, 53],⟨areaIndex (3,7,9),true,(130297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[10, 214, 219, 38, 19, 18, 162],⟨areaIndex (0,2,8),true,(10901/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[11, 215, 220, 39, 239, 17],⟨areaIndex (1,5,8),true,(26329/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(26329/200000)⟩, ⟨areaIndex (0,2,8),true,(10901/31250)⟩, ⟨areaIndex (3,7,9),true,(130297/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(52441/125000)⟩, ⟨areaIndex (0,1,7),true,(45631/250000)⟩, ⟨areaIndex (2,7,9),true,(47327/500000)⟩,
   ⟨areaIndex (3,7,8),true,(98869/1000000)⟩, ⟨areaIndex (4,7,8),true,(5499/40000)⟩, ⟨areaIndex (5,7,8),true,(13213/125000)⟩,
   ⟨areaIndex (4,5,7),true,(43177/125000)⟩, ⟨areaIndex (2,3,4),false,(283817/1000000)⟩, ⟨areaIndex (2,4,5),false,(219303/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[12, 216, 221, 40, 10, 13],⟨areaIndex (2,3,8),false,(481513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[13, 217, 222, 41, 49, 12],⟨areaIndex (2,4,8),false,(542833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[14, 218, 223, 42, 19, 69],⟨areaIndex (2,5,8),true,(42539/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[15, 219, 224, 43, 50, 45],⟨areaIndex (3,8,9),false,(541201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[16, 220, 225, 44, 226, 196],⟨areaIndex (4,8,9),false,(65737/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[17, 221, 226, 45, 20, 71],⟨areaIndex (5,8,9),true,(50911/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[2, 216, 8, 12, 246, 6, 45],⟨areaIndex (1,5,7),true,(37511/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[199, 1, 21, 223, 255, 52],⟨areaIndex (0,5,8),true,(599/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[200, 2, 22, 224, 24, 230],⟨areaIndex (3,4,8),true,(73067/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[201, 3, 23, 225, 201],⟨areaIndex (5,8,9),false,(40329/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[5, 220, 39, 17, 30, 11, 260],⟨areaIndex (0,2,7),true,(58007/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[6, 221, 40, 18, 78, 8, 63],⟨areaIndex (2,5,7),true,(24199/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(24199/100000)⟩, ⟨areaIndex (0,2,7),true,(58007/250000)⟩, ⟨areaIndex (5,8,9),false,(40329/100000)⟩,
   ⟨areaIndex (3,4,8),true,(73067/500000)⟩, ⟨areaIndex (0,5,8),true,(599/6250)⟩, ⟨areaIndex (1,5,7),true,(37511/200000)⟩,
   ⟨areaIndex (5,8,9),true,(50911/250000)⟩, ⟨areaIndex (4,8,9),false,(65737/125000)⟩, ⟨areaIndex (3,8,9),false,(541201/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(42539/200000)⟩, ⟨areaIndex (2,4,8),false,(542833/1000000)⟩, ⟨areaIndex (2,3,8),false,(481513/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,4,9, false⟩,[7, 222, 41, 19, 7],⟨areaIndex (4,7,9),false,(295421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[8, 223, 42, 20, 79, 7],⟨areaIndex (5,7,9),true,(691/4000)⟩⟩,
   .support 70 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [36, 215] ⟨areaIndex (0,1,4),true,(213029/1000000)⟩, .regular ⟨.polynomial 28,[39, 23],⟨areaIndex (2,4,5),true,(36131/50000)⟩⟩,
   .regular ⟨.polynomial 29,[24, 226],⟨areaIndex (4,5,9),true,(352777/500000)⟩⟩, .regular ⟨.polynomial 30,[21, 266, 256],⟨areaIndex (0,1,3),true,(92131/250000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 267, 49],⟨areaIndex (0,2,3),true,(432977/1000000)⟩⟩, .regular ⟨.polynomial 71,[266, 11, 235],⟨areaIndex (0,4,5),true,(3523/12500)⟩⟩,
   .regular ⟨.polynomial 32,[45, 20, 236],⟨areaIndex (1,4,5),true,(322079/1000000)⟩⟩, .regular ⟨.polynomial 33,[52, 9, 48],⟨areaIndex (2,3,5),true,(491911/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[251, 46, 29],⟨areaIndex (2,4,8),true,(340541/1000000)⟩⟩, .regular ⟨.polynomial 34,[14, 244, 239],⟨areaIndex (3,4,5),true,(166067/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(166067/500000)⟩, ⟨areaIndex (2,4,8),true,(340541/1000000)⟩, ⟨areaIndex (2,3,5),true,(491911/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(322079/1000000)⟩, ⟨areaIndex (0,4,5),true,(3523/12500)⟩, ⟨areaIndex (0,2,3),true,(432977/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(92131/250000)⟩, ⟨areaIndex (4,5,9),true,(352777/500000)⟩, ⟨areaIndex (2,4,5),true,(36131/50000)⟩,
   ⟨areaIndex (0,1,4),true,(213029/1000000)⟩, ⟨areaIndex (5,7,9),true,(691/4000)⟩, ⟨areaIndex (4,7,9),false,(295421/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[51, 26, 10],⟨areaIndex (3,5,9),true,(445019/1000000)⟩⟩, .regular ⟨.polynomial 36,[31, 27, 235],⟨areaIndex (3,8,9),true,(161083/500000)⟩⟩,
   .regular ⟨.polynomial 37,[33, 55, 236],⟨areaIndex (4,8,9),true,(88897/250000)⟩⟩, .regular ⟨.polynomial 61,[281, 258, 8, 268, 234],⟨areaIndex (1,2,3),true,(98311/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[282, 12, 192, 79, 236],⟨areaIndex (1,2,5),true,(28453/250000)⟩⟩, .regular ⟨.polynomial 39,[193, 79, 279, 13, 237],⟨areaIndex (2,5,9),true,(28237/250000)⟩⟩,
   .regular ⟨.polynomial 72,[2, 14, 1, 78, 43],⟨areaIndex (1,2,4),true,(63497/500000)⟩⟩, .regular ⟨.polynomial 40,[79, 1, 262, 15, 44],⟨areaIndex (2,4,9),true,(121103/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[4, 7, 272, 263, 45],⟨areaIndex (1,3,9),true,(62193/500000)⟩⟩, .regular ⟨.polynomial 73,[18, 6, 280, 68, 236],⟨areaIndex (1,4,8),true,(133/1250)⟩⟩,
   .regular ⟨.polynomial 42,[18, 256, 2, 10, 226],⟨areaIndex (2,3,4),true,(31871/250000)⟩⟩, .regular ⟨.polynomial 42,[45, 227, 3, 11, 19],⟨areaIndex (3,4,9),false,(137651/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(137651/500000)⟩, ⟨areaIndex (2,3,4),true,(31871/250000)⟩, ⟨areaIndex (1,4,8),true,(133/1250)⟩,
   ⟨areaIndex (1,3,9),true,(62193/500000)⟩, ⟨areaIndex (2,4,9),true,(121103/1000000)⟩, ⟨areaIndex (1,2,4),true,(63497/500000)⟩,
   ⟨areaIndex (2,5,9),true,(28237/250000)⟩, ⟨areaIndex (1,2,5),true,(28453/250000)⟩, ⟨areaIndex (1,2,3),true,(98311/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(88897/250000)⟩, ⟨areaIndex (3,8,9),true,(161083/500000)⟩, ⟨areaIndex (3,5,9),true,(445019/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 74,[200, 12, 16, 14, 47],⟨areaIndex (0,3,5),true,(131841/500000)⟩⟩, .regular ⟨.polynomial 43,[201, 46, 17, 25, 48],⟨areaIndex (0,5,7),true,(187609/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[202, 254, 18, 35, 49],⟨areaIndex (0,5,8),true,(19583/200000)⟩⟩, .regular ⟨.polynomial 44,[203, 22, 19, 9, 50],⟨areaIndex (0,5,9),true,(65173/250000)⟩⟩,
   .regular ⟨.polynomial 6,[280, 256, 19, 261, 52],⟨areaIndex (1,5,8),true,(16633/125000)⟩⟩, .regular ⟨.polynomial 7,[19, 257, 25, 262, 53],⟨areaIndex (2,5,8),true,(108169/500000)⟩⟩,
   .regular ⟨.polynomial 45,[55, 234, 12, 18, 26],⟨areaIndex (3,5,9),false,(364371/500000)⟩⟩, .regular ⟨.polynomial 8,[264, 26, 18, 259, 55],⟨areaIndex (5,8,9),true,(102473/500000)⟩⟩,
   .regular ⟨.polynomial 76,[47, 31, 273, 30, 53],⟨areaIndex (2,7,9),false,(62459/200000)⟩⟩, .regular ⟨.polynomial 9,[266, 18, 19, 261, 35],⟨areaIndex (3,4,8),true,(39073/250000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 8, 22, 35, 30, 295, 59],⟨areaIndex (0,4,7),true,(251229/1000000)⟩⟩, .regular ⟨.polynomial 63,[60, 250, 12, 7, 23, 297, 31],⟨areaIndex (0,3,9),false,(9083/12500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,9),false,(9083/12500)⟩, ⟨areaIndex (0,4,7),true,(251229/1000000)⟩, ⟨areaIndex (3,4,8),true,(39073/250000)⟩,
   ⟨areaIndex (2,7,9),false,(62459/200000)⟩, ⟨areaIndex (5,8,9),true,(102473/500000)⟩, ⟨areaIndex (3,5,9),false,(364371/500000)⟩,
   ⟨areaIndex (2,5,8),true,(108169/500000)⟩, ⟨areaIndex (1,5,8),true,(16633/125000)⟩, ⟨areaIndex (0,5,9),true,(65173/250000)⟩,
   ⟨areaIndex (0,5,8),true,(19583/200000)⟩, ⟨areaIndex (0,5,7),true,(187609/1000000)⟩, ⟨areaIndex (0,3,5),true,(131841/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 77,[32, 76, 28, 289, 212, 83, 256],⟨areaIndex (1,5,9),true,(85173/500000)⟩⟩, .regular ⟨.polynomial 64,[14, 0, 25, 290, 33, 16, 62],⟨areaIndex (1,4,9),true,(53211/250000)⟩⟩,
   .regular ⟨.polynomial 49,[253, 63, 30, 281, 10, 15, 33],⟨areaIndex (0,2,3),false,(150169/200000)⟩⟩, .regular ⟨.polynomial 13,[59, 19, 261, 35, 7, 280, 49],⟨areaIndex (5,7,9),true,(36499/200000)⟩⟩,
   .regular ⟨.polynomial 50,[34, 40, 291, 216, 301, 23, 65],⟨areaIndex (0,1,7),true,(93891/500000)⟩⟩, .regular ⟨.polynomial 51,[29, 58, 28, 282, 275, 41, 245],⟨areaIndex (2,3,7),true,(113129/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[283, 275, 78, 30, 31, 81, 67],⟨areaIndex (4,7,8),true,(69873/500000)⟩⟩, .regular ⟨.polynomial 66,[284, 30, 60, 31, 23, 82, 68],⟨areaIndex (4,7,9),true,(26893/200000)⟩⟩,
   .regular ⟨.polynomial 14,[36, 58, 39, 305, 16, 279, 259],⟨areaIndex (3,5,7),true,(71911/500000)⟩⟩, .regular ⟨.polynomial 52,[37, 31, 17, 11, 76, 278, 249],⟨areaIndex (0,3,8),true,(108439/500000)⟩⟩,
   .regular ⟨.polynomial 15,[42, 268, 28, 3, 26, 66, 250],⟨areaIndex (2,7,8),true,(56837/500000)⟩⟩, .regular ⟨.polynomial 54,[40, 269, 1, 64, 60, 61, 58],⟨areaIndex (0,7,9),true,(55163/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(55163/250000)⟩, ⟨areaIndex (2,7,8),true,(56837/500000)⟩, ⟨areaIndex (0,3,8),true,(108439/500000)⟩,
   ⟨areaIndex (3,5,7),true,(71911/500000)⟩, ⟨areaIndex (4,7,9),true,(26893/200000)⟩, ⟨areaIndex (4,7,8),true,(69873/500000)⟩,
   ⟨areaIndex (2,3,7),true,(113129/1000000)⟩, ⟨areaIndex (0,1,7),true,(93891/500000)⟩, ⟨areaIndex (5,7,9),true,(36499/200000)⟩,
   ⟨areaIndex (0,2,3),false,(150169/200000)⟩, ⟨areaIndex (1,4,9),true,(53211/250000)⟩, ⟨areaIndex (1,5,9),true,(85173/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 55,[7, 309, 299],⟨areaIndex (0,1,3),true,(186891/500000)⟩⟩, .regular ⟨.polynomial 18,[50, 310, 7],⟨areaIndex (0,2,3),true,(438157/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[51, 15, 291],⟨areaIndex (0,2,4),true,(576257/1000000)⟩⟩, .regular ⟨.polynomial 78,[310, 24, 279],⟨areaIndex (0,4,5),true,(56783/200000)⟩⟩,
   .regular ⟨.polynomial 69,[17, 4, 8],⟨areaIndex (0,4,9),true,(303173/500000)⟩⟩, .regular ⟨.polynomial 20,[31, 24, 281],⟨areaIndex (1,4,5),true,(20779/62500)⟩⟩,
   .regular ⟨.polynomial 57,[12, 54, 9],⟨areaIndex (2,3,5),true,(498941/1000000)⟩⟩, .regular ⟨.polynomial 57,[80, 13, 10],⟨areaIndex (2,5,7),false,(206249/500000)⟩⟩,
   .regular ⟨.polynomial 79,[0, 23, 16],⟨areaIndex (2,5,9),false,(271149/500000)⟩⟩, .regular ⟨.polynomial 22,[23, 290, 285],⟨areaIndex (3,4,5),true,(85573/250000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 72, 18],⟨areaIndex (3,5,9),true,(228307/500000)⟩⟩, .regular ⟨.polynomial 24,[16, 15, 281],⟨areaIndex (4,8,9),true,(367211/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(367211/1000000)⟩, ⟨areaIndex (3,5,9),true,(228307/500000)⟩, ⟨areaIndex (3,4,5),true,(85573/250000)⟩,
   ⟨areaIndex (2,5,9),false,(271149/500000)⟩, ⟨areaIndex (2,5,7),false,(206249/500000)⟩, ⟨areaIndex (2,3,5),true,(498941/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(20779/62500)⟩, ⟨areaIndex (0,4,9),true,(303173/500000)⟩, ⟨areaIndex (0,4,5),true,(56783/200000)⟩,
   ⟨areaIndex (0,2,4),true,(576257/1000000)⟩, ⟨areaIndex (0,2,3),true,(438157/1000000)⟩, ⟨areaIndex (0,1,3),true,(186891/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.support 80 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [11, 24] ⟨areaIndex (0,1,9),true,(108283/1000000)⟩, .regular ⟨.polynomial 25,[9],⟨areaIndex (0,2,5),true,(56783/200000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (2,3,5),false,(164427/250000)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (3,4,5),false,(501059/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[41],⟨areaIndex (2,4,5),false,(218129/250000)⟩⟩, .regular ⟨.polynomial 27,[61],⟨areaIndex (2,3,4),false,(13869/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[27, 24, 327, 67, 14, 62, 8],⟨areaIndex (4,5,7),true,(356293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[28, 25, 328, 68, 40, 37, 300],⟨areaIndex (5,7,8),true,(109017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[32, 82, 20, 329, 327, 34, 8],⟨areaIndex (4,7,8),true,(73657/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[285, 297, 42, 328, 330, 304, 24],⟨areaIndex (3,7,8),true,(99091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[282, 25, 75, 321, 323, 313, 52],⟨areaIndex (2,7,9),true,(94873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 26, 71, 29, 337, 22, 335],⟨areaIndex (0,1,7),true,(196307/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(196307/1000000)⟩, ⟨areaIndex (2,7,9),true,(94873/1000000)⟩, ⟨areaIndex (3,7,8),true,(99091/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(73657/500000)⟩, ⟨areaIndex (5,7,8),true,(109017/1000000)⟩, ⟨areaIndex (4,5,7),true,(356293/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(13869/50000)⟩, ⟨areaIndex (2,4,5),false,(218129/250000)⟩, ⟨areaIndex (3,4,5),false,(501059/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(164427/250000)⟩, ⟨areaIndex (0,2,5),true,(56783/200000)⟩, ⟨areaIndex (0,1,9),true,(108283/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[82, 3, 25, 313, 315, 306, 58],⟨areaIndex (3,7,9),true,(132261/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[9, 301, 306, 39, 23, 22, 11],⟨areaIndex (0,2,8),true,(91701/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[10, 302, 307, 40, 49, 22],⟨areaIndex (0,5,8),true,(101637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[11, 303, 308, 41, 327, 21],⟨areaIndex (1,5,8),true,(7029/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[12, 304, 309, 42, 10, 13],⟨areaIndex (2,3,8),false,(232521/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[13, 305, 310, 43, 54, 12],⟨areaIndex (2,4,8),false,(104993/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[14, 306, 311, 44, 23, 74],⟨areaIndex (2,5,8),true,(22673/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[15, 307, 312, 45, 55, 48],⟨areaIndex (3,8,9),false,(509321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[16, 308, 313, 46, 314, 284],⟨areaIndex (4,8,9),false,(512591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[17, 309, 314, 47, 22, 76],⟨areaIndex (5,8,9),true,(107853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[2, 304, 9, 12, 334, 6, 45],⟨areaIndex (1,5,7),true,(39659/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[287, 1, 23, 311, 25, 317],⟨areaIndex (3,4,8),true,(79713/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(79713/500000)⟩, ⟨areaIndex (1,5,7),true,(39659/200000)⟩, ⟨areaIndex (5,8,9),true,(107853/500000)⟩,
   ⟨areaIndex (4,8,9),false,(512591/1000000)⟩, ⟨areaIndex (3,8,9),false,(509321/1000000)⟩, ⟨areaIndex (2,5,8),true,(22673/100000)⟩,
   ⟨areaIndex (2,4,8),false,(104993/200000)⟩, ⟨areaIndex (2,3,8),false,(232521/500000)⟩, ⟨areaIndex (1,5,8),true,(7029/50000)⟩,
   ⟨areaIndex (0,5,8),true,(101637/1000000)⟩, ⟨areaIndex (0,2,8),true,(91701/250000)⟩, ⟨areaIndex (3,7,9),true,(132261/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[288, 2, 24, 312, 288],⟨areaIndex (5,8,9),false,(23903/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[4, 307, 41, 16, 34, 11, 347],⟨areaIndex (0,2,7),true,(252503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[5, 308, 42, 17, 82, 7, 68],⟨areaIndex (2,5,7),true,(253409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[6, 309, 43, 18, 82, 5],⟨areaIndex (5,7,9),true,(92297/500000)⟩⟩,
   .support 70 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1156/625)⟩ [39, 301] ⟨areaIndex (0,1,4),true,(11187/50000)⟩, .regular ⟨.polynomial 28,[42, 21],⟨areaIndex (2,4,5),true,(729541/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 312],⟨areaIndex (4,5,9),true,(708867/1000000)⟩⟩, .regular ⟨.polynomial 30,[19, 352, 342],⟨areaIndex (0,1,3),true,(382307/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 353, 50],⟨areaIndex (0,2,3),true,(57329/125000)⟩⟩, .regular ⟨.polynomial 71,[352, 18, 321],⟨areaIndex (0,4,5),true,(287637/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[345, 11, 49],⟨areaIndex (1,3,5),true,(435117/1000000)⟩⟩, .regular ⟨.polynomial 32,[73, 19, 323],⟨areaIndex (1,4,5),true,(16999/50000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(16999/50000)⟩, ⟨areaIndex (1,3,5),true,(435117/1000000)⟩, ⟨areaIndex (0,4,5),true,(287637/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(57329/125000)⟩, ⟨areaIndex (0,1,3),true,(382307/1000000)⟩, ⟨areaIndex (4,5,9),true,(708867/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(729541/1000000)⟩, ⟨areaIndex (0,1,4),true,(11187/50000)⟩, ⟨areaIndex (5,7,9),true,(92297/500000)⟩,
   ⟨areaIndex (2,5,7),true,(253409/1000000)⟩, ⟨areaIndex (0,2,7),true,(252503/1000000)⟩, ⟨areaIndex (5,8,9),false,(23903/62500)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 33,[54, 9, 51],⟨areaIndex (2,3,5),true,(12759/25000)⟩⟩, .regular ⟨.polynomial 60,[338, 50, 28],⟨areaIndex (2,4,8),true,(88497/250000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 331, 326],⟨areaIndex (3,4,5),true,(172713/500000)⟩⟩, .regular ⟨.polynomial 35,[54, 26, 11],⟨areaIndex (3,5,9),true,(460677/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[30, 27, 322],⟨areaIndex (3,8,9),true,(5068/15625)⟩⟩, .regular ⟨.polynomial 37,[32, 57, 323],⟨areaIndex (4,8,9),true,(374779/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[368, 12, 40, 83, 322],⟨areaIndex (1,2,5),true,(5893/50000)⟩⟩, .regular ⟨.polynomial 39,[41, 83, 365, 13, 323],⟨areaIndex (2,5,9),true,(57981/500000)⟩⟩,
   .regular ⟨.polynomial 2,[1, 84, 357, 14, 47],⟨areaIndex (1,2,4),true,(15143/100000)⟩⟩, .regular ⟨.polynomial 40,[82, 1, 348, 15, 42],⟨areaIndex (2,4,9),true,(62817/500000)⟩⟩,
   .regular ⟨.polynomial 73,[17, 4, 365, 68, 321],⟨areaIndex (1,4,8),true,(58881/500000)⟩⟩, .regular ⟨.polynomial 42,[17, 341, 1, 8, 311],⟨areaIndex (2,3,4),true,(8251/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(8251/62500)⟩, ⟨areaIndex (1,4,8),true,(58881/500000)⟩, ⟨areaIndex (2,4,9),true,(62817/500000)⟩,
   ⟨areaIndex (1,2,4),true,(15143/100000)⟩, ⟨areaIndex (2,5,9),true,(57981/500000)⟩, ⟨areaIndex (1,2,5),true,(5893/50000)⟩,
   ⟨areaIndex (4,8,9),true,(374779/1000000)⟩, ⟨areaIndex (3,8,9),true,(5068/15625)⟩, ⟨areaIndex (3,5,9),true,(460677/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(172713/500000)⟩, ⟨areaIndex (2,4,8),true,(88497/250000)⟩, ⟨areaIndex (2,3,5),true,(12759/25000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 42,[42, 312, 2, 9, 18],⟨areaIndex (3,4,9),false,(260903/1000000)⟩⟩, .regular ⟨.polynomial 82,[10, 65, 343, 42, 313],⟨areaIndex (3,4,7),true,(47221/500000)⟩⟩,
   .regular ⟨.polynomial 74,[48, 11, 16, 13, 45],⟨areaIndex (0,3,5),true,(35081/125000)⟩⟩, .regular ⟨.polynomial 43,[49, 44, 17, 24, 46],⟨areaIndex (0,5,7),true,(49869/250000)⟩⟩,
   .regular ⟨.polynomial 44,[50, 21, 18, 8, 47],⟨areaIndex (0,5,9),true,(67223/250000)⟩⟩, .regular ⟨.polynomial 6,[18, 341, 17, 346, 49],⟨areaIndex (1,5,8),true,(143863/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[17, 342, 24, 347, 50],⟨areaIndex (2,5,8),true,(115067/500000)⟩⟩, .regular ⟨.polynomial 45,[52, 319, 11, 16, 25],⟨areaIndex (3,5,9),false,(352391/500000)⟩⟩,
   .regular ⟨.polynomial 8,[349, 25, 16, 344, 52],⟨areaIndex (5,8,9),true,(8683/40000)⟩⟩, .regular ⟨.polynomial 83,[43, 345, 376, 2, 39],⟨areaIndex (0,5,8),true,(423/4000)⟩⟩,
   .regular ⟨.polynomial 9,[351, 16, 17, 346, 33],⟨areaIndex (3,4,8),true,(170007/1000000)⟩⟩, .regular ⟨.polynomial 48,[11, 7, 20, 33, 29, 380, 56],⟨areaIndex (0,4,7),true,(275809/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(275809/1000000)⟩, ⟨areaIndex (3,4,8),true,(170007/1000000)⟩, ⟨areaIndex (0,5,8),true,(423/4000)⟩,
   ⟨areaIndex (5,8,9),true,(8683/40000)⟩, ⟨areaIndex (3,5,9),false,(352391/500000)⟩, ⟨areaIndex (2,5,8),true,(115067/500000)⟩,
   ⟨areaIndex (1,5,8),true,(143863/1000000)⟩, ⟨areaIndex (0,5,9),true,(67223/250000)⟩, ⟨areaIndex (0,5,7),true,(49869/250000)⟩,
   ⟨areaIndex (0,3,5),true,(35081/125000)⟩, ⟨areaIndex (3,4,7),true,(47221/500000)⟩, ⟨areaIndex (3,4,9),false,(260903/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 63,[57, 335, 12, 7, 21, 382, 30],⟨areaIndex (0,3,9),false,(43799/62500)⟩⟩, .regular ⟨.polynomial 77,[31, 60, 27, 374, 59, 83, 341],⟨areaIndex (1,5,9),true,(188499/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[337, 59, 28, 365, 9, 14, 31],⟨areaIndex (0,2,3),false,(182201/250000)⟩⟩, .regular ⟨.polynomial 13,[55, 17, 345, 33, 6, 364, 45],⟨areaIndex (5,7,9),true,(193787/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[32, 37, 375, 62, 385, 21, 61],⟨areaIndex (0,1,7),true,(20411/100000)⟩⟩, .regular ⟨.polynomial 51,[26, 54, 25, 366, 359, 38, 329],⟨areaIndex (2,3,7),true,(1177/10000)⟩⟩,
   .regular ⟨.polynomial 65,[367, 359, 79, 27, 28, 81, 63],⟨areaIndex (4,7,8),true,(75129/500000)⟩⟩, .regular ⟨.polynomial 66,[368, 27, 56, 28, 21, 82, 64],⟨areaIndex (4,7,9),true,(142439/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[34, 55, 37, 389, 15, 18, 343],⟨areaIndex (3,5,7),true,(146979/1000000)⟩⟩, .regular ⟨.polynomial 52,[35, 28, 16, 10, 76, 362, 333],⟨areaIndex (0,3,8),true,(57971/250000)⟩⟩,
   .regular ⟨.polynomial 15,[40, 352, 26, 3, 24, 62, 334],⟨areaIndex (2,7,8),true,(117447/1000000)⟩⟩, .regular ⟨.polynomial 54,[38, 353, 1, 60, 57, 58, 54],⟨areaIndex (0,7,9),true,(121673/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(121673/500000)⟩, ⟨areaIndex (2,7,8),true,(117447/1000000)⟩, ⟨areaIndex (0,3,8),true,(57971/250000)⟩,
   ⟨areaIndex (3,5,7),true,(146979/1000000)⟩, ⟨areaIndex (4,7,9),true,(142439/1000000)⟩, ⟨areaIndex (4,7,8),true,(75129/500000)⟩,
   ⟨areaIndex (2,3,7),true,(1177/10000)⟩, ⟨areaIndex (0,1,7),true,(20411/100000)⟩, ⟨areaIndex (5,7,9),true,(193787/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(182201/250000)⟩, ⟨areaIndex (1,5,9),true,(188499/1000000)⟩, ⟨areaIndex (0,3,9),false,(43799/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 55,[7, 393, 383],⟨areaIndex (0,1,3),true,(39011/100000)⟩⟩, .regular ⟨.polynomial 18,[47, 394, 7],⟨areaIndex (0,2,3),true,(463203/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[48, 14, 375],⟨areaIndex (0,2,4),true,(9708/15625)⟩⟩, .regular ⟨.polynomial 19,[396, 3, 62],⟨areaIndex (0,3,9),true,(468607/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[395, 18, 364],⟨areaIndex (0,4,5),true,(1167/4000)⟩⟩, .regular ⟨.polynomial 69,[17, 5, 9],⟨areaIndex (0,4,9),true,(330797/500000)⟩⟩,
   .regular ⟨.polynomial 84,[389, 55, 9],⟨areaIndex (1,3,5),true,(219137/500000)⟩⟩, .regular ⟨.polynomial 20,[32, 25, 367],⟨areaIndex (1,4,5),true,(2837/8000)⟩⟩,
   .regular ⟨.polynomial 57,[14, 53, 11],⟨areaIndex (2,3,5),true,(64761/125000)⟩⟩, .regular ⟨.polynomial 22,[22, 374, 369],⟨areaIndex (3,4,5),true,(356007/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 69, 18],⟨areaIndex (3,5,9),true,(473027/1000000)⟩⟩, .regular ⟨.polynomial 24,[16, 15, 365],⟨areaIndex (4,8,9),true,(385697/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(385697/1000000)⟩, ⟨areaIndex (3,5,9),true,(473027/1000000)⟩, ⟨areaIndex (3,4,5),true,(356007/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(64761/125000)⟩, ⟨areaIndex (1,4,5),true,(2837/8000)⟩, ⟨areaIndex (1,3,5),true,(219137/500000)⟩,
   ⟨areaIndex (0,4,9),true,(330797/500000)⟩, ⟨areaIndex (0,4,5),true,(1167/4000)⟩, ⟨areaIndex (0,3,9),true,(468607/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(9708/15625)⟩, ⟨areaIndex (0,2,3),true,(463203/1000000)⟩, ⟨areaIndex (0,1,3),true,(39011/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 25,[7],⟨areaIndex (0,2,5),true,(1167/4000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (2,3,5),false,(643993/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (3,4,5),false,(60239/125000)⟩⟩, .regular ⟨.polynomial 27,[39],⟨areaIndex (2,4,5),false,(54249/62500)⟩⟩,
   .regular ⟨.polynomial 27,[58],⟨areaIndex (2,3,4),false,(270459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[26, 23, 410, 63, 12, 59, 7],⟨areaIndex (4,5,7),true,(369877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[27, 24, 411, 64, 32, 35, 383],⟨areaIndex (5,7,8),true,(56279/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[371, 392, 31, 65, 15, 394, 385],⟨areaIndex (3,7,9),true,(132623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[31, 0, 20, 413, 411, 33, 8],⟨areaIndex (4,7,8),true,(158583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[369, 381, 35, 412, 414, 43, 24],⟨areaIndex (3,7,8),true,(49833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[366, 25, 71, 405, 407, 397, 50],⟨areaIndex (2,7,9),true,(23789/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 26, 68, 29, 421, 22, 419],⟨areaIndex (0,1,7),true,(209911/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(209911/1000000)⟩, ⟨areaIndex (2,7,9),true,(23789/250000)⟩, ⟨areaIndex (3,7,8),true,(49833/500000)⟩,
   ⟨areaIndex (4,7,8),true,(158583/1000000)⟩, ⟨areaIndex (3,7,9),true,(132623/1000000)⟩, ⟨areaIndex (5,7,8),true,(56279/500000)⟩,
   ⟨areaIndex (4,5,7),true,(369877/1000000)⟩, ⟨areaIndex (2,3,4),false,(270459/1000000)⟩, ⟨areaIndex (2,4,5),false,(54249/62500)⟩,
   ⟨areaIndex (3,4,5),false,(60239/125000)⟩, ⟨areaIndex (2,3,5),false,(643993/1000000)⟩, ⟨areaIndex (0,2,5),true,(1167/4000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[78, 3, 25, 397, 399, 390, 55],⟨areaIndex (3,7,9),true,(26797/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[10, 385, 390, 38, 23, 22, 12],⟨areaIndex (0,2,8),true,(97109/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[11, 386, 391, 39, 47, 21],⟨areaIndex (0,5,8),true,(55231/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[12, 387, 392, 40, 20, 19],⟨areaIndex (1,5,8),true,(76507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[13, 388, 393, 41, 11, 14],⟨areaIndex (2,3,8),false,(44763/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[14, 389, 394, 42, 53, 13],⟨areaIndex (2,4,8),false,(507499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[15, 390, 395, 43, 21, 72],⟨areaIndex (2,5,8),true,(240769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[16, 391, 396, 44, 54, 47],⟨areaIndex (3,8,9),false,(60389/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[17, 392, 397, 45, 398, 368],⟨areaIndex (4,8,9),false,(499477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[18, 393, 398, 46, 22, 74],⟨areaIndex (5,8,9),true,(228083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[2, 388, 9, 12, 27, 6, 44],⟨areaIndex (1,5,7),true,(215247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[371, 1, 23, 395, 25, 401],⟨areaIndex (3,4,8),true,(173213/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(173213/1000000)⟩, ⟨areaIndex (1,5,7),true,(215247/1000000)⟩, ⟨areaIndex (5,8,9),true,(228083/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(499477/1000000)⟩, ⟨areaIndex (3,8,9),false,(60389/125000)⟩, ⟨areaIndex (2,5,8),true,(240769/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(507499/1000000)⟩, ⟨areaIndex (2,3,8),false,(44763/100000)⟩, ⟨areaIndex (1,5,8),true,(76507/500000)⟩,
   ⟨areaIndex (0,5,8),true,(55231/500000)⟩, ⟨areaIndex (0,2,8),true,(97109/250000)⟩, ⟨areaIndex (3,7,9),true,(26797/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[372, 2, 24, 396, 372],⟨areaIndex (5,8,9),false,(181981/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[4, 391, 41, 16, 34, 11, 431],⟨areaIndex (0,2,7),true,(13781/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[5, 392, 42, 17, 80, 7, 66],⟨areaIndex (2,5,7),true,(265799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[6, 393, 43, 18, 80, 5],⟨areaIndex (5,7,9),true,(197031/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[41, 21],⟨areaIndex (2,4,5),true,(147371/200000)⟩⟩, .regular ⟨.polynomial 29,[22, 395],⟨areaIndex (4,5,9),true,(89051/125000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 435, 425],⟨areaIndex (0,1,3),true,(395911/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 436, 49],⟨areaIndex (0,2,3),true,(6079/12500)⟩⟩,
   .regular ⟨.polynomial 71,[435, 17, 404],⟨areaIndex (0,4,5),true,(148231/500000)⟩⟩, .regular ⟨.polynomial 81,[428, 10, 48],⟨areaIndex (1,3,5),true,(227613/500000)⟩⟩,
   .regular ⟨.polynomial 33,[52, 7, 49],⟨areaIndex (2,3,5),true,(265239/500000)⟩⟩, .regular ⟨.polynomial 59,[53, 48, 25],⟨areaIndex (2,3,8),true,(334813/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(334813/1000000)⟩, ⟨areaIndex (2,3,5),true,(265239/500000)⟩, ⟨areaIndex (1,3,5),true,(227613/500000)⟩,
   ⟨areaIndex (0,4,5),true,(148231/500000)⟩, ⟨areaIndex (0,2,3),true,(6079/12500)⟩, ⟨areaIndex (0,1,3),true,(395911/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(89051/125000)⟩, ⟨areaIndex (2,4,5),true,(147371/200000)⟩, ⟨areaIndex (5,7,9),true,(197031/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(265799/1000000)⟩, ⟨areaIndex (0,2,7),true,(13781/50000)⟩, ⟨areaIndex (5,8,9),false,(181981/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 60,[421, 49, 27],⟨areaIndex (2,4,8),true,(36903/100000)⟩⟩, .regular ⟨.polynomial 34,[13, 414, 409],⟨areaIndex (3,4,5),true,(359213/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[53, 25, 10],⟨areaIndex (3,5,9),true,(95599/200000)⟩⟩, .regular ⟨.polynomial 36,[29, 26, 405],⟨areaIndex (3,8,9),true,(326651/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[31, 56, 406],⟨areaIndex (4,8,9),true,(197011/500000)⟩⟩, .regular ⟨.polynomial 38,[451, 12, 40, 80, 405],⟨areaIndex (1,2,5),true,(127847/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[41, 80, 448, 13, 406],⟨areaIndex (2,5,9),true,(11931/100000)⟩⟩, .regular ⟨.polynomial 40,[79, 0, 430, 14, 41],⟨areaIndex (2,4,9),true,(32717/250000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 422, 0, 6, 392],⟨areaIndex (2,3,4),true,(13711/100000)⟩⟩, .regular ⟨.polynomial 82,[7, 61, 423, 39, 393],⟨areaIndex (3,4,7),true,(101541/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[45, 8, 13, 11, 42],⟨areaIndex (0,3,5),true,(150963/500000)⟩⟩, .regular ⟨.polynomial 43,[46, 41, 14, 20, 43],⟨areaIndex (0,5,7),true,(53777/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(53777/250000)⟩, ⟨areaIndex (0,3,5),true,(150963/500000)⟩, ⟨areaIndex (3,4,7),true,(101541/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(13711/100000)⟩, ⟨areaIndex (2,4,9),true,(32717/250000)⟩, ⟨areaIndex (2,5,9),true,(11931/100000)⟩,
   ⟨areaIndex (1,2,5),true,(127847/1000000)⟩, ⟨areaIndex (4,8,9),true,(197011/500000)⟩, ⟨areaIndex (3,8,9),true,(326651/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(95599/200000)⟩, ⟨areaIndex (3,4,5),true,(359213/1000000)⟩, ⟨areaIndex (2,4,8),true,(36903/100000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 44,[47, 18, 15, 5, 44],⟨areaIndex (0,5,9),true,(280207/1000000)⟩⟩, .regular ⟨.polynomial 85,[7, 64, 15, 22, 47],⟨areaIndex (1,5,7),true,(108533/500000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 422, 21, 427, 47],⟨areaIndex (2,5,8),true,(244571/1000000)⟩⟩, .regular ⟨.polynomial 8,[428, 21, 12, 423, 48],⟨areaIndex (5,8,9),true,(9189/40000)⟩⟩,
   .regular ⟨.polynomial 83,[38, 424, 455, 1, 34],⟨areaIndex (0,5,8),true,(115999/1000000)⟩⟩, .regular ⟨.polynomial 9,[430, 12, 13, 425, 28],⟨areaIndex (3,4,8),true,(184147/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 6, 16, 28, 25, 459, 52],⟨areaIndex (0,4,7),true,(152973/500000)⟩⟩, .regular ⟨.polynomial 86,[432, 29, 4, 460, 19, 7, 53],⟨areaIndex (0,7,8),true,(46739/250000)⟩⟩,
   .regular ⟨.polynomial 63,[54, 415, 11, 7, 18, 462, 27],⟨areaIndex (0,3,9),false,(335871/500000)⟩⟩, .regular ⟨.polynomial 13,[50, 13, 423, 28, 5, 442, 39],⟨areaIndex (5,7,9),true,(25769/125000)⟩⟩,
   .regular ⟨.polynomial 50,[27, 31, 453, 57, 463, 16, 56],⟨areaIndex (0,1,7),true,(224001/1000000)⟩⟩, .regular ⟨.polynomial 51,[21, 48, 20, 444, 437, 32, 407],⟨areaIndex (2,3,7),true,(30663/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(30663/250000)⟩, ⟨areaIndex (0,1,7),true,(224001/1000000)⟩, ⟨areaIndex (5,7,9),true,(25769/125000)⟩,
   ⟨areaIndex (0,3,9),false,(335871/500000)⟩, ⟨areaIndex (0,7,8),true,(46739/250000)⟩, ⟨areaIndex (0,4,7),true,(152973/500000)⟩,
   ⟨areaIndex (3,4,8),true,(184147/1000000)⟩, ⟨areaIndex (0,5,8),true,(115999/1000000)⟩, ⟨areaIndex (5,8,9),true,(9189/40000)⟩,
   ⟨areaIndex (2,5,8),true,(244571/1000000)⟩, ⟨areaIndex (1,5,7),true,(108533/500000)⟩, ⟨areaIndex (0,5,9),true,(280207/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 65,[445, 437, 73, 22, 23, 75, 58],⟨areaIndex (4,7,8),true,(32633/200000)⟩⟩, .regular ⟨.polynomial 66,[446, 22, 50, 23, 17, 76, 59],⟨areaIndex (4,7,9),true,(151973/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[29, 49, 32, 467, 13, 16, 421],⟨areaIndex (3,5,7),true,(30547/200000)⟩⟩, .regular ⟨.polynomial 52,[30, 23, 14, 9, 69, 440, 411],⟨areaIndex (0,3,8),true,(62293/250000)⟩⟩,
   .regular ⟨.polynomial 87,[62, 423, 17, 20, 63, 442, 34],⟨areaIndex (0,2,3),false,(351033/500000)⟩⟩, .regular ⟨.polynomial 88,[470, 24, 9, 443, 1, 3, 424],⟨areaIndex (3,7,8),true,(104413/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[37, 432, 23, 5, 22, 59, 414],⟨areaIndex (2,7,8),true,(24381/200000)⟩⟩, .regular ⟨.polynomial 54,[35, 433, 3, 56, 53, 54, 50],⟨areaIndex (0,7,9),true,(270273/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 473, 463],⟨areaIndex (0,1,3),true,(410001/1000000)⟩⟩, .regular ⟨.polynomial 18,[43, 474, 9],⟨areaIndex (0,2,3),true,(61409/125000)⟩⟩,
   .regular ⟨.polynomial 56,[44, 15, 455],⟨areaIndex (0,2,4),true,(337283/500000)⟩⟩, .regular ⟨.polynomial 19,[476, 3, 58],⟨areaIndex (0,3,9),true,(248629/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(248629/500000)⟩, ⟨areaIndex (0,2,4),true,(337283/500000)⟩, ⟨areaIndex (0,2,3),true,(61409/125000)⟩,
   ⟨areaIndex (0,1,3),true,(410001/1000000)⟩, ⟨areaIndex (0,7,9),true,(270273/1000000)⟩, ⟨areaIndex (2,7,8),true,(24381/200000)⟩,
   ⟨areaIndex (3,7,8),true,(104413/1000000)⟩, ⟨areaIndex (0,2,3),false,(351033/500000)⟩, ⟨areaIndex (0,3,8),true,(62293/250000)⟩,
   ⟨areaIndex (3,5,7),true,(30547/200000)⟩, ⟨areaIndex (4,7,9),true,(151973/1000000)⟩, ⟨areaIndex (4,7,8),true,(32633/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 78,[475, 19, 444],⟨areaIndex (0,4,5),true,(301999/1000000)⟩⟩, .regular ⟨.polynomial 69,[18, 5, 11],⟨areaIndex (0,4,9),true,(11378/15625)⟩⟩,
   .regular ⟨.polynomial 57,[14, 47, 11],⟨areaIndex (2,3,5),true,(270593/500000)⟩⟩, .regular ⟨.polynomial 89,[15, 8, 9],⟨areaIndex (2,3,8),true,(34897/100000)⟩⟩,
   .regular ⟨.polynomial 22,[22, 453, 448],⟨areaIndex (3,4,5),true,(370147/1000000)⟩⟩, .regular ⟨.polynomial 23,[14, 64, 19],⟨areaIndex (3,5,9),true,(61609/125000)⟩⟩,
   .regular ⟨.polynomial 90,[12, 65, 444],⟨areaIndex (3,8,9),true,(165699/500000)⟩⟩, .regular ⟨.polynomial 91,[73, 17, 21],⟨areaIndex (4,5,9),true,(364001/500000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 18, 446],⟨areaIndex (4,8,9),true,(204069/500000)⟩⟩, .support 80 ⟨areaIndex (0,1,3), areaIndex (0,3,9), areaIndex (0,1,9), (1023/1000)⟩ [12, 24] ⟨areaIndex (0,1,9),true,(70389/500000)⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (0,2,5),true,(301999/1000000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,3,5),false,(629853/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(629853/1000000)⟩, ⟨areaIndex (0,2,5),true,(301999/1000000)⟩, ⟨areaIndex (0,1,9),true,(70389/500000)⟩,
   ⟨areaIndex (4,8,9),true,(204069/500000)⟩, ⟨areaIndex (4,5,9),true,(364001/500000)⟩, ⟨areaIndex (3,8,9),true,(165699/500000)⟩,
   ⟨areaIndex (3,5,9),true,(61609/125000)⟩, ⟨areaIndex (3,4,5),true,(370147/1000000)⟩, ⟨areaIndex (2,3,8),true,(34897/100000)⟩,
   ⟨areaIndex (2,3,5),true,(270593/500000)⟩, ⟨areaIndex (0,4,9),true,(11378/15625)⟩, ⟨areaIndex (0,4,5),true,(301999/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 26,[9],⟨areaIndex (3,4,5),false,(229407/500000)⟩⟩, .regular ⟨.polynomial 27,[40],⟨areaIndex (2,4,5),false,(86289/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[21, 26, 491, 60, 33, 35, 463],⟨areaIndex (5,7,8),true,(23419/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[451, 472, 32, 61, 15, 474, 465],⟨areaIndex (3,7,9),true,(67823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[31, 0, 20, 493, 15, 11, 8],⟨areaIndex (4,5,7),true,(97099/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[32, 1, 21, 494, 492, 35, 8],⟨areaIndex (4,7,8),true,(86651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[446, 27, 40, 485, 487, 477, 47],⟨areaIndex (2,7,9),true,(95471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[7, 28, 64, 31, 7],⟨areaIndex (2,5,7),false,(177233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[74, 2, 25, 477, 479, 470, 13],⟨areaIndex (3,7,9),true,(68343/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[8, 465, 470, 39, 23, 22, 10],⟨areaIndex (0,2,8),true,(207941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[9, 466, 471, 40, 47, 21],⟨areaIndex (0,5,8),true,(122413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[10, 467, 472, 41, 23, 21, 46],⟨areaIndex (0,8,9),true,(415007/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(415007/1000000)⟩, ⟨areaIndex (0,5,8),true,(122413/1000000)⟩, ⟨areaIndex (0,2,8),true,(207941/500000)⟩,
   ⟨areaIndex (3,7,9),true,(68343/500000)⟩, ⟨areaIndex (2,5,7),false,(177233/500000)⟩, ⟨areaIndex (2,7,9),true,(95471/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(86651/500000)⟩, ⟨areaIndex (4,5,7),true,(97099/250000)⟩, ⟨areaIndex (3,7,9),true,(67823/500000)⟩,
   ⟨areaIndex (5,7,8),true,(23419/200000)⟩, ⟨areaIndex (2,4,5),false,(86289/100000)⟩, ⟨areaIndex (3,4,5),false,(229407/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[11, 468, 473, 42, 51, 10],⟨areaIndex (2,4,8),false,(485289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[12, 469, 474, 43, 22, 68],⟨areaIndex (2,5,8),true,(129527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[13, 470, 475, 44, 476, 446],⟨areaIndex (4,8,9),false,(2411/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[14, 471, 476, 45, 21, 19],⟨areaIndex (5,8,9),true,(123733/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,5,9, true⟩,[448, 42, 38, 11, 448],⟨areaIndex (5,7,9),false,(30229/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[449, 1, 20, 473, 24, 479],⟨areaIndex (3,4,8),true,(94771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[450, 2, 21, 474, 450],⟨areaIndex (5,8,9),false,(341521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,0,2, false⟩,[4, 469, 41, 13, 32, 9, 509],⟨areaIndex (0,2,7),true,(12277/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,0,9, false⟩,[5, 470, 42, 14, 30, 8],⟨areaIndex (0,7,9),true,(271239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[6, 471, 43, 15, 76, 7, 62],⟨areaIndex (2,5,7),true,(56491/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[7, 472, 44, 16, 26, 6],⟨areaIndex (5,7,9),true,(218399/1000000)⟩⟩, .regular ⟨.polynomial 31,[3, 512, 47],⟨areaIndex (0,2,3),true,(522577/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(522577/1000000)⟩, ⟨areaIndex (5,7,9),true,(218399/1000000)⟩, ⟨areaIndex (2,5,7),true,(56491/200000)⟩,
   ⟨areaIndex (0,7,9),true,(271239/1000000)⟩, ⟨areaIndex (0,2,7),true,(12277/40000)⟩, ⟨areaIndex (5,8,9),false,(341521/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(94771/500000)⟩, ⟨areaIndex (5,7,9),false,(30229/100000)⟩, ⟨areaIndex (5,8,9),true,(123733/500000)⟩,
   ⟨areaIndex (4,8,9),false,(2411/5000)⟩, ⟨areaIndex (2,5,8),true,(129527/500000)⟩, ⟨areaIndex (2,4,8),false,(485289/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 92,[4, 53, 493],⟨areaIndex (0,2,4),true,(705871/1000000)⟩⟩, .regular ⟨.polynomial 71,[512, 14, 481],⟨areaIndex (0,4,5),true,(308413/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[55, 5, 48],⟨areaIndex (0,4,9),true,(364579/500000)⟩⟩, .regular ⟨.polynomial 33,[51, 5, 48],⟨areaIndex (2,3,5),true,(278921/500000)⟩⟩,
   .regular ⟨.polynomial 94,[497, 6, 23],⟨areaIndex (2,4,5),true,(763851/1000000)⟩⟩, .regular ⟨.polynomial 60,[498, 46, 23],⟨areaIndex (2,4,8),true,(388207/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 491, 486],⟨areaIndex (3,4,5),true,(187771/500000)⟩⟩, .regular ⟨.polynomial 35,[52, 22, 8],⟨areaIndex (3,5,9),true,(25391/50000)⟩⟩,
   .regular ⟨.polynomial 36,[50, 23, 482],⟨areaIndex (3,8,9),true,(334099/1000000)⟩⟩, .regular ⟨.polynomial 95,[28, 55, 10],⟨areaIndex (4,5,9),true,(47423/62500)⟩⟩,
   .regular ⟨.polynomial 37,[28, 56, 484],⟨areaIndex (4,8,9),true,(16731/40000)⟩⟩, .regular ⟨.polynomial 96,[529, 75, 10, 516, 477],⟨areaIndex (0,2,9),true,(50147/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(50147/500000)⟩, ⟨areaIndex (4,8,9),true,(16731/40000)⟩, ⟨areaIndex (4,5,9),true,(47423/62500)⟩,
   ⟨areaIndex (3,8,9),true,(334099/1000000)⟩, ⟨areaIndex (3,5,9),true,(25391/50000)⟩, ⟨areaIndex (3,4,5),true,(187771/500000)⟩,
   ⟨areaIndex (2,4,8),true,(388207/1000000)⟩, ⟨areaIndex (2,4,5),true,(763851/1000000)⟩, ⟨areaIndex (2,3,5),true,(278921/500000)⟩,
   ⟨areaIndex (0,4,9),true,(364579/500000)⟩, ⟨areaIndex (0,4,5),true,(308413/1000000)⟩, ⟨areaIndex (0,2,4),true,(705871/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 39,[37, 76, 0, 7, 484],⟨areaIndex (2,5,9),true,(131731/1000000)⟩⟩, .regular ⟨.polynomial 40,[76, 0, 508, 8, 37],⟨areaIndex (2,4,9),true,(141461/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 500, 0, 7, 470],⟨areaIndex (2,3,4),true,(73673/500000)⟩⟩, .regular ⟨.polynomial 74,[40, 8, 13, 11, 37],⟨areaIndex (0,3,5),true,(330817/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[41, 8, 0, 3, 40],⟨areaIndex (0,5,9),true,(78169/250000)⟩⟩, .regular ⟨.polynomial 43,[42, 36, 15, 19, 39],⟨areaIndex (0,5,7),true,(236887/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 498, 13, 503, 41],⟨areaIndex (2,5,8),true,(133951/500000)⟩⟩, .regular ⟨.polynomial 8,[504, 9, 11, 499, 42],⟨areaIndex (5,8,9),true,(64183/250000)⟩⟩,
   .regular ⟨.polynomial 76,[513, 21, 37, 39, 36],⟨areaIndex (4,7,9),true,(16191/100000)⟩⟩, .regular ⟨.polynomial 98,[40, 495, 0, 42, 28],⟨areaIndex (4,7,8),true,(2847/15625)⟩⟩,
   .regular ⟨.polynomial 9,[507, 11, 13, 502, 27],⟨areaIndex (3,4,8),true,(204879/1000000)⟩⟩, .regular ⟨.polynomial 99,[49, 9, 20, 528, 485],⟨areaIndex (0,2,9),true,(5157/50000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(5157/50000)⟩, ⟨areaIndex (3,4,8),true,(204879/1000000)⟩, ⟨areaIndex (4,7,8),true,(2847/15625)⟩,
   ⟨areaIndex (4,7,9),true,(16191/100000)⟩, ⟨areaIndex (5,8,9),true,(64183/250000)⟩, ⟨areaIndex (2,5,8),true,(133951/500000)⟩,
   ⟨areaIndex (0,5,7),true,(236887/1000000)⟩, ⟨areaIndex (0,5,9),true,(78169/250000)⟩, ⟨areaIndex (0,3,5),true,(330817/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(73673/500000)⟩, ⟨areaIndex (2,4,9),true,(141461/1000000)⟩, ⟨areaIndex (2,5,9),true,(131731/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 46,[0, 14, 7, 10, 491],⟨areaIndex (2,5,9),true,(34793/250000)⟩⟩, .regular ⟨.polynomial 100,[0, 499, 42, 5, 32],⟨areaIndex (2,8,9),true,(123899/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[4, 2, 500, 25, 5, 40, 35],⟨areaIndex (0,2,7),true,(157377/500000)⟩⟩, .regular ⟨.polynomial 102,[501, 26, 1, 80, 44, 538, 494],⟨areaIndex (2,7,8),true,(63871/500000)⟩⟩,
   .regular ⟨.polynomial 86,[513, 1, 9, 541, 60, 10, 52],⟨areaIndex (0,7,8),true,(108639/500000)⟩⟩, .regular ⟨.polynomial 49,[27, 524, 19, 29, 12, 14, 53],⟨areaIndex (0,4,9),true,(37411/50000)⟩⟩,
   .regular ⟨.polynomial 103,[14, 523, 12, 15, 543, 25, 502],⟨areaIndex (3,5,7),true,(2423/15625)⟩⟩, .regular ⟨.polynomial 104,[9, 6, 505, 26, 10, 12, 40],⟨areaIndex (2,5,7),true,(289863/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[25, 49, 24, 525, 518, 0, 488],⟨areaIndex (2,3,7),true,(16323/125000)⟩⟩, .regular ⟨.polynomial 65,[526, 518, 5, 26, 27, 2, 57],⟨areaIndex (4,7,8),true,(92737/500000)⟩⟩,
   .regular ⟨.polynomial 66,[527, 26, 51, 27, 20, 3, 58],⟨areaIndex (4,7,9),true,(41683/250000)⟩⟩, .regular ⟨.polynomial 52,[33, 26, 18, 12, 5, 520, 491],⟨areaIndex (0,3,8),true,(280879/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(280879/1000000)⟩, ⟨areaIndex (4,7,9),true,(41683/250000)⟩, ⟨areaIndex (4,7,8),true,(92737/500000)⟩,
   ⟨areaIndex (2,3,7),true,(16323/125000)⟩, ⟨areaIndex (2,5,7),true,(289863/1000000)⟩, ⟨areaIndex (3,5,7),true,(2423/15625)⟩,
   ⟨areaIndex (0,4,9),true,(37411/50000)⟩, ⟨areaIndex (0,7,8),true,(108639/500000)⟩, ⟨areaIndex (2,7,8),true,(63871/500000)⟩,
   ⟨areaIndex (0,2,7),true,(157377/500000)⟩, ⟨areaIndex (2,8,9),true,(123899/1000000)⟩, ⟨areaIndex (2,5,9),true,(34793/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 105,[36, 516, 32, 547, 61, 13, 47],⟨areaIndex (0,3,5),true,(334547/1000000)⟩⟩, .regular ⟨.polynomial 106,[0, 2, 19, 523, 550, 27, 504],⟨areaIndex (3,5,7),true,(84291/500000)⟩⟩,
   .regular ⟨.polynomial 88,[551, 27, 9, 524, 2, 3, 505],⟨areaIndex (3,7,8),true,(24073/200000)⟩⟩, .regular ⟨.polynomial 15,[34, 513, 14, 5, 25, 60, 495],⟨areaIndex (2,7,8),true,(2103/15625)⟩⟩,
   .regular ⟨.polynomial 107,[33, 514, 520, 55, 525, 5, 47],⟨areaIndex (3,4,8),true,(208883/1000000)⟩⟩, .regular ⟨.polynomial 17,[36, 515, 60, 15, 534, 21, 50],⟨areaIndex (2,5,7),true,(37079/125000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 0, 4],⟨areaIndex (2,3,5),true,(297899/500000)⟩⟩, .regular ⟨.polynomial 89,[10, 3, 4],⟨areaIndex (2,3,8),true,(385541/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[537, 2, 63],⟨areaIndex (2,4,5),true,(194507/250000)⟩⟩, .regular ⟨.polynomial 22,[4, 530, 525],⟨areaIndex (3,4,5),true,(394883/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[0],⟨areaIndex (2,3,5),false,(605117/1000000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (3,4,5),false,(202101/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(202101/500000)⟩, ⟨areaIndex (2,3,5),false,(605117/1000000)⟩, ⟨areaIndex (3,4,5),true,(394883/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(194507/250000)⟩, ⟨areaIndex (2,3,8),true,(385541/1000000)⟩, ⟨areaIndex (2,3,5),true,(297899/500000)⟩,
   ⟨areaIndex (2,5,7),true,(37079/125000)⟩, ⟨areaIndex (3,4,8),true,(208883/1000000)⟩, ⟨areaIndex (2,7,8),true,(2103/15625)⟩,
   ⟨areaIndex (3,7,8),true,(24073/200000)⟩, ⟨areaIndex (3,5,7),true,(84291/500000)⟩, ⟨areaIndex (0,3,5),true,(334547/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 27,[3],⟨areaIndex (2,3,4),false,(55493/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[1, 529, 534, 8, 0, 2],⟨areaIndex (2,3,8),false,(75547/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(75547/200000)⟩, ⟨areaIndex (2,3,4),false,(55493/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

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
  exact false_of_endpoints (l := 6) (u := 0)
    (index := areaIndex (2,3,8)) (low := (385541/1000000))
    (high := (75547/200000)) hb43
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppppmStage0
