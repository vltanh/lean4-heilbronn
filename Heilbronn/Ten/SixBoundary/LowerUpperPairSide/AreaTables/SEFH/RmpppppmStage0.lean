module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpppppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpppppmStage0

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
   Bracket.fact (3,5,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(421329362903/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(166264580127/250000000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(416593044387/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(956220343/1000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(74245531289/100000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(470749/1000000)⟩,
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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (416593044387/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (956220343/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 2 1 3 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 8 2 3 5 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 3 5 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 7 0 1 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 7 2 3 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 9 2 3 4 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 1 3 5 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 8 2 3 5 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 9 0 2 4 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 8 9 1 3 5 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 8 9 2 3 5 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (3,5,7,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (3,7,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (4,7,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,2,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (3,5,7) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (4,5,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 5 8 1 3 4 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (1,3,4,7)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (2,3,5,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (3,5,7,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,3,4) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,4,5) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,3,7,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 36, 22],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 25, 19],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 29, 19],⟨areaIndex (3,8,9),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 3,[50, 46, 49, 47, 12],⟨areaIndex (1,5,7),true,(60939/500000)⟩⟩,
   .regular ⟨.polynomial 4,[66, 43, 62, 55, 18],⟨areaIndex (1,2,5),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[0, 45, 54, 46, 7],⟨areaIndex (1,2,3),true,(557/5000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 46, 55, 47, 16],⟨areaIndex (2,5,9),true,(53377/500000)⟩⟩, .regular ⟨.polynomial 6,[46, 42, 45, 43, 6],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 34, 55, 48, 13],⟨areaIndex (1,3,9),true,(37087/250000)⟩⟩, .regular ⟨.polynomial 8,[55, 35, 0, 37, 17],⟨areaIndex (3,7,9),true,(53491/500000)⟩⟩,
   .regular ⟨.polynomial 9,[70, 49, 64, 5, 16],⟨areaIndex (0,2,5),true,(3303/31250)⟩⟩, .regular ⟨.polynomial 10,[6, 37, 58, 4, 16],⟨areaIndex (1,5,9),true,(6079/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(6079/40000)⟩, ⟨areaIndex (0,2,5),true,(3303/31250)⟩, ⟨areaIndex (3,7,9),true,(53491/500000)⟩,
   ⟨areaIndex (1,3,9),true,(37087/250000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (2,5,9),true,(53377/500000)⟩,
   ⟨areaIndex (1,2,3),true,(557/5000)⟩, ⟨areaIndex (1,2,5),true,(25661/250000)⟩, ⟨areaIndex (1,5,7),true,(60939/500000)⟩,
   ⟨areaIndex (3,8,9),false,(628107/1000000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[59, 31, 8, 39, 10],⟨areaIndex (1,5,8),true,(60401/500000)⟩⟩, .regular ⟨.polynomial 12,[54, 32, 5, 40, 11],⟨areaIndex (2,5,8),true,(1849/15625)⟩⟩,
   .regular ⟨.polynomial 13,[41, 32, 40, 33, 12],⟨areaIndex (5,8,9),true,(58263/500000)⟩⟩, .regular ⟨.polynomial 14,[64, 41, 3, 55, 22],⟨areaIndex (2,5,9),true,(27941/250000)⟩⟩,
   .regular ⟨.polynomial 15,[42, 32, 6, 1, 13],⟨areaIndex (5,7,9),true,(122603/1000000)⟩⟩, .regular ⟨.polynomial 16,[64, 74, 43, 79, 8, 6, 32],⟨areaIndex (1,5,9),true,(41101/250000)⟩⟩,
   .regular ⟨.polynomial 17,[44, 68, 2, 63, 58, 5, 23],⟨areaIndex (1,8,9),true,(22371/200000)⟩⟩, .regular ⟨.polynomial 18,[47, 56, 2, 61, 45, 57, 22],⟨areaIndex (3,7,9),true,(119113/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[81, 43, 76, 63, 80, 51, 28],⟨areaIndex (0,4,7),true,(113553/1000000)⟩⟩, .regular ⟨.polynomial 20,[47, 59, 5, 52, 61, 44, 26],⟨areaIndex (4,7,9),true,(105501/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[64, 5, 53, 6, 60, 48, 22],⟨areaIndex (2,3,7),true,(53079/500000)⟩⟩, .regular ⟨.polynomial 22,[70, 39, 5, 48, 14, 42, 24],⟨areaIndex (1,7,8),true,(57503/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(57503/500000)⟩, ⟨areaIndex (2,3,7),true,(53079/500000)⟩, ⟨areaIndex (4,7,9),true,(105501/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(113553/1000000)⟩, ⟨areaIndex (3,7,9),true,(119113/1000000)⟩, ⟨areaIndex (1,8,9),true,(22371/200000)⟩,
   ⟨areaIndex (1,5,9),true,(41101/250000)⟩, ⟨areaIndex (5,7,9),true,(122603/1000000)⟩, ⟨areaIndex (2,5,9),true,(27941/250000)⟩,
   ⟨areaIndex (5,8,9),true,(58263/500000)⟩, ⟨areaIndex (2,5,8),true,(1849/15625)⟩, ⟨areaIndex (1,5,8),true,(60401/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[65, 40, 8, 49, 64, 43, 25],⟨areaIndex (2,7,8),true,(10267/100000)⟩⟩, .regular ⟨.polynomial 24,[84, 8, 79, 59, 14, 3, 28],⟨areaIndex (0,7,9),true,(107549/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[73, 42, 54, 7, 72, 11, 23],⟨areaIndex (1,5,7),true,(84847/500000)⟩⟩, .regular ⟨.polynomial 26,[68, 43, 55, 60, 4, 12, 24],⟨areaIndex (2,5,7),true,(2047/12500)⟩⟩,
   .regular ⟨.polynomial 27,[5, 3, 53],⟨areaIndex (2,3,8),true,(75457/250000)⟩⟩, .regular ⟨.polynomial 28,[30, 9, 12],⟨areaIndex (3,5,7),false,(572391/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[55, 10, 46],⟨areaIndex (3,8,9),true,(305113/1000000)⟩⟩, .regular ⟨.polynomial 30,[51, 9, 47],⟨areaIndex (4,8,9),true,(291501/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[26],⟨areaIndex (1,2,5),true,(557/5000)⟩⟩, .regular ⟨.polynomial 32,[87],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 33,[66],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 33,[76],⟨areaIndex (3,4,5),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(557/5000)⟩, ⟨areaIndex (4,8,9),true,(291501/1000000)⟩, ⟨areaIndex (3,8,9),true,(305113/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(572391/1000000)⟩, ⟨areaIndex (2,3,8),true,(75457/250000)⟩, ⟨areaIndex (2,5,7),true,(2047/12500)⟩,
   ⟨areaIndex (1,5,7),true,(84847/500000)⟩, ⟨areaIndex (0,7,9),true,(107549/1000000)⟩, ⟨areaIndex (2,7,8),true,(10267/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[75],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[50, 17, 11, 92, 90, 67, 5],⟨areaIndex (4,7,8),true,(29113/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[50, 60, 90, 91, 93, 69, 66],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[50, 17, 13, 18, 101, 90, 88],⟨areaIndex (1,2,7),true,(7233/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[48, 68, 13, 86, 89, 80, 24],⟨areaIndex (2,7,9),true,(47381/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[6, 68, 27, 12, 6],⟨areaIndex (2,3,8),false,(43479/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[0, 3, 17, 19, 9, 89, 29],⟨areaIndex (1,5,7),true,(99409/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[46, 66, 15, 81, 6, 7],⟨areaIndex (3,4,7),false,(249159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[47, 67, 16, 82, 84, 73, 70],⟨areaIndex (3,7,9),true,(156401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[15, 64, 6, 72, 92, 2],⟨areaIndex (1,5,8),true,(145061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[16, 65, 7, 73, 87, 18],⟨areaIndex (2,5,8),true,(27873/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[17, 66, 8, 74, 73, 30],⟨areaIndex (5,8,9),true,(66339/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(66339/500000)⟩, ⟨areaIndex (2,5,8),true,(27873/200000)⟩, ⟨areaIndex (1,5,8),true,(145061/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(156401/1000000)⟩, ⟨areaIndex (3,4,7),false,(249159/1000000)⟩, ⟨areaIndex (1,5,7),true,(99409/500000)⟩,
   ⟨areaIndex (2,3,8),false,(43479/62500)⟩, ⟨areaIndex (2,7,9),true,(47381/500000)⟩, ⟨areaIndex (1,2,7),true,(7233/62500)⟩,
   ⟨areaIndex (3,7,8),true,(115293/1000000)⟩, ⟨areaIndex (4,7,8),true,(29113/250000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[49, 31, 3, 76, 12, 48],⟨areaIndex (4,5,7),false,(599953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[50, 1, 18, 76, 14, 89],⟨areaIndex (2,3,8),false,(161237/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[51, 2, 19, 77, 51],⟨areaIndex (3,8,9),false,(588429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[52, 3, 20, 78, 83, 72],⟨areaIndex (4,5,8),true,(23609/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[53, 4, 21, 79, 81, 52],⟨areaIndex (4,8,9),false,(59391/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[2, 69, 8, 14, 100, 7, 35],⟨areaIndex (1,5,7),true,(235609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[3, 70, 9, 15, 95, 7, 38],⟨areaIndex (2,5,7),true,(211121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[4, 71, 10, 16, 81, 7],⟨areaIndex (5,7,9),true,(2899/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[7, 75, 18, 4, 107, 23, 16],⟨areaIndex (1,2,8),true,(138061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 73, 35, 19, 108, 0, 106],⟨areaIndex (1,2,7),true,(13013/100000)⟩⟩,
   .regular ⟨.polynomial 35,[34, 77],⟨areaIndex (1,3,5),true,(89357/125000)⟩⟩, .regular ⟨.polynomial 36,[34, 78],⟨areaIndex (2,3,5),true,(17563/25000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(17563/25000)⟩, ⟨areaIndex (1,3,5),true,(89357/125000)⟩, ⟨areaIndex (1,2,7),true,(13013/100000)⟩,
   ⟨areaIndex (1,2,8),true,(138061/1000000)⟩, ⟨areaIndex (5,7,9),true,(2899/20000)⟩, ⟨areaIndex (2,5,7),true,(211121/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(235609/1000000)⟩, ⟨areaIndex (4,8,9),false,(59391/100000)⟩, ⟨areaIndex (4,5,8),true,(23609/250000)⟩,
   ⟨areaIndex (3,8,9),false,(588429/1000000)⟩, ⟨areaIndex (2,3,8),false,(161237/250000)⟩, ⟨areaIndex (4,5,7),false,(599953/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[35, 79],⟨areaIndex (2,4,5),true,(17563/25000)⟩⟩, .regular ⟨.polynomial 38,[114, 113, 9],⟨areaIndex (0,4,5),true,(70109/250000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 105, 100],⟨areaIndex (1,2,4),true,(31613/100000)⟩⟩, .regular ⟨.polynomial 40,[90, 24, 82],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[65, 19, 8],⟨areaIndex (3,5,7),false,(128189/250000)⟩⟩, .regular ⟨.polynomial 1,[66, 1, 20],⟨areaIndex (5,7,9),false,(356413/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 28, 85],⟨areaIndex (4,5,7),true,(18993/62500)⟩⟩, .regular ⟨.polynomial 4,[129, 6, 33, 4, 81],⟨areaIndex (1,2,5),true,(174159/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 108, 117, 8, 70],⟨areaIndex (1,2,3),true,(3831/31250)⟩⟩, .regular ⟨.polynomial 5,[1, 109, 118, 9, 79],⟨areaIndex (2,5,9),true,(2937/25000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 96, 11, 110, 35],⟨areaIndex (1,3,9),true,(1671/10000)⟩⟩, .regular ⟨.polynomial 42,[119, 7, 117, 103, 79],⟨areaIndex (3,4,7),true,(9363/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(9363/100000)⟩, ⟨areaIndex (1,3,9),true,(1671/10000)⟩, ⟨areaIndex (2,5,9),true,(2937/25000)⟩,
   ⟨areaIndex (1,2,3),true,(3831/31250)⟩, ⟨areaIndex (1,2,5),true,(174159/1000000)⟩, ⟨areaIndex (4,5,7),true,(18993/62500)⟩,
   ⟨areaIndex (5,7,9),false,(356413/1000000)⟩, ⟨areaIndex (3,5,7),false,(128189/250000)⟩, ⟨areaIndex (3,5,7),true,(301293/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(31613/100000)⟩, ⟨areaIndex (0,4,5),true,(70109/250000)⟩, ⟨areaIndex (2,4,5),true,(17563/25000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 10,[4, 98, 13, 2, 37],⟨areaIndex (1,5,9),true,(225851/1000000)⟩⟩, .regular ⟨.polynomial 13,[100, 17, 99, 92, 8],⟨areaIndex (5,8,9),true,(76081/500000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 90, 29, 93, 8],⟨areaIndex (3,7,8),true,(119427/1000000)⟩⟩, .regular ⟨.polynomial 14,[124, 101, 2, 115, 82],⟨areaIndex (2,5,9),true,(30381/250000)⟩⟩,
   .regular ⟨.polynomial 15,[102, 92, 31, 2, 25],⟨areaIndex (5,7,9),true,(150129/1000000)⟩⟩, .regular ⟨.polynomial 20,[103, 115, 1, 5, 117, 10, 42],⟨areaIndex (4,7,9),true,(7179/62500)⟩⟩,
   .regular ⟨.polynomial 44,[126, 97, 121, 105, 124, 26, 34],⟨areaIndex (1,5,8),true,(174099/1000000)⟩⟩, .regular ⟨.polynomial 21,[121, 2, 7, 3, 117, 105, 79],⟨areaIndex (2,3,7),true,(55597/500000)⟩⟩,
   .regular ⟨.polynomial 22,[21, 96, 7, 5, 9, 99, 81],⟨areaIndex (1,7,8),true,(66941/500000)⟩⟩, .regular ⟨.polynomial 23,[21, 97, 5, 6, 121, 100, 82],⟨areaIndex (2,7,8),true,(108703/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[141, 5, 20, 41, 48, 4, 85],⟨areaIndex (0,7,9),true,(146663/1000000)⟩⟩, .regular ⟨.polynomial 45,[129, 126, 11],⟨areaIndex (1,3,4),true,(27963/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(27963/100000)⟩, ⟨areaIndex (0,7,9),true,(146663/1000000)⟩, ⟨areaIndex (2,7,8),true,(108703/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(66941/500000)⟩, ⟨areaIndex (2,3,7),true,(55597/500000)⟩, ⟨areaIndex (1,5,8),true,(174099/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(7179/62500)⟩, ⟨areaIndex (5,7,9),true,(150129/1000000)⟩, ⟨areaIndex (2,5,9),true,(30381/250000)⟩,
   ⟨areaIndex (3,7,8),true,(119427/1000000)⟩, ⟨areaIndex (5,8,9),true,(76081/500000)⟩, ⟨areaIndex (1,5,9),true,(225851/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 46,[49, 88, 110],⟨areaIndex (2,5,9),false,(314797/500000)⟩⟩, .regular ⟨.polynomial 47,[112, 10, 104],⟨areaIndex (3,5,7),true,(305427/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[87, 41, 9],⟨areaIndex (3,5,7),false,(507577/1000000)⟩⟩, .regular ⟨.polynomial 28,[1, 88, 42],⟨areaIndex (5,7,9),false,(352279/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 43, 104],⟨areaIndex (3,8,9),true,(92207/250000)⟩⟩, .regular ⟨.polynomial 30,[51, 11, 105],⟨areaIndex (4,8,9),true,(81079/250000)⟩⟩,
   .regular ⟨.polynomial 32,[28],⟨areaIndex (0,2,5),true,(70109/250000)⟩⟩, .regular ⟨.polynomial 33,[31],⟨areaIndex (3,4,5),false,(7437/25000)⟩⟩,
   .regular ⟨.polynomial 34,[31],⟨areaIndex (2,3,4),false,(7437/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[106, 48, 10, 148, 146, 123, 3],⟨areaIndex (4,7,8),true,(120329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[102, 8, 40, 140, 102],⟨areaIndex (1,5,7),false,(9246/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[103, 9, 41, 141, 144, 135, 19],⟨areaIndex (2,7,9),true,(95679/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(95679/1000000)⟩, ⟨areaIndex (1,5,7),false,(9246/15625)⟩, ⟨areaIndex (4,7,8),true,(120329/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(7437/25000)⟩, ⟨areaIndex (3,4,5),false,(7437/25000)⟩, ⟨areaIndex (0,2,5),true,(70109/250000)⟩,
   ⟨areaIndex (4,8,9),true,(81079/250000)⟩, ⟨areaIndex (3,8,9),true,(92207/250000)⟩, ⟨areaIndex (5,7,9),false,(352279/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(507577/1000000)⟩, ⟨areaIndex (3,5,7),true,(305427/1000000)⟩, ⟨areaIndex (2,5,9),false,(314797/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,3,4, false⟩,[104, 10, 42, 142, 12, 128],⟨areaIndex (3,4,7),true,(94989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[47, 22, 15, 17, 29, 38, 18],⟨areaIndex (1,5,7),true,(66313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[101, 31, 43, 136, 5, 6],⟨areaIndex (3,4,7),false,(707/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[12, 118, 24, 126, 40, 1],⟨areaIndex (1,5,8),true,(89789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[13, 119, 25, 127, 40, 45],⟨areaIndex (2,5,8),true,(837/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[14, 120, 26, 128, 127, 24],⟨areaIndex (5,8,9),true,(19333/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[103, 0, 13, 129, 103],⟨areaIndex (3,8,9),false,(566443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[104, 1, 14, 130, 135, 124],⟨areaIndex (4,5,8),true,(96947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 120, 59, 29, 45, 4, 31],⟨areaIndex (1,5,7),true,(277217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 121, 60, 30, 45, 4, 29],⟨areaIndex (2,5,7),true,(11479/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[3, 122, 61, 31, 132, 4],⟨areaIndex (5,7,9),true,(156647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[107, 0, 29, 40, 44, 39, 156],⟨areaIndex (1,2,7),true,(145541/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(145541/1000000)⟩, ⟨areaIndex (5,7,9),true,(156647/1000000)⟩, ⟨areaIndex (2,5,7),true,(11479/50000)⟩,
   ⟨areaIndex (1,5,7),true,(277217/1000000)⟩, ⟨areaIndex (4,5,8),true,(96947/1000000)⟩, ⟨areaIndex (3,8,9),false,(566443/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(19333/125000)⟩, ⟨areaIndex (2,5,8),true,(837/5000)⟩, ⟨areaIndex (1,5,8),true,(89789/500000)⟩,
   ⟨areaIndex (3,4,7),false,(707/3125)⟩, ⟨areaIndex (1,5,7),true,(66313/250000)⟩, ⟨areaIndex (3,4,7),true,(94989/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[27, 127],⟨areaIndex (1,3,5),true,(183433/250000)⟩⟩, .regular ⟨.polynomial 36,[27, 128],⟨areaIndex (2,3,5),true,(708553/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[28, 129],⟨areaIndex (2,4,5),true,(708553/1000000)⟩⟩, .regular ⟨.polynomial 38,[164, 163, 7],⟨areaIndex (0,4,5),true,(282947/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 155, 150],⟨areaIndex (1,2,4),true,(331541/1000000)⟩⟩, .regular ⟨.polynomial 48,[159, 156, 16],⟨areaIndex (1,3,4),true,(280989/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[117, 152, 8],⟨areaIndex (4,5,7),false,(558997/1000000)⟩⟩, .regular ⟨.polynomial 1,[116, 70, 8],⟨areaIndex (3,5,7),false,(501059/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 22, 135],⟨areaIndex (4,5,7),true,(77569/250000)⟩⟩, .regular ⟨.polynomial 4,[179, 6, 26, 4, 131],⟨areaIndex (1,2,5),true,(45053/250000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 158, 167, 8, 33],⟨areaIndex (1,2,3),true,(131283/1000000)⟩⟩, .regular ⟨.polynomial 7,[0, 145, 10, 159, 84],⟨areaIndex (1,3,9),true,(87843/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(87843/500000)⟩, ⟨areaIndex (1,2,3),true,(131283/1000000)⟩, ⟨areaIndex (1,2,5),true,(45053/250000)⟩,
   ⟨areaIndex (4,5,7),true,(77569/250000)⟩, ⟨areaIndex (3,5,7),false,(501059/1000000)⟩, ⟨areaIndex (4,5,7),false,(558997/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(280989/1000000)⟩, ⟨areaIndex (1,2,4),true,(331541/1000000)⟩, ⟨areaIndex (0,4,5),true,(282947/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(708553/1000000)⟩, ⟨areaIndex (2,3,5),true,(708553/1000000)⟩, ⟨areaIndex (1,3,5),true,(183433/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 10,[2, 146, 11, 44, 85],⟨areaIndex (1,5,9),true,(236199/1000000)⟩⟩, .regular ⟨.polynomial 13,[148, 14, 147, 140, 5],⟨areaIndex (5,8,9),true,(31577/200000)⟩⟩,
   .regular ⟨.polynomial 50,[168, 5, 165, 36, 27],⟨areaIndex (3,4,7),true,(19353/200000)⟩⟩, .regular ⟨.polynomial 43,[37, 139, 78, 142, 35],⟨areaIndex (3,7,8),true,(381/3125)⟩⟩,
   .regular ⟨.polynomial 14,[173, 150, 3, 164, 131],⟨areaIndex (2,5,9),true,(122891/1000000)⟩⟩, .regular ⟨.polynomial 15,[151, 141, 80, 3, 22],⟨areaIndex (5,7,9),true,(4923/31250)⟩⟩,
   .regular ⟨.polynomial 20,[152, 164, 1, 3, 166, 9, 91],⟨areaIndex (4,7,9),true,(23217/200000)⟩⟩, .regular ⟨.polynomial 44,[13, 146, 170, 154, 173, 23, 28],⟨areaIndex (1,5,8),true,(96793/500000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 144, 7, 4, 8, 147, 129],⟨areaIndex (1,7,8),true,(6963/50000)⟩⟩, .regular ⟨.polynomial 23,[19, 145, 4, 5, 169, 148, 130],⟨areaIndex (2,7,8),true,(109969/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[189, 4, 18, 34, 39, 3, 133],⟨areaIndex (0,7,9),true,(75879/500000)⟩⟩, .regular ⟨.polynomial 45,[177, 174, 8],⟨areaIndex (1,3,4),true,(56553/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(56553/200000)⟩, ⟨areaIndex (0,7,9),true,(75879/500000)⟩, ⟨areaIndex (2,7,8),true,(109969/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(6963/50000)⟩, ⟨areaIndex (1,5,8),true,(96793/500000)⟩, ⟨areaIndex (4,7,9),true,(23217/200000)⟩,
   ⟨areaIndex (5,7,9),true,(4923/31250)⟩, ⟨areaIndex (2,5,9),true,(122891/1000000)⟩, ⟨areaIndex (3,7,8),true,(381/3125)⟩,
   ⟨areaIndex (3,4,7),true,(19353/200000)⟩, ⟨areaIndex (5,8,9),true,(31577/200000)⟩, ⟨areaIndex (1,5,9),true,(236199/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 47,[159, 8, 151],⟨areaIndex (3,5,7),true,(3849/12500)⟩⟩, .regular ⟨.polynomial 28,[134, 88, 7],⟨areaIndex (3,5,7),false,(50017/100000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 135, 89],⟨areaIndex (5,7,9),false,(174893/500000)⟩⟩, .regular ⟨.polynomial 29,[11, 90, 151],⟨areaIndex (3,8,9),true,(371321/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[42, 9, 152],⟨areaIndex (4,8,9),true,(164707/500000)⟩⟩, .regular ⟨.polynomial 32,[25],⟨areaIndex (0,2,5),true,(282947/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[28],⟨areaIndex (3,4,5),false,(291447/1000000)⟩⟩, .regular ⟨.polynomial 34,[28],⟨areaIndex (2,3,4),false,(291447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[153, 95, 9, 195, 193, 170, 3],⟨areaIndex (4,7,8),true,(30233/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[149, 8, 36, 187, 149],⟨areaIndex (1,5,7),false,(589251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[150, 9, 37, 188, 191, 182, 17],⟨areaIndex (2,7,9),true,(95807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[146, 26, 37, 181, 3, 4],⟨areaIndex (3,4,7),false,(215549/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(215549/1000000)⟩, ⟨areaIndex (2,7,9),true,(95807/1000000)⟩, ⟨areaIndex (1,5,7),false,(589251/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(30233/250000)⟩, ⟨areaIndex (2,3,4),false,(291447/1000000)⟩, ⟨areaIndex (3,4,5),false,(291447/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(282947/1000000)⟩, ⟨areaIndex (4,8,9),true,(164707/500000)⟩, ⟨areaIndex (3,8,9),true,(371321/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(174893/500000)⟩, ⟨areaIndex (3,5,7),false,(50017/100000)⟩, ⟨areaIndex (3,5,7),true,(3849/12500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[10, 163, 20, 171, 34, 38],⟨areaIndex (2,5,8),true,(174433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[11, 164, 21, 172, 171, 19],⟨areaIndex (5,8,9),true,(158331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[147, 0, 10, 173, 147],⟨areaIndex (3,8,9),false,(70347/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[148, 1, 11, 174, 179, 168],⟨areaIndex (4,5,8),true,(48683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[149, 2, 12, 175, 177, 148],⟨areaIndex (4,8,9),false,(564427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[2, 165, 104, 25, 40, 21, 28],⟨areaIndex (1,5,7),true,(146039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[3, 166, 105, 26, 40, 5, 25],⟨areaIndex (2,5,7),true,(58499/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[4, 167, 106, 27, 177, 5],⟨areaIndex (5,7,9),true,(79343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[37, 171, 11, 4, 39, 34, 44],⟨areaIndex (1,2,8),true,(91993/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 169, 26, 12, 40, 0, 202],⟨areaIndex (1,2,7),true,(151017/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 173],⟨areaIndex (1,3,5),true,(73911/100000)⟩⟩, .regular ⟨.polynomial 36,[25, 174],⟨areaIndex (2,3,5),true,(709819/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(709819/1000000)⟩, ⟨areaIndex (1,3,5),true,(73911/100000)⟩, ⟨areaIndex (1,2,7),true,(151017/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(91993/500000)⟩, ⟨areaIndex (5,7,9),true,(79343/500000)⟩, ⟨areaIndex (2,5,7),true,(58499/250000)⟩,
   ⟨areaIndex (1,5,7),true,(146039/500000)⟩, ⟨areaIndex (4,8,9),false,(564427/1000000)⟩, ⟨areaIndex (4,5,8),true,(48683/500000)⟩,
   ⟨areaIndex (3,8,9),false,(70347/125000)⟩, ⟨areaIndex (5,8,9),true,(158331/1000000)⟩, ⟨areaIndex (2,5,8),true,(174433/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[26, 175],⟨areaIndex (2,4,5),true,(709819/1000000)⟩⟩, .regular ⟨.polynomial 38,[210, 209, 9],⟨areaIndex (0,4,5),true,(141683/500000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 201, 196],⟨areaIndex (1,2,4),true,(337017/1000000)⟩⟩, .regular ⟨.polynomial 49,[162, 197, 8],⟨areaIndex (4,5,7),false,(554581/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[161, 115, 8],⟨areaIndex (3,5,7),false,(24951/50000)⟩⟩, .regular ⟨.polynomial 41,[13, 20, 180],⟨areaIndex (4,5,7),true,(155649/500000)⟩⟩,
   .regular ⟨.polynomial 4,[224, 5, 24, 3, 176],⟨areaIndex (1,2,5),true,(22881/125000)⟩⟩, .regular ⟨.polynomial 5,[0, 203, 212, 7, 78],⟨areaIndex (1,2,3),true,(131889/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 190, 9, 204, 129],⟨areaIndex (1,3,9),true,(176701/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 191, 10, 40, 130],⟨areaIndex (1,5,9),true,(60051/250000)⟩⟩,
   .regular ⟨.polynomial 13,[193, 14, 192, 185, 5],⟨areaIndex (5,8,9),true,(158911/1000000)⟩⟩, .regular ⟨.polynomial 50,[213, 5, 210, 34, 25],⟨areaIndex (3,4,7),true,(97729/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(97729/1000000)⟩, ⟨areaIndex (5,8,9),true,(158911/1000000)⟩, ⟨areaIndex (1,5,9),true,(60051/250000)⟩,
   ⟨areaIndex (1,3,9),true,(176701/1000000)⟩, ⟨areaIndex (1,2,3),true,(131889/1000000)⟩, ⟨areaIndex (1,2,5),true,(22881/125000)⟩,
   ⟨areaIndex (4,5,7),true,(155649/500000)⟩, ⟨areaIndex (3,5,7),false,(24951/50000)⟩, ⟨areaIndex (4,5,7),false,(554581/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(337017/1000000)⟩, ⟨areaIndex (0,4,5),true,(141683/500000)⟩, ⟨areaIndex (2,4,5),true,(709819/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 43,[35, 184, 123, 187, 33],⟨areaIndex (3,7,8),true,(30863/250000)⟩⟩, .regular ⟨.polynomial 14,[218, 195, 3, 209, 176],⟨areaIndex (2,5,9),true,(6171/50000)⟩⟩,
   .regular ⟨.polynomial 15,[196, 186, 125, 3, 23],⟨areaIndex (5,7,9),true,(158847/1000000)⟩⟩, .regular ⟨.polynomial 20,[197, 209, 1, 3, 211, 9, 136],⟨areaIndex (4,7,9),true,(116377/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[40, 191, 215, 199, 218, 24, 28],⟨areaIndex (1,5,8),true,(40827/200000)⟩⟩, .regular ⟨.polynomial 22,[18, 189, 7, 4, 8, 192, 174],⟨areaIndex (1,7,8),true,(70521/500000)⟩⟩,
   .regular ⟨.polynomial 23,[18, 190, 4, 5, 214, 193, 175],⟨areaIndex (2,7,8),true,(55213/500000)⟩⟩, .regular ⟨.polynomial 24,[234, 4, 17, 32, 37, 3, 178],⟨areaIndex (0,7,9),true,(152969/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[222, 219, 8],⟨areaIndex (1,3,4),true,(283729/1000000)⟩⟩, .regular ⟨.polynomial 47,[204, 8, 196],⟨areaIndex (3,5,7),true,(77363/250000)⟩⟩,
   .regular ⟨.polynomial 28,[179, 133, 7],⟨areaIndex (3,5,7),false,(498859/1000000)⟩⟩, .regular ⟨.polynomial 28,[1, 180, 134],⟨areaIndex (5,7,9),false,(174127/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(174127/500000)⟩, ⟨areaIndex (3,5,7),false,(498859/1000000)⟩, ⟨areaIndex (3,5,7),true,(77363/250000)⟩,
   ⟨areaIndex (1,3,4),true,(283729/1000000)⟩, ⟨areaIndex (0,7,9),true,(152969/1000000)⟩, ⟨areaIndex (2,7,8),true,(55213/500000)⟩,
   ⟨areaIndex (1,7,8),true,(70521/500000)⟩, ⟨areaIndex (1,5,8),true,(40827/200000)⟩, ⟨areaIndex (4,7,9),true,(116377/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(158847/1000000)⟩, ⟨areaIndex (2,5,9),true,(6171/50000)⟩, ⟨areaIndex (3,7,8),true,(30863/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 29,[11, 135, 196],⟨areaIndex (3,8,9),true,(372853/1000000)⟩⟩, .regular ⟨.polynomial 30,[40, 9, 197],⟨areaIndex (4,8,9),true,(330309/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[24],⟨areaIndex (0,2,5),true,(141683/500000)⟩⟩, .regular ⟨.polynomial 33,[27],⟨areaIndex (3,4,5),false,(290181/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[27],⟨areaIndex (2,3,4),false,(290181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[198, 140, 9, 240, 238, 215, 3],⟨areaIndex (4,7,8),true,(121037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[194, 8, 36, 232, 194],⟨areaIndex (1,5,7),false,(587719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[195, 9, 37, 233, 236, 227, 17],⟨areaIndex (2,7,9),true,(95857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[191, 26, 37, 226, 3, 4],⟨areaIndex (3,4,7),false,(213159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[10, 208, 20, 216, 33, 38],⟨areaIndex (2,5,8),true,(175951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[11, 209, 21, 217, 216, 19],⟨areaIndex (5,8,9),true,(9937/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[192, 0, 10, 218, 192],⟨areaIndex (3,8,9),false,(112423/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(112423/200000)⟩, ⟨areaIndex (5,8,9),true,(9937/62500)⟩, ⟨areaIndex (2,5,8),true,(175951/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(213159/1000000)⟩, ⟨areaIndex (2,7,9),true,(95857/1000000)⟩, ⟨areaIndex (1,5,7),false,(587719/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(121037/1000000)⟩, ⟨areaIndex (2,3,4),false,(290181/1000000)⟩, ⟨areaIndex (3,4,5),false,(290181/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(141683/500000)⟩, ⟨areaIndex (4,8,9),true,(330309/1000000)⟩, ⟨areaIndex (3,8,9),true,(372853/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[193, 1, 11, 219, 224, 213],⟨areaIndex (4,5,8),true,(48721/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[194, 2, 12, 220, 222, 193],⟨areaIndex (4,8,9),false,(563667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[2, 210, 149, 25, 39, 21, 28],⟨areaIndex (1,5,7),true,(150283/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[3, 211, 150, 26, 39, 5, 25],⟨areaIndex (2,5,7),true,(235053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[4, 212, 151, 27, 222, 5],⟨areaIndex (5,7,9),true,(159057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[37, 216, 11, 4, 38, 34, 43],⟨areaIndex (1,2,8),true,(94599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 214, 26, 12, 39, 0, 247],⟨areaIndex (1,2,7),true,(76561/500000)⟩⟩, .regular ⟨.polynomial 35,[25, 218],⟨areaIndex (1,3,5),true,(185223/250000)⟩⟩,
   .regular ⟨.polynomial 36,[25, 219],⟨areaIndex (2,3,5),true,(177569/250000)⟩⟩, .regular ⟨.polynomial 37,[26, 220],⟨areaIndex (2,4,5),true,(177569/250000)⟩⟩,
   .regular ⟨.polynomial 38,[255, 254, 9],⟨areaIndex (0,4,5),true,(141721/500000)⟩⟩, .regular ⟨.polynomial 39,[4, 246, 241],⟨areaIndex (1,2,4),true,(169561/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(169561/500000)⟩, ⟨areaIndex (0,4,5),true,(141721/500000)⟩, ⟨areaIndex (2,4,5),true,(177569/250000)⟩,
   ⟨areaIndex (2,3,5),true,(177569/250000)⟩, ⟨areaIndex (1,3,5),true,(185223/250000)⟩, ⟨areaIndex (1,2,7),true,(76561/500000)⟩,
   ⟨areaIndex (1,2,8),true,(94599/500000)⟩, ⟨areaIndex (5,7,9),true,(159057/1000000)⟩, ⟨areaIndex (2,5,7),true,(235053/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(150283/500000)⟩, ⟨areaIndex (4,8,9),false,(563667/1000000)⟩, ⟨areaIndex (4,5,8),true,(48721/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 49,[207, 242, 8],⟨areaIndex (4,5,7),false,(138381/250000)⟩⟩, .regular ⟨.polynomial 1,[206, 160, 8],⟨areaIndex (3,5,7),false,(498649/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 20, 225],⟨areaIndex (4,5,7),true,(311479/1000000)⟩⟩, .regular ⟨.polynomial 4,[269, 5, 24, 3, 221],⟨areaIndex (1,2,5),true,(183933/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 248, 257, 7, 123],⟨areaIndex (1,2,3),true,(132087/1000000)⟩⟩, .regular ⟨.polynomial 7,[0, 235, 9, 249, 174],⟨areaIndex (1,3,9),true,(35407/200000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 236, 10, 40, 175],⟨areaIndex (1,5,9),true,(48311/200000)⟩⟩, .regular ⟨.polynomial 13,[238, 14, 237, 230, 5],⟨areaIndex (5,8,9),true,(79549/500000)⟩⟩,
   .regular ⟨.polynomial 50,[258, 5, 255, 34, 25],⟨areaIndex (3,4,7),true,(19651/200000)⟩⟩, .regular ⟨.polynomial 43,[35, 229, 168, 232, 33],⟨areaIndex (3,7,8),true,(31101/250000)⟩⟩,
   .regular ⟨.polynomial 14,[263, 240, 3, 254, 221],⟨areaIndex (2,5,9),true,(123599/1000000)⟩⟩, .regular ⟨.polynomial 15,[241, 231, 170, 3, 23],⟨areaIndex (5,7,9),true,(79543/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(79543/500000)⟩, ⟨areaIndex (2,5,9),true,(123599/1000000)⟩, ⟨areaIndex (3,7,8),true,(31101/250000)⟩,
   ⟨areaIndex (3,4,7),true,(19651/200000)⟩, ⟨areaIndex (5,8,9),true,(79549/500000)⟩, ⟨areaIndex (1,5,9),true,(48311/200000)⟩,
   ⟨areaIndex (1,3,9),true,(35407/200000)⟩, ⟨areaIndex (1,2,3),true,(132087/1000000)⟩, ⟨areaIndex (1,2,5),true,(183933/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(311479/1000000)⟩, ⟨areaIndex (3,5,7),false,(498649/1000000)⟩, ⟨areaIndex (4,5,7),false,(138381/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 20,[242, 254, 1, 3, 256, 9, 181],⟨areaIndex (4,7,9),true,(116487/1000000)⟩⟩, .regular ⟨.polynomial 44,[40, 236, 260, 244, 263, 24, 28],⟨areaIndex (1,5,8),true,(206877/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 234, 7, 4, 8, 237, 219],⟨areaIndex (1,7,8),true,(35443/250000)⟩⟩, .regular ⟨.polynomial 23,[18, 235, 4, 5, 259, 238, 220],⟨areaIndex (2,7,8),true,(110649/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[279, 4, 17, 32, 37, 3, 223],⟨areaIndex (0,7,9),true,(153211/1000000)⟩⟩, .regular ⟨.polynomial 45,[267, 264, 8],⟨areaIndex (1,3,4),true,(56851/200000)⟩⟩,
   .regular ⟨.polynomial 47,[249, 8, 241],⟨areaIndex (3,5,7),true,(77601/250000)⟩⟩, .regular ⟨.polynomial 28,[224, 178, 7],⟨areaIndex (3,5,7),false,(24931/50000)⟩⟩,
   .regular ⟨.polynomial 28,[1, 225, 179],⟨areaIndex (5,7,9),false,(173651/500000)⟩⟩, .regular ⟨.polynomial 29,[11, 180, 241],⟨areaIndex (3,8,9),true,(74761/200000)⟩⟩,
   .regular ⟨.polynomial 30,[40, 9, 242],⟨areaIndex (4,8,9),true,(82631/250000)⟩⟩, .regular ⟨.polynomial 32,[24],⟨areaIndex (0,2,5),true,(141721/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(141721/500000)⟩, ⟨areaIndex (4,8,9),true,(82631/250000)⟩, ⟨areaIndex (3,8,9),true,(74761/200000)⟩,
   ⟨areaIndex (5,7,9),false,(173651/500000)⟩, ⟨areaIndex (3,5,7),false,(24931/50000)⟩, ⟨areaIndex (3,5,7),true,(77601/250000)⟩,
   ⟨areaIndex (1,3,4),true,(56851/200000)⟩, ⟨areaIndex (0,7,9),true,(153211/1000000)⟩, ⟨areaIndex (2,7,8),true,(110649/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(35443/250000)⟩, ⟨areaIndex (1,5,8),true,(206877/1000000)⟩, ⟨areaIndex (4,7,9),true,(116487/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 33,[27],⟨areaIndex (3,4,5),false,(72431/250000)⟩⟩, .regular ⟨.polynomial 34,[27],⟨areaIndex (2,3,4),false,(72431/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[243, 185, 9, 285, 283, 260, 3],⟨areaIndex (4,7,8),true,(121063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[239, 8, 36, 277, 239],⟨areaIndex (1,5,7),false,(586767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[240, 9, 37, 278, 281, 272, 17],⟨areaIndex (2,7,9),true,(95873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[236, 26, 37, 271, 3, 4],⟨areaIndex (3,4,7),false,(53119/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[10, 253, 20, 261, 33, 38],⟨areaIndex (2,5,8),true,(176317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[11, 254, 21, 262, 261, 19],⟨areaIndex (5,8,9),true,(159113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[237, 0, 10, 263, 237],⟨areaIndex (3,8,9),false,(280997/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[238, 1, 11, 264, 269, 258],⟨areaIndex (4,5,8),true,(19491/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[239, 2, 12, 265, 267, 238],⟨areaIndex (4,8,9),false,(70441/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[2, 255, 194, 25, 39, 21, 28],⟨areaIndex (1,5,7),true,(302923/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(302923/1000000)⟩, ⟨areaIndex (4,8,9),false,(70441/125000)⟩, ⟨areaIndex (4,5,8),true,(19491/200000)⟩,
   ⟨areaIndex (3,8,9),false,(280997/500000)⟩, ⟨areaIndex (5,8,9),true,(159113/1000000)⟩, ⟨areaIndex (2,5,8),true,(176317/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(53119/250000)⟩, ⟨areaIndex (2,7,9),true,(95873/1000000)⟩, ⟨areaIndex (1,5,7),false,(586767/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(121063/1000000)⟩, ⟨areaIndex (2,3,4),false,(72431/250000)⟩, ⟨areaIndex (3,4,5),false,(72431/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[3, 256, 195, 26, 39, 5, 25],⟨areaIndex (2,5,7),true,(117677/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[4, 257, 196, 27, 267, 5],⟨areaIndex (5,7,9),true,(1273/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[37, 261, 11, 4, 38, 34, 43],⟨areaIndex (1,2,8),true,(191111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 259, 26, 12, 39, 0, 292],⟨areaIndex (1,2,7),true,(76949/500000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 263],⟨areaIndex (1,3,5),true,(370811/500000)⟩⟩, .regular ⟨.polynomial 36,[25, 264],⟨areaIndex (2,3,5),true,(710499/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 265],⟨areaIndex (2,4,5),true,(710499/1000000)⟩⟩, .regular ⟨.polynomial 38,[300, 299, 9],⟨areaIndex (0,4,5),true,(56691/200000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 291, 286],⟨areaIndex (1,2,4),true,(169949/500000)⟩⟩, .regular ⟨.polynomial 49,[252, 287, 8],⟨areaIndex (4,5,7),false,(553223/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[251, 205, 8],⟨areaIndex (3,5,7),false,(498581/1000000)⟩⟩, .regular ⟨.polynomial 41,[13, 20, 270],⟨areaIndex (4,5,7),true,(155759/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(155759/500000)⟩, ⟨areaIndex (3,5,7),false,(498581/1000000)⟩, ⟨areaIndex (4,5,7),false,(553223/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(169949/500000)⟩, ⟨areaIndex (0,4,5),true,(56691/200000)⟩, ⟨areaIndex (2,4,5),true,(710499/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(710499/1000000)⟩, ⟨areaIndex (1,3,5),true,(370811/500000)⟩, ⟨areaIndex (1,2,7),true,(76949/500000)⟩,
   ⟨areaIndex (1,2,8),true,(191111/1000000)⟩, ⟨areaIndex (5,7,9),true,(1273/8000)⟩, ⟨areaIndex (2,5,7),true,(117677/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 4,[314, 5, 24, 3, 266],⟨areaIndex (1,2,5),true,(36847/200000)⟩⟩, .regular ⟨.polynomial 5,[0, 293, 302, 7, 168],⟨areaIndex (1,2,3),true,(33041/250000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 280, 9, 294, 219],⟨areaIndex (1,3,9),true,(177169/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 281, 10, 40, 220],⟨areaIndex (1,5,9),true,(242031/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[283, 14, 282, 275, 5],⟨areaIndex (5,8,9),true,(39783/250000)⟩⟩, .regular ⟨.polynomial 50,[303, 5, 300, 34, 25],⟨areaIndex (3,4,7),true,(98571/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[35, 274, 213, 277, 33],⟨areaIndex (3,7,8),true,(1/8)⟩⟩, .regular ⟨.polynomial 14,[308, 285, 3, 299, 266],⟨areaIndex (2,5,9),true,(61831/500000)⟩⟩,
   .regular ⟨.polynomial 15,[286, 276, 215, 3, 23],⟨areaIndex (5,7,9),true,(15913/100000)⟩⟩, .regular ⟨.polynomial 20,[287, 299, 1, 3, 301, 9, 226],⟨areaIndex (4,7,9),true,(5827/50000)⟩⟩,
   .regular ⟨.polynomial 44,[40, 281, 305, 289, 308, 24, 28],⟨areaIndex (1,5,8),true,(103889/500000)⟩⟩, .regular ⟨.polynomial 22,[18, 279, 7, 4, 8, 282, 264],⟨areaIndex (1,7,8),true,(3553/25000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(3553/25000)⟩, ⟨areaIndex (1,5,8),true,(103889/500000)⟩, ⟨areaIndex (4,7,9),true,(5827/50000)⟩,
   ⟨areaIndex (5,7,9),true,(15913/100000)⟩, ⟨areaIndex (2,5,9),true,(61831/500000)⟩, ⟨areaIndex (3,7,8),true,(1/8)⟩,
   ⟨areaIndex (3,4,7),true,(98571/1000000)⟩, ⟨areaIndex (5,8,9),true,(39783/250000)⟩, ⟨areaIndex (1,5,9),true,(242031/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(177169/1000000)⟩, ⟨areaIndex (1,2,3),true,(33041/250000)⟩, ⟨areaIndex (1,2,5),true,(36847/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 23,[18, 280, 4, 5, 304, 283, 265],⟨areaIndex (2,7,8),true,(4431/40000)⟩⟩, .regular ⟨.polynomial 24,[324, 4, 17, 32, 37, 3, 268],⟨areaIndex (0,7,9),true,(38317/250000)⟩⟩,
   .regular ⟨.polynomial 45,[312, 309, 8],⟨areaIndex (1,3,4),true,(284571/1000000)⟩⟩, .regular ⟨.polynomial 47,[294, 8, 286],⟨areaIndex (3,5,7),true,(311/1000)⟩⟩,
   .regular ⟨.polynomial 28,[269, 223, 7],⟨areaIndex (3,5,7),false,(31161/62500)⟩⟩, .regular ⟨.polynomial 28,[1, 270, 224],⟨areaIndex (5,7,9),false,(173353/500000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 225, 286],⟨areaIndex (3,8,9),true,(374401/1000000)⟩⟩, .regular ⟨.polynomial 30,[40, 9, 287],⟨areaIndex (4,8,9),true,(330603/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[24],⟨areaIndex (0,2,5),true,(56691/200000)⟩⟩, .regular ⟨.polynomial 33,[27],⟨areaIndex (3,4,5),false,(289501/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[27],⟨areaIndex (2,3,4),false,(289501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[288, 230, 9, 330, 328, 305, 3],⟨areaIndex (4,7,8),true,(7567/62500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(7567/62500)⟩, ⟨areaIndex (2,3,4),false,(289501/1000000)⟩, ⟨areaIndex (3,4,5),false,(289501/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(56691/200000)⟩, ⟨areaIndex (4,8,9),true,(330603/1000000)⟩, ⟨areaIndex (3,8,9),true,(374401/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(173353/500000)⟩, ⟨areaIndex (3,5,7),false,(31161/62500)⟩, ⟨areaIndex (3,5,7),true,(311/1000)⟩,
   ⟨areaIndex (1,3,4),true,(284571/1000000)⟩, ⟨areaIndex (0,7,9),true,(38317/250000)⟩, ⟨areaIndex (2,7,8),true,(4431/40000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[284, 8, 36, 322, 284],⟨areaIndex (1,5,7),false,(586171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[285, 9, 37, 323, 326, 317, 17],⟨areaIndex (2,7,9),true,(95879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[281, 26, 37, 316, 3, 4],⟨areaIndex (3,4,7),false,(106107/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[10, 298, 20, 306, 33, 38],⟨areaIndex (2,5,8),true,(176431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[11, 299, 21, 307, 306, 19],⟨areaIndex (5,8,9),true,(31827/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[282, 0, 10, 308, 282],⟨areaIndex (3,8,9),false,(140493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[283, 1, 11, 309, 314, 303],⟨areaIndex (4,5,8),true,(48729/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[284, 2, 12, 310, 312, 283],⟨areaIndex (4,8,9),false,(563503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[2, 300, 239, 25, 39, 21, 28],⟨areaIndex (1,5,7),true,(151871/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[3, 301, 240, 26, 39, 5, 25],⟨areaIndex (2,5,7),true,(117731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[4, 302, 241, 27, 312, 5],⟨areaIndex (5,7,9),true,(159137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[37, 306, 11, 4, 38, 34, 43],⟨areaIndex (1,2,8),true,(47951/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(47951/250000)⟩, ⟨areaIndex (5,7,9),true,(159137/1000000)⟩, ⟨areaIndex (2,5,7),true,(117731/500000)⟩,
   ⟨areaIndex (1,5,7),true,(151871/500000)⟩, ⟨areaIndex (4,8,9),false,(563503/1000000)⟩, ⟨areaIndex (4,5,8),true,(48729/500000)⟩,
   ⟨areaIndex (3,8,9),false,(140493/250000)⟩, ⟨areaIndex (5,8,9),true,(31827/200000)⟩, ⟨areaIndex (2,5,8),true,(176431/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(106107/500000)⟩, ⟨areaIndex (2,7,9),true,(95879/1000000)⟩, ⟨areaIndex (1,5,7),false,(586171/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 304, 26, 12, 39, 0, 337],⟨areaIndex (1,2,7),true,(154181/1000000)⟩⟩, .regular ⟨.polynomial 35,[25, 308],⟨areaIndex (1,3,5),true,(74197/100000)⟩⟩,
   .regular ⟨.polynomial 36,[25, 309],⟨areaIndex (2,3,5),true,(1137/1600)⟩⟩, .regular ⟨.polynomial 37,[26, 310],⟨areaIndex (2,4,5),true,(1137/1600)⟩⟩,
   .regular ⟨.polynomial 38,[345, 344, 9],⟨areaIndex (0,4,5),true,(141729/500000)⟩⟩, .regular ⟨.polynomial 39,[4, 336, 331],⟨areaIndex (1,2,4),true,(340181/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[297, 332, 8],⟨areaIndex (4,5,7),false,(110623/200000)⟩⟩, .regular ⟨.polynomial 1,[296, 250, 8],⟨areaIndex (3,5,7),false,(498569/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 20, 315],⟨areaIndex (4,5,7),true,(31153/100000)⟩⟩, .regular ⟨.polynomial 4,[359, 5, 24, 3, 311],⟨areaIndex (1,2,5),true,(23043/125000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 338, 347, 7, 213],⟨areaIndex (1,2,3),true,(132199/1000000)⟩⟩, .regular ⟨.polynomial 7,[0, 325, 9, 339, 264],⟨areaIndex (1,3,9),true,(177231/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(177231/1000000)⟩, ⟨areaIndex (1,2,3),true,(132199/1000000)⟩, ⟨areaIndex (1,2,5),true,(23043/125000)⟩,
   ⟨areaIndex (4,5,7),true,(31153/100000)⟩, ⟨areaIndex (3,5,7),false,(498569/1000000)⟩, ⟨areaIndex (4,5,7),false,(110623/200000)⟩,
   ⟨areaIndex (1,2,4),true,(340181/1000000)⟩, ⟨areaIndex (0,4,5),true,(141729/500000)⟩, ⟨areaIndex (2,4,5),true,(1137/1600)⟩,
   ⟨areaIndex (2,3,5),true,(1137/1600)⟩, ⟨areaIndex (1,3,5),true,(74197/100000)⟩, ⟨areaIndex (1,2,7),true,(154181/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 10,[2, 326, 10, 40, 265],⟨areaIndex (1,5,9),true,(121107/500000)⟩⟩, .regular ⟨.polynomial 12,[10, 320, 15, 328, 5],⟨areaIndex (2,5,8),true,(176477/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[329, 15, 328, 321, 6],⟨areaIndex (5,8,9),true,(79569/500000)⟩⟩, .regular ⟨.polynomial 50,[349, 6, 346, 35, 26],⟨areaIndex (3,4,7),true,(6173/62500)⟩⟩,
   .regular ⟨.polynomial 43,[36, 320, 259, 323, 34],⟨areaIndex (3,7,8),true,(1003/8000)⟩⟩, .regular ⟨.polynomial 14,[354, 331, 4, 345, 312],⟨areaIndex (2,5,9),true,(61843/500000)⟩⟩,
   .regular ⟨.polynomial 15,[332, 322, 261, 3, 24],⟨areaIndex (5,7,9),true,(79569/500000)⟩⟩, .regular ⟨.polynomial 20,[333, 345, 1, 3, 347, 10, 272],⟨areaIndex (4,7,9),true,(116571/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[41, 327, 351, 335, 354, 25, 29],⟨areaIndex (1,5,8),true,(8327/40000)⟩⟩, .regular ⟨.polynomial 22,[19, 325, 8, 4, 9, 328, 310],⟨areaIndex (1,7,8),true,(142307/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[19, 326, 4, 5, 350, 329, 311],⟨areaIndex (2,7,8),true,(2217/20000)⟩⟩, .regular ⟨.polynomial 24,[370, 4, 18, 33, 38, 3, 314],⟨areaIndex (0,7,9),true,(153287/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(153287/1000000)⟩, ⟨areaIndex (2,7,8),true,(2217/20000)⟩, ⟨areaIndex (1,7,8),true,(142307/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(8327/40000)⟩, ⟨areaIndex (4,7,9),true,(116571/1000000)⟩, ⟨areaIndex (5,7,9),true,(79569/500000)⟩,
   ⟨areaIndex (2,5,9),true,(61843/500000)⟩, ⟨areaIndex (3,7,8),true,(1003/8000)⟩, ⟨areaIndex (3,4,7),true,(6173/62500)⟩,
   ⟨areaIndex (5,8,9),true,(79569/500000)⟩, ⟨areaIndex (2,5,8),true,(176477/1000000)⟩, ⟨areaIndex (1,5,9),true,(121107/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 45,[358, 355, 8],⟨areaIndex (1,3,4),true,(8899/31250)⟩⟩, .regular ⟨.polynomial 47,[340, 8, 332],⟨areaIndex (3,5,7),true,(2491/8000)⟩⟩,
   .regular ⟨.polynomial 28,[315, 269, 7],⟨areaIndex (3,5,7),false,(62321/125000)⟩⟩, .regular ⟨.polynomial 28,[1, 316, 270],⟨areaIndex (5,7,9),false,(346331/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[11, 271, 332],⟨areaIndex (3,8,9),true,(46847/125000)⟩⟩, .regular ⟨.polynomial 30,[41, 9, 333],⟨areaIndex (4,8,9),true,(330643/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[25],⟨areaIndex (0,2,5),true,(141729/500000)⟩⟩, .regular ⟨.polynomial 33,[28],⟨areaIndex (3,4,5),false,(463/1600)⟩⟩,
   .regular ⟨.polynomial 34,[28],⟨areaIndex (2,3,4),false,(463/1600)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[334, 276, 9, 376, 374, 351, 3],⟨areaIndex (4,7,8),true,(121077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[330, 8, 37, 368, 330],⟨areaIndex (1,5,7),false,(146449/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[331, 9, 38, 369, 372, 363, 17],⟨areaIndex (2,7,9),true,(47941/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(47941/500000)⟩, ⟨areaIndex (1,5,7),false,(146449/250000)⟩, ⟨areaIndex (4,7,8),true,(121077/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(463/1600)⟩, ⟨areaIndex (3,4,5),false,(463/1600)⟩, ⟨areaIndex (0,2,5),true,(141729/500000)⟩,
   ⟨areaIndex (4,8,9),true,(330643/1000000)⟩, ⟨areaIndex (3,8,9),true,(46847/125000)⟩, ⟨areaIndex (5,7,9),false,(346331/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(62321/125000)⟩, ⟨areaIndex (3,5,7),true,(2491/8000)⟩, ⟨areaIndex (1,3,4),true,(8899/31250)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[327, 27, 38, 362, 3, 4],⟨areaIndex (3,4,7),false,(106043/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[10, 344, 20, 352, 351, 18],⟨areaIndex (5,8,9),true,(159139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[327, 0, 9, 353, 327],⟨areaIndex (3,8,9),false,(35123/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[328, 1, 10, 354, 356, 327],⟨areaIndex (4,8,9),false,(281749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 344, 283, 23, 38, 19, 27],⟨areaIndex (1,5,7),true,(152053/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 345, 284, 24, 38, 27, 23],⟨areaIndex (2,5,7),true,(23551/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[3, 346, 285, 25, 356, 4],⟨areaIndex (5,7,9),true,(159139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[36, 350, 9, 48, 37, 33, 42],⟨areaIndex (1,2,8),true,(192057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[4, 348, 24, 10, 38, 0, 381],⟨areaIndex (1,2,7),true,(77143/500000)⟩⟩, .regular ⟨.polynomial 35,[23, 352],⟨areaIndex (1,3,5),true,(742157/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[23, 353],⟨areaIndex (2,3,5),true,(7107/10000)⟩⟩, .regular ⟨.polynomial 37,[24, 354],⟨areaIndex (2,4,5),true,(7107/10000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(7107/10000)⟩, ⟨areaIndex (2,3,5),true,(7107/10000)⟩, ⟨areaIndex (1,3,5),true,(742157/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(77143/500000)⟩, ⟨areaIndex (1,2,8),true,(192057/1000000)⟩, ⟨areaIndex (5,7,9),true,(159139/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(23551/100000)⟩, ⟨areaIndex (1,5,7),true,(152053/500000)⟩, ⟨areaIndex (4,8,9),false,(281749/500000)⟩,
   ⟨areaIndex (3,8,9),false,(35123/62500)⟩, ⟨areaIndex (5,8,9),true,(159139/1000000)⟩, ⟨areaIndex (3,4,7),false,(106043/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 39,[3, 379, 374],⟨areaIndex (1,2,4),true,(170143/500000)⟩⟩, .regular ⟨.polynomial 49,[340, 375, 7],⟨areaIndex (4,5,7),false,(553067/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[339, 293, 7],⟨areaIndex (3,5,7),false,(498567/1000000)⟩⟩, .regular ⟨.polynomial 41,[56, 17, 358],⟨areaIndex (4,5,7),true,(62307/200000)⟩⟩,
   .regular ⟨.polynomial 4,[402, 4, 21, 3, 354],⟨areaIndex (1,2,5),true,(184387/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 381, 390, 6, 256],⟨areaIndex (1,2,3),true,(132217/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 368, 8, 382, 307],⟨areaIndex (1,3,9),true,(11079/62500)⟩⟩, .regular ⟨.polynomial 10,[2, 369, 9, 37, 308],⟨areaIndex (1,5,9),true,(60573/250000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 363, 14, 371, 5],⟨areaIndex (2,5,8),true,(353/2000)⟩⟩, .regular ⟨.polynomial 50,[391, 5, 388, 31, 22],⟨areaIndex (3,4,7),true,(24723/250000)⟩⟩,
   .regular ⟨.polynomial 43,[32, 362, 301, 365, 30],⟨areaIndex (3,7,8),true,(125611/1000000)⟩⟩, .regular ⟨.polynomial 14,[396, 373, 3, 387, 354],⟨areaIndex (2,5,9),true,(7731/62500)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(7731/62500)⟩, ⟨areaIndex (3,7,8),true,(125611/1000000)⟩, ⟨areaIndex (3,4,7),true,(24723/250000)⟩,
   ⟨areaIndex (2,5,8),true,(353/2000)⟩, ⟨areaIndex (1,5,9),true,(60573/250000)⟩, ⟨areaIndex (1,3,9),true,(11079/62500)⟩,
   ⟨areaIndex (1,2,3),true,(132217/1000000)⟩, ⟨areaIndex (1,2,5),true,(184387/1000000)⟩, ⟨areaIndex (4,5,7),true,(62307/200000)⟩,
   ⟨areaIndex (3,5,7),false,(498567/1000000)⟩, ⟨areaIndex (4,5,7),false,(553067/1000000)⟩, ⟨areaIndex (1,2,4),true,(170143/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 20,[374, 386, 0, 2, 388, 8, 313],⟨areaIndex (4,7,9),true,(11659/100000)⟩⟩, .regular ⟨.polynomial 44,[36, 368, 392, 376, 395, 66, 24],⟨areaIndex (1,5,8),true,(208387/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 366, 6, 3, 7, 369, 351],⟨areaIndex (1,7,8),true,(71207/500000)⟩⟩, .regular ⟨.polynomial 23,[16, 367, 3, 4, 391, 370, 352],⟨areaIndex (2,7,8),true,(6931/62500)⟩⟩,
   .regular ⟨.polynomial 24,[411, 21, 59, 28, 33, 3, 355],⟨areaIndex (0,7,9),true,(30659/200000)⟩⟩, .regular ⟨.polynomial 45,[399, 396, 7],⟨areaIndex (1,3,4),true,(71223/250000)⟩⟩,
   .regular ⟨.polynomial 47,[381, 7, 373],⟨areaIndex (3,5,7),true,(311611/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 356, 310],⟨areaIndex (5,7,9),false,(69219/200000)⟩⟩,
   .regular ⟨.polynomial 30,[34, 7, 372],⟨areaIndex (4,8,9),true,(330667/1000000)⟩⟩, .regular ⟨.polynomial 33,[22],⟨areaIndex (3,4,5),false,(2893/10000)⟩⟩,
   .regular ⟨.polynomial 34,[22],⟨areaIndex (2,3,4),false,(2893/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[372, 314, 6, 414, 412, 389, 2],⟨areaIndex (4,7,8),true,(3027/25000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(3027/25000)⟩, ⟨areaIndex (2,3,4),false,(2893/10000)⟩, ⟨areaIndex (3,4,5),false,(2893/10000)⟩,
   ⟨areaIndex (4,8,9),true,(330667/1000000)⟩, ⟨areaIndex (5,7,9),false,(69219/200000)⟩, ⟨areaIndex (3,5,7),true,(311611/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(71223/250000)⟩, ⟨areaIndex (0,7,9),true,(30659/200000)⟩, ⟨areaIndex (2,7,8),true,(6931/62500)⟩,
   ⟨areaIndex (1,7,8),true,(71207/500000)⟩, ⟨areaIndex (1,5,8),true,(208387/1000000)⟩, ⟨areaIndex (4,7,9),true,(11659/100000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[368, 5, 31, 406, 368],⟨areaIndex (1,5,7),false,(14639/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[369, 6, 32, 407, 410, 401, 13],⟨areaIndex (2,7,9),true,(95883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[365, 22, 32, 400, 3, 4],⟨areaIndex (3,4,7),false,(42403/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[36, 379, 318, 16, 29, 13, 19],⟨areaIndex (1,5,7),true,(152149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[37, 380, 319, 17, 29, 19, 16],⟨areaIndex (2,5,7),true,(47107/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[27, 384, 5, 82, 28, 24, 32],⟨areaIndex (1,2,8),true,(24019/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[38, 382, 17, 6, 29, 0, 415],⟨areaIndex (1,2,7),true,(154327/1000000)⟩⟩, .regular ⟨.polynomial 35,[16, 386],⟨areaIndex (1,3,5),true,(92783/125000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 387],⟨areaIndex (2,3,5),true,(355373/500000)⟩⟩, .regular ⟨.polynomial 37,[17, 388],⟨areaIndex (2,4,5),true,(355373/500000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 413, 408],⟨areaIndex (1,2,4),true,(340327/1000000)⟩⟩, .regular ⟨.polynomial 49,[374, 409, 6],⟨areaIndex (4,5,7),false,(276521/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(276521/500000)⟩, ⟨areaIndex (1,2,4),true,(340327/1000000)⟩, ⟨areaIndex (2,4,5),true,(355373/500000)⟩,
   ⟨areaIndex (2,3,5),true,(355373/500000)⟩, ⟨areaIndex (1,3,5),true,(92783/125000)⟩, ⟨areaIndex (1,2,7),true,(154327/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(24019/125000)⟩, ⟨areaIndex (2,5,7),true,(47107/200000)⟩, ⟨areaIndex (1,5,7),true,(152149/500000)⟩,
   ⟨areaIndex (3,4,7),false,(42403/200000)⟩, ⟨areaIndex (2,7,9),true,(95883/1000000)⟩, ⟨areaIndex (1,5,7),false,(14639/25000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 41,[89, 12, 391],⟨areaIndex (4,5,7),true,(155769/500000)⟩⟩, .regular ⟨.polynomial 4,[435, 3, 54, 2, 387],⟨areaIndex (1,2,5),true,(36881/200000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 414, 423, 5, 289],⟨areaIndex (1,2,3),true,(66113/500000)⟩⟩, .regular ⟨.polynomial 7,[0, 401, 7, 415, 340],⟨areaIndex (1,3,9),true,(88641/500000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 402, 8, 28, 341],⟨areaIndex (1,5,9),true,(30291/125000)⟩⟩, .regular ⟨.polynomial 12,[8, 396, 12, 404, 38],⟨areaIndex (2,5,8),true,(88257/500000)⟩⟩,
   .regular ⟨.polynomial 50,[424, 5, 421, 23, 17],⟨areaIndex (3,4,7),true,(98969/1000000)⟩⟩, .regular ⟨.polynomial 43,[24, 395, 334, 398, 23],⟨areaIndex (3,7,8),true,(393/3125)⟩⟩,
   .regular ⟨.polynomial 14,[429, 406, 3, 420, 387],⟨areaIndex (2,5,9),true,(123701/1000000)⟩⟩, .regular ⟨.polynomial 20,[407, 419, 0, 2, 421, 8, 346],⟨areaIndex (4,7,9),true,(116601/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[28, 401, 425, 409, 428, 99, 19],⟨areaIndex (1,5,8),true,(208511/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 399, 6, 3, 7, 402, 384],⟨areaIndex (1,7,8),true,(71239/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(71239/500000)⟩, ⟨areaIndex (1,5,8),true,(208511/1000000)⟩, ⟨areaIndex (4,7,9),true,(116601/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(123701/1000000)⟩, ⟨areaIndex (3,7,8),true,(393/3125)⟩, ⟨areaIndex (3,4,7),true,(98969/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(88257/500000)⟩, ⟨areaIndex (1,5,9),true,(30291/125000)⟩, ⟨areaIndex (1,3,9),true,(88641/500000)⟩,
   ⟨areaIndex (1,2,3),true,(66113/500000)⟩, ⟨areaIndex (1,2,5),true,(36881/200000)⟩, ⟨areaIndex (4,5,7),true,(155769/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 23,[15, 400, 3, 4, 424, 403, 385],⟨areaIndex (2,7,8),true,(4437/40000)⟩⟩, .regular ⟨.polynomial 24,[444, 54, 92, 23, 66, 3, 388],⟨areaIndex (0,7,9),true,(76649/500000)⟩⟩,
   .regular ⟨.polynomial 45,[432, 429, 7],⟨areaIndex (1,3,4),true,(284969/1000000)⟩⟩, .regular ⟨.polynomial 47,[414, 7, 406],⟨areaIndex (3,5,7),true,(3897/12500)⟩⟩,
   .regular ⟨.polynomial 28,[0, 389, 343],⟨areaIndex (5,7,9),false,(172973/500000)⟩⟩, .regular ⟨.polynomial 30,[29, 7, 405],⟨areaIndex (4,8,9),true,(330681/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21],⟨areaIndex (3,4,5),false,(144627/500000)⟩⟩, .regular ⟨.polynomial 34,[21],⟨areaIndex (2,3,4),false,(144627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[405, 347, 6, 447, 445, 422, 2],⟨areaIndex (4,7,8),true,(121081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[401, 5, 29, 439, 401],⟨areaIndex (1,5,7),false,(585411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[397, 21, 29, 432, 2, 3],⟨areaIndex (3,4,7),false,(211973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[68, 411, 350, 15, 27, 12, 18],⟨areaIndex (1,5,7),true,(304409/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(304409/1000000)⟩, ⟨areaIndex (3,4,7),false,(211973/1000000)⟩, ⟨areaIndex (1,5,7),false,(585411/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(121081/1000000)⟩, ⟨areaIndex (2,3,4),false,(144627/500000)⟩, ⟨areaIndex (3,4,5),false,(144627/500000)⟩,
   ⟨areaIndex (4,8,9),true,(330681/1000000)⟩, ⟨areaIndex (5,7,9),false,(172973/500000)⟩, ⟨areaIndex (3,5,7),true,(3897/12500)⟩,
   ⟨areaIndex (1,3,4),true,(284969/1000000)⟩, ⟨areaIndex (0,7,9),true,(76649/500000)⟩, ⟨areaIndex (2,7,8),true,(4437/40000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[69, 412, 351, 16, 27, 18, 15],⟨areaIndex (2,5,7),true,(235549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[25, 416, 4, 114, 26, 23, 30],⟨areaIndex (1,2,8),true,(19219/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,1,2, false⟩,[70, 414, 16, 5, 27, 0, 447],⟨areaIndex (1,2,7),true,(154343/1000000)⟩⟩, .regular ⟨.polynomial 35,[15, 418],⟨areaIndex (1,3,5),true,(92791/125000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 419],⟨areaIndex (2,3,5),true,(28431/40000)⟩⟩, .regular ⟨.polynomial 37,[16, 420],⟨areaIndex (2,4,5),true,(28431/40000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 445, 440],⟨areaIndex (1,2,4),true,(340343/1000000)⟩⟩, .regular ⟨.polynomial 41,[120, 10, 422],⟨areaIndex (4,5,7),true,(311539/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[466, 2, 85, 1, 418],⟨areaIndex (1,2,5),true,(184413/1000000)⟩⟩, .regular ⟨.polynomial 10,[0, 431, 5, 24, 370],⟨areaIndex (1,5,9),true,(242347/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 425, 9, 433, 67],⟨areaIndex (2,5,8),true,(88261/500000)⟩⟩, .regular ⟨.polynomial 50,[453, 3, 450, 19, 13],⟨areaIndex (3,4,7),true,(49509/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(49509/500000)⟩, ⟨areaIndex (2,5,8),true,(88261/500000)⟩, ⟨areaIndex (1,5,9),true,(242347/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(184413/1000000)⟩, ⟨areaIndex (4,5,7),true,(311539/1000000)⟩, ⟨areaIndex (1,2,4),true,(340343/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(28431/40000)⟩, ⟨areaIndex (2,3,5),true,(28431/40000)⟩, ⟨areaIndex (1,3,5),true,(92791/125000)⟩,
   ⟨areaIndex (1,2,7),true,(154343/1000000)⟩, ⟨areaIndex (1,2,8),true,(19219/100000)⟩, ⟨areaIndex (2,5,7),true,(235549/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 43,[20, 424, 363, 427, 19],⟨areaIndex (3,7,8),true,(62927/500000)⟩⟩, .regular ⟨.polynomial 14,[458, 435, 3, 449, 416],⟨areaIndex (2,5,9),true,(15463/125000)⟩⟩,
   .regular ⟨.polynomial 20,[436, 448, 0, 2, 450, 6, 375],⟨areaIndex (4,7,9),true,(1822/15625)⟩⟩, .regular ⟨.polynomial 44,[24, 430, 454, 438, 457, 128, 16],⟨areaIndex (1,5,8),true,(104293/500000)⟩⟩,
   .regular ⟨.polynomial 24,[471, 81, 119, 50, 93, 1, 415],⟨areaIndex (0,7,9),true,(153301/1000000)⟩⟩, .regular ⟨.polynomial 51,[468, 0, 368],⟨areaIndex (0,3,9),true,(201351/500000)⟩⟩,
   .regular ⟨.polynomial 47,[441, 5, 433],⟨areaIndex (3,5,7),true,(155927/500000)⟩⟩, .regular ⟨.polynomial 29,[6, 370, 431],⟨areaIndex (3,8,9),true,(75051/200000)⟩⟩,
   .regular ⟨.polynomial 34,[14],⟨areaIndex (2,3,4),false,(11569/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[425, 2, 21, 463, 425],⟨areaIndex (1,5,7),false,(585317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[91, 434, 373, 9, 18, 6, 12],⟨areaIndex (1,5,7),true,(12179/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[92, 435, 374, 10, 18, 12, 9],⟨areaIndex (2,5,7),true,(117779/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(117779/500000)⟩, ⟨areaIndex (1,5,7),true,(12179/40000)⟩, ⟨areaIndex (1,5,7),false,(585317/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(11569/40000)⟩, ⟨areaIndex (3,8,9),true,(75051/200000)⟩, ⟨areaIndex (3,5,7),true,(155927/500000)⟩,
   ⟨areaIndex (0,3,9),true,(201351/500000)⟩, ⟨areaIndex (0,7,9),true,(153301/1000000)⟩, ⟨areaIndex (1,5,8),true,(104293/500000)⟩,
   ⟨areaIndex (4,7,9),true,(1822/15625)⟩, ⟨areaIndex (2,5,9),true,(15463/125000)⟩, ⟨areaIndex (3,7,8),true,(62927/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(141729/500000)⟩, ⟨areaIndex (0,3,9),true,(201351/500000)⟩, ⟨areaIndex (0,7,9),true,(153301/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(340343/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(92791/125000)⟩,
   ⟨areaIndex (1,5,7),true,(12179/40000)⟩, ⟨areaIndex (1,5,7),false,(585317/1000000)⟩, ⟨areaIndex (1,5,8),true,(104293/500000)⟩,
   ⟨areaIndex (2,3,4),false,(11569/40000)⟩, ⟨areaIndex (2,4,5),true,(28431/40000)⟩, ⟨areaIndex (2,5,7),true,(117779/500000)⟩,
   ⟨areaIndex (2,7,9),true,(95883/1000000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,8,9),true,(75051/200000)⟩,
   ⟨areaIndex (4,5,7),true,(311539/1000000)⟩, ⟨areaIndex (4,5,8),true,(48729/500000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (5,7,9),true,(159139/1000000)⟩, ⟨areaIndex (5,8,9),true,(159139/1000000)⟩]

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
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hsub : exported.all (state34.contains) = true := by decide +kernel
  intro e he
  exact hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpppppmStage0
