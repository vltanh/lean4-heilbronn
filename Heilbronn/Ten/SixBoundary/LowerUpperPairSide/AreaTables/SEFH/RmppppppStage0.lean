module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpppppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppppppStage0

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
   Bracket.fact (3,5,8) true, Bracket.fact (1,4,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(421329362903/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(166264580127/250000000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(416593044387/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(956220343/1000000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (0,1,4),false,(77955556953/100000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(16602976833/125000000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(29680589/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(470749/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (77955556953/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (16602976833/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (29680589/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (59732467597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (470749/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,5,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,5,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,4,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,1,2,4,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨9,3,4,5,7⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 2 1 4 5 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 4 2 3 5 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 1 4 3 5 7 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 1 4 5 7 8 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 1 5 3 7 8 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 1 8 2 4 5 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 3 1 4 5 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 3 1 4 5 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 5 9 0 3 4 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 5 9 1 3 4 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 7 8 1 3 5 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 7 8 2 3 5 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 7 9 0 2 4 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 8 9 1 3 5 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 8 9 2 3 5 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,3,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,3,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (3,5,7,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (3,7,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (4,7,8,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .fan (0,2,3) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,4,5) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (3,5,7) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (4,5,7) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨7,4,5,8,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 4 7 1 3 5 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 9 0 2 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,3,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (2,3,5,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (3,5,7,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (4,5,7,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (0,3,5) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (2,3,5) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨5,0,2,3,7⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 5 7 1 2 3 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (0,4,5,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (1,4,5,7)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (1,5,7,9)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (2,3,5,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (2,5,7,9)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (3,5,8,9)

def clause77 : Clause := [(relation77.index facts false).getD []]

def terms78 : SignedPoly := [((1),[(1,2,3),(1,2,7)]), ((-1023/1000),[(1,2,3)]), ((1023/1000),[(2,3,7)])]

def clause78 : Clause := [(terms78.index facts).getD []]

theorem clause78_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause78).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms78 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 3) (c := 4) (d := 7) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms78,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms79 : SignedPoly := [((1),[(1,3,8),(3,8,9)]), ((-1023/1000),[(1,3,8)]), ((-1023/1000),[(1,8,9)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 1) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms80 : SignedPoly := [((1),[(1,3,9),(1,7,9)]), ((1023/1000),[(1,3,9)]), ((1023/1000),[(3,7,9)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 3) (c := 4) (d := 7) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation81 : Relation := .fan (1,3,5) 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (3,8,9) 7

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨1,2,3,5,9⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨8,3,5,7,9⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 2 5 1 3 4 7

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 3 7 1 2 5 9

def clause88 : Clause := [(relation88.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88]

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
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   clause78_holds S hs,
   clause79_holds S hs,
   clause80_holds S hs,
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 43, 21],⟨areaIndex (1,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 36, 22],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 25, 19],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 29, 19],⟨areaIndex (3,8,9),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 50, 63, 55, 18],⟨areaIndex (1,2,5),true,(1467/15625)⟩⟩, .regular ⟨.polynomial 5,[0, 44, 54, 45, 7],⟨areaIndex (1,2,3),true,(3443/31250)⟩⟩,
   .regular ⟨.polynomial 5,[1, 45, 55, 46, 15],⟨areaIndex (2,5,9),true,(105581/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 43, 56, 45, 9],⟨areaIndex (1,2,4),true,(3443/31250)⟩⟩,
   .regular ⟨.polynomial 7,[46, 42, 45, 43, 6],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 34, 56, 48, 14],⟨areaIndex (1,3,9),true,(147459/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 32, 55, 48, 16],⟨areaIndex (2,4,7),true,(1351/12500)⟩⟩, .regular ⟨.polynomial 10,[3, 31, 57, 47, 14],⟨areaIndex (1,4,9),true,(31989/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(31989/200000)⟩, ⟨areaIndex (2,4,7),true,(1351/12500)⟩, ⟨areaIndex (1,3,9),true,(147459/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (1,2,4),true,(3443/31250)⟩, ⟨areaIndex (2,5,9),true,(105581/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(3443/31250)⟩, ⟨areaIndex (1,2,5),true,(1467/15625)⟩, ⟨areaIndex (3,8,9),false,(628107/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(628107/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (1,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[57, 32, 0, 34, 18],⟨areaIndex (4,7,9),true,(123831/1000000)⟩⟩, .regular ⟨.polynomial 12,[72, 51, 67, 8, 19],⟨areaIndex (0,2,5),true,(4117/40000)⟩⟩,
   .regular ⟨.polynomial 13,[73, 34, 68, 56, 20],⟨areaIndex (0,5,9),true,(115247/1000000)⟩⟩, .regular ⟨.polynomial 14,[10, 37, 61, 6, 18],⟨areaIndex (1,5,7),true,(112547/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 36, 62, 9, 19],⟨areaIndex (1,5,9),true,(157027/1000000)⟩⟩, .regular ⟨.polynomial 16,[64, 35, 1, 43, 14],⟨areaIndex (1,5,8),true,(5971/50000)⟩⟩,
   .regular ⟨.polynomial 17,[58, 36, 9, 44, 15],⟨areaIndex (2,5,8),true,(1849/15625)⟩⟩, .regular ⟨.polynomial 18,[45, 36, 44, 37, 16],⟨areaIndex (5,8,9),true,(58263/500000)⟩⟩,
   .regular ⟨.polynomial 19,[69, 45, 3, 59, 27],⟨areaIndex (2,5,9),true,(7027/62500)⟩⟩, .regular ⟨.polynomial 20,[49, 38, 46, 8, 21],⟨areaIndex (3,7,9),true,(112249/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[47, 37, 0, 2, 18],⟨areaIndex (5,7,9),true,(6179/50000)⟩⟩, .regular ⟨.polynomial 22,[69, 80, 43, 83, 11, 9, 35],⟨areaIndex (1,5,9),true,(165097/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(165097/1000000)⟩, ⟨areaIndex (5,7,9),true,(6179/50000)⟩, ⟨areaIndex (3,7,9),true,(112249/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(7027/62500)⟩, ⟨areaIndex (5,8,9),true,(58263/500000)⟩, ⟨areaIndex (2,5,8),true,(1849/15625)⟩,
   ⟨areaIndex (1,5,8),true,(5971/50000)⟩, ⟨areaIndex (1,5,9),true,(157027/1000000)⟩, ⟨areaIndex (1,5,7),true,(112547/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(115247/1000000)⟩, ⟨areaIndex (0,2,5),true,(4117/40000)⟩, ⟨areaIndex (4,7,9),true,(123831/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[49, 16, 3, 72, 63, 70, 29],⟨areaIndex (1,4,9),true,(164909/1000000)⟩⟩, .regular ⟨.polynomial 24,[52, 0, 2, 73, 50, 70, 31],⟨areaIndex (3,7,9),true,(29241/200000)⟩⟩,
   .regular ⟨.polynomial 25,[44, 1, 41, 72, 6, 71, 25],⟨areaIndex (5,7,9),true,(130417/1000000)⟩⟩, .regular ⟨.polynomial 26,[51, 3, 42, 74, 1, 9, 23],⟨areaIndex (1,5,7),true,(77499/500000)⟩⟩,
   .regular ⟨.polynomial 27,[48, 78, 7, 72, 64, 10, 31],⟨areaIndex (1,8,9),true,(7587/62500)⟩⟩, .regular ⟨.polynomial 28,[51, 23, 1, 70, 74, 69, 35],⟨areaIndex (2,3,7),true,(128901/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[76, 69, 50, 24, 6, 71, 35],⟨areaIndex (1,4,9),true,(83953/500000)⟩⟩, .regular ⟨.polynomial 30,[87, 11, 60, 16, 84, 56, 31],⟨areaIndex (0,3,8),true,(13229/125000)⟩⟩,
   .regular ⟨.polynomial 31,[80, 5, 62, 8, 77, 57, 32],⟨areaIndex (1,3,7),true,(58891/500000)⟩⟩, .regular ⟨.polynomial 32,[80, 48, 9, 57, 23, 51, 34],⟨areaIndex (1,7,8),true,(14373/125000)⟩⟩,
   .regular ⟨.polynomial 33,[74, 49, 13, 58, 73, 52, 35],⟨areaIndex (2,7,8),true,(102747/1000000)⟩⟩, .regular ⟨.polynomial 34,[93, 8, 89, 68, 21, 22, 38],⟨areaIndex (0,7,9),true,(11353/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(11353/100000)⟩, ⟨areaIndex (2,7,8),true,(102747/1000000)⟩, ⟨areaIndex (1,7,8),true,(14373/125000)⟩,
   ⟨areaIndex (1,3,7),true,(58891/500000)⟩, ⟨areaIndex (0,3,8),true,(13229/125000)⟩, ⟨areaIndex (1,4,9),true,(83953/500000)⟩,
   ⟨areaIndex (2,3,7),true,(128901/1000000)⟩, ⟨areaIndex (1,8,9),true,(7587/62500)⟩, ⟨areaIndex (1,5,7),true,(77499/500000)⟩,
   ⟨areaIndex (5,7,9),true,(130417/1000000)⟩, ⟨areaIndex (3,7,9),true,(29241/200000)⟩, ⟨areaIndex (1,4,9),true,(164909/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[83, 51, 63, 7, 3, 16, 32],⟨areaIndex (1,5,7),true,(5579/31250)⟩⟩, .regular ⟨.polynomial 36,[77, 52, 64, 69, 7, 17, 33],⟨areaIndex (2,5,7),true,(167979/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 90, 64],⟨areaIndex (0,3,5),true,(36479/125000)⟩⟩, .regular ⟨.polynomial 38,[9, 4, 63],⟨areaIndex (2,3,8),true,(40581/125000)⟩⟩,
   .regular ⟨.polynomial 39,[41, 14, 13],⟨areaIndex (3,5,7),false,(107497/200000)⟩⟩, .regular ⟨.polynomial 40,[65, 15, 56],⟨areaIndex (3,8,9),true,(66441/200000)⟩⟩,
   .regular ⟨.polynomial 41,[61, 29, 57],⟨areaIndex (4,8,9),true,(309831/1000000)⟩⟩, .regular ⟨.polynomial 42,[37],⟨areaIndex (1,2,5),true,(3443/31250)⟩⟩,
   .regular ⟨.polynomial 43,[98],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 44,[76],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[57, 20, 10, 101, 99, 75, 3],⟨areaIndex (4,7,8),true,(59309/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[57, 68, 99, 100, 102, 77, 74],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(115293/1000000)⟩, ⟨areaIndex (4,7,8),true,(59309/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(3443/31250)⟩, ⟨areaIndex (4,8,9),true,(309831/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(66441/200000)⟩, ⟨areaIndex (3,5,7),false,(107497/200000)⟩, ⟨areaIndex (2,3,8),true,(40581/125000)⟩,
   ⟨areaIndex (0,3,5),true,(36479/125000)⟩, ⟨areaIndex (2,5,7),true,(167979/1000000)⟩, ⟨areaIndex (1,5,7),true,(5579/31250)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[56, 75, 11, 15, 97, 87, 27],⟨areaIndex (2,7,9),true,(95311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[55, 71, 12, 94, 43, 90, 89],⟨areaIndex (2,3,7),true,(34687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[56, 72, 13, 95, 40, 78, 75],⟨areaIndex (3,7,9),true,(43409/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,4,9, true⟩,[57, 73, 14, 96, 20, 71],⟨areaIndex (4,7,9),true,(2527/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[6, 78, 33, 12, 93, 55],⟨areaIndex (2,4,8),false,(132143/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[0, 6, 18, 42, 9, 99, 35],⟨areaIndex (1,5,7),true,(202477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[13, 72, 6, 80, 101, 0],⟨areaIndex (1,5,8),true,(31023/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[14, 73, 7, 81, 95, 17],⟨areaIndex (2,5,8),true,(74573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[15, 74, 8, 82, 81, 29],⟨areaIndex (5,8,9),true,(142647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,4, true⟩,[58, 0, 15, 83, 105, 63, 26],⟨areaIndex (1,4,8),false,(581217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[59, 1, 16, 84, 59],⟨areaIndex (3,8,9),false,(28923/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[60, 2, 17, 85, 90, 79],⟨areaIndex (4,5,8),true,(47787/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(47787/500000)⟩, ⟨areaIndex (3,8,9),false,(28923/50000)⟩, ⟨areaIndex (1,4,8),false,(581217/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(142647/1000000)⟩, ⟨areaIndex (2,5,8),true,(74573/500000)⟩, ⟨areaIndex (1,5,8),true,(31023/200000)⟩,
   ⟨areaIndex (1,5,7),true,(202477/1000000)⟩, ⟨areaIndex (2,4,8),false,(132143/200000)⟩, ⟨areaIndex (4,7,9),true,(2527/20000)⟩,
   ⟨areaIndex (3,7,9),true,(43409/250000)⟩, ⟨areaIndex (2,3,7),true,(34687/200000)⟩, ⟨areaIndex (2,7,9),true,(95311/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[1, 75, 9, 12, 107, 5, 36],⟨areaIndex (1,5,7),true,(243741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[2, 76, 10, 13, 101, 5, 40],⟨areaIndex (2,5,7),true,(27119/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[3, 77, 11, 14, 87, 5],⟨areaIndex (5,7,9),true,(154393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[63, 0, 11, 85, 121, 18, 120],⟨areaIndex (0,2,7),true,(1901/10000)⟩⟩,
   .regular ⟨.polynomial 45,[30, 82],⟨areaIndex (1,3,5),true,(357417/500000)⟩⟩, .regular ⟨.polynomial 46,[31, 83],⟨areaIndex (1,4,5),true,(357417/500000)⟩⟩,
   .regular ⟨.polynomial 47,[31, 84],⟨areaIndex (2,3,5),true,(702597/1000000)⟩⟩, .regular ⟨.polynomial 48,[32, 85],⟨areaIndex (2,4,5),true,(702597/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[4, 123, 18],⟨areaIndex (0,2,3),true,(91307/200000)⟩⟩, .regular ⟨.polynomial 50,[122, 121, 9],⟨areaIndex (0,4,5),true,(140787/500000)⟩⟩,
   .regular ⟨.polynomial 51,[96, 22, 88],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩, .regular ⟨.polynomial 2,[72, 20, 8],⟨areaIndex (3,5,7),false,(243039/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(243039/500000)⟩, ⟨areaIndex (3,5,7),true,(301293/1000000)⟩, ⟨areaIndex (0,4,5),true,(140787/500000)⟩,
   ⟨areaIndex (0,2,3),true,(91307/200000)⟩, ⟨areaIndex (2,4,5),true,(702597/1000000)⟩, ⟨areaIndex (2,3,5),true,(702597/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(357417/500000)⟩, ⟨areaIndex (1,3,5),true,(357417/500000)⟩, ⟨areaIndex (0,2,7),true,(1901/10000)⟩,
   ⟨areaIndex (5,7,9),true,(154393/1000000)⟩, ⟨areaIndex (2,5,7),true,(27119/125000)⟩, ⟨areaIndex (1,5,7),true,(243741/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 2,[73, 1, 21],⟨areaIndex (5,7,9),false,(169589/500000)⟩⟩, .regular ⟨.polynomial 52,[13, 26, 91],⟨areaIndex (4,5,7),true,(38399/125000)⟩⟩,
   .regular ⟨.polynomial 5,[30, 113, 123, 7, 76],⟨areaIndex (1,2,3),true,(14207/125000)⟩⟩, .regular ⟨.polynomial 6,[31, 111, 124, 7, 77],⟨areaIndex (1,2,4),true,(14207/125000)⟩⟩,
   .regular ⟨.polynomial 8,[1, 101, 11, 115, 30],⟨areaIndex (1,3,9),true,(160261/1000000)⟩⟩, .regular ⟨.polynomial 11,[122, 97, 46, 3, 83],⟨areaIndex (4,7,9),true,(3293/25000)⟩⟩,
   .regular ⟨.polynomial 53,[33, 98, 8, 57, 81],⟨areaIndex (0,5,9),true,(127773/500000)⟩⟩, .regular ⟨.polynomial 15,[35, 99, 13, 58, 82],⟨areaIndex (1,5,9),true,(177899/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[15, 98, 19, 106, 8],⟨areaIndex (1,5,8),true,(183401/1000000)⟩⟩, .regular ⟨.polynomial 18,[107, 18, 106, 99, 9],⟨areaIndex (5,8,9),true,(2029/12500)⟩⟩,
   .regular ⟨.polynomial 54,[11, 97, 31, 100, 9],⟨areaIndex (3,7,8),true,(130221/1000000)⟩⟩, .regular ⟨.polynomial 55,[9, 98, 5, 101, 10],⟨areaIndex (4,7,8),true,(60173/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(60173/500000)⟩, ⟨areaIndex (3,7,8),true,(130221/1000000)⟩, ⟨areaIndex (5,8,9),true,(2029/12500)⟩,
   ⟨areaIndex (1,5,8),true,(183401/1000000)⟩, ⟨areaIndex (1,5,9),true,(177899/1000000)⟩, ⟨areaIndex (0,5,9),true,(127773/500000)⟩,
   ⟨areaIndex (4,7,9),true,(3293/25000)⟩, ⟨areaIndex (1,3,9),true,(160261/1000000)⟩, ⟨areaIndex (1,2,4),true,(14207/125000)⟩,
   ⟨areaIndex (1,2,3),true,(14207/125000)⟩, ⟨areaIndex (4,5,7),true,(38399/125000)⟩, ⟨areaIndex (5,7,9),false,(169589/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[133, 109, 4, 123, 91],⟨areaIndex (2,5,9),true,(115189/1000000)⟩⟩, .regular ⟨.polynomial 22,[19, 142, 105, 145, 54, 40, 97],⟨areaIndex (1,5,9),true,(1261/6250)⟩⟩,
   .regular ⟨.polynomial 23,[111, 10, 1, 134, 125, 20, 40],⟨areaIndex (1,4,9),true,(44777/250000)⟩⟩, .regular ⟨.polynomial 25,[105, 0, 102, 21, 5, 132, 29],⟨areaIndex (5,7,9),true,(169011/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 127, 108, 13, 2, 129, 42],⟨areaIndex (1,4,9),true,(46651/250000)⟩⟩, .regular ⟨.polynomial 56,[114, 134, 3, 119, 12, 15, 97],⟨areaIndex (4,7,9),true,(33463/250000)⟩⟩,
   .regular ⟨.polynomial 30,[146, 8, 119, 11, 143, 115, 90],⟨areaIndex (0,3,8),true,(1997/15625)⟩⟩, .regular ⟨.polynomial 31,[139, 3, 121, 5, 136, 116, 91],⟨areaIndex (1,3,7),true,(1029/8000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 107, 6, 9, 15, 110, 93],⟨areaIndex (1,7,8),true,(132239/1000000)⟩⟩, .regular ⟨.polynomial 33,[26, 108, 8, 10, 132, 111, 94],⟨areaIndex (2,7,8),true,(10931/100000)⟩⟩,
   .regular ⟨.polynomial 57,[25, 6, 55, 45, 49, 43, 48],⟨areaIndex (0,7,9),true,(169149/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 147, 121],⟨areaIndex (0,3,5),true,(19613/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(19613/62500)⟩, ⟨areaIndex (0,7,9),true,(169149/1000000)⟩, ⟨areaIndex (2,7,8),true,(10931/100000)⟩,
   ⟨areaIndex (1,7,8),true,(132239/1000000)⟩, ⟨areaIndex (1,3,7),true,(1029/8000)⟩, ⟨areaIndex (0,3,8),true,(1997/15625)⟩,
   ⟨areaIndex (4,7,9),true,(33463/250000)⟩, ⟨areaIndex (1,4,9),true,(46651/250000)⟩, ⟨areaIndex (5,7,9),true,(169011/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(44777/250000)⟩, ⟨areaIndex (1,5,9),true,(1261/6250)⟩, ⟨areaIndex (2,5,9),true,(115189/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 58,[4, 3, 13],⟨areaIndex (1,3,8),true,(78217/200000)⟩⟩, .regular ⟨.polynomial 59,[51, 101, 122],⟨areaIndex (2,5,9),false,(314797/500000)⟩⟩,
   .regular ⟨.polynomial 60,[124, 15, 116],⟨areaIndex (3,5,7),true,(316221/1000000)⟩⟩, .regular ⟨.polynomial 39,[100, 48, 11],⟨areaIndex (3,5,7),false,(23573/50000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 49, 115],⟨areaIndex (3,8,9),true,(396857/1000000)⟩⟩, .regular ⟨.polynomial 61,[41, 17, 119],⟨areaIndex (4,5,7),true,(7723/25000)⟩⟩,
   .regular ⟨.polynomial 41,[18, 12, 117],⟨areaIndex (4,8,9),true,(173599/500000)⟩⟩, .regular ⟨.polynomial 42,[28],⟨areaIndex (1,2,5),true,(14207/125000)⟩⟩,
   .regular ⟨.polynomial 43,[34],⟨areaIndex (0,2,5),true,(140787/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[116, 54, 10, 160, 158, 134, 2],⟨areaIndex (4,7,8),true,(123033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[114, 132, 25, 9, 155, 145, 21],⟨areaIndex (2,8,9),true,(101763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[113, 5, 46, 152, 113],⟨areaIndex (1,5,7),false,(479657/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(479657/1000000)⟩, ⟨areaIndex (2,8,9),true,(101763/1000000)⟩, ⟨areaIndex (4,7,8),true,(123033/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(140787/500000)⟩, ⟨areaIndex (1,2,5),true,(14207/125000)⟩, ⟨areaIndex (4,8,9),true,(173599/500000)⟩,
   ⟨areaIndex (4,5,7),true,(7723/25000)⟩, ⟨areaIndex (3,8,9),true,(396857/1000000)⟩, ⟨areaIndex (3,5,7),false,(23573/50000)⟩,
   ⟨areaIndex (3,5,7),true,(316221/1000000)⟩, ⟨areaIndex (2,5,9),false,(314797/500000)⟩, ⟨areaIndex (1,3,8),true,(78217/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[114, 6, 47, 153, 33, 149, 41],⟨areaIndex (2,3,7),true,(177103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[115, 7, 48, 154, 32, 137, 134],⟨areaIndex (3,7,9),true,(17997/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, true⟩,[64, 11, 48, 1, 5, 14],⟨areaIndex (0,5,7),true,(173231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[65, 12, 49, 2, 65],⟨areaIndex (2,5,7),false,(103419/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[12, 130, 29, 138, 16, 1],⟨areaIndex (0,5,8),true,(96073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[13, 131, 30, 139, 48, 52],⟨areaIndex (1,5,8),true,(5909/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[14, 132, 31, 140, 47, 52],⟨areaIndex (2,5,8),true,(181389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[15, 133, 32, 141, 140, 27],⟨areaIndex (5,8,9),true,(170237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[117, 28, 6, 17, 70, 155],⟨areaIndex (2,3,7),false,(165139/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[118, 29, 7, 18, 118],⟨areaIndex (5,7,9),false,(79479/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,4, true⟩,[119, 2, 17, 144, 166, 124, 29],⟨areaIndex (1,4,8),false,(21767/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[120, 3, 18, 145, 160, 122, 155],⟨areaIndex (2,4,8),false,(561137/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(561137/1000000)⟩, ⟨areaIndex (1,4,8),false,(21767/40000)⟩, ⟨areaIndex (5,7,9),false,(79479/250000)⟩,
   ⟨areaIndex (2,3,7),false,(165139/500000)⟩, ⟨areaIndex (5,8,9),true,(170237/1000000)⟩, ⟨areaIndex (2,5,8),true,(181389/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(5909/31250)⟩, ⟨areaIndex (0,5,8),true,(96073/1000000)⟩, ⟨areaIndex (2,5,7),false,(103419/250000)⟩,
   ⟨areaIndex (0,5,7),true,(173231/1000000)⟩, ⟨areaIndex (3,7,9),true,(17997/100000)⟩, ⟨areaIndex (2,3,7),true,(177103/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[121, 4, 19, 146, 121],⟨areaIndex (3,8,9),false,(55087/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[122, 5, 20, 147, 152, 141],⟨areaIndex (4,5,8),true,(49363/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[123, 6, 21, 148, 150, 122],⟨areaIndex (4,8,9),false,(550743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[2, 138, 13, 40, 58, 9, 37],⟨areaIndex (1,5,7),true,(140421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,4, true⟩,[3, 139, 14, 41, 165, 4, 160],⟨areaIndex (2,4,7),false,(291779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[4, 140, 15, 42, 58, 10, 40],⟨areaIndex (2,5,7),true,(47197/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,9, false⟩,[5, 141, 16, 43, 154, 3],⟨areaIndex (4,7,9),false,(311873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[6, 142, 17, 44, 152, 11],⟨areaIndex (5,7,9),true,(8639/50000)⟩⟩,
   .regular ⟨.polynomial 45,[35, 146],⟨areaIndex (1,3,5),true,(732089/1000000)⟩⟩, .regular ⟨.polynomial 46,[36, 147],⟨areaIndex (1,4,5),true,(732089/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[36, 148],⟨areaIndex (2,4,5),true,(17729/25000)⟩⟩, .regular ⟨.polynomial 62,[40, 18, 157],⟨areaIndex (0,3,5),true,(316881/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(316881/1000000)⟩, ⟨areaIndex (2,4,5),true,(17729/25000)⟩, ⟨areaIndex (1,4,5),true,(732089/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(732089/1000000)⟩, ⟨areaIndex (5,7,9),true,(8639/50000)⟩, ⟨areaIndex (4,7,9),false,(311873/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(47197/200000)⟩, ⟨areaIndex (2,4,7),false,(291779/1000000)⟩, ⟨areaIndex (1,5,7),true,(140421/500000)⟩,
   ⟨areaIndex (4,8,9),false,(550743/1000000)⟩, ⟨areaIndex (4,5,8),true,(49363/500000)⟩, ⟨areaIndex (3,8,9),false,(55087/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 63,[23, 6, 33],⟨areaIndex (2,3,5),true,(729309/1000000)⟩⟩, .regular ⟨.polynomial 2,[134, 23, 5],⟨areaIndex (3,5,7),false,(461357/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[135, 35, 6],⟨areaIndex (3,7,9),false,(162553/500000)⟩⟩, .regular ⟨.polynomial 52,[13, 29, 153],⟨areaIndex (4,5,7),true,(314759/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[32, 175, 185, 3, 38],⟨areaIndex (1,2,3),true,(124517/1000000)⟩⟩, .regular ⟨.polynomial 6,[33, 173, 186, 6, 39],⟨areaIndex (1,2,4),true,(121541/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[183, 158, 49, 2, 144],⟨areaIndex (4,7,9),true,(139837/1000000)⟩⟩, .regular ⟨.polynomial 11,[145, 12, 184, 159, 3],⟨areaIndex (1,4,9),false,(334221/500000)⟩⟩,
   .regular ⟨.polynomial 64,[35, 41, 8, 14, 94],⟨areaIndex (0,5,7),true,(22577/125000)⟩⟩, .regular ⟨.polynomial 65,[9, 159, 0, 167, 7],⟨areaIndex (0,5,8),true,(20057/200000)⟩⟩,
   .regular ⟨.polynomial 18,[168, 14, 167, 160, 8],⟨areaIndex (5,8,9),true,(43681/250000)⟩⟩, .regular ⟨.polynomial 66,[35, 18, 188, 17, 7],⟨areaIndex (1,2,7),false,(374913/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),false,(374913/1000000)⟩, ⟨areaIndex (5,8,9),true,(43681/250000)⟩, ⟨areaIndex (0,5,8),true,(20057/200000)⟩,
   ⟨areaIndex (0,5,7),true,(22577/125000)⟩, ⟨areaIndex (1,4,9),false,(334221/500000)⟩, ⟨areaIndex (4,7,9),true,(139837/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(121541/1000000)⟩, ⟨areaIndex (1,2,3),true,(124517/1000000)⟩, ⟨areaIndex (4,5,7),true,(314759/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(162553/500000)⟩, ⟨areaIndex (3,5,7),false,(461357/1000000)⟩, ⟨areaIndex (2,3,5),true,(729309/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 67,[36, 9, 52, 16, 45],⟨areaIndex (1,7,9),false,(84571/200000)⟩⟩, .regular ⟨.polynomial 68,[33, 10, 36, 17, 46],⟨areaIndex (2,7,9),false,(82133/250000)⟩⟩,
   .regular ⟨.polynomial 54,[47, 161, 36, 164, 28],⟨areaIndex (3,7,8),true,(2903/20000)⟩⟩, .regular ⟨.polynomial 55,[11, 162, 8, 165, 29],⟨areaIndex (4,7,8),true,(132983/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[197, 168, 62, 184, 8],⟨areaIndex (2,5,9),true,(62313/500000)⟩⟩, .regular ⟨.polynomial 70,[188, 169, 0, 177, 150],⟨areaIndex (2,4,9),true,(23379/250000)⟩⟩,
   .regular ⟨.polynomial 22,[20, 207, 170, 210, 61, 45, 162],⟨areaIndex (1,5,9),true,(210043/1000000)⟩⟩, .regular ⟨.polynomial 23,[176, 13, 2, 199, 190, 21, 105],⟨areaIndex (1,4,9),true,(94227/500000)⟩⟩,
   .regular ⟨.polynomial 25,[170, 0, 167, 22, 9, 197, 33],⟨areaIndex (5,7,9),true,(93591/500000)⟩⟩, .regular ⟨.polynomial 29,[23, 192, 173, 16, 2, 194, 107],⟨areaIndex (1,4,9),true,(39553/200000)⟩⟩,
   .regular ⟨.polynomial 71,[17, 1, 193, 30, 203, 55, 42],⟨areaIndex (1,3,9),true,(190569/1000000)⟩⟩, .regular ⟨.polynomial 31,[203, 2, 185, 4, 200, 180, 155],⟨areaIndex (1,3,7),true,(132739/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(132739/1000000)⟩, ⟨areaIndex (1,3,9),true,(190569/1000000)⟩, ⟨areaIndex (1,4,9),true,(39553/200000)⟩,
   ⟨areaIndex (5,7,9),true,(93591/500000)⟩, ⟨areaIndex (1,4,9),true,(94227/500000)⟩, ⟨areaIndex (1,5,9),true,(210043/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(23379/250000)⟩, ⟨areaIndex (2,5,9),true,(62313/500000)⟩, ⟨areaIndex (4,7,8),true,(132983/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(2903/20000)⟩, ⟨areaIndex (2,7,9),false,(82133/250000)⟩, ⟨areaIndex (1,7,9),false,(84571/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[27, 171, 5, 9, 1, 174, 157],⟨areaIndex (1,7,8),true,(142849/1000000)⟩⟩, .regular ⟨.polynomial 33,[24, 172, 8, 10, 196, 175, 158],⟨areaIndex (2,7,8),true,(29039/250000)⟩⟩,
   .regular ⟨.polynomial 36,[25, 173, 59, 51, 49, 15, 37],⟨areaIndex (2,5,7),true,(237713/1000000)⟩⟩, .regular ⟨.polynomial 72,[212, 17, 37],⟨areaIndex (0,4,5),true,(292011/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[4, 3, 13],⟨areaIndex (1,3,8),true,(210369/500000)⟩⟩, .regular ⟨.polynomial 73,[167, 206, 25],⟨areaIndex (1,5,7),false,(236909/500000)⟩⟩,
   .regular ⟨.polynomial 74,[0, 17, 9],⟨areaIndex (1,5,9),false,(709491/1000000)⟩⟩, .regular ⟨.polynomial 75,[54, 4, 64],⟨areaIndex (2,3,5),true,(731037/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[52, 18, 11],⟨areaIndex (2,5,9),false,(277513/500000)⟩⟩, .regular ⟨.polynomial 60,[191, 18, 183],⟨areaIndex (3,5,7),true,(6623/20000)⟩⟩,
   .regular ⟨.polynomial 39,[167, 56, 13],⟨areaIndex (3,5,7),false,(89391/200000)⟩⟩, .regular ⟨.polynomial 39,[1, 168, 14],⟨areaIndex (3,7,9),false,(11831/40000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(11831/40000)⟩, ⟨areaIndex (3,5,7),false,(89391/200000)⟩, ⟨areaIndex (3,5,7),true,(6623/20000)⟩,
   ⟨areaIndex (2,5,9),false,(277513/500000)⟩, ⟨areaIndex (2,3,5),true,(731037/1000000)⟩, ⟨areaIndex (1,5,9),false,(709491/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(236909/500000)⟩, ⟨areaIndex (1,3,8),true,(210369/500000)⟩, ⟨areaIndex (0,4,5),true,(292011/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(237713/1000000)⟩, ⟨areaIndex (2,7,8),true,(29039/250000)⟩, ⟨areaIndex (1,7,8),true,(142849/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 39,[2, 58, 15],⟨areaIndex (3,5,9),true,(349151/500000)⟩⟩, .regular ⟨.polynomial 77,[195, 170, 26],⟨areaIndex (3,8,9),false,(546383/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[23, 60, 185],⟨areaIndex (3,8,9),true,(10453/25000)⟩⟩, .regular ⟨.polynomial 61,[49, 23, 189],⟨areaIndex (4,5,7),true,(324709/1000000)⟩⟩,
   .support 78 ⟨areaIndex (1,2,3), areaIndex (1,2,7), areaIndex (2,3,7), (1023/1000)⟩ [55, 28] ⟨areaIndex (1,2,3),false,(260671/500000)⟩, .support 79 ⟨areaIndex (1,3,8), areaIndex (3,8,9), areaIndex (1,8,9), (1023/1000)⟩ [12, 3] ⟨areaIndex (1,8,9),true,(98011/500000)⟩,
   .support 80 ⟨areaIndex (1,3,9), areaIndex (1,7,9), areaIndex (3,7,9), (1023/1000)⟩ [6, 29] ⟨areaIndex (1,3,9),false,(20167/40000)⟩, .regular ⟨.polynomial 42,[38],⟨areaIndex (1,2,5),true,(124517/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[16],⟨areaIndex (0,2,5),true,(292011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[185, 11, 53, 21, 226, 216, 28],⟨areaIndex (2,7,9),true,(97239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[184, 6, 54, 223, 41, 219, 14],⟨areaIndex (2,3,7),true,(185293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[185, 7, 55, 224, 24, 207, 10],⟨areaIndex (3,7,9),true,(24099/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(24099/125000)⟩, ⟨areaIndex (2,3,7),true,(185293/1000000)⟩, ⟨areaIndex (2,7,9),true,(97239/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(292011/1000000)⟩, ⟨areaIndex (1,2,5),true,(124517/1000000)⟩, ⟨areaIndex (1,3,9),false,(20167/40000)⟩,
   ⟨areaIndex (1,8,9),true,(98011/500000)⟩, ⟨areaIndex (1,2,3),false,(260671/500000)⟩, ⟨areaIndex (4,5,7),true,(324709/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(10453/25000)⟩, ⟨areaIndex (3,8,9),false,(546383/1000000)⟩, ⟨areaIndex (3,5,9),true,(349151/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,4,9, true⟩,[186, 8, 56, 225, 26, 200],⟨areaIndex (4,7,9),true,(73027/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[135, 15, 22, 2, 135],⟨areaIndex (2,5,7),false,(390557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[15, 200, 35, 208, 53, 58],⟨areaIndex (1,5,8),true,(42153/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[16, 201, 36, 209, 19, 24],⟨areaIndex (2,5,8),true,(50393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, false⟩,[17, 202, 37, 210, 185, 16],⟨areaIndex (3,8,9),false,(536861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[18, 203, 38, 211, 16, 32],⟨areaIndex (5,8,9),true,(92123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[187, 33, 6, 20, 140, 225],⟨areaIndex (2,3,7),false,(18231/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[188, 34, 7, 21, 188],⟨areaIndex (3,5,7),false,(434133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,5,9, true⟩,[189, 35, 8, 22, 189],⟨areaIndex (5,7,9),false,(58033/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,4, true⟩,[190, 3, 18, 215, 237, 195, 35],⟨areaIndex (1,4,8),false,(525177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[191, 4, 19, 216, 221, 210],⟨areaIndex (4,5,8),true,(50163/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[192, 5, 20, 217, 219, 191],⟨areaIndex (4,8,9),false,(267321/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(267321/500000)⟩, ⟨areaIndex (4,5,8),true,(50163/500000)⟩, ⟨areaIndex (1,4,8),false,(525177/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(58033/200000)⟩, ⟨areaIndex (3,5,7),false,(434133/1000000)⟩, ⟨areaIndex (2,3,7),false,(18231/62500)⟩,
   ⟨areaIndex (5,8,9),true,(92123/500000)⟩, ⟨areaIndex (3,8,9),false,(536861/1000000)⟩, ⟨areaIndex (2,5,8),true,(50393/250000)⟩,
   ⟨areaIndex (1,5,8),true,(42153/200000)⟩, ⟨areaIndex (2,5,7),false,(390557/1000000)⟩, ⟨areaIndex (4,7,9),true,(73027/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[7, 207, 12, 45, 28, 8, 43],⟨areaIndex (2,5,7),true,(128653/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,1,5, true⟩,[1, 208, 12, 45, 63, 10, 42],⟨areaIndex (1,5,7),true,(301049/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[37, 212],⟨areaIndex (1,4,5),true,(742699/1000000)⟩⟩, .regular ⟨.polynomial 48,[37, 213],⟨areaIndex (2,4,5),true,(358003/500000)⟩⟩,
   .regular ⟨.polynomial 81,[40, 2, 30],⟨areaIndex (1,3,5),true,(382469/500000)⟩⟩, .regular ⟨.polynomial 63,[18, 4, 31],⟨areaIndex (2,3,5),true,(773749/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 224, 216],⟨areaIndex (3,7,8),false,(248133/1000000)⟩⟩, .regular ⟨.polynomial 2,[33, 19, 46],⟨areaIndex (3,5,9),true,(177781/250000)⟩⟩,
   .regular ⟨.polynomial 82,[53, 20, 215],⟨areaIndex (3,8,9),true,(215471/500000)⟩⟩, .regular ⟨.polynomial 52,[10, 53, 219],⟨areaIndex (4,5,7),true,(326309/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[26, 47, 251, 5, 39],⟨areaIndex (1,2,3),true,(133713/1000000)⟩⟩, .regular ⟨.polynomial 84,[263, 5, 26, 0, 216],⟨areaIndex (1,2,5),true,(7879/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(7879/62500)⟩, ⟨areaIndex (1,2,3),true,(133713/1000000)⟩, ⟨areaIndex (4,5,7),true,(326309/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(215471/500000)⟩, ⟨areaIndex (3,5,9),true,(177781/250000)⟩, ⟨areaIndex (3,7,8),false,(248133/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(773749/1000000)⟩, ⟨areaIndex (1,3,5),true,(382469/500000)⟩, ⟨areaIndex (2,4,5),true,(358003/500000)⟩,
   ⟨areaIndex (1,4,5),true,(742699/1000000)⟩, ⟨areaIndex (1,5,7),true,(301049/1000000)⟩, ⟨areaIndex (2,5,7),true,(128653/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 5,[0, 243, 253, 6, 39],⟨areaIndex (1,2,3),true,(37693/250000)⟩⟩, .regular ⟨.polynomial 5,[1, 244, 254, 7, 32],⟨areaIndex (2,5,9),true,(160513/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 56, 255, 10, 41],⟨areaIndex (1,2,4),true,(70607/500000)⟩⟩, .regular ⟨.polynomial 11,[252, 227, 53, 5, 213],⟨areaIndex (4,7,9),true,(146413/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 228, 13, 2, 211],⟨areaIndex (1,5,9),true,(234467/1000000)⟩⟩, .regular ⟨.polynomial 54,[43, 224, 29, 227, 20],⟨areaIndex (3,7,8),true,(167927/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 225, 2, 228, 21],⟨areaIndex (4,7,8),true,(15151/100000)⟩⟩, .regular ⟨.polynomial 85,[237, 226, 10, 229, 12],⟨areaIndex (5,8,9),true,(49093/250000)⟩⟩,
   .regular ⟨.polynomial 19,[261, 12, 3, 251, 37],⟨areaIndex (2,5,9),true,(174423/1000000)⟩⟩, .regular ⟨.polynomial 86,[0, 228, 35, 1, 24],⟨areaIndex (2,8,9),true,(121711/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 7, 1, 262, 253, 19, 168],⟨areaIndex (1,4,9),true,(215409/1000000)⟩⟩, .regular ⟨.polynomial 25,[233, 0, 230, 20, 3, 260, 25],⟨areaIndex (5,7,9),true,(102219/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(102219/500000)⟩, ⟨areaIndex (1,4,9),true,(215409/1000000)⟩, ⟨areaIndex (2,8,9),true,(121711/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(174423/1000000)⟩, ⟨areaIndex (5,8,9),true,(49093/250000)⟩, ⟨areaIndex (4,7,8),true,(15151/100000)⟩,
   ⟨areaIndex (3,7,8),true,(167927/1000000)⟩, ⟨areaIndex (1,5,9),true,(234467/1000000)⟩, ⟨areaIndex (4,7,9),true,(146413/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(70607/500000)⟩, ⟨areaIndex (2,5,9),true,(160513/1000000)⟩, ⟨areaIndex (1,2,3),true,(37693/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 87,[264, 23, 246, 12, 261, 18, 219],⟨areaIndex (1,3,7),true,(69119/500000)⟩⟩, .regular ⟨.polynomial 88,[13, 37, 4, 0, 266, 51, 30],⟨areaIndex (1,5,9),true,(6789/25000)⟩⟩,
   .regular ⟨.polynomial 71,[13, 2, 257, 24, 267, 52, 36],⟨areaIndex (1,3,9),true,(114731/500000)⟩⟩, .regular ⟨.polynomial 31,[267, 3, 249, 1, 264, 19, 219],⟨areaIndex (1,3,7),true,(72229/500000)⟩⟩,
   .regular ⟨.polynomial 35,[23, 235, 54, 46, 0, 8, 35],⟨areaIndex (1,5,7),true,(15313/50000)⟩⟩, .regular ⟨.polynomial 36,[23, 236, 55, 7, 42, 9, 36],⟨areaIndex (2,5,7),true,(138443/500000)⟩⟩,
   .regular ⟨.polynomial 75,[43, 0, 56],⟨areaIndex (2,3,5),true,(793329/1000000)⟩⟩, .regular ⟨.polynomial 60,[249, 13, 241],⟨areaIndex (3,5,7),true,(353927/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[225, 44, 8],⟨areaIndex (3,5,7),false,(416877/1000000)⟩⟩, .regular ⟨.polynomial 39,[1, 45, 9],⟨areaIndex (3,5,9),true,(751157/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[35, 15, 244],⟨areaIndex (4,5,7),true,(86209/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[233, 0, 6, 272, 22, 268, 4],⟨areaIndex (2,3,7),true,(101137/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(101137/500000)⟩, ⟨areaIndex (4,5,7),true,(86209/250000)⟩, ⟨areaIndex (3,5,9),true,(751157/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(416877/1000000)⟩, ⟨areaIndex (3,5,7),true,(353927/1000000)⟩, ⟨areaIndex (2,3,5),true,(793329/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(138443/500000)⟩, ⟨areaIndex (1,5,7),true,(15313/50000)⟩, ⟨areaIndex (1,3,7),true,(72229/500000)⟩,
   ⟨areaIndex (1,3,9),true,(114731/500000)⟩, ⟨areaIndex (1,5,9),true,(6789/25000)⟩, ⟨areaIndex (1,3,7),true,(69119/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[234, 1, 7, 273, 9, 256, 2],⟨areaIndex (3,7,9),true,(215809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, true⟩,[183, 5, 7, 1, 16, 230],⟨areaIndex (5,7,9),false,(246809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,7,9, false⟩,[5, 248, 20, 256, 1, 0],⟨areaIndex (7,8,9),false,(17709/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(17709/200000)⟩, ⟨areaIndex (5,7,9),false,(246809/1000000)⟩, ⟨areaIndex (3,7,9),true,(215809/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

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
  exact false_of_endpoints (l := 246) (u := 0)
    (index := areaIndex (7,8,9)) (low := (93/1000))
    (high := (17709/200000)) hb20
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppppppStage0
