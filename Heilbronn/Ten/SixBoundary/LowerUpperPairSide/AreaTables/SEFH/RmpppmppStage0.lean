module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpppmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((421369/1000000),(907/1000)), ((119863/1000000),(793217/1000000)), ((21133/200000),(645551/1000000)), ((10339/31250),(907/1000)), ((71/100),(1)), ((119863/1000000),(288731/500000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (4,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(421329362903/500000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,4,9),false,(82470339981/125000000000)⟩,
   ⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(169472157/250000000)⟩,
   ⟨areaIndex (1,4,9),false,(868977828237/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(161282235907/200000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(79249/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(41800444489/125000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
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
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (82470339981/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (169472157/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (868977828237/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (161282235907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (41800444489/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (3,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 2 1 3 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 8 1 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 0 1 3 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 5 1 2 4 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 4 8 0 1 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 2 3 5 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 8 9 2 3 5 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,1,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,4,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,5,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,5,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (3,7,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,1,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,4,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,4,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,4,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (3,5,7) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (4,5,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (4,8,9) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 0 2 1 4 5 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 5 0 3 4 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 4 7 1 2 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 7 9 0 2 4 5

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 7 9 1 2 3 5

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,2,3,7)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,4,5,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,3,4,7)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,3,5,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (2,4,5,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (2,4,5,9)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (3,4,5,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (3,5,8,9)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (0,3,5) 8

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .fan (2,3,5) 7

def clause69 : Clause := [(relation69.index facts true).getD []]

def terms70 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation71 : Relation := .affine (1,3,4,8)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .fan (0,2,3) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 0 8 2 3 4 5

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 1 3 5 7 8 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 4 8 0 2 3 5

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 2 4 3 5 7 8

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 7 9 0 2 4 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (3,5,7,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 4 7 0 2 3 5

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 4 7 0 1 2 9

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 0 8 2 4 5 7

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 0 8 2 4 5 9

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (0,3,7,9)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (4,5,7,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   clause70_holds S hs,
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 27, 20],⟨areaIndex (3,5,7),false,(628107/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 31, 20],⟨areaIndex (3,8,9),false,(628107/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[53, 42, 50, 44, 12],⟨areaIndex (2,5,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 3,[45, 41, 44, 42, 8],⟨areaIndex (2,5,7),true,(138699/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 33, 50, 44, 8],⟨areaIndex (1,3,9),true,(133709/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 34, 0, 36, 13],⟨areaIndex (3,7,9),true,(102857/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[67, 30, 63, 43, 18],⟨areaIndex (2,4,5),true,(352123/1000000)⟩⟩, .regular ⟨.polynomial 7,[68, 29, 63, 44, 19],⟨areaIndex (2,4,8),true,(27097/200000)⟩⟩,
   .regular ⟨.polynomial 8,[59, 39, 54, 4, 12],⟨areaIndex (1,5,7),true,(126583/1000000)⟩⟩, .regular ⟨.polynomial 9,[60, 38, 55, 6, 13],⟨areaIndex (1,5,9),true,(35667/250000)⟩⟩,
   .regular ⟨.polynomial 10,[56, 31, 1, 40, 9],⟨areaIndex (1,5,8),true,(60749/500000)⟩⟩, .regular ⟨.polynomial 11,[41, 31, 40, 32, 10],⟨areaIndex (5,8,9),true,(58263/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(58263/500000)⟩, ⟨areaIndex (1,5,8),true,(60749/500000)⟩, ⟨areaIndex (1,5,9),true,(35667/250000)⟩,
   ⟨areaIndex (1,5,7),true,(126583/1000000)⟩, ⟨areaIndex (2,4,8),true,(27097/200000)⟩, ⟨areaIndex (2,4,5),true,(352123/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(102857/1000000)⟩, ⟨areaIndex (1,3,9),true,(133709/1000000)⟩, ⟨areaIndex (2,5,7),true,(138699/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(52731/500000)⟩, ⟨areaIndex (3,8,9),false,(628107/1000000)⟩, ⟨areaIndex (3,5,7),false,(628107/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 36, 2, 49, 18],⟨areaIndex (2,5,9),true,(120079/1000000)⟩⟩, .regular ⟨.polynomial 13,[42, 31, 7, 1, 11],⟨areaIndex (5,7,9),true,(60919/500000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 73, 43, 80, 9, 74, 31],⟨areaIndex (1,5,9),true,(160719/1000000)⟩⟩, .regular ⟨.polynomial 15,[62, 70, 50, 78, 61, 71, 22],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩,
   .regular ⟨.polynomial 16,[81, 54, 61, 77, 74, 68, 21],⟨areaIndex (0,1,7),true,(96911/1000000)⟩⟩, .regular ⟨.polynomial 17,[69, 48, 55, 63, 67, 52, 21],⟨areaIndex (1,4,7),true,(10269/100000)⟩⟩,
   .regular ⟨.polynomial 18,[83, 43, 64, 74, 82, 51, 33],⟨areaIndex (1,4,8),true,(112639/1000000)⟩⟩, .regular ⟨.polynomial 19,[61, 37, 6, 47, 59, 40, 20],⟨areaIndex (2,7,8),true,(5181/50000)⟩⟩,
   .regular ⟨.polynomial 20,[62, 38, 51, 56, 61, 8, 18],⟨areaIndex (2,5,7),true,(161319/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 79, 66],⟨areaIndex (0,1,3),true,(282911/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 77, 52],⟨areaIndex (0,3,5),true,(59691/200000)⟩⟩, .regular ⟨.polynomial 23,[68, 5, 57],⟨areaIndex (1,3,4),true,(28869/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(28869/100000)⟩, ⟨areaIndex (0,3,5),true,(59691/200000)⟩, ⟨areaIndex (0,1,3),true,(282911/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(161319/1000000)⟩, ⟨areaIndex (2,7,8),true,(5181/50000)⟩, ⟨areaIndex (1,4,8),true,(112639/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(10269/100000)⟩, ⟨areaIndex (0,1,7),true,(96911/1000000)⟩, ⟨areaIndex (0,3,8),true,(22491/200000)⟩,
   ⟨areaIndex (1,5,9),true,(160719/1000000)⟩, ⟨areaIndex (5,7,9),true,(60919/500000)⟩, ⟨areaIndex (2,5,9),true,(120079/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[5, 13, 49],⟨areaIndex (1,4,5),true,(327137/1000000)⟩⟩, .regular ⟨.polynomial 25,[7, 69, 48],⟨areaIndex (1,4,9),true,(28869/100000)⟩⟩,
   .regular ⟨.polynomial 26,[30, 29, 55],⟨areaIndex (2,5,9),false,(765727/1000000)⟩⟩, .regular ⟨.polynomial 27,[28, 21, 13],⟨areaIndex (3,5,7),false,(147353/250000)⟩⟩,
   .regular ⟨.polynomial 28,[56, 22, 46],⟨areaIndex (3,8,9),true,(288857/1000000)⟩⟩, .regular ⟨.polynomial 29,[86],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 30,[65],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 30,[73],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 31,[75],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 31,[26],⟨areaIndex (2,3,4),false,(647877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[48, 28, 88, 92, 90, 67, 56],⟨areaIndex (4,7,8),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[48, 60, 90, 91, 13, 11, 81],⟨areaIndex (1,3,8),true,(83219/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(83219/250000)⟩, ⟨areaIndex (4,7,8),true,(4599/40000)⟩, ⟨areaIndex (2,3,4),false,(647877/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(288857/1000000)⟩, ⟨areaIndex (3,5,7),false,(147353/250000)⟩,
   ⟨areaIndex (2,5,9),false,(765727/1000000)⟩, ⟨areaIndex (1,4,9),true,(28869/100000)⟩, ⟨areaIndex (1,4,5),true,(327137/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[49, 61, 91, 92, 94, 70, 67],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[46, 71, 19, 82, 85, 77, 74],⟨areaIndex (2,7,9),true,(2289/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 72, 76, 79, 8, 15, 95],⟨areaIndex (0,5,7),true,(4403/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 73, 77, 80, 90, 85, 14],⟨areaIndex (1,5,7),true,(2661/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[6, 74, 78, 81, 89, 4, 21],⟨areaIndex (1,7,8),true,(32563/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[7, 75, 79, 82, 8, 9],⟨areaIndex (4,5,7),false,(557933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 73, 21, 83, 108, 20, 106],⟨areaIndex (0,1,7),true,(126777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[12, 74, 22, 84, 12],⟨areaIndex (2,5,7),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[13, 75, 23, 85, 87, 79],⟨areaIndex (3,4,7),true,(47679/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[17, 66, 8, 75, 23, 109, 2],⟨areaIndex (0,1,8),true,(64147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[18, 67, 9, 76, 92, 6],⟨areaIndex (1,5,8),true,(143091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[19, 68, 10, 77, 89, 26],⟨areaIndex (2,5,8),true,(26991/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(26991/200000)⟩, ⟨areaIndex (1,5,8),true,(143091/1000000)⟩, ⟨areaIndex (0,1,8),true,(64147/500000)⟩,
   ⟨areaIndex (3,4,7),true,(47679/500000)⟩, ⟨areaIndex (2,5,7),false,(107/200)⟩, ⟨areaIndex (0,1,7),true,(126777/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(557933/1000000)⟩, ⟨areaIndex (1,7,8),true,(32563/250000)⟩, ⟨areaIndex (1,5,7),true,(2661/12500)⟩,
   ⟨areaIndex (0,5,7),true,(4403/15625)⟩, ⟨areaIndex (2,7,9),true,(2289/20000)⟩, ⟨areaIndex (3,7,8),true,(115293/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,5,9, false⟩,[20, 69, 11, 78, 77, 34],⟨areaIndex (5,8,9),true,(64363/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[50, 0, 20, 79, 50],⟨areaIndex (3,8,9),false,(592381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[51, 1, 21, 80, 85, 74],⟨areaIndex (4,5,8),true,(2937/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,1, false⟩,[1, 69, 45, 14, 29, 5, 113],⟨areaIndex (0,1,7),true,(128943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[2, 70, 46, 15, 98, 5, 37],⟨areaIndex (1,5,7),true,(233011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[3, 71, 47, 16, 95, 5, 40],⟨areaIndex (2,5,7),true,(212763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[4, 72, 48, 17, 83, 5],⟨areaIndex (5,7,9),true,(16413/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[13, 76, 20, 4, 112, 16],⟨areaIndex (0,5,8),true,(93973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[14, 77, 21, 5, 80, 1],⟨areaIndex (5,8,9),true,(68899/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[57, 2, 80, 83, 118, 27, 116],⟨areaIndex (0,2,7),true,(151143/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 79],⟨areaIndex (1,3,5),true,(365051/500000)⟩⟩, .regular ⟨.polynomial 33,[39, 80],⟨areaIndex (2,3,5),true,(70347/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(70347/100000)⟩, ⟨areaIndex (1,3,5),true,(365051/500000)⟩, ⟨areaIndex (0,2,7),true,(151143/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(68899/500000)⟩, ⟨areaIndex (0,5,8),true,(93973/1000000)⟩, ⟨areaIndex (5,7,9),true,(16413/125000)⟩,
   ⟨areaIndex (2,5,7),true,(212763/1000000)⟩, ⟨areaIndex (1,5,7),true,(233011/1000000)⟩, ⟨areaIndex (0,1,7),true,(128943/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(2937/31250)⟩, ⟨areaIndex (3,8,9),false,(592381/1000000)⟩, ⟨areaIndex (5,8,9),true,(64363/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[8, 118, 105],⟨areaIndex (0,1,3),true,(314943/1000000)⟩⟩, .regular ⟨.polynomial 35,[117, 5, 10],⟨areaIndex (0,4,5),true,(280957/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[43, 15, 11],⟨areaIndex (1,4,5),true,(174857/500000)⟩⟩, .regular ⟨.polynomial 37,[104, 101, 18],⟨areaIndex (2,3,4),true,(140679/500000)⟩⟩,
   .regular ⟨.polynomial 38,[56, 16, 13],⟨areaIndex (2,4,5),true,(45553/125000)⟩⟩, .regular ⟨.polynomial 39,[103, 27, 88],⟨areaIndex (2,4,9),true,(6009/20000)⟩⟩,
   .regular ⟨.polynomial 40,[96, 29, 87],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩, .regular ⟨.polynomial 0,[68, 61, 12],⟨areaIndex (3,5,7),false,(289973/500000)⟩⟩,
   .regular ⟨.polynomial 1,[69, 98, 11],⟨areaIndex (3,8,9),false,(583309/1000000)⟩⟩, .regular ⟨.polynomial 41,[18, 34, 90],⟨areaIndex (4,5,7),true,(301959/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[35, 93, 88],⟨areaIndex (4,8,9),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 43,[137, 11, 41, 124, 88],⟨areaIndex (1,2,5),true,(51883/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(51883/500000)⟩, ⟨areaIndex (4,8,9),true,(12039/40000)⟩, ⟨areaIndex (4,5,7),true,(301959/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(583309/1000000)⟩, ⟨areaIndex (3,5,7),false,(289973/500000)⟩, ⟨areaIndex (3,5,7),true,(301293/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(6009/20000)⟩, ⟨areaIndex (2,4,5),true,(45553/125000)⟩, ⟨areaIndex (2,3,4),true,(140679/500000)⟩,
   ⟨areaIndex (1,4,5),true,(174857/500000)⟩, ⟨areaIndex (0,4,5),true,(280957/1000000)⟩, ⟨areaIndex (0,1,3),true,(314943/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[42, 6, 131, 7, 88],⟨areaIndex (2,5,9),true,(13353/100000)⟩⟩, .regular ⟨.polynomial 2,[1, 113, 121, 13, 46],⟨areaIndex (1,2,3),true,(98041/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 7, 119, 14, 82],⟨areaIndex (2,3,7),true,(2997/31250)⟩⟩, .regular ⟨.polynomial 4,[1, 104, 16, 115, 44],⟨areaIndex (1,3,9),true,(74939/500000)⟩⟩,
   .regular ⟨.polynomial 5,[121, 105, 0, 9, 84],⟨areaIndex (3,7,9),true,(27697/250000)⟩⟩, .regular ⟨.polynomial 46,[138, 112, 15, 13, 44],⟨areaIndex (0,3,4),true,(38193/250000)⟩⟩,
   .regular ⟨.polynomial 6,[90, 45, 16, 12, 102],⟨areaIndex (0,2,4),false,(396373/500000)⟩⟩, .regular ⟨.polynomial 7,[140, 8, 135, 13, 91],⟨areaIndex (2,4,8),true,(146101/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[50, 115, 18, 20, 47],⟨areaIndex (0,3,5),true,(310113/1000000)⟩⟩, .regular ⟨.polynomial 48,[51, 105, 19, 8, 48],⟨areaIndex (0,5,9),true,(64117/200000)⟩⟩,
   .regular ⟨.polynomial 49,[1, 103, 43, 112, 14],⟨areaIndex (0,5,8),true,(94917/1000000)⟩⟩, .regular ⟨.polynomial 10,[24, 104, 30, 113, 15],⟨areaIndex (1,5,8),true,(38611/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(38611/250000)⟩, ⟨areaIndex (0,5,8),true,(94917/1000000)⟩, ⟨areaIndex (0,5,9),true,(64117/200000)⟩,
   ⟨areaIndex (0,3,5),true,(310113/1000000)⟩, ⟨areaIndex (2,4,8),true,(146101/1000000)⟩, ⟨areaIndex (0,2,4),false,(396373/500000)⟩,
   ⟨areaIndex (0,3,4),true,(38193/250000)⟩, ⟨areaIndex (3,7,9),true,(27697/250000)⟩, ⟨areaIndex (1,3,9),true,(74939/500000)⟩,
   ⟨areaIndex (2,3,7),true,(2997/31250)⟩, ⟨areaIndex (1,2,3),true,(98041/1000000)⟩, ⟨areaIndex (2,5,9),true,(13353/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 50,[24, 105, 30, 114, 16],⟨areaIndex (2,5,8),true,(73463/500000)⟩⟩, .regular ⟨.polynomial 51,[120, 28, 115, 109, 86],⟨areaIndex (4,5,8),true,(4751/50000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 31, 110, 107, 44],⟨areaIndex (5,8,9),true,(69021/500000)⟩⟩, .regular ⟨.polynomial 53,[12, 17, 125, 20, 43],⟨areaIndex (3,4,7),true,(106503/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[147, 112, 6, 22, 100],⟨areaIndex (2,5,9),true,(182769/1000000)⟩⟩, .regular ⟨.polynomial 13,[118, 107, 12, 2, 20],⟨areaIndex (5,7,9),true,(68433/500000)⟩⟩,
   .regular ⟨.polynomial 55,[27, 149, 114, 156, 64, 60, 11],⟨areaIndex (1,5,9),true,(224043/1000000)⟩⟩, .regular ⟨.polynomial 56,[13, 6, 124, 61, 147, 31, 58],⟨areaIndex (0,3,8),true,(78929/500000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 22, 33, 130, 20, 4, 61],⟨areaIndex (1,4,7),true,(59843/500000)⟩⟩, .regular ⟨.polynomial 18,[32, 7, 34, 149, 157, 126, 108],⟨areaIndex (1,4,8),true,(60487/500000)⟩⟩,
   .regular ⟨.polynomial 19,[34, 112, 5, 57, 134, 115, 95],⟨areaIndex (2,7,8),true,(29217/250000)⟩⟩, .regular ⟨.polynomial 58,[156, 5, 33, 57, 65, 118, 62],⟨areaIndex (0,7,9),true,(28813/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(28813/200000)⟩, ⟨areaIndex (2,7,8),true,(29217/250000)⟩, ⟨areaIndex (1,4,8),true,(60487/500000)⟩,
   ⟨areaIndex (1,4,7),true,(59843/500000)⟩, ⟨areaIndex (0,3,8),true,(78929/500000)⟩, ⟨areaIndex (1,5,9),true,(224043/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(68433/500000)⟩, ⟨areaIndex (2,5,9),true,(182769/1000000)⟩, ⟨areaIndex (3,4,7),true,(106503/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(69021/500000)⟩, ⟨areaIndex (4,5,8),true,(4751/50000)⟩, ⟨areaIndex (2,5,8),true,(73463/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 59,[22, 6, 37, 58, 24, 19, 65],⟨areaIndex (1,7,9),true,(119597/1000000)⟩⟩, .regular ⟨.polynomial 60,[39, 155, 22],⟨areaIndex (0,2,3),true,(340047/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 15, 128],⟨areaIndex (0,3,5),true,(13831/40000)⟩⟩, .regular ⟨.polynomial 61,[155, 16, 13],⟨areaIndex (0,4,5),true,(282937/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[145, 7, 12],⟨areaIndex (1,3,4),true,(319189/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 17, 15],⟨areaIndex (1,4,5),true,(185219/500000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 5, 125],⟨areaIndex (1,4,9),true,(332283/1000000)⟩⟩, .regular ⟨.polynomial 62,[28, 141, 15],⟨areaIndex (2,3,4),true,(295407/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[73, 29, 37],⟨areaIndex (2,5,7),false,(509803/1000000)⟩⟩, .regular ⟨.polynomial 64,[25, 20, 19],⟨areaIndex (2,4,5),true,(388047/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[73, 108, 130],⟨areaIndex (2,5,9),false,(686763/1000000)⟩⟩, .regular ⟨.polynomial 66,[75, 108, 131],⟨areaIndex (3,4,9),false,(426107/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(426107/1000000)⟩, ⟨areaIndex (2,5,9),false,(686763/1000000)⟩, ⟨areaIndex (2,4,5),true,(388047/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(509803/1000000)⟩, ⟨areaIndex (2,3,4),true,(295407/1000000)⟩, ⟨areaIndex (1,4,9),true,(332283/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(185219/500000)⟩, ⟨areaIndex (1,3,4),true,(319189/1000000)⟩, ⟨areaIndex (0,4,5),true,(282937/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(13831/40000)⟩, ⟨areaIndex (0,2,3),true,(340047/1000000)⟩, ⟨areaIndex (1,7,9),true,(119597/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 27,[109, 31, 18],⟨areaIndex (3,5,7),false,(566453/1000000)⟩⟩, .regular ⟨.polynomial 67,[139, 110, 22],⟨areaIndex (3,8,9),false,(116613/200000)⟩⟩,
   .regular ⟨.polynomial 28,[73, 33, 128],⟨areaIndex (3,8,9),true,(319081/1000000)⟩⟩, .regular ⟨.polynomial 29,[11],⟨areaIndex (0,2,5),true,(282937/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[52],⟨areaIndex (3,4,5),false,(29653/100000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (2,4,5),false,(704593/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (2,3,4),false,(611953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[130, 145, 32, 23, 181, 41, 43],⟨areaIndex (1,2,8),true,(47737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[130, 39, 20, 174, 172, 149, 45],⟨areaIndex (4,7,8),true,(29393/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[130, 31, 34, 173, 56, 16, 58],⟨areaIndex (1,3,8),true,(365223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[131, 32, 35, 174, 176, 30, 51],⟨areaIndex (3,7,8),true,(119617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[128, 31, 26, 164, 167, 159, 53],⟨areaIndex (2,7,9),true,(29231/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(29231/250000)⟩, ⟨areaIndex (3,7,8),true,(119617/1000000)⟩, ⟨areaIndex (1,3,8),true,(365223/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(29393/250000)⟩, ⟨areaIndex (1,2,8),true,(47737/500000)⟩, ⟨areaIndex (2,3,4),false,(611953/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(704593/1000000)⟩, ⟨areaIndex (3,4,5),false,(29653/100000)⟩, ⟨areaIndex (0,2,5),true,(282937/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(319081/1000000)⟩, ⟨areaIndex (3,8,9),false,(116613/200000)⟩, ⟨areaIndex (3,5,7),false,(566453/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 32, 158, 45, 8, 21, 20],⟨areaIndex (0,5,7),true,(146243/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 33, 159, 46, 49, 62, 19],⟨areaIndex (1,5,7),true,(30093/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[7, 34, 160, 47, 6, 4, 28],⟨areaIndex (1,7,8),true,(8779/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[8, 35, 161, 48, 9, 10],⟨areaIndex (4,5,7),false,(532157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[93, 57, 70, 49, 190, 63, 188],⟨areaIndex (0,1,7),true,(145063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[94, 58, 71, 50, 21, 160],⟨areaIndex (3,4,7),true,(107963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[17, 147, 7, 156, 27, 5],⟨areaIndex (0,5,8),true,(104789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[18, 148, 8, 157, 68, 5],⟨areaIndex (1,5,8),true,(159393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[19, 149, 9, 158, 68, 74],⟨areaIndex (2,5,8),true,(75213/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[130, 39, 52, 62, 31, 17, 188],⟨areaIndex (0,2,7),true,(8019/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[131, 43, 19, 160, 17, 22],⟨areaIndex (3,4,8),false,(303069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[132, 44, 20, 161, 166, 155],⟨areaIndex (4,5,8),true,(11881/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(11881/125000)⟩, ⟨areaIndex (3,4,8),false,(303069/1000000)⟩, ⟨areaIndex (0,2,7),true,(8019/50000)⟩,
   ⟨areaIndex (2,5,8),true,(75213/500000)⟩, ⟨areaIndex (1,5,8),true,(159393/1000000)⟩, ⟨areaIndex (0,5,8),true,(104789/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(107963/1000000)⟩, ⟨areaIndex (0,1,7),true,(145063/1000000)⟩, ⟨areaIndex (4,5,7),false,(532157/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(8779/62500)⟩, ⟨areaIndex (1,5,7),true,(30093/125000)⟩, ⟨areaIndex (0,5,7),true,(146243/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[133, 45, 21, 162, 164, 132],⟨areaIndex (4,8,9),false,(117549/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[23, 151, 56, 14, 74, 5, 42],⟨areaIndex (1,5,7),true,(52737/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[24, 152, 57, 15, 74, 5, 45],⟨areaIndex (2,5,7),true,(30659/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[25, 153, 58, 16, 4, 27],⟨areaIndex (3,4,7),false,(83691/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[26, 154, 59, 17, 165, 49],⟨areaIndex (5,7,9),true,(136923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[13, 158, 20, 5, 24, 1],⟨areaIndex (3,4,8),false,(133907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[14, 159, 21, 6, 162, 1],⟨areaIndex (5,8,9),true,(145739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,3,4, true⟩,[6, 157, 162, 22, 1, 31],⟨areaIndex (3,4,7),false,(333637/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 161],⟨areaIndex (1,3,5),true,(370157/500000)⟩⟩, .regular ⟨.polynomial 33,[46, 162],⟨areaIndex (2,3,5),true,(358359/500000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 200, 187],⟨areaIndex (0,1,3),true,(331063/1000000)⟩⟩, .regular ⟨.polynomial 68,[51, 16, 173],⟨areaIndex (0,3,5),true,(355647/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(355647/1000000)⟩, ⟨areaIndex (0,1,3),true,(331063/1000000)⟩, ⟨areaIndex (2,3,5),true,(358359/500000)⟩,
   ⟨areaIndex (1,3,5),true,(370157/500000)⟩, ⟨areaIndex (3,4,7),false,(333637/1000000)⟩, ⟨areaIndex (5,8,9),true,(145739/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(133907/500000)⟩, ⟨areaIndex (5,7,9),true,(136923/1000000)⟩, ⟨areaIndex (3,4,7),false,(83691/250000)⟩,
   ⟨areaIndex (2,5,7),true,(30659/125000)⟩, ⟨areaIndex (1,5,7),true,(52737/200000)⟩, ⟨areaIndex (4,8,9),false,(117549/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[200, 17, 12],⟨areaIndex (0,4,5),true,(292837/1000000)⟩⟩, .regular ⟨.polynomial 36,[51, 17, 13],⟨areaIndex (1,4,5),true,(75083/200000)⟩⟩,
   .regular ⟨.polynomial 37,[71, 184, 20],⟨areaIndex (2,3,4),true,(296867/1000000)⟩⟩, .regular ⟨.polynomial 69,[116, 72, 12],⟨areaIndex (3,5,7),false,(8841/15625)⟩⟩,
   .regular ⟨.polynomial 39,[186, 28, 171],⟨areaIndex (2,4,9),true,(75731/250000)⟩⟩, .regular ⟨.polynomial 40,[179, 30, 170],⟨areaIndex (3,5,7),true,(305617/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[151, 180, 11],⟨areaIndex (3,8,9),false,(71921/125000)⟩⟩, .regular ⟨.polynomial 41,[19, 34, 172],⟨areaIndex (4,5,7),true,(15281/50000)⟩⟩,
   .regular ⟨.polynomial 42,[35, 175, 170],⟨areaIndex (4,8,9),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 43,[219, 11, 41, 79, 170],⟨areaIndex (1,2,5),true,(67/625)⟩⟩,
   .regular ⟨.polynomial 2,[0, 194, 202, 12, 47],⟨areaIndex (1,2,3),true,(111573/1000000)⟩⟩, .regular ⟨.polynomial 45,[0, 5, 200, 13, 163],⟨areaIndex (2,3,7),true,(101753/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(101753/1000000)⟩, ⟨areaIndex (1,2,3),true,(111573/1000000)⟩, ⟨areaIndex (1,2,5),true,(67/625)⟩,
   ⟨areaIndex (4,8,9),true,(75893/250000)⟩, ⟨areaIndex (4,5,7),true,(15281/50000)⟩, ⟨areaIndex (3,8,9),false,(71921/125000)⟩,
   ⟨areaIndex (3,5,7),true,(305617/1000000)⟩, ⟨areaIndex (2,4,9),true,(75731/250000)⟩, ⟨areaIndex (3,5,7),false,(8841/15625)⟩,
   ⟨areaIndex (2,3,4),true,(296867/1000000)⟩, ⟨areaIndex (1,4,5),true,(75083/200000)⟩, ⟨areaIndex (0,4,5),true,(292837/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 4,[1, 185, 15, 196, 125],⟨areaIndex (1,3,9),true,(161279/1000000)⟩⟩, .regular ⟨.polynomial 5,[202, 186, 0, 7, 165],⟨areaIndex (3,7,9),true,(114961/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[219, 193, 13, 11, 44],⟨areaIndex (0,3,4),true,(167519/1000000)⟩⟩, .regular ⟨.polynomial 6,[171, 45, 14, 10, 183],⟨areaIndex (0,2,4),false,(765751/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[221, 7, 216, 11, 172],⟨areaIndex (2,4,8),true,(147349/1000000)⟩⟩, .regular ⟨.polynomial 48,[49, 185, 16, 72, 47],⟨areaIndex (0,5,9),true,(88661/250000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 183, 41, 192, 14],⟨areaIndex (0,5,8),true,(3329/31250)⟩⟩, .regular ⟨.polynomial 50,[21, 184, 28, 193, 15],⟨areaIndex (2,5,8),true,(79057/500000)⟩⟩,
   .regular ⟨.polynomial 51,[199, 25, 194, 188, 165],⟨areaIndex (4,5,8),true,(11991/125000)⟩⟩, .regular ⟨.polynomial 52,[0, 28, 189, 186, 41],⟨areaIndex (5,8,9),true,(29193/200000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 14, 204, 16, 61],⟨areaIndex (3,4,7),true,(116751/1000000)⟩⟩, .regular ⟨.polynomial 54,[226, 191, 5, 18, 179],⟨areaIndex (2,5,9),true,(3053/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(3053/15625)⟩, ⟨areaIndex (3,4,7),true,(116751/1000000)⟩, ⟨areaIndex (5,8,9),true,(29193/200000)⟩,
   ⟨areaIndex (4,5,8),true,(11991/125000)⟩, ⟨areaIndex (2,5,8),true,(79057/500000)⟩, ⟨areaIndex (0,5,8),true,(3329/31250)⟩,
   ⟨areaIndex (0,5,9),true,(88661/250000)⟩, ⟨areaIndex (2,4,8),true,(147349/1000000)⟩, ⟨areaIndex (0,2,4),false,(765751/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(167519/1000000)⟩, ⟨areaIndex (3,7,9),true,(114961/1000000)⟩, ⟨areaIndex (1,3,9),true,(161279/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 13,[197, 186, 10, 2, 17],⟨areaIndex (5,7,9),true,(141339/1000000)⟩⟩, .regular ⟨.polynomial 55,[23, 228, 193, 235, 66, 57, 9],⟨areaIndex (1,5,9),true,(126327/500000)⟩⟩,
   .regular ⟨.polynomial 56,[11, 6, 203, 58, 226, 28, 56],⟨areaIndex (0,3,8),true,(169537/1000000)⟩⟩, .regular ⟨.polynomial 57,[16, 19, 30, 209, 17, 4, 140],⟨areaIndex (1,4,7),true,(127303/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[29, 7, 31, 228, 236, 205, 187],⟨areaIndex (1,4,8),true,(24827/200000)⟩⟩, .regular ⟨.polynomial 19,[31, 191, 5, 54, 213, 194, 174],⟨areaIndex (2,7,8),true,(121207/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[235, 5, 29, 54, 62, 197, 60],⟨areaIndex (0,7,9),true,(7651/50000)⟩⟩, .regular ⟨.polynomial 60,[45, 233, 19],⟨areaIndex (0,2,3),true,(355133/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 13, 206],⟨areaIndex (0,3,5),true,(73813/200000)⟩⟩, .regular ⟨.polynomial 61,[233, 14, 12],⟨areaIndex (0,4,5),true,(9233/31250)⟩⟩,
   .regular ⟨.polynomial 23,[223, 6, 11],⟨areaIndex (1,3,4),true,(168527/500000)⟩⟩, .regular ⟨.polynomial 62,[23, 217, 12],⟨areaIndex (2,3,4),true,(19469/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(19469/62500)⟩, ⟨areaIndex (1,3,4),true,(168527/500000)⟩, ⟨areaIndex (0,4,5),true,(9233/31250)⟩,
   ⟨areaIndex (0,3,5),true,(73813/200000)⟩, ⟨areaIndex (0,2,3),true,(355133/1000000)⟩, ⟨areaIndex (0,7,9),true,(7651/50000)⟩,
   ⟨areaIndex (2,7,8),true,(121207/1000000)⟩, ⟨areaIndex (1,4,8),true,(24827/200000)⟩, ⟨areaIndex (1,4,7),true,(127303/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(169537/1000000)⟩, ⟨areaIndex (1,5,9),true,(126327/500000)⟩, ⟨areaIndex (5,7,9),true,(141339/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 63,[149, 24, 30],⟨areaIndex (2,5,7),false,(49963/100000)⟩⟩, .regular ⟨.polynomial 64,[20, 17, 16],⟨areaIndex (2,4,5),true,(401391/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[68, 184, 206],⟨areaIndex (2,5,9),false,(167589/250000)⟩⟩, .regular ⟨.polynomial 66,[70, 184, 207],⟨areaIndex (3,4,9),false,(416637/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[185, 26, 15],⟨areaIndex (3,5,7),false,(557807/1000000)⟩⟩, .regular ⟨.polynomial 67,[215, 186, 19],⟨areaIndex (3,8,9),false,(287571/500000)⟩⟩,
   .regular ⟨.polynomial 28,[67, 28, 204],⟨areaIndex (3,8,9),true,(163789/500000)⟩⟩, .regular ⟨.polynomial 70,[32],⟨areaIndex (1,2,5),true,(111573/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[10],⟨areaIndex (0,2,5),true,(9233/31250)⟩⟩, .regular ⟨.polynomial 30,[47],⟨areaIndex (3,4,5),false,(141641/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10],⟨areaIndex (2,4,5),false,(43031/62500)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (2,3,4),false,(598609/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(598609/1000000)⟩, ⟨areaIndex (2,4,5),false,(43031/62500)⟩, ⟨areaIndex (3,4,5),false,(141641/500000)⟩,
   ⟨areaIndex (0,2,5),true,(9233/31250)⟩, ⟨areaIndex (1,2,5),true,(111573/1000000)⟩, ⟨areaIndex (3,8,9),true,(163789/500000)⟩,
   ⟨areaIndex (3,8,9),false,(287571/500000)⟩, ⟨areaIndex (3,5,7),false,(557807/1000000)⟩, ⟨areaIndex (3,4,9),false,(416637/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(167589/250000)⟩, ⟨areaIndex (2,4,5),true,(401391/1000000)⟩, ⟨areaIndex (2,5,7),false,(49963/100000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[207, 222, 29, 21, 258, 37, 4],⟨areaIndex (1,2,8),true,(3953/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[207, 35, 18, 251, 249, 226, 40],⟨areaIndex (4,7,8),true,(117879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[207, 29, 31, 250, 51, 15, 53],⟨areaIndex (1,3,8),true,(190469/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[208, 30, 32, 251, 253, 28, 45],⟨areaIndex (3,7,8),true,(24349/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[205, 29, 24, 241, 244, 236, 47],⟨areaIndex (2,7,9),true,(117209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 30, 235, 41, 8, 20, 19],⟨areaIndex (0,5,7),true,(306891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[6, 31, 236, 42, 5, 3, 25],⟨areaIndex (1,7,8),true,(36739/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[168, 49, 64, 43, 265, 56, 263],⟨areaIndex (0,1,7),true,(157377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[169, 50, 65, 44, 9, 10],⟨areaIndex (4,5,7),false,(250839/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[16, 222, 5, 231, 60, 67],⟨areaIndex (1,5,8),true,(167391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[17, 223, 6, 232, 60, 67],⟨areaIndex (2,5,8),true,(160387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[18, 224, 7, 233, 13, 63],⟨areaIndex (3,4,8),false,(133511/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(133511/500000)⟩, ⟨areaIndex (2,5,8),true,(160387/1000000)⟩, ⟨areaIndex (1,5,8),true,(167391/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(250839/500000)⟩, ⟨areaIndex (0,1,7),true,(157377/1000000)⟩, ⟨areaIndex (1,7,8),true,(36739/250000)⟩,
   ⟨areaIndex (0,5,7),true,(306891/1000000)⟩, ⟨areaIndex (2,7,9),true,(117209/1000000)⟩, ⟨areaIndex (3,7,8),true,(24349/200000)⟩,
   ⟨areaIndex (1,3,8),true,(190469/500000)⟩, ⟨areaIndex (4,7,8),true,(117879/1000000)⟩, ⟨areaIndex (1,2,8),true,(3953/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[205, 35, 46, 54, 28, 15, 263],⟨areaIndex (0,2,7),true,(83549/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[206, 39, 18, 235, 50, 17, 253],⟨areaIndex (1,2,8),true,(103803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[207, 40, 19, 236, 214, 49],⟨areaIndex (1,3,8),false,(340551/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[208, 41, 20, 237, 242, 231],⟨areaIndex (4,5,8),true,(95953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[22, 226, 50, 12, 67, 6, 38],⟨areaIndex (1,5,7),true,(869/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[23, 227, 51, 13, 67, 6, 41],⟨areaIndex (2,5,7),true,(51551/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[24, 228, 52, 14, 6, 26],⟨areaIndex (3,4,7),false,(159681/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[25, 229, 53, 15, 240, 45],⟨areaIndex (5,7,9),true,(28279/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[11, 233, 18, 4, 34, 14],⟨areaIndex (0,5,8),true,(28367/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[12, 234, 19, 5, 23, 2],⟨areaIndex (3,4,8),false,(125841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[13, 235, 20, 6, 238, 2],⟨areaIndex (5,8,9),true,(9731/62500)⟩⟩, .regular ⟨.polynomial 32,[16, 236],⟨areaIndex (1,3,5),true,(373403/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(373403/500000)⟩, ⟨areaIndex (5,8,9),true,(9731/62500)⟩, ⟨areaIndex (3,4,8),false,(125841/500000)⟩,
   ⟨areaIndex (0,5,8),true,(28367/250000)⟩, ⟨areaIndex (5,7,9),true,(28279/200000)⟩, ⟨areaIndex (3,4,7),false,(159681/500000)⟩,
   ⟨areaIndex (2,5,7),true,(51551/200000)⟩, ⟨areaIndex (1,5,7),true,(869/3125)⟩, ⟨areaIndex (4,5,8),true,(95953/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(340551/500000)⟩, ⟨areaIndex (1,2,8),true,(103803/1000000)⟩, ⟨areaIndex (0,2,7),true,(83549/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 33,[42, 237],⟨areaIndex (2,3,5),true,(721057/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 275, 262],⟨areaIndex (0,1,3),true,(343377/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[47, 5, 248],⟨areaIndex (0,3,5),true,(75201/200000)⟩⟩, .regular ⟨.polynomial 35,[275, 6, 11],⟨areaIndex (0,4,5),true,(302421/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[189, 64, 10],⟨areaIndex (3,5,7),false,(136873/250000)⟩⟩, .regular ⟨.polynomial 39,[259, 24, 244],⟨areaIndex (2,4,9),true,(303209/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[252, 26, 243],⟨areaIndex (3,5,7),true,(61549/200000)⟩⟩, .regular ⟨.polynomial 1,[224, 253, 8],⟨areaIndex (3,8,9),false,(565411/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 30, 245],⟨areaIndex (4,5,7),true,(19177/62500)⟩⟩, .regular ⟨.polynomial 42,[31, 248, 243],⟨areaIndex (4,8,9),true,(303879/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[292, 9, 37, 71, 243],⟨areaIndex (1,2,5),true,(113593/1000000)⟩⟩, .regular ⟨.polynomial 2,[0, 267, 275, 10, 44],⟨areaIndex (1,2,3),true,(7237/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(7237/62500)⟩, ⟨areaIndex (1,2,5),true,(113593/1000000)⟩, ⟨areaIndex (4,8,9),true,(303879/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(19177/62500)⟩, ⟨areaIndex (3,8,9),false,(565411/1000000)⟩, ⟨areaIndex (3,5,7),true,(61549/200000)⟩,
   ⟨areaIndex (2,4,9),true,(303209/1000000)⟩, ⟨areaIndex (3,5,7),false,(136873/250000)⟩, ⟨areaIndex (0,4,5),true,(302421/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(75201/200000)⟩, ⟨areaIndex (0,1,3),true,(343377/1000000)⟩, ⟨areaIndex (2,3,5),true,(721057/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 45,[0, 5, 273, 11, 236],⟨areaIndex (2,3,7),true,(3241/31250)⟩⟩, .regular ⟨.polynomial 4,[1, 258, 13, 269, 198],⟨areaIndex (1,3,9),true,(165173/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[275, 259, 0, 7, 238],⟨areaIndex (3,7,9),true,(58259/500000)⟩⟩, .regular ⟨.polynomial 46,[292, 266, 11, 51, 40],⟨areaIndex (0,3,4),true,(181997/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[293, 6, 288, 10, 244],⟨areaIndex (2,4,8),true,(29499/200000)⟩⟩, .regular ⟨.polynomial 48,[44, 257, 13, 65, 42],⟨areaIndex (0,5,9),true,(383643/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 255, 36, 264, 13],⟨areaIndex (0,5,8),true,(29/250)⟩⟩, .regular ⟨.polynomial 50,[18, 256, 25, 265, 14],⟨areaIndex (2,5,8),true,(83133/500000)⟩⟩,
   .regular ⟨.polynomial 51,[271, 21, 266, 260, 237],⟨areaIndex (4,5,8),true,(19413/200000)⟩⟩, .regular ⟨.polynomial 52,[0, 25, 261, 258, 36],⟨areaIndex (5,8,9),true,(156009/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 13, 276, 15, 57],⟨areaIndex (3,4,7),true,(60487/500000)⟩⟩, .regular ⟨.polynomial 54,[298, 263, 5, 17, 251],⟨areaIndex (2,5,9),true,(205497/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(205497/1000000)⟩, ⟨areaIndex (3,4,7),true,(60487/500000)⟩, ⟨areaIndex (5,8,9),true,(156009/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(19413/200000)⟩, ⟨areaIndex (2,5,8),true,(83133/500000)⟩, ⟨areaIndex (0,5,8),true,(29/250)⟩,
   ⟨areaIndex (0,5,9),true,(383643/1000000)⟩, ⟨areaIndex (2,4,8),true,(29499/200000)⟩, ⟨areaIndex (0,3,4),true,(181997/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(58259/500000)⟩, ⟨areaIndex (1,3,9),true,(165173/1000000)⟩, ⟨areaIndex (2,3,7),true,(3241/31250)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 13,[269, 258, 9, 2, 16],⟨areaIndex (5,7,9),true,(1463/10000)⟩⟩, .regular ⟨.polynomial 56,[9, 5, 274, 52, 297, 24, 50],⟨areaIndex (0,3,8),true,(90629/500000)⟩⟩,
   .regular ⟨.polynomial 57,[14, 17, 26, 280, 15, 3, 211],⟨areaIndex (1,4,7),true,(8181/62500)⟩⟩, .regular ⟨.polynomial 18,[25, 6, 27, 299, 307, 276, 258],⟨areaIndex (1,4,8),true,(126607/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[27, 262, 4, 48, 284, 265, 245],⟨areaIndex (2,7,8),true,(4949/40000)⟩⟩, .regular ⟨.polynomial 58,[306, 4, 25, 48, 56, 268, 54],⟨areaIndex (0,7,9),true,(162451/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[18, 5, 30, 49, 19, 15, 215],⟨areaIndex (1,7,9),true,(129777/1000000)⟩⟩, .regular ⟨.polynomial 60,[42, 305, 18],⟨areaIndex (0,2,3),true,(36381/100000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 13, 278],⟨areaIndex (0,3,5),true,(195129/500000)⟩⟩, .regular ⟨.polynomial 61,[305, 14, 12],⟨areaIndex (0,4,5),true,(61213/200000)⟩⟩,
   .regular ⟨.polynomial 23,[295, 7, 11],⟨areaIndex (1,3,4),true,(34487/100000)⟩⟩, .regular ⟨.polynomial 71,[44, 7, 37],⟨areaIndex (1,3,4),false,(806177/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(806177/1000000)⟩, ⟨areaIndex (1,3,4),true,(34487/100000)⟩, ⟨areaIndex (0,4,5),true,(61213/200000)⟩,
   ⟨areaIndex (0,3,5),true,(195129/500000)⟩, ⟨areaIndex (0,2,3),true,(36381/100000)⟩, ⟨areaIndex (1,7,9),true,(129777/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(162451/1000000)⟩, ⟨areaIndex (2,7,8),true,(4949/40000)⟩, ⟨areaIndex (1,4,8),true,(126607/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(8181/62500)⟩, ⟨areaIndex (0,3,8),true,(90629/500000)⟩, ⟨areaIndex (5,7,9),true,(1463/10000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 25,[9, 5, 275],⟨areaIndex (1,4,9),true,(353673/1000000)⟩⟩, .regular ⟨.polynomial 62,[24, 291, 14],⟨areaIndex (2,3,4),true,(158843/500000)⟩⟩,
   .regular ⟨.polynomial 63,[223, 25, 31],⟨areaIndex (2,5,7),false,(495543/1000000)⟩⟩, .regular ⟨.polynomial 63,[224, 26, 45],⟨areaIndex (3,5,7),false,(545533/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[23, 20, 19],⟨areaIndex (2,4,5),true,(205413/500000)⟩⟩, .regular ⟨.polynomial 65,[66, 259, 281],⟨areaIndex (2,5,9),false,(654259/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[68, 259, 282],⟨areaIndex (3,4,9),false,(403389/1000000)⟩⟩, .regular ⟨.polynomial 67,[289, 260, 21],⟨areaIndex (3,8,9),false,(282549/500000)⟩⟩,
   .regular ⟨.polynomial 28,[64, 29, 278],⟨areaIndex (3,8,9),true,(331263/1000000)⟩⟩, .regular ⟨.polynomial 70,[33],⟨areaIndex (1,2,5),true,(7237/62500)⟩⟩,
   .regular ⟨.polynomial 29,[12],⟨areaIndex (0,2,5),true,(61213/200000)⟩⟩, .regular ⟨.polynomial 30,[46],⟨areaIndex (3,4,5),false,(278943/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(278943/1000000)⟩, ⟨areaIndex (0,2,5),true,(61213/200000)⟩, ⟨areaIndex (1,2,5),true,(7237/62500)⟩,
   ⟨areaIndex (3,8,9),true,(331263/1000000)⟩, ⟨areaIndex (3,8,9),false,(282549/500000)⟩, ⟨areaIndex (3,4,9),false,(403389/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(654259/1000000)⟩, ⟨areaIndex (2,4,5),true,(205413/500000)⟩, ⟨areaIndex (3,5,7),false,(545533/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(495543/1000000)⟩, ⟨areaIndex (2,3,4),true,(158843/500000)⟩, ⟨areaIndex (1,4,9),true,(353673/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 31,[10],⟨areaIndex (2,4,5),false,(341157/500000)⟩⟩, .regular ⟨.polynomial 31,[8],⟨areaIndex (2,3,4),false,(294587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[280, 35, 20, 324, 322, 299, 40],⟨areaIndex (4,7,8),true,(23583/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[280, 30, 32, 323, 49, 16, 51],⟨areaIndex (1,3,8),true,(78391/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[281, 31, 33, 324, 326, 29, 45],⟨areaIndex (3,7,8),true,(122921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[17, 30, 26, 314, 317, 309, 47],⟨areaIndex (2,7,9),true,(117249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 31, 308, 41, 7, 21, 20],⟨areaIndex (0,5,7),true,(159677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[5, 32, 309, 42, 65, 3, 27],⟨areaIndex (1,7,8),true,(153301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[241, 49, 62, 43, 338, 54, 336],⟨areaIndex (0,1,7),true,(164153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[242, 50, 63, 44, 8, 9],⟨areaIndex (4,5,7),false,(489663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[18, 295, 5, 304, 58, 65],⟨areaIndex (1,5,8),true,(174717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[19, 296, 6, 305, 58, 65],⟨areaIndex (2,5,8),true,(166863/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(166863/1000000)⟩, ⟨areaIndex (1,5,8),true,(174717/1000000)⟩, ⟨areaIndex (4,5,7),false,(489663/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(164153/1000000)⟩, ⟨areaIndex (1,7,8),true,(153301/1000000)⟩, ⟨areaIndex (0,5,7),true,(159677/500000)⟩,
   ⟨areaIndex (2,7,9),true,(117249/1000000)⟩, ⟨areaIndex (3,7,8),true,(122921/1000000)⟩, ⟨areaIndex (1,3,8),true,(78391/200000)⟩,
   ⟨areaIndex (4,7,8),true,(23583/200000)⟩, ⟨areaIndex (2,3,4),false,(294587/500000)⟩, ⟨areaIndex (2,4,5),false,(341157/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[277, 35, 45, 53, 28, 13, 335],⟨areaIndex (0,2,7),true,(538/3125)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[278, 39, 16, 307, 49, 15, 325],⟨areaIndex (1,2,8),true,(106641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[279, 40, 17, 308, 286, 48],⟨areaIndex (1,3,8),false,(668441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[280, 41, 18, 309, 314, 303],⟨areaIndex (4,5,8),true,(97101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[20, 298, 49, 11, 63, 4, 40],⟨areaIndex (2,5,7),true,(33309/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[21, 299, 50, 12, 67, 22],⟨areaIndex (3,4,7),false,(152861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,5,9, false⟩,[22, 300, 51, 13, 311, 44],⟨areaIndex (5,7,9),true,(146381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[9, 304, 16, 3, 344, 20, 6],⟨areaIndex (0,2,8),true,(235219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[10, 305, 17, 4, 34, 13],⟨areaIndex (0,5,8),true,(60729/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[11, 306, 18, 5, 21, 3],⟨areaIndex (3,4,8),false,(241209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[12, 307, 19, 6, 310, 3],⟨areaIndex (5,8,9),true,(40209/250000)⟩⟩, .regular ⟨.polynomial 32,[15, 308],⟨areaIndex (1,3,5),true,(753151/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(753151/1000000)⟩, ⟨areaIndex (5,8,9),true,(40209/250000)⟩, ⟨areaIndex (3,4,8),false,(241209/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(60729/500000)⟩, ⟨areaIndex (0,2,8),true,(235219/1000000)⟩, ⟨areaIndex (5,7,9),true,(146381/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(152861/500000)⟩, ⟨areaIndex (2,5,7),true,(33309/125000)⟩, ⟨areaIndex (4,5,8),true,(97101/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(668441/1000000)⟩, ⟨areaIndex (1,2,8),true,(106641/1000000)⟩, ⟨areaIndex (0,2,7),true,(538/3125)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 33,[43, 309],⟨areaIndex (2,3,5),true,(28943/40000)⟩⟩, .regular ⟨.polynomial 34,[16, 347, 334],⟨areaIndex (0,1,3),true,(350153/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[13, 348, 61],⟨areaIndex (0,2,3),true,(46109/125000)⟩⟩, .regular ⟨.polynomial 68,[49, 6, 321],⟨areaIndex (0,3,5),true,(98929/250000)⟩⟩,
   .regular ⟨.polynomial 35,[348, 7, 12],⟨areaIndex (0,4,5),true,(311559/1000000)⟩⟩, .regular ⟨.polynomial 36,[49, 18, 13],⟨areaIndex (1,4,5),true,(15937/40000)⟩⟩,
   .regular ⟨.polynomial 69,[263, 65, 13],⟨areaIndex (3,5,7),false,(33551/62500)⟩⟩, .regular ⟨.polynomial 39,[333, 25, 318],⟨areaIndex (2,4,9),true,(303249/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[326, 27, 317],⟨areaIndex (3,5,7),true,(308921/1000000)⟩⟩, .regular ⟨.polynomial 41,[17, 30, 318],⟨areaIndex (4,5,7),true,(19251/62500)⟩⟩,
   .regular ⟨.polynomial 42,[31, 321, 316],⟨areaIndex (4,8,9),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 43,[365, 10, 36, 71, 316],⟨areaIndex (1,2,5),true,(11667/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(11667/100000)⟩, ⟨areaIndex (4,8,9),true,(60783/200000)⟩, ⟨areaIndex (4,5,7),true,(19251/62500)⟩,
   ⟨areaIndex (3,5,7),true,(308921/1000000)⟩, ⟨areaIndex (2,4,9),true,(303249/1000000)⟩, ⟨areaIndex (3,5,7),false,(33551/62500)⟩,
   ⟨areaIndex (1,4,5),true,(15937/40000)⟩, ⟨areaIndex (0,4,5),true,(311559/1000000)⟩, ⟨areaIndex (0,3,5),true,(98929/250000)⟩,
   ⟨areaIndex (0,2,3),true,(46109/125000)⟩, ⟨areaIndex (0,1,3),true,(350153/1000000)⟩, ⟨areaIndex (2,3,5),true,(28943/40000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 2,[0, 340, 348, 11, 42],⟨areaIndex (1,2,3),true,(119437/1000000)⟩⟩, .regular ⟨.polynomial 45,[0, 4, 346, 12, 309],⟨areaIndex (2,3,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 331, 14, 342, 271],⟨areaIndex (1,3,9),true,(168613/1000000)⟩⟩, .regular ⟨.polynomial 5,[348, 332, 0, 6, 311],⟨areaIndex (3,7,9),true,(117787/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[316, 39, 11, 8, 328],⟨areaIndex (0,2,4),false,(729179/1000000)⟩⟩, .regular ⟨.polynomial 48,[42, 329, 12, 65, 40],⟨areaIndex (0,5,9),true,(405141/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[317, 41, 13, 66, 330],⟨areaIndex (0,2,5),false,(773063/1000000)⟩⟩, .regular ⟨.polynomial 73,[15, 20, 1, 337, 308],⟨areaIndex (0,5,8),true,(124459/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 329, 27, 338, 13],⟨areaIndex (2,5,8),true,(171519/1000000)⟩⟩, .regular ⟨.polynomial 51,[344, 22, 339, 333, 310],⟨areaIndex (4,5,8),true,(24413/250000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 27, 334, 331, 36],⟨areaIndex (5,8,9),true,(161001/1000000)⟩⟩, .regular ⟨.polynomial 53,[9, 13, 349, 14, 56],⟨areaIndex (3,4,7),true,(123379/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(123379/1000000)⟩, ⟨areaIndex (5,8,9),true,(161001/1000000)⟩, ⟨areaIndex (4,5,8),true,(24413/250000)⟩,
   ⟨areaIndex (2,5,8),true,(171519/1000000)⟩, ⟨areaIndex (0,5,8),true,(124459/1000000)⟩, ⟨areaIndex (0,2,5),false,(773063/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(405141/1000000)⟩, ⟨areaIndex (0,2,4),false,(729179/1000000)⟩, ⟨areaIndex (3,7,9),true,(117787/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(168613/1000000)⟩, ⟨areaIndex (2,3,7),true,(105223/1000000)⟩, ⟨areaIndex (1,2,3),true,(119437/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 54,[371, 336, 6, 16, 324],⟨areaIndex (2,5,9),true,(106461/500000)⟩⟩, .regular ⟨.polynomial 55,[19, 372, 337, 379, 60, 50, 8],⟨areaIndex (1,5,9),true,(287779/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[60, 6, 349, 30, 25, 370, 49],⟨areaIndex (0,3,8),true,(23579/125000)⟩⟩, .regular ⟨.polynomial 75,[336, 12, 333, 27, 4, 360, 36],⟨areaIndex (5,7,9),true,(37661/250000)⟩⟩,
   .regular ⟨.polynomial 57,[15, 18, 28, 354, 16, 4, 285],⟨areaIndex (1,4,7),true,(16707/125000)⟩⟩, .regular ⟨.polynomial 18,[27, 7, 29, 373, 381, 350, 332],⟨areaIndex (1,4,8),true,(64129/500000)⟩⟩,
   .regular ⟨.polynomial 76,[27, 8, 29, 374, 55, 351, 333],⟨areaIndex (2,4,8),true,(149723/1000000)⟩⟩, .regular ⟨.polynomial 19,[30, 337, 6, 50, 359, 340, 320],⟨areaIndex (2,7,8),true,(12543/100000)⟩⟩,
   .regular ⟨.polynomial 58,[381, 4, 27, 50, 57, 343, 55],⟨areaIndex (0,7,9),true,(84543/500000)⟩⟩, .regular ⟨.polynomial 59,[20, 5, 33, 51, 21, 17, 290],⟨areaIndex (1,7,9),true,(132349/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[45, 380, 20],⟨areaIndex (0,2,3),true,(370383/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 15, 353],⟨areaIndex (0,3,5),true,(406091/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(406091/1000000)⟩, ⟨areaIndex (0,2,3),true,(370383/1000000)⟩, ⟨areaIndex (1,7,9),true,(132349/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(84543/500000)⟩, ⟨areaIndex (2,7,8),true,(12543/100000)⟩, ⟨areaIndex (2,4,8),true,(149723/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(64129/500000)⟩, ⟨areaIndex (1,4,7),true,(16707/125000)⟩, ⟨areaIndex (5,7,9),true,(37661/250000)⟩,
   ⟨areaIndex (0,3,8),true,(23579/125000)⟩, ⟨areaIndex (1,5,9),true,(287779/1000000)⟩, ⟨areaIndex (2,5,9),true,(106461/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 61,[380, 16, 14],⟨areaIndex (0,4,5),true,(315111/1000000)⟩⟩, .regular ⟨.polynomial 23,[370, 8, 13],⟨areaIndex (1,3,4),true,(70007/200000)⟩⟩,
   .regular ⟨.polynomial 71,[47, 8, 40],⟨areaIndex (1,3,4),false,(48837/62500)⟩⟩, .regular ⟨.polynomial 25,[10, 5, 350],⟨areaIndex (1,4,9),true,(71801/200000)⟩⟩,
   .regular ⟨.polynomial 62,[26, 366, 16],⟨areaIndex (2,3,4),true,(160801/500000)⟩⟩, .regular ⟨.polynomial 63,[298, 27, 32],⟨areaIndex (2,5,7),false,(61607/125000)⟩⟩,
   .regular ⟨.polynomial 63,[299, 28, 49],⟨areaIndex (3,5,7),false,(107061/200000)⟩⟩, .regular ⟨.polynomial 64,[12, 22, 21],⟨areaIndex (2,4,5),true,(209447/500000)⟩⟩,
   .regular ⟨.polynomial 65,[67, 334, 356],⟨areaIndex (2,5,9),false,(648077/1000000)⟩⟩, .regular ⟨.polynomial 66,[69, 334, 357],⟨areaIndex (3,4,9),false,(7981/20000)⟩⟩,
   .regular ⟨.polynomial 67,[364, 335, 23],⟨areaIndex (3,8,9),false,(280053/500000)⟩⟩, .regular ⟨.polynomial 28,[66, 31, 353],⟨areaIndex (3,8,9),true,(83427/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(83427/250000)⟩, ⟨areaIndex (3,8,9),false,(280053/500000)⟩, ⟨areaIndex (3,4,9),false,(7981/20000)⟩,
   ⟨areaIndex (2,5,9),false,(648077/1000000)⟩, ⟨areaIndex (2,4,5),true,(209447/500000)⟩, ⟨areaIndex (3,5,7),false,(107061/200000)⟩,
   ⟨areaIndex (2,5,7),false,(61607/125000)⟩, ⟨areaIndex (2,3,4),true,(160801/500000)⟩, ⟨areaIndex (1,4,9),true,(71801/200000)⟩,
   ⟨areaIndex (1,3,4),false,(48837/62500)⟩, ⟨areaIndex (1,3,4),true,(70007/200000)⟩, ⟨areaIndex (0,4,5),true,(315111/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 70,[35],⟨areaIndex (1,2,5),true,(119437/1000000)⟩⟩, .regular ⟨.polynomial 29,[12],⟨areaIndex (0,2,5),true,(315111/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[31],⟨areaIndex (0,4,5),false,(773063/1000000)⟩⟩, .regular ⟨.polynomial 30,[50],⟨areaIndex (3,4,5),false,(11057/40000)⟩⟩,
   .regular ⟨.polynomial 31,[11],⟨areaIndex (2,4,5),false,(339199/500000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (2,3,4),false,(290553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[356, 38, 21, 400, 398, 375, 43],⟨areaIndex (4,7,8),true,(117919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[4, 33, 35, 399, 53, 17, 55],⟨areaIndex (1,3,8),true,(79709/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[5, 34, 36, 400, 402, 32, 47],⟨areaIndex (3,7,8),true,(61933/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[18, 33, 28, 390, 393, 385, 49],⟨areaIndex (2,7,9),true,(118023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 34, 384, 44, 8, 22, 21],⟨areaIndex (0,5,7),true,(329671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[5, 35, 385, 45, 69, 3, 29],⟨areaIndex (1,7,8),true,(157271/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(157271/1000000)⟩, ⟨areaIndex (0,5,7),true,(329671/1000000)⟩, ⟨areaIndex (2,7,9),true,(118023/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(61933/500000)⟩, ⟨areaIndex (1,3,8),true,(79709/200000)⟩, ⟨areaIndex (4,7,8),true,(117919/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(290553/500000)⟩, ⟨areaIndex (2,4,5),false,(339199/500000)⟩, ⟨areaIndex (3,4,5),false,(11057/40000)⟩,
   ⟨areaIndex (0,4,5),false,(773063/1000000)⟩, ⟨areaIndex (0,2,5),true,(315111/1000000)⟩, ⟨areaIndex (1,2,5),true,(119437/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[317, 51, 67, 46, 414, 58, 412],⟨areaIndex (0,1,7),true,(3371/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[318, 52, 68, 47, 8, 9],⟨areaIndex (4,5,7),false,(240799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[19, 371, 5, 380, 26, 3],⟨areaIndex (0,5,8),true,(5113/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[20, 372, 6, 381, 62, 70],⟨areaIndex (2,5,8),true,(172003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[353, 36, 48, 55, 29, 14, 411],⟨areaIndex (0,2,7),true,(176463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[354, 42, 17, 383, 52, 16, 401],⟨areaIndex (1,2,8),true,(13633/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[355, 43, 18, 384, 362, 51],⟨areaIndex (1,3,8),false,(661977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[356, 44, 19, 385, 67, 41],⟨areaIndex (1,5,8),true,(9091/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[357, 45, 20, 386, 27, 15, 60],⟨areaIndex (2,4,8),false,(23031/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[358, 46, 21, 387, 392, 381],⟨areaIndex (4,5,8),true,(97671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[23, 376, 54, 13, 70, 2, 44],⟨areaIndex (1,5,7),true,(75029/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[24, 377, 55, 14, 70, 7, 46],⟨areaIndex (2,5,7),true,(54527/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(54527/200000)⟩, ⟨areaIndex (1,5,7),true,(75029/250000)⟩, ⟨areaIndex (4,5,8),true,(97671/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(23031/62500)⟩, ⟨areaIndex (1,5,8),true,(9091/50000)⟩, ⟨areaIndex (1,3,8),false,(661977/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(13633/125000)⟩, ⟨areaIndex (0,2,7),true,(176463/1000000)⟩, ⟨areaIndex (2,5,8),true,(172003/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(5113/40000)⟩, ⟨areaIndex (4,5,7),false,(240799/500000)⟩, ⟨areaIndex (0,1,7),true,(3371/20000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[25, 378, 56, 15, 74, 26],⟨areaIndex (3,4,7),false,(299599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[11, 382, 18, 3, 422, 23, 8],⟨areaIndex (0,2,8),true,(24091/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[12, 383, 19, 4, 22, 1],⟨areaIndex (3,4,8),false,(236071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[13, 384, 20, 5, 387, 47],⟨areaIndex (5,8,9),true,(164567/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 385],⟨areaIndex (1,3,5),true,(757121/1000000)⟩⟩, .regular ⟨.polynomial 33,[45, 386],⟨areaIndex (2,3,5),true,(4533/6250)⟩⟩,
   .regular ⟨.polynomial 34,[17, 424, 411],⟨areaIndex (0,1,3),true,(7091/20000)⟩⟩, .regular ⟨.polynomial 72,[14, 425, 65],⟨areaIndex (0,2,3),true,(187343/500000)⟩⟩,
   .regular ⟨.polynomial 68,[53, 17, 398],⟨areaIndex (0,3,5),true,(409457/1000000)⟩⟩, .regular ⟨.polynomial 35,[425, 18, 11],⟨areaIndex (0,4,5),true,(9953/31250)⟩⟩,
   .regular ⟨.polynomial 36,[52, 14, 12],⟨areaIndex (1,4,5),true,(407749/1000000)⟩⟩, .regular ⟨.polynomial 69,[340, 69, 11],⟨areaIndex (3,5,7),false,(264571/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(264571/500000)⟩, ⟨areaIndex (1,4,5),true,(407749/1000000)⟩, ⟨areaIndex (0,4,5),true,(9953/31250)⟩,
   ⟨areaIndex (0,3,5),true,(409457/1000000)⟩, ⟨areaIndex (0,2,3),true,(187343/500000)⟩, ⟨areaIndex (0,1,3),true,(7091/20000)⟩,
   ⟨areaIndex (2,3,5),true,(4533/6250)⟩, ⟨areaIndex (1,3,5),true,(757121/1000000)⟩, ⟨areaIndex (5,8,9),true,(164567/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(236071/1000000)⟩, ⟨areaIndex (0,2,8),true,(24091/100000)⟩, ⟨areaIndex (3,4,7),false,(299599/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 39,[410, 26, 395],⟨areaIndex (2,4,9),true,(304023/1000000)⟩⟩, .regular ⟨.polynomial 40,[403, 28, 394],⟨areaIndex (3,5,7),true,(154933/500000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 31, 395],⟨areaIndex (4,5,7),true,(30859/100000)⟩⟩, .regular ⟨.polynomial 42,[32, 398, 393],⟨areaIndex (4,8,9),true,(303919/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[39, 416, 424, 10, 43],⟨areaIndex (1,2,3),true,(60609/500000)⟩⟩, .regular ⟨.polynomial 45,[0, 3, 422, 11, 385],⟨areaIndex (2,3,7),true,(53027/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 407, 13, 418, 347],⟨areaIndex (1,3,9),true,(170383/1000000)⟩⟩, .regular ⟨.polynomial 5,[424, 408, 0, 5, 387],⟨areaIndex (3,7,9),true,(59251/500000)⟩⟩,
   .regular ⟨.polynomial 6,[392, 39, 10, 7, 404],⟨areaIndex (0,2,4),false,(360413/500000)⟩⟩, .regular ⟨.polynomial 48,[43, 405, 11, 68, 40],⟨areaIndex (0,5,9),true,(422321/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[393, 41, 12, 69, 406],⟨areaIndex (0,2,5),false,(152527/200000)⟩⟩, .regular ⟨.polynomial 73,[14, 19, 1, 413, 384],⟨areaIndex (0,5,8),true,(131013/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(131013/1000000)⟩, ⟨areaIndex (0,2,5),false,(152527/200000)⟩, ⟨areaIndex (0,5,9),true,(422321/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(360413/500000)⟩, ⟨areaIndex (3,7,9),true,(59251/500000)⟩, ⟨areaIndex (1,3,9),true,(170383/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(53027/500000)⟩, ⟨areaIndex (1,2,3),true,(60609/500000)⟩, ⟨areaIndex (4,8,9),true,(303919/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(30859/100000)⟩, ⟨areaIndex (3,5,7),true,(154933/500000)⟩, ⟨areaIndex (2,4,9),true,(304023/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 50,[18, 405, 24, 414, 12],⟨areaIndex (2,5,8),true,(175389/1000000)⟩⟩, .regular ⟨.polynomial 51,[420, 21, 415, 409, 386],⟨areaIndex (4,5,8),true,(49039/500000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 70, 410, 407, 36],⟨areaIndex (5,8,9),true,(32939/200000)⟩⟩, .regular ⟨.polynomial 53,[9, 12, 425, 13, 57],⟨areaIndex (3,4,7),true,(124873/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[447, 412, 6, 15, 400],⟨areaIndex (2,5,9),true,(54803/250000)⟩⟩, .regular ⟨.polynomial 55,[18, 448, 413, 455, 61, 51, 8],⟨areaIndex (1,5,9),true,(149543/500000)⟩⟩,
   .regular ⟨.polynomial 74,[61, 6, 425, 28, 24, 446, 49],⟨areaIndex (0,3,8),true,(608/3125)⟩⟩, .regular ⟨.polynomial 75,[412, 12, 409, 26, 4, 436, 36],⟨areaIndex (5,7,9),true,(153441/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[18, 73, 413, 63, 422, 430, 51],⟨areaIndex (3,7,8),true,(15653/125000)⟩⟩, .regular ⟨.polynomial 57,[16, 18, 28, 431, 56, 5, 362],⟨areaIndex (1,4,7),true,(135317/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[27, 8, 29, 450, 458, 427, 409],⟨areaIndex (1,4,8),true,(129337/1000000)⟩⟩, .regular ⟨.polynomial 76,[27, 9, 29, 451, 57, 428, 410],⟨areaIndex (2,4,8),true,(75843/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(75843/500000)⟩, ⟨areaIndex (1,4,8),true,(129337/1000000)⟩, ⟨areaIndex (1,4,7),true,(135317/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(15653/125000)⟩, ⟨areaIndex (5,7,9),true,(153441/1000000)⟩, ⟨areaIndex (0,3,8),true,(608/3125)⟩,
   ⟨areaIndex (1,5,9),true,(149543/500000)⟩, ⟨areaIndex (2,5,9),true,(54803/250000)⟩, ⟨areaIndex (3,4,7),true,(124873/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(32939/200000)⟩, ⟨areaIndex (4,5,8),true,(49039/500000)⟩, ⟨areaIndex (2,5,8),true,(175389/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 19,[30, 414, 7, 3, 436, 417, 397],⟨areaIndex (2,7,8),true,(25439/200000)⟩⟩, .regular ⟨.polynomial 78,[458, 415, 453, 51, 35, 420, 40],⟨areaIndex (0,7,9),true,(87491/500000)⟩⟩,
   .regular ⟨.polynomial 59,[21, 6, 33, 52, 61, 18, 367],⟨areaIndex (1,7,9),true,(134631/1000000)⟩⟩, .regular ⟨.polynomial 60,[46, 457, 21],⟨areaIndex (0,2,3),true,(375517/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 16, 430],⟨areaIndex (0,3,5),true,(418573/1000000)⟩⟩, .regular ⟨.polynomial 61,[457, 17, 15],⟨areaIndex (0,4,5),true,(322091/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[447, 8, 14],⟨areaIndex (1,3,4),true,(35319/100000)⟩⟩, .regular ⟨.polynomial 71,[48, 8, 40],⟨areaIndex (1,3,4),false,(768711/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 5, 427],⟨areaIndex (1,4,9),true,(90737/250000)⟩⟩, .regular ⟨.polynomial 62,[27, 443, 17],⟨areaIndex (2,3,4),true,(323927/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[10, 21, 20],⟨areaIndex (2,4,5),true,(425153/1000000)⟩⟩, .regular ⟨.polynomial 65,[66, 409, 431],⟨areaIndex (2,5,9),false,(644161/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(644161/1000000)⟩, ⟨areaIndex (2,4,5),true,(425153/1000000)⟩, ⟨areaIndex (2,3,4),true,(323927/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(90737/250000)⟩, ⟨areaIndex (1,3,4),false,(768711/1000000)⟩, ⟨areaIndex (1,3,4),true,(35319/100000)⟩,
   ⟨areaIndex (0,4,5),true,(322091/1000000)⟩, ⟨areaIndex (0,3,5),true,(418573/1000000)⟩, ⟨areaIndex (0,2,3),true,(375517/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(134631/1000000)⟩, ⟨areaIndex (0,7,9),true,(87491/500000)⟩, ⟨areaIndex (2,7,8),true,(25439/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 66,[68, 409, 432],⟨areaIndex (3,4,9),false,(99133/250000)⟩⟩, .regular ⟨.polynomial 79,[439, 16, 430],⟨areaIndex (3,5,7),true,(38903/125000)⟩⟩,
   .regular ⟨.polynomial 67,[440, 411, 23],⟨areaIndex (3,8,9),false,(139103/250000)⟩⟩, .regular ⟨.polynomial 28,[18, 31, 429],⟨areaIndex (3,8,9),true,(168363/500000)⟩⟩,
   .regular ⟨.polynomial 70,[35],⟨areaIndex (1,2,5),true,(60609/500000)⟩⟩, .regular ⟨.polynomial 29,[11],⟨areaIndex (0,2,5),true,(322091/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[31],⟨areaIndex (0,4,5),false,(152527/200000)⟩⟩, .regular ⟨.polynomial 30,[49],⟨areaIndex (3,4,5),false,(1717/6250)⟩⟩,
   .regular ⟨.polynomial 31,[10],⟨areaIndex (2,4,5),false,(676073/1000000)⟩⟩, .regular ⟨.polynomial 31,[10],⟨areaIndex (2,3,4),false,(574847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[432, 38, 20, 476, 474, 451, 42],⟨areaIndex (4,7,8),true,(737/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[4, 33, 35, 475, 52, 16, 54],⟨areaIndex (1,3,8),true,(201311/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(201311/500000)⟩, ⟨areaIndex (4,7,8),true,(737/6250)⟩, ⟨areaIndex (2,3,4),false,(574847/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(676073/1000000)⟩, ⟨areaIndex (3,4,5),false,(1717/6250)⟩, ⟨areaIndex (0,4,5),false,(152527/200000)⟩,
   ⟨areaIndex (0,2,5),true,(322091/1000000)⟩, ⟨areaIndex (1,2,5),true,(60609/500000)⟩, ⟨areaIndex (3,8,9),true,(168363/500000)⟩,
   ⟨areaIndex (3,8,9),false,(139103/250000)⟩, ⟨areaIndex (3,5,7),true,(38903/125000)⟩, ⟨areaIndex (3,4,9),false,(99133/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[16, 32, 26, 465, 468, 460, 47],⟨areaIndex (2,7,9),true,(118529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[429, 11, 62, 466, 44, 55],⟨areaIndex (2,3,7),true,(106221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[430, 12, 63, 467, 43, 451],⟨areaIndex (3,7,9),true,(7421/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[5, 35, 461, 1, 9, 22, 21],⟨areaIndex (0,5,7),true,(3377/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[6, 36, 462, 2, 70, 4, 29],⟨areaIndex (1,7,8),true,(80151/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[394, 15, 65, 3, 491, 58, 489],⟨areaIndex (0,1,7),true,(171619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[395, 16, 66, 4, 395],⟨areaIndex (2,5,7),false,(97911/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[396, 17, 67, 5, 396],⟨areaIndex (3,5,7),false,(33009/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[397, 18, 68, 6, 11, 12],⟨areaIndex (4,5,7),false,(238127/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 450, 36, 459, 29, 15, 76],⟨areaIndex (0,2,8),true,(123021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[2, 451, 37, 460, 29, 6],⟨areaIndex (0,5,8),true,(13317/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 452, 38, 461, 65, 71],⟨areaIndex (2,5,8),true,(175721/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(175721/1000000)⟩, ⟨areaIndex (0,5,8),true,(13317/100000)⟩, ⟨areaIndex (0,2,8),true,(123021/500000)⟩,
   ⟨areaIndex (4,5,7),false,(238127/500000)⟩, ⟨areaIndex (3,5,7),false,(33009/62500)⟩, ⟨areaIndex (2,5,7),false,(97911/200000)⟩,
   ⟨areaIndex (0,1,7),true,(171619/1000000)⟩, ⟨areaIndex (1,7,8),true,(80151/500000)⟩, ⟨areaIndex (0,5,7),true,(3377/10000)⟩,
   ⟨areaIndex (3,7,9),true,(7421/62500)⟩, ⟨areaIndex (2,3,7),true,(106221/1000000)⟩, ⟨areaIndex (2,7,9),true,(118529/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[433, 40, 9, 22, 32, 18, 491],⟨areaIndex (0,2,7),true,(8983/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[434, 46, 21, 463, 56, 20, 481],⟨areaIndex (1,2,8),true,(110379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[435, 47, 22, 464, 442, 55],⟨areaIndex (1,3,8),false,(657281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[436, 48, 23, 465, 70, 45],⟨areaIndex (1,5,8),true,(46833/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[437, 49, 24, 466, 471, 460],⟨areaIndex (4,5,8),true,(98093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[26, 455, 14, 44, 72, 1, 47],⟨areaIndex (1,5,7),true,(153859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[27, 456, 15, 45, 72, 6, 49],⟨areaIndex (2,5,7),true,(277363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[28, 457, 16, 46, 76, 30],⟨areaIndex (3,4,7),false,(148007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[11, 461, 21, 3, 24, 0],⟨areaIndex (3,4,8),false,(116469/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[12, 462, 22, 4, 465, 49],⟨areaIndex (5,8,9),true,(41781/250000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 463],⟨areaIndex (1,3,5),true,(95019/125000)⟩⟩, .regular ⟨.polynomial 33,[46, 464],⟨areaIndex (2,3,5),true,(145409/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(145409/200000)⟩, ⟨areaIndex (1,3,5),true,(95019/125000)⟩, ⟨areaIndex (5,8,9),true,(41781/250000)⟩,
   ⟨areaIndex (3,4,8),false,(116469/500000)⟩, ⟨areaIndex (3,4,7),false,(148007/500000)⟩, ⟨areaIndex (2,5,7),true,(277363/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(153859/500000)⟩, ⟨areaIndex (4,5,8),true,(98093/1000000)⟩, ⟨areaIndex (1,5,8),true,(46833/250000)⟩,
   ⟨areaIndex (1,3,8),false,(657281/1000000)⟩, ⟨areaIndex (1,2,8),true,(110379/1000000)⟩, ⟨areaIndex (0,2,7),true,(8983/50000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 34,[18, 502, 489],⟨areaIndex (0,1,3),true,(357619/1000000)⟩⟩, .regular ⟨.polynomial 72,[12, 503, 23],⟨areaIndex (0,2,3),true,(378881/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[55, 15, 476],⟨areaIndex (0,3,5),true,(42073/100000)⟩⟩, .regular ⟨.polynomial 35,[503, 16, 10],⟨areaIndex (0,4,5),true,(324263/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[53, 12, 11],⟨areaIndex (1,4,5),true,(207381/500000)⟩⟩, .regular ⟨.polynomial 37,[27, 487, 61],⟨areaIndex (2,3,4),true,(162047/500000)⟩⟩,
   .regular ⟨.polynomial 69,[419, 28, 11],⟨areaIndex (3,5,7),false,(65427/125000)⟩⟩, .regular ⟨.polynomial 39,[489, 30, 474],⟨areaIndex (2,4,9),true,(304529/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 33, 473],⟨areaIndex (4,5,7),true,(309013/1000000)⟩⟩, .regular ⟨.polynomial 2,[40, 493, 501, 9, 45],⟨areaIndex (1,2,3),true,(61233/500000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 44, 499, 10, 462],⟨areaIndex (2,3,7),true,(106779/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 484, 12, 495, 424],⟨areaIndex (1,3,9),true,(2682/15625)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(2682/15625)⟩, ⟨areaIndex (2,3,7),true,(106779/1000000)⟩, ⟨areaIndex (1,2,3),true,(61233/500000)⟩,
   ⟨areaIndex (4,5,7),true,(309013/1000000)⟩, ⟨areaIndex (2,4,9),true,(304529/1000000)⟩, ⟨areaIndex (3,5,7),false,(65427/125000)⟩,
   ⟨areaIndex (2,3,4),true,(162047/500000)⟩, ⟨areaIndex (1,4,5),true,(207381/500000)⟩, ⟨areaIndex (0,4,5),true,(324263/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(42073/100000)⟩, ⟨areaIndex (0,2,3),true,(378881/1000000)⟩, ⟨areaIndex (0,1,3),true,(357619/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 5,[501, 485, 0, 46, 464],⟨areaIndex (3,7,9),true,(59567/500000)⟩⟩, .regular ⟨.polynomial 6,[469, 40, 9, 5, 481],⟨areaIndex (0,2,4),false,(143023/200000)⟩⟩,
   .regular ⟨.polynomial 48,[44, 482, 10, 69, 41],⟨areaIndex (0,5,9),true,(435771/1000000)⟩⟩, .regular ⟨.polynomial 48,[470, 42, 11, 70, 483],⟨areaIndex (0,2,5),false,(377489/500000)⟩⟩,
   .regular ⟨.polynomial 73,[13, 18, 1, 490, 461],⟨areaIndex (0,5,8),true,(2723/20000)⟩⟩, .regular ⟨.polynomial 50,[17, 482, 22, 491, 10],⟨areaIndex (2,5,8),true,(89231/500000)⟩⟩,
   .regular ⟨.polynomial 51,[497, 20, 492, 486, 463],⟨areaIndex (4,5,8),true,(98371/1000000)⟩⟩, .regular ⟨.polynomial 52,[0, 71, 487, 484, 34],⟨areaIndex (5,8,9),true,(167213/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 11, 502, 54, 37],⟨areaIndex (3,4,7),true,(63261/500000)⟩⟩, .regular ⟨.polynomial 54,[524, 489, 6, 13, 477],⟨areaIndex (2,5,9),true,(224109/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[17, 525, 490, 532, 61, 52, 8],⟨areaIndex (1,5,9),true,(153833/500000)⟩⟩, .regular ⟨.polynomial 74,[17, 6, 502, 37, 23, 523, 50],⟨areaIndex (0,3,8),true,(49781/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(49781/250000)⟩, ⟨areaIndex (1,5,9),true,(153833/500000)⟩, ⟨areaIndex (2,5,9),true,(224109/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(63261/500000)⟩, ⟨areaIndex (5,8,9),true,(167213/1000000)⟩, ⟨areaIndex (4,5,8),true,(98371/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(89231/500000)⟩, ⟨areaIndex (0,5,8),true,(2723/20000)⟩, ⟨areaIndex (0,2,5),false,(377489/500000)⟩,
   ⟨areaIndex (0,5,9),true,(435771/1000000)⟩, ⟨areaIndex (0,2,4),false,(143023/200000)⟩, ⟨areaIndex (3,7,9),true,(59567/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 75,[489, 12, 486, 25, 4, 513, 33],⟨areaIndex (5,7,9),true,(155501/1000000)⟩⟩, .regular ⟨.polynomial 77,[59, 73, 490, 19, 499, 507, 52],⟨areaIndex (3,7,8),true,(63601/500000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 17, 27, 508, 57, 5, 439],⟨areaIndex (1,4,7),true,(2134/15625)⟩⟩, .regular ⟨.polynomial 18,[26, 8, 28, 527, 535, 504, 486],⟨areaIndex (1,4,8),true,(65059/500000)⟩⟩,
   .regular ⟨.polynomial 76,[26, 9, 28, 528, 58, 505, 487],⟨areaIndex (2,4,8),true,(38301/250000)⟩⟩, .regular ⟨.polynomial 19,[29, 491, 7, 3, 513, 494, 474],⟨areaIndex (2,7,8),true,(64347/500000)⟩⟩,
   .regular ⟨.polynomial 59,[20, 5, 31, 53, 61, 17, 443],⟨areaIndex (1,7,9),true,(2129/15625)⟩⟩, .regular ⟨.polynomial 60,[42, 533, 20],⟨areaIndex (0,2,3),true,(379439/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 15, 506],⟨areaIndex (0,3,5),true,(214137/500000)⟩⟩, .regular ⟨.polynomial 61,[533, 16, 14],⟨areaIndex (0,4,5),true,(327521/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[523, 7, 13],⟨areaIndex (1,3,4),true,(178049/500000)⟩⟩, .regular ⟨.polynomial 71,[44, 7, 38],⟨areaIndex (1,3,4),false,(760101/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(760101/1000000)⟩, ⟨areaIndex (1,3,4),true,(178049/500000)⟩, ⟨areaIndex (0,4,5),true,(327521/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(214137/500000)⟩, ⟨areaIndex (0,2,3),true,(379439/1000000)⟩, ⟨areaIndex (1,7,9),true,(2129/15625)⟩,
   ⟨areaIndex (2,7,8),true,(64347/500000)⟩, ⟨areaIndex (2,4,8),true,(38301/250000)⟩, ⟨areaIndex (1,4,8),true,(65059/500000)⟩,
   ⟨areaIndex (1,4,7),true,(2134/15625)⟩, ⟨areaIndex (3,7,8),true,(63601/500000)⟩, ⟨areaIndex (5,7,9),true,(155501/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 25,[9, 5, 503],⟨areaIndex (1,4,9),true,(45729/125000)⟩⟩, .regular ⟨.polynomial 62,[26, 519, 16],⟨areaIndex (2,3,4),true,(326301/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[9, 20, 19],⟨areaIndex (2,4,5),true,(430037/1000000)⟩⟩, .regular ⟨.polynomial 65,[66, 485, 507],⟨areaIndex (2,5,9),false,(160459/250000)⟩⟩,
   .regular ⟨.polynomial 66,[68, 485, 508],⟨areaIndex (3,4,9),false,(394827/1000000)⟩⟩, .regular ⟨.polynomial 79,[515, 15, 506],⟨areaIndex (3,5,7),true,(156601/500000)⟩⟩,
   .regular ⟨.polynomial 67,[516, 487, 22],⟨areaIndex (3,8,9),false,(276947/500000)⟩⟩, .regular ⟨.polynomial 28,[17, 30, 505],⟨areaIndex (3,8,9),true,(42417/125000)⟩⟩,
   .regular ⟨.polynomial 29,[10],⟨areaIndex (0,2,5),true,(327521/1000000)⟩⟩, .regular ⟨.polynomial 29,[29],⟨areaIndex (0,4,5),false,(377489/500000)⟩⟩,
   .regular ⟨.polynomial 30,[46],⟨areaIndex (3,4,5),false,(54591/200000)⟩⟩, .regular ⟨.polynomial 31,[9],⟨areaIndex (2,4,5),false,(673699/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(673699/1000000)⟩, ⟨areaIndex (3,4,5),false,(54591/200000)⟩, ⟨areaIndex (0,4,5),false,(377489/500000)⟩,
   ⟨areaIndex (0,2,5),true,(327521/1000000)⟩, ⟨areaIndex (3,8,9),true,(42417/125000)⟩, ⟨areaIndex (3,8,9),false,(276947/500000)⟩,
   ⟨areaIndex (3,5,7),true,(156601/500000)⟩, ⟨areaIndex (3,4,9),false,(394827/1000000)⟩, ⟨areaIndex (2,5,9),false,(160459/250000)⟩,
   ⟨areaIndex (2,4,5),true,(430037/1000000)⟩, ⟨areaIndex (2,3,4),true,(326301/1000000)⟩, ⟨areaIndex (1,4,9),true,(45729/125000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 31,[9],⟨areaIndex (2,3,4),false,(569963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[3, 30, 32, 549, 48, 14, 50],⟨areaIndex (1,3,8),true,(101517/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[14, 29, 23, 539, 542, 534, 42],⟨areaIndex (2,7,9),true,(118881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[503, 9, 57, 540, 41, 51],⟨areaIndex (2,3,7),true,(107023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[504, 10, 58, 541, 40, 525],⟨areaIndex (3,7,9),true,(29869/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[4, 32, 535, 1, 63, 3, 25],⟨areaIndex (1,7,8),true,(40583/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[467, 12, 59, 2, 564, 53, 562],⟨areaIndex (0,1,7),true,(173921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[468, 13, 60, 3, 468],⟨areaIndex (2,5,7),false,(19471/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[469, 14, 61, 4, 469],⟨areaIndex (3,5,7),false,(261307/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[470, 15, 62, 5, 9, 10],⟨areaIndex (4,5,7),false,(471657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 523, 32, 532, 26, 13, 69],⟨areaIndex (0,2,8),true,(251199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 524, 33, 533, 59, 64],⟨areaIndex (2,5,8),true,(11171/62500)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(11171/62500)⟩, ⟨areaIndex (0,2,8),true,(251199/1000000)⟩, ⟨areaIndex (4,5,7),false,(471657/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(261307/500000)⟩, ⟨areaIndex (2,5,7),false,(19471/40000)⟩, ⟨areaIndex (0,1,7),true,(173921/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(40583/250000)⟩, ⟨areaIndex (3,7,9),true,(29869/250000)⟩, ⟨areaIndex (2,3,7),true,(107023/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(118881/1000000)⟩, ⟨areaIndex (1,3,8),true,(101517/250000)⟩, ⟨areaIndex (2,3,4),false,(569963/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[505, 35, 7, 18, 28, 15, 563],⟨areaIndex (0,2,7),true,(182129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[506, 41, 17, 535, 28, 46],⟨areaIndex (0,5,8),true,(27549/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[507, 42, 18, 536, 514, 50],⟨areaIndex (1,3,8),false,(327037/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[508, 43, 19, 537, 64, 40],⟨areaIndex (1,5,8),true,(191277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[509, 44, 20, 538, 543, 532],⟨areaIndex (4,5,8),true,(98381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[22, 527, 12, 39, 66, 1, 42],⟨areaIndex (1,5,7),true,(313521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[23, 528, 13, 40, 66, 6, 44],⟨areaIndex (2,5,7),true,(140609/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[24, 529, 14, 41, 70, 26],⟨areaIndex (3,4,7),false,(58723/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[10, 533, 93, 3, 21, 0],⟨areaIndex (3,4,8),false,(57639/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[11, 534, 94, 4, 537, 44],⟨areaIndex (5,8,9),true,(42319/250000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 535],⟨areaIndex (1,3,5),true,(381091/500000)⟩⟩, .regular ⟨.polynomial 33,[41, 536],⟨areaIndex (2,3,5),true,(22767/31250)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(22767/31250)⟩, ⟨areaIndex (1,3,5),true,(381091/500000)⟩, ⟨areaIndex (5,8,9),true,(42319/250000)⟩,
   ⟨areaIndex (3,4,8),false,(57639/250000)⟩, ⟨areaIndex (3,4,7),false,(58723/200000)⟩, ⟨areaIndex (2,5,7),true,(140609/500000)⟩,
   ⟨areaIndex (1,5,7),true,(313521/1000000)⟩, ⟨areaIndex (4,5,8),true,(98381/1000000)⟩, ⟨areaIndex (1,5,8),true,(191277/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(327037/500000)⟩, ⟨areaIndex (0,5,8),true,(27549/200000)⟩, ⟨areaIndex (0,2,7),true,(182129/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 34,[17, 574, 561],⟨areaIndex (0,1,3),true,(359921/1000000)⟩⟩, .regular ⟨.polynomial 72,[12, 575, 21],⟨areaIndex (0,2,3),true,(47769/125000)⟩⟩,
   .regular ⟨.polynomial 68,[50, 12, 548],⟨areaIndex (0,3,5),true,(429869/1000000)⟩⟩, .regular ⟨.polynomial 35,[575, 13, 10],⟨areaIndex (0,4,5),true,(164563/500000)⟩⟩,
   .regular ⟨.polynomial 36,[48, 12, 11],⟨areaIndex (1,4,5),true,(6559/15625)⟩⟩, .regular ⟨.polynomial 37,[25, 559, 56],⟨areaIndex (2,3,4),true,(65309/200000)⟩⟩,
   .regular ⟨.polynomial 39,[560, 27, 545],⟨areaIndex (2,4,9),true,(304881/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 104, 544],⟨areaIndex (4,5,7),true,(309301/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[590, 8, 35, 70, 541],⟨areaIndex (1,2,5),true,(122499/1000000)⟩⟩, .regular ⟨.polynomial 2,[0, 565, 573, 9, 41],⟨areaIndex (1,2,3),true,(123313/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 40, 571, 10, 534],⟨areaIndex (2,3,7),true,(13429/125000)⟩⟩, .regular ⟨.polynomial 4,[1, 556, 12, 567, 496],⟨areaIndex (1,3,9),true,(34501/200000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(34501/200000)⟩, ⟨areaIndex (2,3,7),true,(13429/125000)⟩, ⟨areaIndex (1,2,3),true,(123313/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(122499/1000000)⟩, ⟨areaIndex (4,5,7),true,(309301/1000000)⟩, ⟨areaIndex (2,4,9),true,(304881/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(65309/200000)⟩, ⟨areaIndex (1,4,5),true,(6559/15625)⟩, ⟨areaIndex (0,4,5),true,(164563/500000)⟩,
   ⟨areaIndex (0,3,5),true,(429869/1000000)⟩, ⟨areaIndex (0,2,3),true,(47769/125000)⟩, ⟨areaIndex (0,1,3),true,(359921/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 5,[573, 557, 0, 42, 536],⟨areaIndex (3,7,9),true,(119747/1000000)⟩⟩, .regular ⟨.polynomial 6,[541, 37, 9, 6, 553],⟨areaIndex (0,2,4),false,(709803/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[41, 554, 10, 64, 38],⟨areaIndex (0,5,9),true,(143/320)⟩⟩, .regular ⟨.polynomial 48,[542, 39, 11, 65, 555],⟨areaIndex (0,2,5),false,(748109/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[13, 18, 1, 562, 533],⟨areaIndex (0,5,8),true,(140431/1000000)⟩⟩, .regular ⟨.polynomial 80,[18, 19, 66, 563, 534],⟨areaIndex (1,5,8),true,(1549/8000)⟩⟩,
   .regular ⟨.polynomial 51,[569, 20, 564, 558, 535],⟨areaIndex (4,5,8),true,(12327/125000)⟩⟩, .regular ⟨.polynomial 52,[0, 66, 559, 556, 33],⟨areaIndex (5,8,9),true,(169353/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 12, 574, 50, 36],⟨areaIndex (3,4,7),true,(128101/1000000)⟩⟩, .regular ⟨.polynomial 54,[596, 561, 6, 14, 549],⟨areaIndex (2,5,9),true,(22813/100000)⟩⟩,
   .regular ⟨.polynomial 55,[17, 597, 562, 604, 57, 49, 8],⟨areaIndex (1,5,9),true,(314733/1000000)⟩⟩, .regular ⟨.polynomial 74,[17, 6, 574, 36, 23, 595, 47],⟨areaIndex (0,3,8),true,(40663/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(40663/200000)⟩, ⟨areaIndex (1,5,9),true,(314733/1000000)⟩, ⟨areaIndex (2,5,9),true,(22813/100000)⟩,
   ⟨areaIndex (3,4,7),true,(128101/1000000)⟩, ⟨areaIndex (5,8,9),true,(169353/1000000)⟩, ⟨areaIndex (4,5,8),true,(12327/125000)⟩,
   ⟨areaIndex (1,5,8),true,(1549/8000)⟩, ⟨areaIndex (0,5,8),true,(140431/1000000)⟩, ⟨areaIndex (0,2,5),false,(748109/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(143/320)⟩, ⟨areaIndex (0,2,4),false,(709803/1000000)⟩, ⟨areaIndex (3,7,9),true,(119747/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 75,[561, 12, 558, 25, 4, 585, 33],⟨areaIndex (5,7,9),true,(78489/500000)⟩⟩, .regular ⟨.polynomial 77,[55, 68, 562, 19, 571, 579, 49],⟨areaIndex (3,7,8),true,(129139/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[24, 18, 23, 580, 53, 5, 511],⟨areaIndex (0,4,7),true,(110327/500000)⟩⟩, .regular ⟨.polynomial 57,[17, 19, 28, 581, 18, 6, 512],⟨areaIndex (1,4,7),true,(137503/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[27, 9, 29, 600, 608, 577, 559],⟨areaIndex (1,4,8),true,(13069/100000)⟩⟩, .regular ⟨.polynomial 76,[27, 10, 29, 601, 56, 578, 560],⟨areaIndex (2,4,8),true,(19301/125000)⟩⟩,
   .regular ⟨.polynomial 19,[30, 564, 8, 4, 586, 567, 547],⟨areaIndex (2,7,8),true,(130037/1000000)⟩⟩, .regular ⟨.polynomial 59,[21, 6, 32, 52, 22, 18, 516],⟨areaIndex (1,7,9),true,(68707/500000)⟩⟩,
   .regular ⟨.polynomial 60,[43, 606, 21],⟨areaIndex (0,2,3),true,(382561/1000000)⟩⟩, .regular ⟨.polynomial 22,[9, 16, 579],⟨areaIndex (0,3,5),true,(218373/500000)⟩⟩,
   .regular ⟨.polynomial 61,[606, 17, 15],⟨areaIndex (0,4,5),true,(332047/1000000)⟩⟩, .regular ⟨.polynomial 71,[44, 6, 38],⟨areaIndex (1,3,4),false,(37697/50000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(37697/50000)⟩, ⟨areaIndex (0,4,5),true,(332047/1000000)⟩, ⟨areaIndex (0,3,5),true,(218373/500000)⟩,
   ⟨areaIndex (0,2,3),true,(382561/1000000)⟩, ⟨areaIndex (1,7,9),true,(68707/500000)⟩, ⟨areaIndex (2,7,8),true,(130037/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(19301/125000)⟩, ⟨areaIndex (1,4,8),true,(13069/100000)⟩, ⟨areaIndex (1,4,7),true,(137503/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(110327/500000)⟩, ⟨areaIndex (3,7,8),true,(129139/1000000)⟩, ⟨areaIndex (5,7,9),true,(78489/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 24,[7, 18, 17],⟨areaIndex (1,4,5),true,(422931/1000000)⟩⟩, .regular ⟨.polynomial 25,[9, 5, 576],⟨areaIndex (1,4,9),true,(367917/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[27, 592, 17],⟨areaIndex (2,3,4),true,(328533/1000000)⟩⟩, .regular ⟨.polynomial 65,[63, 557, 579],⟨areaIndex (2,5,9),false,(319731/500000)⟩⟩,
   .regular ⟨.polynomial 66,[65, 557, 580],⟨areaIndex (3,4,9),false,(196531/500000)⟩⟩, .regular ⟨.polynomial 79,[587, 15, 578],⟨areaIndex (3,5,7),true,(315139/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[588, 559, 22],⟨areaIndex (3,8,9),false,(275877/500000)⟩⟩, .regular ⟨.polynomial 28,[17, 30, 577],⟨areaIndex (3,8,9),true,(170943/500000)⟩⟩,
   .regular ⟨.polynomial 29,[9],⟨areaIndex (0,2,5),true,(332047/1000000)⟩⟩, .regular ⟨.polynomial 29,[29],⟨areaIndex (0,4,5),false,(748109/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[46],⟨areaIndex (3,4,5),false,(8483/31250)⟩⟩, .regular ⟨.polynomial 31,[8],⟨areaIndex (2,4,5),false,(671467/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(671467/1000000)⟩, ⟨areaIndex (3,4,5),false,(8483/31250)⟩, ⟨areaIndex (0,4,5),false,(748109/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(332047/1000000)⟩, ⟨areaIndex (3,8,9),true,(170943/500000)⟩, ⟨areaIndex (3,8,9),false,(275877/500000)⟩,
   ⟨areaIndex (3,5,7),true,(315139/1000000)⟩, ⟨areaIndex (3,4,9),false,(196531/500000)⟩, ⟨areaIndex (2,5,9),false,(319731/500000)⟩,
   ⟨areaIndex (2,3,4),true,(328533/1000000)⟩, ⟨areaIndex (1,4,9),true,(367917/1000000)⟩, ⟨areaIndex (1,4,5),true,(422931/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[2, 29, 31, 620, 65, 20, 54],⟨areaIndex (1,7,8),true,(32837/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[13, 28, 21, 610, 613, 605, 42],⟨areaIndex (2,7,9),true,(23827/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[574, 8, 56, 611, 14, 13],⟨areaIndex (1,4,7),false,(8069/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[575, 9, 57, 612, 41, 51],⟨areaIndex (2,3,7),true,(107673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[576, 10, 58, 613, 40, 597],⟨areaIndex (3,7,9),true,(24017/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[538, 11, 58, 1, 635, 52, 633],⟨areaIndex (0,1,7),true,(175759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[539, 12, 59, 2, 539],⟨areaIndex (2,5,7),false,(121047/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[540, 13, 60, 3, 540],⟨areaIndex (3,5,7),false,(518109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[541, 14, 61, 4, 8, 9],⟨areaIndex (4,5,7),false,(467731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 594, 31, 603, 24, 12, 68],⟨areaIndex (0,2,8),true,(255473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 595, 32, 604, 58, 63],⟨areaIndex (2,5,8),true,(181251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[576, 34, 6, 17, 26, 14, 634],⟨areaIndex (0,2,7),true,(92047/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(92047/500000)⟩, ⟨areaIndex (2,5,8),true,(181251/1000000)⟩, ⟨areaIndex (0,2,8),true,(255473/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(467731/1000000)⟩, ⟨areaIndex (3,5,7),false,(518109/1000000)⟩, ⟨areaIndex (2,5,7),false,(121047/250000)⟩,
   ⟨areaIndex (0,1,7),true,(175759/1000000)⟩, ⟨areaIndex (3,7,9),true,(24017/200000)⟩, ⟨areaIndex (2,3,7),true,(107673/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(8069/20000)⟩, ⟨areaIndex (2,7,9),true,(23827/200000)⟩, ⟨areaIndex (1,7,8),true,(32837/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[577, 40, 16, 606, 26, 45],⟨areaIndex (0,5,8),true,(70951/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[578, 41, 17, 607, 585, 49],⟨areaIndex (1,3,8),false,(325687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[579, 42, 18, 608, 63, 39],⟨areaIndex (1,5,8),true,(38901/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[580, 43, 19, 609, 614, 603],⟨areaIndex (4,5,8),true,(789/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[21, 598, 11, 38, 65, 1, 41],⟨areaIndex (1,5,7),true,(39791/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[22, 599, 12, 39, 65, 6, 43],⟨areaIndex (2,5,7),true,(284471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[23, 600, 13, 40, 69, 25],⟨areaIndex (3,4,7),false,(145721/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[10, 604, 164, 3, 20, 0],⟨areaIndex (3,4,8),false,(28557/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[11, 605, 165, 4, 608, 43],⟨areaIndex (5,8,9),true,(171089/1000000)⟩⟩, .regular ⟨.polynomial 32,[20, 606],⟨areaIndex (1,3,5),true,(152807/200000)⟩⟩,
   .regular ⟨.polynomial 33,[39, 607],⟨areaIndex (2,3,5),true,(729887/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 645, 632],⟨areaIndex (0,1,3),true,(361759/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(361759/1000000)⟩, ⟨areaIndex (2,3,5),true,(729887/1000000)⟩, ⟨areaIndex (1,3,5),true,(152807/200000)⟩,
   ⟨areaIndex (5,8,9),true,(171089/1000000)⟩, ⟨areaIndex (3,4,8),false,(28557/125000)⟩, ⟨areaIndex (3,4,7),false,(145721/500000)⟩,
   ⟨areaIndex (2,5,7),true,(284471/1000000)⟩, ⟨areaIndex (1,5,7),true,(39791/125000)⟩, ⟨areaIndex (4,5,8),true,(789/8000)⟩,
   ⟨areaIndex (1,5,8),true,(38901/200000)⟩, ⟨areaIndex (1,3,8),false,(325687/500000)⟩, ⟨areaIndex (0,5,8),true,(70951/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 72,[12, 646, 20],⟨areaIndex (0,2,3),true,(384767/1000000)⟩⟩, .regular ⟨.polynomial 68,[49, 12, 619],⟨areaIndex (0,3,5),true,(438217/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[646, 13, 10],⟨areaIndex (0,4,5),true,(333527/1000000)⟩⟩, .regular ⟨.polynomial 36,[46, 12, 11],⟨areaIndex (1,4,5),true,(21191/50000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 630, 55],⟨areaIndex (2,3,4),true,(164387/500000)⟩⟩, .regular ⟨.polynomial 39,[631, 27, 616],⟨areaIndex (2,4,9),true,(61027/200000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 175, 615],⟨areaIndex (4,5,7),true,(61909/200000)⟩⟩, .regular ⟨.polynomial 43,[661, 8, 34, 69, 612],⟨areaIndex (1,2,5),true,(123589/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 636, 644, 9, 40],⟨areaIndex (1,2,3),true,(993/8000)⟩⟩, .regular ⟨.polynomial 45,[0, 39, 642, 10, 605],⟨areaIndex (2,3,7),true,(54029/500000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 627, 12, 638, 567],⟨areaIndex (1,3,9),true,(43329/250000)⟩⟩, .regular ⟨.polynomial 5,[644, 628, 0, 41, 607],⟨areaIndex (3,7,9),true,(120343/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(120343/1000000)⟩, ⟨areaIndex (1,3,9),true,(43329/250000)⟩, ⟨areaIndex (2,3,7),true,(54029/500000)⟩,
   ⟨areaIndex (1,2,3),true,(993/8000)⟩, ⟨areaIndex (1,2,5),true,(123589/1000000)⟩, ⟨areaIndex (4,5,7),true,(61909/200000)⟩,
   ⟨areaIndex (2,4,9),true,(61027/200000)⟩, ⟨areaIndex (2,3,4),true,(164387/500000)⟩, ⟨areaIndex (1,4,5),true,(21191/50000)⟩,
   ⟨areaIndex (0,4,5),true,(333527/1000000)⟩, ⟨areaIndex (0,3,5),true,(438217/1000000)⟩, ⟨areaIndex (0,2,3),true,(384767/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 6,[612, 36, 9, 6, 624],⟨areaIndex (0,2,4),false,(704917/1000000)⟩⟩, .regular ⟨.polynomial 48,[40, 625, 10, 63, 37],⟨areaIndex (0,5,9),true,(91301/200000)⟩⟩,
   .regular ⟨.polynomial 48,[613, 38, 11, 64, 626],⟨areaIndex (0,2,5),false,(29677/40000)⟩⟩, .regular ⟨.polynomial 73,[13, 18, 1, 633, 604],⟨areaIndex (0,5,8),true,(72121/500000)⟩⟩,
   .regular ⟨.polynomial 51,[639, 19, 634, 628, 605],⟨areaIndex (4,5,8),true,(98823/1000000)⟩⟩, .regular ⟨.polynomial 52,[0, 64, 629, 626, 32],⟨areaIndex (5,8,9),true,(42789/250000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 11, 644, 48, 35],⟨areaIndex (3,4,7),true,(32403/250000)⟩⟩, .regular ⟨.polynomial 54,[666, 631, 5, 13, 619],⟨areaIndex (2,5,9),true,(231597/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[16, 667, 632, 674, 54, 47, 7],⟨areaIndex (1,5,9),true,(320779/1000000)⟩⟩, .regular ⟨.polynomial 74,[16, 5, 644, 35, 22, 665, 45],⟨areaIndex (0,3,8),true,(207101/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[631, 11, 628, 24, 4, 655, 32],⟨areaIndex (5,7,9),true,(158267/1000000)⟩⟩, .regular ⟨.polynomial 77,[53, 65, 632, 18, 641, 649, 47],⟨areaIndex (3,7,8),true,(26177/200000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(26177/200000)⟩, ⟨areaIndex (5,7,9),true,(158267/1000000)⟩, ⟨areaIndex (0,3,8),true,(207101/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(320779/1000000)⟩, ⟨areaIndex (2,5,9),true,(231597/1000000)⟩, ⟨areaIndex (3,4,7),true,(32403/250000)⟩,
   ⟨areaIndex (5,8,9),true,(42789/250000)⟩, ⟨areaIndex (4,5,8),true,(98823/1000000)⟩, ⟨areaIndex (0,5,8),true,(72121/500000)⟩,
   ⟨areaIndex (0,2,5),false,(29677/40000)⟩, ⟨areaIndex (0,5,9),true,(91301/200000)⟩, ⟨areaIndex (0,2,4),false,(704917/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 82,[678, 635, 660, 69, 674, 650, 45],⟨areaIndex (0,2,9),true,(46869/500000)⟩⟩, .regular ⟨.polynomial 57,[16, 18, 27, 651, 17, 6, 582],⟨areaIndex (1,4,7),true,(138363/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[26, 9, 28, 670, 678, 647, 629],⟨areaIndex (1,4,8),true,(131177/1000000)⟩⟩, .regular ⟨.polynomial 76,[26, 10, 28, 671, 54, 648, 630],⟨areaIndex (2,4,8),true,(155411/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[29, 634, 8, 4, 656, 637, 617],⟨areaIndex (2,7,8),true,(131237/1000000)⟩⟩, .regular ⟨.polynomial 60,[41, 675, 19],⟨areaIndex (0,2,3),true,(6018/15625)⟩⟩,
   .regular ⟨.polynomial 22,[8, 14, 648],⟨areaIndex (0,3,5),true,(444343/1000000)⟩⟩, .regular ⟨.polynomial 61,[675, 15, 14],⟨areaIndex (0,4,5),true,(67213/200000)⟩⟩,
   .regular ⟨.polynomial 71,[42, 5, 36],⟨areaIndex (1,3,4),false,(748653/1000000)⟩⟩, .regular ⟨.polynomial 62,[23, 659, 14],⟨areaIndex (2,3,4),true,(33067/100000)⟩⟩,
   .regular ⟨.polynomial 65,[58, 624, 646],⟨areaIndex (2,5,9),false,(63723/100000)⟩⟩, .regular ⟨.polynomial 66,[60, 624, 647],⟨areaIndex (3,4,9),false,(391563/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(391563/1000000)⟩, ⟨areaIndex (2,5,9),false,(63723/100000)⟩, ⟨areaIndex (2,3,4),true,(33067/100000)⟩,
   ⟨areaIndex (1,3,4),false,(748653/1000000)⟩, ⟨areaIndex (0,4,5),true,(67213/200000)⟩, ⟨areaIndex (0,3,5),true,(444343/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(6018/15625)⟩, ⟨areaIndex (2,7,8),true,(131237/1000000)⟩, ⟨areaIndex (2,4,8),true,(155411/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(131177/1000000)⟩, ⟨areaIndex (1,4,7),true,(138363/1000000)⟩, ⟨areaIndex (0,2,9),true,(46869/500000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 79,[654, 12, 645],⟨areaIndex (3,5,7),true,(63377/200000)⟩⟩, .regular ⟨.polynomial 67,[655, 626, 19],⟨areaIndex (3,8,9),false,(549951/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 26, 644],⟨areaIndex (3,8,9),true,(86057/250000)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (0,2,5),true,(67213/200000)⟩⟩,
   .regular ⟨.polynomial 29,[25],⟨areaIndex (0,4,5),false,(29677/40000)⟩⟩, .regular ⟨.polynomial 30,[42],⟨areaIndex (3,4,5),false,(270113/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (2,4,5),false,(66933/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[2, 26, 27, 687, 61, 17, 50],⟨areaIndex (1,7,8),true,(82951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[11, 25, 18, 677, 680, 672, 38],⟨areaIndex (2,7,9),true,(14919/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[641, 8, 52, 678, 36, 46],⟨areaIndex (2,3,7),true,(108277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[642, 9, 53, 679, 35, 663],⟨areaIndex (3,7,9),true,(120649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[604, 10, 53, 1, 701, 47, 699],⟨areaIndex (0,1,7),true,(177293/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(177293/1000000)⟩, ⟨areaIndex (3,7,9),true,(120649/1000000)⟩, ⟨areaIndex (2,3,7),true,(108277/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(14919/125000)⟩, ⟨areaIndex (1,7,8),true,(82951/500000)⟩, ⟨areaIndex (2,4,5),false,(66933/100000)⟩,
   ⟨areaIndex (3,4,5),false,(270113/1000000)⟩, ⟨areaIndex (0,4,5),false,(29677/40000)⟩, ⟨areaIndex (0,2,5),true,(67213/200000)⟩,
   ⟨areaIndex (3,8,9),true,(86057/250000)⟩, ⟨areaIndex (3,8,9),false,(549951/1000000)⟩, ⟨areaIndex (3,5,7),true,(63377/200000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[605, 11, 54, 2, 605],⟨areaIndex (2,5,7),false,(240919/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[606, 12, 55, 3, 606],⟨areaIndex (3,5,7),false,(128563/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[607, 13, 56, 4, 7, 8],⟨areaIndex (4,5,7),false,(58027/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 660, 27, 669, 21, 11, 63],⟨areaIndex (0,2,8),true,(259133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 661, 28, 670, 53, 58],⟨areaIndex (2,5,8),true,(183441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[642, 35, 14, 671, 22, 39],⟨areaIndex (0,5,8),true,(72783/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[643, 36, 15, 672, 650, 43],⟨areaIndex (1,3,8),false,(10142/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[644, 37, 16, 673, 57, 34],⟨areaIndex (1,5,8),true,(197273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[645, 38, 17, 674, 22, 13, 50],⟨areaIndex (2,4,8),false,(173887/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[646, 39, 18, 675, 680, 669],⟨areaIndex (4,5,8),true,(98831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,5, true⟩,[20, 664, 11, 34, 60, 2, 37],⟨areaIndex (1,5,7),true,(322509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[21, 665, 12, 35, 60, 6, 39],⟨areaIndex (2,5,7),true,(287309/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(287309/1000000)⟩, ⟨areaIndex (1,5,7),true,(322509/1000000)⟩, ⟨areaIndex (4,5,8),true,(98831/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(173887/500000)⟩, ⟨areaIndex (1,5,8),true,(197273/1000000)⟩, ⟨areaIndex (1,3,8),false,(10142/15625)⟩,
   ⟨areaIndex (0,5,8),true,(72783/500000)⟩, ⟨areaIndex (2,5,8),true,(183441/1000000)⟩, ⟨areaIndex (0,2,8),true,(259133/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(58027/125000)⟩, ⟨areaIndex (3,5,7),false,(128563/250000)⟩, ⟨areaIndex (2,5,7),false,(240919/500000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,3,4, true⟩,[22, 666, 13, 36, 64, 24],⟨areaIndex (3,4,7),false,(57913/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[10, 670, 230, 3, 19, 0],⟨areaIndex (3,4,8),false,(113307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[11, 671, 231, 4, 674, 39],⟨areaIndex (5,8,9),true,(172729/1000000)⟩⟩, .regular ⟨.polynomial 32,[19, 672],⟨areaIndex (1,3,5),true,(95719/125000)⟩⟩,
   .regular ⟨.polynomial 33,[35, 673],⟨areaIndex (2,3,5),true,(731087/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 711, 698],⟨areaIndex (0,1,3),true,(363293/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[44, 12, 684],⟨areaIndex (0,3,5),true,(445667/1000000)⟩⟩, .regular ⟨.polynomial 35,[711, 13, 9],⟨areaIndex (0,4,5),true,(337397/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[22, 694, 49],⟨areaIndex (2,3,4),true,(330889/1000000)⟩⟩, .regular ⟨.polynomial 39,[695, 24, 680],⟨areaIndex (2,4,9),true,(38169/125000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 239, 679],⟨areaIndex (4,5,7),true,(309751/1000000)⟩⟩, .regular ⟨.polynomial 43,[725, 6, 31, 62, 676],⟨areaIndex (1,2,5),true,(124589/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(124589/1000000)⟩, ⟨areaIndex (4,5,7),true,(309751/1000000)⟩, ⟨areaIndex (2,4,9),true,(38169/125000)⟩,
   ⟨areaIndex (2,3,4),true,(330889/1000000)⟩, ⟨areaIndex (0,4,5),true,(337397/1000000)⟩, ⟨areaIndex (0,3,5),true,(445667/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(363293/1000000)⟩, ⟨areaIndex (2,3,5),true,(731087/1000000)⟩, ⟨areaIndex (1,3,5),true,(95719/125000)⟩,
   ⟨areaIndex (5,8,9),true,(172729/1000000)⟩, ⟨areaIndex (3,4,8),false,(113307/500000)⟩, ⟨areaIndex (3,4,7),false,(57913/200000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 2,[0, 700, 708, 7, 37],⟨areaIndex (1,2,3),true,(1561/12500)⟩⟩, .regular ⟨.polynomial 45,[0, 36, 706, 8, 669],⟨areaIndex (2,3,7),true,(108631/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 691, 10, 702, 631],⟨areaIndex (1,3,9),true,(17407/100000)⟩⟩, .regular ⟨.polynomial 5,[708, 692, 0, 38, 671],⟨areaIndex (3,7,9),true,(12089/100000)⟩⟩,
   .regular ⟨.polynomial 6,[676, 33, 8, 6, 688],⟨areaIndex (0,2,4),false,(1751/2500)⟩⟩, .regular ⟨.polynomial 48,[37, 689, 9, 57, 34],⟨areaIndex (0,5,9),true,(93039/200000)⟩⟩,
   .regular ⟨.polynomial 73,[11, 15, 0, 696, 667],⟨areaIndex (0,5,8),true,(73849/500000)⟩⟩, .regular ⟨.polynomial 51,[702, 16, 697, 691, 668],⟨areaIndex (4,5,8),true,(99011/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 57, 692, 689, 29],⟨areaIndex (5,8,9),true,(17279/100000)⟩⟩, .regular ⟨.polynomial 53,[7, 10, 707, 44, 32],⟨areaIndex (3,4,7),true,(32749/250000)⟩⟩,
   .regular ⟨.polynomial 54,[57, 694, 4, 12, 682],⟨areaIndex (2,5,9),true,(117653/500000)⟩⟩, .regular ⟨.polynomial 74,[14, 4, 706, 31, 18, 727, 40],⟨areaIndex (0,3,8),true,(210601/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(210601/1000000)⟩, ⟨areaIndex (2,5,9),true,(117653/500000)⟩, ⟨areaIndex (3,4,7),true,(32749/250000)⟩,
   ⟨areaIndex (5,8,9),true,(17279/100000)⟩, ⟨areaIndex (4,5,8),true,(99011/1000000)⟩, ⟨areaIndex (0,5,8),true,(73849/500000)⟩,
   ⟨areaIndex (0,5,9),true,(93039/200000)⟩, ⟨areaIndex (0,2,4),false,(1751/2500)⟩, ⟨areaIndex (3,7,9),true,(12089/100000)⟩,
   ⟨areaIndex (1,3,9),true,(17407/100000)⟩, ⟨areaIndex (2,3,7),true,(108631/1000000)⟩, ⟨areaIndex (1,2,3),true,(1561/12500)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 83,[13, 32, 24, 728, 710, 5, 41],⟨areaIndex (0,7,8),true,(90181/500000)⟩⟩, .regular ⟨.polynomial 84,[697, 33, 2, 729, 15, 6, 42],⟨areaIndex (0,8,9),true,(368759/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[695, 11, 692, 22, 5, 719, 31],⟨areaIndex (5,7,9),true,(39853/250000)⟩⟩, .regular ⟨.polynomial 77,[50, 59, 696, 18, 705, 713, 44],⟨areaIndex (3,7,8),true,(66237/500000)⟩⟩,
   .regular ⟨.polynomial 57,[15, 17, 24, 714, 16, 6, 645],⟨areaIndex (1,4,7),true,(139159/1000000)⟩⟩, .regular ⟨.polynomial 18,[23, 9, 25, 733, 741, 710, 692],⟨areaIndex (1,4,8),true,(16451/125000)⟩⟩,
   .regular ⟨.polynomial 78,[739, 696, 734, 45, 38, 701, 33],⟨areaIndex (0,7,9),true,(190637/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 12, 709],⟨areaIndex (0,3,5),true,(451299/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[738, 1, 16],⟨areaIndex (0,3,9),true,(404527/1000000)⟩⟩, .regular ⟨.polynomial 61,[737, 14, 13],⟨areaIndex (0,4,5),true,(339709/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[727, 5, 12],⟨areaIndex (1,3,4),true,(72631/200000)⟩⟩, .regular ⟨.polynomial 71,[40, 5, 33],⟨areaIndex (1,3,4),false,(372047/500000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(372047/500000)⟩, ⟨areaIndex (1,3,4),true,(72631/200000)⟩, ⟨areaIndex (0,4,5),true,(339709/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(404527/1000000)⟩, ⟨areaIndex (0,3,5),true,(451299/1000000)⟩, ⟨areaIndex (0,7,9),true,(190637/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(16451/125000)⟩, ⟨areaIndex (1,4,7),true,(139159/1000000)⟩, ⟨areaIndex (3,7,8),true,(66237/500000)⟩,
   ⟨areaIndex (5,7,9),true,(39853/250000)⟩, ⟨areaIndex (0,8,9),true,(368759/1000000)⟩, ⟨areaIndex (0,7,8),true,(90181/500000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 62,[22, 722, 14],⟨areaIndex (2,3,4),true,(332627/1000000)⟩⟩, .regular ⟨.polynomial 79,[715, 9, 706],⟨areaIndex (3,5,7),true,(159237/500000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 22, 704],⟨areaIndex (3,8,9),true,(86591/250000)⟩⟩, .regular ⟨.polynomial 86,[19, 268, 708],⟨areaIndex (4,5,7),true,(309931/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[27],⟨areaIndex (1,2,5),true,(1561/12500)⟩⟩, .regular ⟨.polynomial 29,[7],⟨areaIndex (0,2,5),true,(339709/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[37],⟨areaIndex (3,4,5),false,(268913/1000000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (2,4,5),false,(667373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[8, 22, 15, 737, 740, 732, 34],⟨areaIndex (2,7,9),true,(5977/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,5, false⟩,[701, 7, 46, 738, 701],⟨areaIndex (1,5,7),false,(578697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[702, 8, 47, 739, 33, 41],⟨areaIndex (2,3,7),true,(108831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[703, 9, 48, 740, 32, 724],⟨areaIndex (3,7,9),true,(121169/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(121169/1000000)⟩, ⟨areaIndex (2,3,7),true,(108831/1000000)⟩, ⟨areaIndex (1,5,7),false,(578697/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(5977/50000)⟩, ⟨areaIndex (2,4,5),false,(667373/1000000)⟩, ⟨areaIndex (3,4,5),false,(268913/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(339709/1000000)⟩, ⟨areaIndex (1,2,5),true,(1561/12500)⟩, ⟨areaIndex (4,5,7),true,(309931/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(86591/250000)⟩, ⟨areaIndex (3,5,7),true,(159237/500000)⟩, ⟨areaIndex (2,3,4),true,(332627/1000000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[665, 10, 48, 1, 4, 5],⟨areaIndex (4,5,7),false,(115269/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[698, 22, 1, 11, 36, 8, 745],⟨areaIndex (1,2,7),true,(103987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[699, 29, 11, 728, 18, 32],⟨areaIndex (0,5,8),true,(148927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[700, 30, 12, 729, 734, 723],⟨areaIndex (4,5,8),true,(49509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,5,9, false⟩,[3, 721, 281, 0, 724, 25],⟨areaIndex (5,8,9),true,(34843/200000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(34843/200000)⟩, ⟨areaIndex (4,5,8),true,(49509/500000)⟩, ⟨areaIndex (0,5,8),true,(148927/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(103987/1000000)⟩, ⟨areaIndex (4,5,7),false,(115269/250000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,4),false,(1751/2500)⟩, ⟨areaIndex (0,2,5),true,(339709/1000000)⟩, ⟨areaIndex (0,3,9),true,(404527/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(339709/1000000)⟩, ⟨areaIndex (0,5,8),true,(148927/1000000)⟩, ⟨areaIndex (0,5,9),true,(93039/200000)⟩,
   ⟨areaIndex (0,7,8),true,(90181/500000)⟩, ⟨areaIndex (0,7,9),true,(190637/1000000)⟩, ⟨areaIndex (0,8,9),true,(368759/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(103987/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(72631/200000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),false,(578697/1000000)⟩, ⟨areaIndex (2,3,4),true,(332627/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(667373/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(38169/125000)⟩, ⟨areaIndex (2,7,9),true,(5977/50000)⟩, ⟨areaIndex (3,5,7),true,(159237/500000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,7,9),true,(121169/1000000)⟩, ⟨areaIndex (3,8,9),true,(86591/250000)⟩,
   ⟨areaIndex (4,5,7),true,(309931/1000000)⟩, ⟨areaIndex (4,5,8),true,(49509/500000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (5,7,9),true,(39853/250000)⟩, ⟨areaIndex (5,8,9),true,(34843/200000)⟩]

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
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hsub : exported.all (state58.contains) = true := by decide +kernel
  intro e he
  exact hb59 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpppmppStage0
