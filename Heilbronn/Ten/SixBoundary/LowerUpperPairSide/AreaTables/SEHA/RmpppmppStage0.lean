module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(156907/250000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(881577/1000000)), ((98447/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((84331/200000),(907/1000)), ((70069/500000),(788019/1000000)), ((21133/200000),(64067/100000)), ((10339/31250),(872607/1000000)), ((71/100),(1)), ((119863/1000000),(590741/1000000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false, Bracket.fact (5,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(125181529553/200000000000)⟩, ⟨areaIndex (2,5,9),false,(211938913/250000000)⟩, ⟨areaIndex (2,4,9),false,(165123279491/250000000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(169472157/250000000)⟩,
   ⟨areaIndex (1,5,9),false,(191348673999/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(153476509/250000000)⟩,
   ⟨areaIndex (0,1,9),false,(124745845707/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(32433366491/250000000000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(79249/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(21092371843/62500000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) true false
      [((1),[10, 13]), ((-1),[5, 10]), ((-1),[11, 12]), ((1),[5, 12])] (125181529553/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (211938913/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (165123279491/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (191348673999/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (153476509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (124745845707/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (32433366491/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (21092371843/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,5,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,4,5,8,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,2,4,5,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 3 2 5 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 4 2 5 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 8 1 2 5 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 8 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 4 5 7 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 0 1 3 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 5 0 3 8 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 7 0 1 3 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 8 0 1 5 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 3 4 2 5 8 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 3 7 2 5 8 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 4 8 0 1 3 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 5 9 0 2 4 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 9 1 2 4 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 8 0 1 5 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 7 8 0 2 5 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 7 9 1 3 5 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 7 9 2 3 5 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,1,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,2,3,7)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,3,4,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,5,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,4,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,4,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,5,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,5,8,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (5,7,8,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[(3,8,9),(5,8,9)]), ((-1023/1000),[(3,8,9)]), ((1023/1000),[(3,5,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 3) (c := 4) (d := 5) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms46 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(7,8,9)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (0,1,3) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (0,2,3) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (0,3,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,3,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (0,4,5) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (0,5,9) 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (1,3,8) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,3,4) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (2,4,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (3,8,9) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (4,8,9) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (5,8,9) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨2,0,3,5,8⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨9,1,5,7,8⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 0 3 1 2 5 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 0 3 1 5 8 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 0 3 1 7 8 9

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 0 3 2 7 8 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 2 5 0 3 4 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 2 5 0 4 8 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 2 5 3 7 8 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 3 4 2 5 7 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 3 7 0 4 8 9

def clause79 : Clause := [(relation79.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hbox hs,
   clause44_holds S hbox hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 35, 29],⟨areaIndex (3,5,8),false,(148351/250000)⟩⟩, .regular ⟨.polynomial 1,[2, 30, 18],⟨areaIndex (2,8,9),false,(118939/250000)⟩⟩,
   .regular ⟨.polynomial 2,[62, 49, 60, 56, 17],⟨areaIndex (0,2,5),true,(3667/31250)⟩⟩, .regular ⟨.polynomial 3,[53, 50, 52, 51, 14],⟨areaIndex (0,8,9),true,(116623/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 43, 62, 47, 12],⟨areaIndex (0,1,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 5,[65, 36, 60, 48, 19],⟨areaIndex (1,2,4),true,(93389/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 34, 3, 49, 20],⟨areaIndex (1,2,5),true,(122909/1000000)⟩⟩, .regular ⟨.polynomial 7,[44, 32, 41, 34, 12],⟨areaIndex (3,5,9),true,(107969/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 27, 58, 39, 18],⟨areaIndex (2,4,8),true,(136459/1000000)⟩⟩, .regular ⟨.polynomial 9,[67, 37, 56, 2, 15],⟨areaIndex (0,2,5),true,(31323/200000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 27, 57, 39, 11],⟨areaIndex (0,5,8),true,(5107/40000)⟩⟩, .regular ⟨.polynomial 11,[4, 28, 50, 40, 12],⟨areaIndex (1,5,8),true,(58291/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(58291/500000)⟩, ⟨areaIndex (0,5,8),true,(5107/40000)⟩, ⟨areaIndex (0,2,5),true,(31323/200000)⟩,
   ⟨areaIndex (2,4,8),true,(136459/1000000)⟩, ⟨areaIndex (3,5,9),true,(107969/1000000)⟩, ⟨areaIndex (1,2,5),true,(122909/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(93389/1000000)⟩, ⟨areaIndex (0,1,9),true,(23583/250000)⟩, ⟨areaIndex (0,8,9),true,(116623/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(3667/31250)⟩, ⟨areaIndex (2,8,9),false,(118939/250000)⟩, ⟨areaIndex (3,5,8),false,(148351/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 29, 41, 4, 13],⟨areaIndex (3,5,8),true,(120121/500000)⟩⟩, .regular ⟨.polynomial 13,[4, 30, 42, 32, 11],⟨areaIndex (4,5,8),true,(67281/500000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 42, 61, 57, 20],⟨areaIndex (0,2,9),true,(67943/500000)⟩⟩, .regular ⟨.polynomial 15,[62, 31, 11, 33, 15],⟨areaIndex (0,7,9),true,(24089/200000)⟩⟩,
   .regular ⟨.polynomial 16,[45, 67, 33, 72, 44, 68, 14],⟨areaIndex (0,3,5),true,(70763/200000)⟩⟩, .regular ⟨.polynomial 17,[46, 66, 34, 72, 45, 67, 28],⟨areaIndex (2,8,9),true,(237973/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[47, 67, 35, 73, 46, 68, 16],⟨areaIndex (0,4,5),true,(388109/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 15, 47, 76, 62, 8, 25],⟨areaIndex (0,2,8),true,(23713/250000)⟩⟩,
   .regular ⟨.polynomial 19,[58, 9, 47, 0, 57, 70, 23],⟨areaIndex (0,3,8),true,(15453/125000)⟩⟩, .regular ⟨.polynomial 20,[37, 54, 38, 53, 39, 12, 23],⟨areaIndex (5,7,8),true,(25783/250000)⟩⟩,
   .regular ⟨.polynomial 21,[81, 52, 63, 12, 75, 15, 26],⟨areaIndex (0,1,7),true,(107557/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 51, 45, 13, 74, 52, 27],⟨areaIndex (0,8,9),true,(161007/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(161007/1000000)⟩, ⟨areaIndex (0,1,7),true,(107557/1000000)⟩, ⟨areaIndex (5,7,8),true,(25783/250000)⟩,
   ⟨areaIndex (0,3,8),true,(15453/125000)⟩, ⟨areaIndex (0,2,8),true,(23713/250000)⟩, ⟨areaIndex (0,4,5),true,(388109/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(237973/1000000)⟩, ⟨areaIndex (0,3,5),true,(70763/200000)⟩, ⟨areaIndex (0,7,9),true,(24089/200000)⟩,
   ⟨areaIndex (0,2,9),true,(67943/500000)⟩, ⟨areaIndex (4,5,8),true,(67281/500000)⟩, ⟨areaIndex (3,5,8),true,(120121/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[83, 54, 7, 69, 82, 60, 31],⟨areaIndex (0,2,7),true,(6029/50000)⟩⟩, .regular ⟨.polynomial 24,[83, 7, 72, 69, 20, 54, 31],⟨areaIndex (0,2,8),true,(99761/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[55, 51, 43, 64, 8, 53, 27],⟨areaIndex (3,4,8),true,(2002/15625)⟩⟩, .regular ⟨.polynomial 26,[56, 50, 44, 63, 55, 51, 25],⟨areaIndex (3,5,7),true,(208379/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[87, 14, 70, 78, 86, 1, 41],⟨areaIndex (1,4,8),true,(64763/500000)⟩⟩, .regular ⟨.polynomial 28,[84, 46, 79, 57, 3, 50, 38],⟨areaIndex (2,4,8),true,(39003/200000)⟩⟩,
   .regular ⟨.polynomial 29,[24, 48, 62, 69, 75, 51, 31],⟨areaIndex (1,4,7),true,(100609/1000000)⟩⟩, .regular ⟨.polynomial 30,[89, 47, 70, 77, 26, 9, 40],⟨areaIndex (1,7,8),true,(23553/250000)⟩⟩,
   .regular ⟨.polynomial 31,[22, 48, 60, 78, 17, 10, 41],⟨areaIndex (2,7,8),true,(105803/1000000)⟩⟩, .regular ⟨.polynomial 32,[75, 49, 21, 56, 73, 51, 32],⟨areaIndex (1,7,9),true,(85381/500000)⟩⟩,
   .regular ⟨.polynomial 33,[71, 50, 63, 57, 69, 52, 33],⟨areaIndex (2,7,9),true,(83533/500000)⟩⟩, .regular ⟨.polynomial 34,[12, 88, 76],⟨areaIndex (0,1,3),true,(293557/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(293557/1000000)⟩, ⟨areaIndex (2,7,9),true,(83533/500000)⟩, ⟨areaIndex (1,7,9),true,(85381/500000)⟩,
   ⟨areaIndex (2,7,8),true,(105803/1000000)⟩, ⟨areaIndex (1,7,8),true,(23553/250000)⟩, ⟨areaIndex (1,4,7),true,(100609/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(39003/200000)⟩, ⟨areaIndex (1,4,8),true,(64763/500000)⟩, ⟨areaIndex (3,5,7),true,(208379/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(2002/15625)⟩, ⟨areaIndex (0,2,8),true,(99761/1000000)⟩, ⟨areaIndex (0,2,7),true,(6029/50000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[11, 89, 72],⟨areaIndex (0,2,3),true,(15329/50000)⟩⟩, .regular ⟨.polynomial 36,[78, 6, 63],⟨areaIndex (1,3,4),true,(286609/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[26, 6, 16],⟨areaIndex (1,5,7),true,(156963/500000)⟩⟩, .regular ⟨.polynomial 38,[9, 68, 25],⟨areaIndex (2,4,5),true,(422577/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[72, 5, 60],⟨areaIndex (2,4,9),true,(176533/500000)⟩⟩, .regular ⟨.polynomial 40,[70, 8, 19],⟨areaIndex (2,5,7),true,(60387/200000)⟩⟩,
   .regular ⟨.polynomial 41,[71, 43, 24],⟨areaIndex (5,8,9),false,(516783/1000000)⟩⟩, .regular ⟨.polynomial 42,[21, 61, 59],⟨areaIndex (5,8,9),true,(72283/250000)⟩⟩,
   .regular ⟨.polynomial 43,[4],⟨areaIndex (2,4,9),false,(577423/1000000)⟩⟩, .regular ⟨.polynomial 43,[4],⟨areaIndex (2,4,5),false,(323467/500000)⟩⟩,
   .regular ⟨.polynomial 44,[74],⟨areaIndex (4,5,9),false,(153/500)⟩⟩, .support 45 ⟨areaIndex (3,8,9), areaIndex (5,8,9), areaIndex (3,5,9), (1023/1000)⟩ [69, 4] ⟨areaIndex (3,5,9),true,(138059/1000000)⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(138059/1000000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(323467/500000)⟩,
   ⟨areaIndex (2,4,9),false,(577423/1000000)⟩, ⟨areaIndex (5,8,9),true,(72283/250000)⟩, ⟨areaIndex (5,8,9),false,(516783/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(60387/200000)⟩, ⟨areaIndex (2,4,9),true,(176533/500000)⟩, ⟨areaIndex (2,4,5),true,(422577/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(156963/500000)⟩, ⟨areaIndex (1,3,4),true,(286609/1000000)⟩, ⟨areaIndex (0,2,3),true,(15329/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[29],⟨areaIndex (0,2,5),true,(388109/1000000)⟩⟩, .regular ⟨.polynomial 47,[76],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 48,[10],⟨areaIndex (2,3,4),false,(577423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[63, 74, 35, 104, 101, 24, 70],⟨areaIndex (4,7,8),true,(120351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[63, 38, 41, 102, 16, 14, 94],⟨areaIndex (1,3,8),true,(336643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[64, 39, 42, 103, 16, 91, 90],⟨areaIndex (2,3,8),true,(83381/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[65, 40, 43, 104, 107, 80, 26],⟨areaIndex (3,7,8),true,(106829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[64, 11, 31, 44, 115, 48, 98],⟨areaIndex (1,2,8),true,(98471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[63, 43, 44, 3, 99, 90, 84],⟨areaIndex (2,8,9),true,(29733/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[63, 75, 23, 18, 19, 84, 82],⟨areaIndex (3,4,7),true,(111819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[7, 0, 90, 94, 2, 5, 29],⟨areaIndex (1,7,8),true,(17729/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 31, 17, 95, 119, 23, 117],⟨areaIndex (0,1,7),true,(39941/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(39941/250000)⟩, ⟨areaIndex (1,7,8),true,(17729/125000)⟩, ⟨areaIndex (3,4,7),true,(111819/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(29733/100000)⟩, ⟨areaIndex (1,2,8),true,(98471/1000000)⟩, ⟨areaIndex (3,7,8),true,(106829/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(83381/250000)⟩, ⟨areaIndex (1,3,8),true,(336643/1000000)⟩, ⟨areaIndex (4,7,8),true,(120351/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(577423/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(388109/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[10, 47, 89, 6, 23, 11],⟨areaIndex (0,2,8),true,(174151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[11, 48, 90, 7, 11],⟨areaIndex (3,5,8),false,(120119/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[12, 49, 91, 8, 17, 87, 15],⟨areaIndex (4,8,9),false,(408873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,5,9, false⟩,[13, 50, 92, 9, 64, 15],⟨areaIndex (5,8,9),false,(54367/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[65, 82, 29, 22, 102, 91, 89],⟨areaIndex (3,4,7),true,(28351/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[66, 21, 8, 94, 16, 112],⟨areaIndex (0,5,8),true,(208499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[67, 22, 9, 95, 59, 105],⟨areaIndex (1,5,8),true,(118051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,9, true⟩,[68, 23, 10, 96, 110, 73],⟨areaIndex (1,8,9),false,(493767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,4, true⟩,[69, 24, 11, 97, 22, 27],⟨areaIndex (2,4,8),false,(19787/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,5, false⟩,[70, 25, 12, 98, 70],⟨areaIndex (2,5,8),false,(130647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[71, 26, 13, 99, 71],⟨areaIndex (2,8,9),false,(58203/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[72, 27, 14, 100, 109, 98, 96],⟨areaIndex (3,4,8),true,(39109/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(39109/250000)⟩, ⟨areaIndex (2,8,9),false,(58203/125000)⟩, ⟨areaIndex (2,5,8),false,(130647/500000)⟩,
   ⟨areaIndex (2,4,8),false,(19787/62500)⟩, ⟨areaIndex (1,8,9),false,(493767/1000000)⟩, ⟨areaIndex (1,5,8),true,(118051/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(208499/1000000)⟩, ⟨areaIndex (3,4,7),true,(28351/250000)⟩, ⟨areaIndex (5,8,9),false,(54367/125000)⟩,
   ⟨areaIndex (4,8,9),false,(408873/1000000)⟩, ⟨areaIndex (3,5,8),false,(120119/250000)⟩, ⟨areaIndex (0,2,8),true,(174151/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[73, 28, 15, 101, 109, 24],⟨areaIndex (3,5,8),true,(125919/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[74, 29, 16, 102, 33, 94],⟨areaIndex (4,5,8),true,(79177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,8, true⟩,[11, 90, 94, 22, 44, 17],⟨areaIndex (2,7,8),true,(211/1600)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,5,8, false⟩,[12, 91, 95, 23, 1, 31],⟨areaIndex (5,7,8),true,(121123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,0,2, false⟩,[12, 92, 94, 0, 27, 15, 61],⟨areaIndex (0,2,7),true,(197999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,0,9, false⟩,[13, 93, 95, 1, 124, 53],⟨areaIndex (0,7,9),true,(182821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,1,8, false⟩,[14, 94, 96, 2, 11, 10],⟨areaIndex (1,7,8),false,(128683/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,2,5, false⟩,[15, 95, 97, 3, 9, 80],⟨areaIndex (2,5,7),false,(108217/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,8,9), 7,2,8, false⟩,[16, 96, 98, 4, 109, 9],⟨areaIndex (2,7,8),false,(49323/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,8,9), 7,2,9, false⟩,[17, 97, 99, 5, 109, 24],⟨areaIndex (2,7,9),true,(21197/100000)⟩⟩,
   .regular ⟨.polynomial 49,[23, 98],⟨areaIndex (1,5,9),true,(370841/500000)⟩⟩, .regular ⟨.polynomial 50,[28, 7],⟨areaIndex (2,3,5),true,(367401/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(367401/500000)⟩, ⟨areaIndex (1,5,9),true,(370841/500000)⟩, ⟨areaIndex (2,7,9),true,(21197/100000)⟩,
   ⟨areaIndex (2,7,8),false,(49323/200000)⟩, ⟨areaIndex (2,5,7),false,(108217/200000)⟩, ⟨areaIndex (1,7,8),false,(128683/500000)⟩,
   ⟨areaIndex (0,7,9),true,(182821/1000000)⟩, ⟨areaIndex (0,2,7),true,(197999/1000000)⟩, ⟨areaIndex (5,7,8),true,(121123/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(211/1600)⟩, ⟨areaIndex (4,5,8),true,(79177/500000)⟩, ⟨areaIndex (3,5,8),true,(125919/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 51,[9, 100],⟨areaIndex (2,5,9),true,(29269/40000)⟩⟩, .regular ⟨.polynomial 52,[25, 138, 126],⟨areaIndex (0,1,3),true,(86441/250000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 139, 122],⟨areaIndex (0,2,3),true,(383999/1000000)⟩⟩, .regular ⟨.polynomial 54,[66, 21, 14],⟨areaIndex (0,3,5),true,(583961/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[141, 10, 111],⟨areaIndex (0,3,9),true,(368821/1000000)⟩⟩, .regular ⟨.polynomial 56,[139, 23, 15],⟨areaIndex (0,4,5),true,(459853/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[99, 24, 46],⟨areaIndex (0,8,9),false,(191253/500000)⟩⟩, .regular ⟨.polynomial 58,[132, 32, 36],⟨areaIndex (1,3,8),true,(341661/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[128, 124, 27],⟨areaIndex (2,3,4),true,(74851/250000)⟩⟩, .regular ⟨.polynomial 60,[125, 11, 113],⟨areaIndex (2,4,9),true,(39797/100000)⟩⟩,
   .regular ⟨.polynomial 61,[39, 117, 110],⟨areaIndex (3,8,9),true,(292829/1000000)⟩⟩, .regular ⟨.polynomial 62,[43, 115, 111],⟨areaIndex (4,8,9),true,(306351/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(306351/1000000)⟩, ⟨areaIndex (3,8,9),true,(292829/1000000)⟩, ⟨areaIndex (2,4,9),true,(39797/100000)⟩,
   ⟨areaIndex (2,3,4),true,(74851/250000)⟩, ⟨areaIndex (1,3,8),true,(341661/1000000)⟩, ⟨areaIndex (0,8,9),false,(191253/500000)⟩,
   ⟨areaIndex (0,4,5),true,(459853/1000000)⟩, ⟨areaIndex (0,3,9),true,(368821/1000000)⟩, ⟨areaIndex (0,3,5),true,(583961/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(383999/1000000)⟩, ⟨areaIndex (0,1,3),true,(86441/250000)⟩, ⟨areaIndex (2,5,9),true,(29269/40000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 63,[20, 114, 112],⟨areaIndex (5,8,9),true,(307123/1000000)⟩⟩, .regular ⟨.polynomial 6,[157, 12, 48, 140, 111],⟨areaIndex (1,2,5),true,(84821/500000)⟩⟩,
   .regular ⟨.polynomial 64,[11, 127, 49, 44, 48],⟨areaIndex (0,2,8),true,(182089/1000000)⟩⟩, .regular ⟨.polynomial 8,[154, 3, 149, 5, 30],⟨areaIndex (0,4,9),true,(221733/500000)⟩⟩,
   .regular ⟨.polynomial 65,[10, 125, 0, 127, 53],⟨areaIndex (0,3,4),true,(137269/500000)⟩⟩, .regular ⟨.polynomial 11,[3, 4, 18, 130, 102],⟨areaIndex (1,5,8),true,(142821/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[138, 118, 20, 47, 21],⟨areaIndex (3,7,9),true,(31723/250000)⟩⟩, .regular ⟨.polynomial 67,[4, 31, 153, 49, 34],⟨areaIndex (0,3,8),true,(46987/250000)⟩⟩,
   .regular ⟨.polynomial 68,[12, 7, 2, 9, 42],⟨areaIndex (1,8,9),true,(152717/500000)⟩⟩, .regular ⟨.polynomial 69,[22, 121, 0, 123, 41],⟨areaIndex (1,7,9),true,(223899/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[21, 122, 49, 124, 42],⟨areaIndex (2,7,9),true,(220037/1000000)⟩⟩, .regular ⟨.polynomial 71,[9, 18, 22, 21, 150, 19, 113],⟨areaIndex (0,2,3),true,(386603/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(386603/1000000)⟩, ⟨areaIndex (2,7,9),true,(220037/1000000)⟩, ⟨areaIndex (1,7,9),true,(223899/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(152717/500000)⟩, ⟨areaIndex (0,3,8),true,(46987/250000)⟩, ⟨areaIndex (3,7,9),true,(31723/250000)⟩,
   ⟨areaIndex (1,5,8),true,(142821/1000000)⟩, ⟨areaIndex (0,3,4),true,(137269/500000)⟩, ⟨areaIndex (0,4,9),true,(221733/500000)⟩,
   ⟨areaIndex (0,2,8),true,(182089/1000000)⟩, ⟨areaIndex (1,2,5),true,(84821/500000)⟩, ⟨areaIndex (5,8,9),true,(307123/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 72,[6, 19, 11, 22, 25, 4, 121],⟨areaIndex (1,8,9),true,(84721/250000)⟩⟩, .regular ⟨.polynomial 73,[125, 23, 0, 162, 3, 5, 30],⟨areaIndex (0,3,9),true,(410907/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[139, 0, 13, 2, 25, 6, 123],⟨areaIndex (2,8,9),true,(167289/500000)⟩⟩, .regular ⟨.polynomial 74,[127, 3, 0, 164, 4, 7, 30],⟨areaIndex (0,3,9),true,(219827/500000)⟩⟩,
   .regular ⟨.polynomial 75,[11, 141, 40, 63, 162, 28, 66],⟨areaIndex (0,3,8),true,(119473/500000)⟩⟩, .regular ⟨.polynomial 22,[22, 63, 18, 64, 1, 142, 0],⟨areaIndex (2,5,9),false,(161037/200000)⟩⟩,
   .regular ⟨.polynomial 22,[23, 64, 1, 29, 2, 143, 65],⟨areaIndex (3,8,9),false,(42257/125000)⟩⟩, .regular ⟨.polynomial 22,[2, 30, 20, 66, 3, 144, 65],⟨areaIndex (0,8,9),true,(363153/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 31, 21, 67, 4, 145, 25],⟨areaIndex (2,3,5),true,(861111/1000000)⟩⟩, .regular ⟨.polynomial 76,[26, 71, 167, 32, 21, 68, 146],⟨areaIndex (0,4,9),false,(325313/500000)⟩⟩,
   .regular ⟨.polynomial 77,[3, 38, 134, 1, 15, 147, 33],⟨areaIndex (3,7,8),false,(124409/1000000)⟩⟩, .regular ⟨.polynomial 77,[64, 34, 135, 2, 16, 148, 4],⟨areaIndex (2,5,7),true,(251517/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(251517/500000)⟩, ⟨areaIndex (3,7,8),false,(124409/1000000)⟩, ⟨areaIndex (0,4,9),false,(325313/500000)⟩,
   ⟨areaIndex (2,3,5),true,(861111/1000000)⟩, ⟨areaIndex (0,8,9),true,(363153/1000000)⟩, ⟨areaIndex (3,8,9),false,(42257/125000)⟩,
   ⟨areaIndex (2,5,9),false,(161037/200000)⟩, ⟨areaIndex (0,3,8),true,(119473/500000)⟩, ⟨areaIndex (0,3,9),true,(219827/500000)⟩,
   ⟨areaIndex (2,8,9),true,(167289/500000)⟩, ⟨areaIndex (0,3,9),true,(410907/1000000)⟩, ⟨areaIndex (1,8,9),true,(84721/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 78,[0, 145, 138, 27, 13, 147, 6],⟨areaIndex (3,4,7),true,(118097/1000000)⟩⟩, .regular ⟨.polynomial 79,[3, 2, 25, 174, 5, 0, 18],⟨areaIndex (0,4,8),false,(37693/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(37693/500000)⟩, ⟨areaIndex (3,4,7),true,(118097/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 172) (u := 0)
    (index := areaIndex (0,4,8)) (low := (93/1000))
    (high := (37693/500000)) hb11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmppStage0
