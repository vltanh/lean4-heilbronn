module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(581187/1000000)), ((21139/200000),(72009/250000)), ((481203/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(72009/250000)), ((607827/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((513747/1000000),(881851/1000000)), ((43717/200000),(683183/1000000)), ((9071/31250),(645551/1000000)), ((44249/125000),(378051/500000)), ((71/100),(1)), ((119863/1000000),(128473/250000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (5,7,9) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,5),false,(49085208947/125000000000)⟩, ⟨areaIndex (2,4,9),false,(44485472321/62500000000)⟩,
   ⟨areaIndex (2,3,9),false,(408364314189/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(955248121/1000000000)⟩, ⟨areaIndex (2,3,4),false,(214845689/250000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,1,4),false,(72009/250000)⟩, ⟨areaIndex (0,1,3),false,(168758218317/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,5,9),true,(9093936603/31250000000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(75914791053/125000000000)⟩,
   ⟨areaIndex (1,3,4),true,(177991/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(65740658001/250000000000)⟩, ⟨areaIndex (0,2,3),true,(176911468097/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (49085208947/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (44485472321/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (408364314189/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955248121/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (214845689/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (72009/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (168758218317/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (9093936603/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (75914791053/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (177991/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (65740658001/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (176911468097/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 5 2 3 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 4 0 3 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 8 1 2 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 5 9 1 2 3 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 5 9 1 3 4 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 1 2 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,4,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-1),[(3,4,7),(3,7,8)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,4,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 8) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def relation28 : Relation := .fan (0,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,3,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,5,7) 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .fan (1,2,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,9) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 0 8 1 2 3 4

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 1 3 2 4 5 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 3 7 2 4 8 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 4 9 2 3 7 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 5 7 0 2 4 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 7 8 3 4 5 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (1,3,4,5)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (2,3,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def terms46 : SignedPoly := [((-1),[(2,4,9),(4,5,9)]), ((1023/1000),[(2,4,9)]), ((-1023/1000),[(2,5,9)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .fan (0,3,4) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨8,4,5,7,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 0 4 1 2 3 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 2 8 1 4 5 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 3 5 1 2 4 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 4 8 0 2 3 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 4 9 0 1 3 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 7 8 2 3 4 5

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 8 9 0 2 4 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 8 9 1 2 4 5

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,4,8,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,4,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (3,7,8,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (5,7,8,9)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 4 3 5 7 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,3,5,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (2,5,7,8)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (1,3,4,7)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .fan (1,5,7) 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 7 9 0 2 3 5

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (0,3,4,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,3,7,9)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (1,3,7,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def terms75 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hbox hs,
   clause23_holds S hbox hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   clause46_holds S hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   clause75_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 21],⟨areaIndex (3,7,8),false,(214257/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 38, 36],⟨areaIndex (3,4,8),false,(487383/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[64, 52, 61, 57, 18],⟨areaIndex (0,2,5),true,(114931/1000000)⟩⟩, .regular ⟨.polynomial 3,[65, 47, 62, 50, 20],⟨areaIndex (1,2,5),true,(122109/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 34, 57, 40, 8],⟨areaIndex (0,3,9),true,(284219/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 43, 48, 45, 17],⟨areaIndex (3,4,7),true,(188407/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 44, 49, 45, 18],⟨areaIndex (3,5,7),true,(10899/62500)⟩⟩, .regular ⟨.polynomial 7,[47, 37, 10, 8, 11],⟨areaIndex (3,4,9),true,(33633/100000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 33, 58, 42, 21],⟨areaIndex (2,4,5),true,(56419/500000)⟩⟩, .regular ⟨.polynomial 9,[49, 31, 44, 1, 11],⟨areaIndex (3,4,8),true,(134623/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 32, 45, 37, 8],⟨areaIndex (2,8,9),true,(53237/500000)⟩⟩, .regular ⟨.polynomial 11,[57, 41, 52, 47, 18],⟨areaIndex (2,5,9),true,(32533/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(32533/250000)⟩, ⟨areaIndex (2,8,9),true,(53237/500000)⟩, ⟨areaIndex (3,4,8),true,(134623/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(56419/500000)⟩, ⟨areaIndex (3,4,9),true,(33633/100000)⟩, ⟨areaIndex (3,5,7),true,(10899/62500)⟩,
   ⟨areaIndex (3,4,7),true,(188407/1000000)⟩, ⟨areaIndex (0,3,9),true,(284219/1000000)⟩, ⟨areaIndex (1,2,5),true,(122109/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(114931/1000000)⟩, ⟨areaIndex (3,4,8),false,(487383/1000000)⟩, ⟨areaIndex (3,7,8),false,(214257/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[2, 8, 47, 56, 49, 54, 17],⟨areaIndex (1,5,8),true,(29791/250000)⟩⟩, .regular ⟨.polynomial 13,[64, 47, 40, 68, 8, 48, 18],⟨areaIndex (0,8,9),true,(146321/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[61, 40, 58, 49, 10, 4, 18],⟨areaIndex (1,4,8),true,(51749/500000)⟩⟩, .regular ⟨.polynomial 15,[62, 35, 53, 56, 58, 3, 15],⟨areaIndex (1,2,7),true,(35931/250000)⟩⟩,
   .regular ⟨.polynomial 16,[61, 36, 10, 57, 59, 41, 16],⟨areaIndex (1,4,7),true,(343213/1000000)⟩⟩, .regular ⟨.polynomial 17,[64, 37, 61, 49, 13, 45, 21],⟨areaIndex (1,7,9),true,(76251/500000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 61, 56],⟨areaIndex (1,2,3),true,(82431/250000)⟩⟩, .regular ⟨.polynomial 19,[24, 57, 13],⟨areaIndex (2,4,7),false,(72247/125000)⟩⟩,
   .regular ⟨.polynomial 20,[55, 9, 42],⟨areaIndex (2,4,9),true,(146237/500000)⟩⟩, .regular ⟨.polynomial 21,[15, 49, 44],⟨areaIndex (3,4,9),true,(374407/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[47],⟨areaIndex (3,4,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 22,[1],⟨areaIndex (4,5,9),false,(50573/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(50573/100000)⟩, ⟨areaIndex (3,4,9),false,(601137/1000000)⟩, ⟨areaIndex (3,4,9),true,(374407/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(146237/500000)⟩, ⟨areaIndex (2,4,7),false,(72247/125000)⟩, ⟨areaIndex (1,2,3),true,(82431/250000)⟩,
   ⟨areaIndex (1,7,9),true,(76251/500000)⟩, ⟨areaIndex (1,4,7),true,(343213/1000000)⟩, ⟨areaIndex (1,2,7),true,(35931/250000)⟩,
   ⟨areaIndex (1,4,8),true,(51749/500000)⟩, ⟨areaIndex (0,8,9),true,(146321/1000000)⟩, ⟨areaIndex (1,5,8),true,(29791/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[55],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 23,[55],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩,
   .support 24 ⟨areaIndex (3,4,7), areaIndex (3,7,8), areaIndex (3,4,8), (1023/1000)⟩ [20, 25] ⟨areaIndex (3,4,8),true,(148947/1000000)⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (1,2,5),true,(82431/250000)⟩⟩,
   .regular ⟨.polynomial 26,[59],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 27,[69],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[45, 3, 79, 81, 88, 73, 13],⟨areaIndex (1,7,8),true,(60539/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[43, 69, 74, 15, 42, 40],⟨areaIndex (1,4,7),false,(379297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[44, 70, 75, 16, 42, 40],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[45, 71, 76, 17, 5, 4],⟨areaIndex (2,5,7),false,(619729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[41, 62, 16, 77, 91, 85, 20],⟨areaIndex (0,7,8),true,(25011/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[3, 59, 4, 20, 81, 14, 67],⟨areaIndex (2,8,9),true,(124837/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(124837/1000000)⟩, ⟨areaIndex (0,7,8),true,(25011/250000)⟩, ⟨areaIndex (2,5,7),false,(619729/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (1,4,7),false,(379297/500000)⟩, ⟨areaIndex (1,7,8),true,(60539/500000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(82431/250000)⟩,
   ⟨areaIndex (3,4,8),true,(148947/1000000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[3, 57, 5, 23, 81, 67, 30],⟨areaIndex (3,4,8),true,(7047/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[42, 0, 72, 74, 99, 98, 97],⟨areaIndex (0,1,8),true,(105589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[43, 1, 73, 75, 77, 29],⟨areaIndex (2,5,8),true,(22347/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[44, 2, 74, 76, 42, 16],⟨areaIndex (3,8,9),false,(99313/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[20, 64, 73, 75, 37, 90, 88],⟨areaIndex (0,5,8),true,(126457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 62, 74, 2, 81, 72, 35],⟨areaIndex (3,4,8),true,(20039/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,9, true⟩,[19, 65, 70, 36, 17, 18],⟨areaIndex (5,7,9),false,(496899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[18, 63, 71, 36, 99, 40, 97],⟨areaIndex (0,2,7),true,(188039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[19, 64, 72, 37, 25, 16, 90],⟨areaIndex (1,2,7),true,(1639/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[20, 65, 73, 38, 19, 22],⟨areaIndex (3,4,7),false,(339033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[6, 64, 74, 75, 77, 72, 71],⟨areaIndex (4,5,7),true,(25567/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[4, 65, 66, 68, 40, 77],⟨areaIndex (3,5,8),true,(162527/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(162527/1000000)⟩, ⟨areaIndex (4,5,7),true,(25567/200000)⟩, ⟨areaIndex (3,4,7),false,(339033/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(1639/8000)⟩, ⟨areaIndex (0,2,7),true,(188039/1000000)⟩, ⟨areaIndex (5,7,9),false,(496899/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(20039/100000)⟩, ⟨areaIndex (0,5,8),true,(126457/1000000)⟩, ⟨areaIndex (3,8,9),false,(99313/200000)⟩,
   ⟨areaIndex (2,5,8),true,(22347/200000)⟩, ⟨areaIndex (0,1,8),true,(105589/1000000)⟩, ⟨areaIndex (3,4,8),true,(7047/40000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[4, 100, 86],⟨areaIndex (0,2,3),true,(374039/1000000)⟩⟩, .regular ⟨.polynomial 29,[100, 8, 1],⟨areaIndex (0,3,5),true,(11937/31250)⟩⟩,
   .regular ⟨.polynomial 30,[9, 15, 71],⟨areaIndex (0,5,7),true,(319501/1000000)⟩⟩, .regular ⟨.polynomial 31,[6, 94, 89],⟨areaIndex (1,2,3),true,(3127/8000)⟩⟩,
   .regular ⟨.polynomial 32,[87, 16, 74],⟨areaIndex (2,4,9),true,(310837/1000000)⟩⟩, .regular ⟨.polynomial 33,[1, 44, 25, 93, 24],⟨areaIndex (1,2,4),true,(300919/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[115, 12, 105, 99, 69],⟨areaIndex (1,3,8),true,(121303/1000000)⟩⟩, .regular ⟨.polynomial 7,[95, 85, 58, 29, 26],⟨areaIndex (3,4,9),true,(89443/200000)⟩⟩,
   .regular ⟨.polynomial 35,[111, 82, 106, 91, 26],⟨areaIndex (0,4,8),true,(13523/125000)⟩⟩, .regular ⟨.polynomial 36,[3, 82, 99, 4, 63],⟨areaIndex (2,4,5),true,(26123/200000)⟩⟩,
   .regular ⟨.polynomial 37,[117, 97, 8, 30, 66],⟨areaIndex (0,2,5),true,(96191/500000)⟩⟩, .regular ⟨.polynomial 38,[7, 2, 99, 21, 5, 110, 68],⟨areaIndex (0,2,8),true,(40129/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(40129/250000)⟩, ⟨areaIndex (0,2,5),true,(96191/500000)⟩, ⟨areaIndex (2,4,5),true,(26123/200000)⟩,
   ⟨areaIndex (0,4,8),true,(13523/125000)⟩, ⟨areaIndex (3,4,9),true,(89443/200000)⟩, ⟨areaIndex (1,3,8),true,(121303/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(300919/1000000)⟩, ⟨areaIndex (2,4,9),true,(310837/1000000)⟩, ⟨areaIndex (1,2,3),true,(3127/8000)⟩,
   ⟨areaIndex (0,5,7),true,(319501/1000000)⟩, ⟨areaIndex (0,3,5),true,(11937/31250)⟩, ⟨areaIndex (0,2,3),true,(374039/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[2, 5, 86, 8, 95, 104, 69],⟨areaIndex (2,5,8),true,(1519/12500)⟩⟩, .regular ⟨.polynomial 40,[96, 89, 83, 99, 8, 90, 15],⟨areaIndex (2,8,9),true,(136287/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 88, 106, 97, 34, 20, 33],⟨areaIndex (1,4,8),true,(87599/500000)⟩⟩, .regular ⟨.polynomial 41,[101, 85, 92, 10, 100, 86, 40],⟨areaIndex (2,7,8),true,(105639/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[119, 85, 99, 13, 4, 17, 30],⟨areaIndex (0,4,8),true,(60259/500000)⟩⟩, .regular ⟨.polynomial 43,[96, 83, 90, 94, 9, 86, 40],⟨areaIndex (4,7,8),true,(9679/100000)⟩⟩,
   .regular ⟨.polynomial 44,[111, 108, 40],⟨areaIndex (1,3,5),true,(315761/500000)⟩⟩, .regular ⟨.polynomial 45,[105, 3, 96],⟨areaIndex (2,3,8),true,(291639/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[103, 6, 90],⟨areaIndex (2,4,9),true,(322287/1000000)⟩⟩, .regular ⟨.polynomial 22,[13],⟨areaIndex (4,5,9),false,(216461/500000)⟩⟩,
   .support 46 ⟨areaIndex (2,4,9), areaIndex (4,5,9), areaIndex (2,5,9), (1023/1000)⟩ [1, 0] ⟨areaIndex (2,5,9),true,(92949/500000)⟩, .regular ⟨.polynomial 25,[19],⟨areaIndex (1,2,5),true,(3127/8000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(3127/8000)⟩, ⟨areaIndex (2,5,9),true,(92949/500000)⟩, ⟨areaIndex (4,5,9),false,(216461/500000)⟩,
   ⟨areaIndex (2,4,9),true,(322287/1000000)⟩, ⟨areaIndex (2,3,8),true,(291639/1000000)⟩, ⟨areaIndex (1,3,5),true,(315761/500000)⟩,
   ⟨areaIndex (4,7,8),true,(9679/100000)⟩, ⟨areaIndex (0,4,8),true,(60259/500000)⟩, ⟨areaIndex (2,7,8),true,(105639/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(87599/500000)⟩, ⟨areaIndex (2,8,9),true,(136287/1000000)⟩, ⟨areaIndex (2,5,8),true,(1519/12500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[84, 110, 115, 27, 0, 43],⟨areaIndex (2,5,7),false,(122307/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,3,5, false⟩,[85, 111, 116, 28, 6, 112],⟨areaIndex (3,5,7),true,(177627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[83, 32, 11, 19, 133, 24, 124],⟨areaIndex (0,5,8),true,(149613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[80, 33, 110, 7, 137, 136, 135],⟨areaIndex (0,1,8),true,(6611/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[81, 34, 111, 8, 46, 50],⟨areaIndex (4,5,8),false,(94593/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 98, 13, 16, 117, 108, 71],⟨areaIndex (3,4,8),true,(50839/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,9, true⟩,[55, 101, 106, 72, 53, 8],⟨areaIndex (5,7,9),false,(97127/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[54, 99, 107, 5, 30, 20, 133],⟨areaIndex (0,2,7),true,(40871/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[55, 100, 108, 6, 28, 8, 126],⟨areaIndex (1,2,7),true,(9351/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[56, 100, 108, 33, 29, 9, 127],⟨areaIndex (1,2,8),true,(9351/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[12, 101, 104, 108, 56, 59],⟨areaIndex (3,4,8),false,(95713/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[4, 101, 102, 104, 9, 113],⟨areaIndex (3,5,8),true,(83459/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(83459/500000)⟩, ⟨areaIndex (3,4,8),false,(95713/250000)⟩, ⟨areaIndex (1,2,8),true,(9351/40000)⟩,
   ⟨areaIndex (1,2,7),true,(9351/40000)⟩, ⟨areaIndex (0,2,7),true,(40871/200000)⟩, ⟨areaIndex (5,7,9),false,(97127/200000)⟩,
   ⟨areaIndex (3,4,8),true,(50839/250000)⟩, ⟨areaIndex (4,5,8),false,(94593/500000)⟩, ⟨areaIndex (0,1,8),true,(6611/62500)⟩,
   ⟨areaIndex (0,5,8),true,(149613/1000000)⟩, ⟨areaIndex (3,5,7),true,(177627/1000000)⟩, ⟨areaIndex (2,5,7),false,(122307/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 47,[113, 18],⟨areaIndex (2,3,4),true,(2177/3125)⟩⟩, .regular ⟨.polynomial 28,[5, 137, 123],⟨areaIndex (0,2,3),true,(78071/200000)⟩⟩,
   .regular ⟨.polynomial 48,[137, 21, 8],⟨areaIndex (0,3,4),true,(208437/500000)⟩⟩, .regular ⟨.polynomial 29,[138, 12, 3],⟨areaIndex (0,3,5),true,(409531/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 131, 126],⟨areaIndex (1,2,3),true,(16791/40000)⟩⟩, .regular ⟨.polynomial 33,[0, 31, 17, 4, 60],⟨areaIndex (1,2,4),true,(36067/100000)⟩⟩,
   .regular ⟨.polynomial 5,[135, 128, 133, 5, 102],⟨areaIndex (3,4,7),true,(188761/1000000)⟩⟩, .regular ⟨.polynomial 7,[6, 121, 94, 65, 62],⟨areaIndex (3,4,9),true,(89847/200000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 117, 134, 23, 98],⟨areaIndex (2,4,5),true,(150609/1000000)⟩⟩, .regular ⟨.polynomial 37,[152, 132, 5, 21, 101],⟨areaIndex (0,2,5),true,(226847/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[22, 124, 27, 23, 65],⟨areaIndex (1,5,9),true,(214259/500000)⟩⟩, .regular ⟨.polynomial 10,[27, 117, 130, 122, 12],⟨areaIndex (2,8,9),true,(17327/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(17327/125000)⟩, ⟨areaIndex (1,5,9),true,(214259/500000)⟩, ⟨areaIndex (0,2,5),true,(226847/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(150609/1000000)⟩, ⟨areaIndex (3,4,9),true,(89847/200000)⟩, ⟨areaIndex (3,4,7),true,(188761/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(36067/100000)⟩, ⟨areaIndex (1,2,3),true,(16791/40000)⟩, ⟨areaIndex (0,3,5),true,(409531/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(208437/500000)⟩, ⟨areaIndex (0,2,3),true,(78071/200000)⟩, ⟨areaIndex (2,3,4),true,(2177/3125)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 50,[30, 115, 118, 117, 19],⟨areaIndex (7,8,9),true,(5831/62500)⟩⟩, .regular ⟨.polynomial 51,[8, 147, 136, 157, 25, 10, 105],⟨areaIndex (0,2,4),true,(27807/100000)⟩⟩,
   .regular ⟨.polynomial 52,[140, 2, 123, 16, 3, 133, 104],⟨areaIndex (2,5,8),true,(33469/250000)⟩⟩, .regular ⟨.polynomial 53,[9, 129, 30, 32, 145, 130, 70],⟨areaIndex (1,4,9),true,(254953/500000)⟩⟩,
   .regular ⟨.polynomial 40,[135, 128, 122, 138, 31, 129, 54],⟨areaIndex (2,8,9),true,(139427/1000000)⟩⟩, .regular ⟨.polynomial 54,[15, 127, 13, 136, 7, 23, 72],⟨areaIndex (0,4,8),true,(132877/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 128, 35, 137, 30, 24, 73],⟨areaIndex (1,4,8),true,(24429/125000)⟩⟩, .regular ⟨.polynomial 55,[164, 125, 154, 3, 27, 11, 116],⟨areaIndex (1,3,8),true,(31491/250000)⟩⟩,
   .regular ⟨.polynomial 41,[142, 126, 133, 35, 36, 127, 81],⟨areaIndex (2,7,8),true,(54683/500000)⟩⟩, .regular ⟨.polynomial 56,[20, 126, 136, 0, 12, 134, 76],⟨areaIndex (4,7,8),true,(98087/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 126, 39, 138, 34, 134, 77],⟨areaIndex (1,7,9),true,(116979/500000)⟩⟩, .regular ⟨.polynomial 57,[9, 126, 157, 6, 13, 129, 77],⟨areaIndex (0,8,9),true,(19583/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(19583/100000)⟩, ⟨areaIndex (1,7,9),true,(116979/500000)⟩, ⟨areaIndex (4,7,8),true,(98087/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(54683/500000)⟩, ⟨areaIndex (1,3,8),true,(31491/250000)⟩, ⟨areaIndex (1,4,8),true,(24429/125000)⟩,
   ⟨areaIndex (0,4,8),true,(132877/1000000)⟩, ⟨areaIndex (2,8,9),true,(139427/1000000)⟩, ⟨areaIndex (1,4,9),true,(254953/500000)⟩,
   ⟨areaIndex (2,5,8),true,(33469/250000)⟩, ⟨areaIndex (0,2,4),true,(27807/100000)⟩, ⟨areaIndex (7,8,9),true,(5831/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 58,[18, 127, 150, 7, 36, 130, 78],⟨areaIndex (1,8,9),true,(27657/100000)⟩⟩, .regular ⟨.polynomial 59,[6, 0, 131],⟨areaIndex (1,4,9),true,(282501/500000)⟩⟩,
   .regular ⟨.polynomial 45,[148, 5, 139],⟨areaIndex (2,3,8),true,(147683/500000)⟩⟩, .regular ⟨.polynomial 60,[146, 6, 5],⟨areaIndex (2,4,7),true,(300453/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[147, 11, 134],⟨areaIndex (2,4,9),true,(325427/1000000)⟩⟩, .regular ⟨.polynomial 61,[142, 141, 16],⟨areaIndex (3,8,9),true,(4364/15625)⟩⟩,
   .regular ⟨.polynomial 62,[135, 133, 17],⟨areaIndex (5,7,9),true,(4364/15625)⟩⟩, .regular ⟨.polynomial 22,[23],⟨areaIndex (4,5,9),false,(215451/500000)⟩⟩,
   .regular ⟨.polynomial 25,[27],⟨areaIndex (1,2,5),true,(16791/40000)⟩⟩, .regular ⟨.polynomial 27,[32],⟨areaIndex (2,4,5),false,(948/3125)⟩⟩,
   .regular ⟨.polynomial 27,[25],⟨areaIndex (2,3,4),false,(849391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[131, 157, 162, 38, 2, 90],⟨areaIndex (2,5,7),false,(303831/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(303831/500000)⟩, ⟨areaIndex (2,3,4),false,(849391/1000000)⟩, ⟨areaIndex (2,4,5),false,(948/3125)⟩,
   ⟨areaIndex (1,2,5),true,(16791/40000)⟩, ⟨areaIndex (4,5,9),false,(215451/500000)⟩, ⟨areaIndex (5,7,9),true,(4364/15625)⟩,
   ⟨areaIndex (3,8,9),true,(4364/15625)⟩, ⟨areaIndex (2,4,9),true,(325427/1000000)⟩, ⟨areaIndex (2,4,7),true,(300453/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(147683/500000)⟩, ⟨areaIndex (1,4,9),true,(282501/500000)⟩, ⟨areaIndex (1,8,9),true,(27657/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[129, 42, 17, 16, 179, 32, 170],⟨areaIndex (0,5,8),true,(162171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[128, 149, 14, 164, 45, 172, 13],⟨areaIndex (0,7,8),true,(108273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[3, 31, 10, 160, 3],⟨areaIndex (2,4,7),false,(56763/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[4, 45, 158, 12, 185, 184, 183],⟨areaIndex (0,1,8),true,(52991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[5, 46, 159, 13, 127, 101],⟨areaIndex (3,8,9),false,(244583/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[6, 47, 160, 14, 7, 99],⟨areaIndex (4,5,8),false,(46259/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[6, 147, 21, 27, 41, 157, 35],⟨areaIndex (3,4,8),true,(206481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,9, true⟩,[104, 150, 155, 36, 102, 11],⟨areaIndex (5,7,9),false,(484859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[103, 13, 156, 54, 42, 34, 182],⟨areaIndex (0,2,7),true,(214323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[104, 14, 157, 55, 40, 12, 175],⟨areaIndex (1,2,7),true,(61889/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[105, 15, 158, 56, 104, 107],⟨areaIndex (3,4,7),false,(338807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[106, 150, 17, 47, 42, 14, 177],⟨areaIndex (1,2,8),true,(61889/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(61889/250000)⟩, ⟨areaIndex (3,4,7),false,(338807/1000000)⟩, ⟨areaIndex (1,2,7),true,(61889/250000)⟩,
   ⟨areaIndex (0,2,7),true,(214323/1000000)⟩, ⟨areaIndex (5,7,9),false,(484859/1000000)⟩, ⟨areaIndex (3,4,8),true,(206481/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(46259/250000)⟩, ⟨areaIndex (3,8,9),false,(244583/500000)⟩, ⟨areaIndex (0,1,8),true,(52991/500000)⟩,
   ⟨areaIndex (2,4,7),false,(56763/100000)⟩, ⟨areaIndex (0,7,8),true,(108273/1000000)⟩, ⟨areaIndex (0,5,8),true,(162171/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[7, 35, 160, 161, 163, 158, 157],⟨areaIndex (4,5,7),true,(64181/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[17, 152, 155, 159, 107, 110],⟨areaIndex (3,4,8),false,(95457/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[6, 37, 153, 155, 60, 164],⟨areaIndex (3,5,8),true,(33437/200000)⟩⟩, .regular ⟨.polynomial 47,[164, 29],⟨areaIndex (2,3,4),true,(697937/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 188, 174],⟨areaIndex (0,2,3),true,(400323/1000000)⟩⟩, .regular ⟨.polynomial 48,[188, 35, 10],⟨areaIndex (0,3,4),true,(216179/500000)⟩⟩,
   .regular ⟨.polynomial 29,[189, 17, 3],⟨areaIndex (0,3,5),true,(105589/250000)⟩⟩, .regular ⟨.polynomial 30,[18, 17, 160],⟨areaIndex (0,5,7),true,(90861/250000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 183, 178],⟨areaIndex (1,2,3),true,(108389/250000)⟩⟩, .regular ⟨.polynomial 33,[0, 48, 24, 5, 112],⟨areaIndex (1,2,4),true,(395009/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[25, 29, 188, 49, 153],⟨areaIndex (2,5,9),true,(97059/500000)⟩⟩, .regular ⟨.polynomial 5,[188, 181, 186, 7, 155],⟨areaIndex (3,4,7),true,(94467/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(94467/500000)⟩, ⟨areaIndex (2,5,9),true,(97059/500000)⟩, ⟨areaIndex (1,2,4),true,(395009/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(108389/250000)⟩, ⟨areaIndex (0,5,7),true,(90861/250000)⟩, ⟨areaIndex (0,3,5),true,(105589/250000)⟩,
   ⟨areaIndex (0,3,4),true,(216179/500000)⟩, ⟨areaIndex (0,2,3),true,(400323/1000000)⟩, ⟨areaIndex (2,3,4),true,(697937/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(33437/200000)⟩, ⟨areaIndex (3,4,8),false,(95457/250000)⟩, ⟨areaIndex (4,5,7),true,(64181/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 7,[8, 174, 147, 118, 115],⟨areaIndex (3,4,9),true,(450227/1000000)⟩⟩, .regular ⟨.polynomial 36,[3, 170, 187, 32, 151],⟨areaIndex (2,4,5),true,(161693/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[205, 185, 7, 29, 154],⟨areaIndex (0,2,5),true,(244237/1000000)⟩⟩, .regular ⟨.polynomial 49,[30, 177, 80, 4, 118],⟨areaIndex (1,5,9),true,(228177/500000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 170, 183, 34, 14],⟨areaIndex (2,8,9),true,(139967/1000000)⟩⟩, .regular ⟨.polynomial 50,[43, 168, 171, 170, 23],⟨areaIndex (7,8,9),true,(96041/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 200, 189, 210, 33, 12, 158],⟨areaIndex (0,2,4),true,(18631/62500)⟩⟩, .regular ⟨.polynomial 38,[10, 49, 15, 27, 9, 202, 160],⟨areaIndex (0,2,8),true,(94103/500000)⟩⟩,
   .regular ⟨.polynomial 64,[78, 187, 173, 16, 181, 6, 29],⟨areaIndex (3,5,8),true,(169943/1000000)⟩⟩, .regular ⟨.polynomial 52,[195, 4, 178, 21, 5, 188, 159],⟨areaIndex (2,5,8),true,(14123/100000)⟩⟩,
   .regular ⟨.polynomial 40,[189, 182, 176, 192, 41, 183, 23],⟨areaIndex (2,8,9),true,(70191/500000)⟩⟩, .regular ⟨.polynomial 14,[14, 181, 88, 190, 38, 28, 126],⟨areaIndex (1,4,8),true,(204771/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(204771/1000000)⟩, ⟨areaIndex (2,8,9),true,(70191/500000)⟩, ⟨areaIndex (2,5,8),true,(14123/100000)⟩,
   ⟨areaIndex (3,5,8),true,(169943/1000000)⟩, ⟨areaIndex (0,2,8),true,(94103/500000)⟩, ⟨areaIndex (0,2,4),true,(18631/62500)⟩,
   ⟨areaIndex (7,8,9),true,(96041/1000000)⟩, ⟨areaIndex (2,8,9),true,(139967/1000000)⟩, ⟨areaIndex (1,5,9),true,(228177/500000)⟩,
   ⟨areaIndex (0,2,5),true,(244237/1000000)⟩, ⟨areaIndex (2,4,5),true,(161693/1000000)⟩, ⟨areaIndex (3,4,9),true,(450227/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 55,[217, 178, 207, 46, 32, 11, 169],⟨areaIndex (1,3,8),true,(13201/100000)⟩⟩, .regular ⟨.polynomial 41,[195, 179, 186, 44, 46, 180, 134],⟨areaIndex (2,7,8),true,(27607/250000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 179, 193, 18, 6, 25, 38],⟨areaIndex (0,4,8),true,(70501/500000)⟩⟩, .regular ⟨.polynomial 56,[23, 180, 190, 1, 13, 188, 130],⟨areaIndex (4,7,8),true,(19893/200000)⟩⟩,
   .regular ⟨.polynomial 17,[19, 45, 93, 192, 43, 188, 131],⟨areaIndex (1,7,9),true,(120651/500000)⟩⟩, .regular ⟨.polynomial 57,[10, 180, 211, 6, 14, 183, 43],⟨areaIndex (0,8,9),true,(209297/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 181, 204, 7, 45, 184, 44],⟨areaIndex (1,8,9),true,(37337/125000)⟩⟩, .regular ⟨.polynomial 65,[214, 42, 10],⟨areaIndex (0,3,5),true,(212557/500000)⟩⟩,
   .regular ⟨.polynomial 59,[8, 1, 186],⟨areaIndex (1,4,9),true,(596467/1000000)⟩⟩, .regular ⟨.polynomial 45,[203, 7, 194],⟨areaIndex (2,3,8),true,(74107/250000)⟩⟩,
   .regular ⟨.polynomial 60,[201, 8, 6],⟨areaIndex (2,4,7),true,(302893/1000000)⟩⟩, .regular ⟨.polynomial 20,[202, 12, 189],⟨areaIndex (2,4,9),true,(163191/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(163191/500000)⟩, ⟨areaIndex (2,4,7),true,(302893/1000000)⟩, ⟨areaIndex (2,3,8),true,(74107/250000)⟩,
   ⟨areaIndex (1,4,9),true,(596467/1000000)⟩, ⟨areaIndex (0,3,5),true,(212557/500000)⟩, ⟨areaIndex (1,8,9),true,(37337/125000)⟩,
   ⟨areaIndex (0,8,9),true,(209297/1000000)⟩, ⟨areaIndex (1,7,9),true,(120651/500000)⟩, ⟨areaIndex (4,7,8),true,(19893/200000)⟩,
   ⟨areaIndex (0,4,8),true,(70501/500000)⟩, ⟨areaIndex (2,7,8),true,(27607/250000)⟩, ⟨areaIndex (1,3,8),true,(13201/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 61,[197, 196, 18],⟨areaIndex (3,8,9),true,(282041/1000000)⟩⟩, .regular ⟨.polynomial 62,[190, 188, 19],⟨areaIndex (5,7,9),true,(282041/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[25],⟨areaIndex (4,5,9),false,(42991/100000)⟩⟩, .regular ⟨.polynomial 25,[30],⟨areaIndex (1,2,5),true,(108389/250000)⟩⟩,
   .regular ⟨.polynomial 27,[36],⟨areaIndex (2,4,5),false,(302063/1000000)⟩⟩, .regular ⟨.polynomial 27,[27],⟨areaIndex (2,3,4),false,(838307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[186, 212, 217, 44, 2, 145],⟨areaIndex (2,5,7),false,(121163/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[184, 48, 19, 18, 234, 11, 225],⟨areaIndex (0,5,8),true,(42261/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[183, 204, 15, 219, 52, 227, 14],⟨areaIndex (0,7,8),true,(110079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[3, 33, 10, 215, 3],⟨areaIndex (2,4,7),false,(556373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[4, 51, 213, 12, 240, 239, 238],⟨areaIndex (0,1,8),true,(10617/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[5, 52, 214, 13, 182, 156],⟨areaIndex (3,8,9),false,(486967/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(486967/1000000)⟩, ⟨areaIndex (0,1,8),true,(10617/100000)⟩, ⟨areaIndex (2,4,7),false,(556373/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(110079/1000000)⟩, ⟨areaIndex (0,5,8),true,(42261/250000)⟩, ⟨areaIndex (2,5,7),false,(121163/200000)⟩,
   ⟨areaIndex (2,3,4),false,(838307/1000000)⟩, ⟨areaIndex (2,4,5),false,(302063/1000000)⟩, ⟨areaIndex (1,2,5),true,(108389/250000)⟩,
   ⟨areaIndex (4,5,9),false,(42991/100000)⟩, ⟨areaIndex (5,7,9),true,(282041/1000000)⟩, ⟨areaIndex (3,8,9),true,(282041/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[6, 53, 215, 14, 7, 154],⟨areaIndex (4,5,8),false,(22799/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[6, 202, 23, 27, 45, 212, 37],⟨areaIndex (3,4,8),true,(208229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[157, 12, 210, 108, 45, 35, 236],⟨areaIndex (0,2,7),true,(110493/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[158, 13, 211, 109, 42, 11, 229],⟨areaIndex (1,2,7),true,(127631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[159, 14, 212, 110, 158, 161],⟨areaIndex (3,4,7),false,(33671/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[160, 204, 16, 32, 44, 13, 231],⟨areaIndex (1,2,8),true,(127631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[6, 36, 214, 215, 217, 212, 211],⟨areaIndex (4,5,7),true,(128521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, true⟩,[16, 206, 209, 213, 161, 164],⟨areaIndex (3,4,8),false,(190661/500000)⟩⟩,
   .regular ⟨.polynomial 47,[217, 28],⟨areaIndex (2,3,4),true,(139863/200000)⟩⟩, .regular ⟨.polynomial 28,[6, 241, 227],⟨areaIndex (0,2,3),true,(203493/500000)⟩⟩,
   .regular ⟨.polynomial 48,[241, 31, 8],⟨areaIndex (0,3,4),true,(442231/1000000)⟩⟩, .regular ⟨.polynomial 29,[242, 15, 38],⟨areaIndex (0,3,5),true,(431987/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(431987/1000000)⟩, ⟨areaIndex (0,3,4),true,(442231/1000000)⟩, ⟨areaIndex (0,2,3),true,(203493/500000)⟩,
   ⟨areaIndex (2,3,4),true,(139863/200000)⟩, ⟨areaIndex (3,4,8),false,(190661/500000)⟩, ⟨areaIndex (4,5,7),true,(128521/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(127631/500000)⟩, ⟨areaIndex (3,4,7),false,(33671/100000)⟩, ⟨areaIndex (1,2,7),true,(127631/500000)⟩,
   ⟨areaIndex (0,2,7),true,(110493/500000)⟩, ⟨areaIndex (3,4,8),true,(208229/1000000)⟩, ⟨areaIndex (4,5,8),false,(22799/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 30,[16, 15, 213],⟨areaIndex (0,5,7),true,(372123/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 236, 231],⟨areaIndex (1,2,3),true,(220631/500000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 48, 22, 5, 165],⟨areaIndex (1,2,4),true,(82589/200000)⟩⟩, .regular ⟨.polynomial 63,[23, 27, 241, 49, 206],⟨areaIndex (2,5,9),true,(1261/6250)⟩⟩,
   .regular ⟨.polynomial 5,[241, 234, 239, 7, 208],⟨areaIndex (3,4,7),true,(189119/1000000)⟩⟩, .regular ⟨.polynomial 7,[8, 227, 200, 171, 168],⟨areaIndex (3,4,9),true,(225641/500000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 223, 240, 30, 204],⟨areaIndex (2,4,5),true,(83701/500000)⟩⟩, .regular ⟨.polynomial 37,[258, 238, 7, 27, 207],⟨areaIndex (0,2,5),true,(63583/250000)⟩⟩,
   .regular ⟨.polynomial 49,[28, 230, 133, 4, 171],⟨areaIndex (1,5,9),true,(23611/50000)⟩⟩, .regular ⟨.polynomial 66,[239, 41, 34, 230, 16],⟨areaIndex (2,7,8),true,(27783/250000)⟩⟩,
   .regular ⟨.polynomial 10,[36, 224, 237, 33, 14],⟨areaIndex (2,8,9),true,(141081/1000000)⟩⟩, .regular ⟨.polynomial 50,[43, 222, 225, 224, 22],⟨areaIndex (7,8,9),true,(12267/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(12267/125000)⟩, ⟨areaIndex (2,8,9),true,(141081/1000000)⟩, ⟨areaIndex (2,7,8),true,(27783/250000)⟩,
   ⟨areaIndex (1,5,9),true,(23611/50000)⟩, ⟨areaIndex (0,2,5),true,(63583/250000)⟩, ⟨areaIndex (2,4,5),true,(83701/500000)⟩,
   ⟨areaIndex (3,4,9),true,(225641/500000)⟩, ⟨areaIndex (3,4,7),true,(189119/1000000)⟩, ⟨areaIndex (2,5,9),true,(1261/6250)⟩,
   ⟨areaIndex (1,2,4),true,(82589/200000)⟩, ⟨areaIndex (1,2,3),true,(220631/500000)⟩, ⟨areaIndex (0,5,7),true,(372123/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 51,[10, 254, 243, 264, 32, 13, 212],⟨areaIndex (0,2,4),true,(7729/25000)⟩⟩, .regular ⟨.polynomial 38,[11, 46, 16, 26, 10, 256, 214],⟨areaIndex (0,2,8),true,(12221/62500)⟩⟩,
   .regular ⟨.polynomial 64,[132, 241, 227, 17, 235, 7, 28],⟨areaIndex (3,5,8),true,(87283/500000)⟩⟩, .regular ⟨.polynomial 52,[249, 4, 232, 21, 6, 242, 213],⟨areaIndex (2,5,8),true,(29083/200000)⟩⟩,
   .regular ⟨.polynomial 40,[243, 236, 230, 246, 40, 237, 23],⟨areaIndex (2,8,9),true,(1769/12500)⟩⟩, .regular ⟨.polynomial 14,[15, 235, 142, 244, 37, 27, 180],⟨areaIndex (1,4,8),true,(104767/500000)⟩⟩,
   .regular ⟨.polynomial 55,[271, 232, 261, 45, 31, 12, 223],⟨areaIndex (1,3,8),true,(67779/500000)⟩⟩, .regular ⟨.polynomial 42,[6, 232, 246, 18, 5, 24, 36],⟨areaIndex (0,4,8),true,(146067/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[23, 233, 243, 10, 13, 241, 183],⟨areaIndex (4,7,8),true,(12533/125000)⟩⟩, .regular ⟨.polynomial 17,[19, 43, 146, 245, 41, 241, 184],⟨areaIndex (1,7,9),true,(246423/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 233, 264, 5, 14, 236, 41],⟨areaIndex (0,8,9),true,(217061/1000000)⟩⟩, .regular ⟨.polynomial 58,[20, 234, 257, 6, 43, 237, 42],⟨areaIndex (1,8,9),true,(155071/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(155071/500000)⟩, ⟨areaIndex (0,8,9),true,(217061/1000000)⟩, ⟨areaIndex (1,7,9),true,(246423/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(12533/125000)⟩, ⟨areaIndex (0,4,8),true,(146067/1000000)⟩, ⟨areaIndex (1,3,8),true,(67779/500000)⟩,
   ⟨areaIndex (1,4,8),true,(104767/500000)⟩, ⟨areaIndex (2,8,9),true,(1769/12500)⟩, ⟨areaIndex (2,5,8),true,(29083/200000)⟩,
   ⟨areaIndex (3,5,8),true,(87283/500000)⟩, ⟨areaIndex (0,2,8),true,(12221/62500)⟩, ⟨areaIndex (0,2,4),true,(7729/25000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 65,[267, 40, 9],⟨areaIndex (0,3,5),true,(43661/100000)⟩⟩, .regular ⟨.polynomial 59,[7, 1, 239],⟨areaIndex (1,4,9),true,(153169/250000)⟩⟩,
   .regular ⟨.polynomial 45,[256, 16, 247],⟨areaIndex (2,3,8),true,(74283/250000)⟩⟩, .regular ⟨.polynomial 60,[254, 17, 6],⟨areaIndex (2,4,7),true,(76099/250000)⟩⟩,
   .regular ⟨.polynomial 20,[255, 11, 242],⟨areaIndex (2,4,9),true,(2047/6250)⟩⟩, .regular ⟨.polynomial 61,[250, 249, 17],⟨areaIndex (3,8,9),true,(35517/125000)⟩⟩,
   .regular ⟨.polynomial 62,[243, 241, 18],⟨areaIndex (5,7,9),true,(35517/125000)⟩⟩, .regular ⟨.polynomial 25,[29],⟨areaIndex (1,2,5),true,(220631/500000)⟩⟩,
   .regular ⟨.polynomial 27,[35],⟨areaIndex (2,4,5),false,(60137/200000)⟩⟩, .regular ⟨.polynomial 27,[26],⟨areaIndex (2,3,4),false,(416299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[238, 264, 269, 42, 2, 197],⟨areaIndex (2,5,7),false,(302391/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[236, 45, 17, 16, 286, 10, 277],⟨areaIndex (0,5,8),true,(173507/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(173507/1000000)⟩, ⟨areaIndex (2,5,7),false,(302391/500000)⟩, ⟨areaIndex (2,3,4),false,(416299/500000)⟩,
   ⟨areaIndex (2,4,5),false,(60137/200000)⟩, ⟨areaIndex (1,2,5),true,(220631/500000)⟩, ⟨areaIndex (5,7,9),true,(35517/125000)⟩,
   ⟨areaIndex (3,8,9),true,(35517/125000)⟩, ⟨areaIndex (2,4,9),true,(2047/6250)⟩, ⟨areaIndex (2,4,7),true,(76099/250000)⟩,
   ⟨areaIndex (2,3,8),true,(74283/250000)⟩, ⟨areaIndex (1,4,9),true,(153169/250000)⟩, ⟨areaIndex (0,3,5),true,(43661/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[235, 256, 14, 271, 49, 279, 13],⟨areaIndex (0,7,8),true,(11113/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[3, 32, 9, 267, 3],⟨areaIndex (2,4,7),false,(550479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[4, 48, 265, 11, 292, 291, 290],⟨areaIndex (0,1,8),true,(106271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[5, 49, 266, 12, 234, 208],⟨areaIndex (3,8,9),false,(24289/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[6, 50, 267, 13, 7, 206],⟨areaIndex (4,5,8),false,(22573/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[6, 254, 31, 25, 44, 264, 36],⟨areaIndex (3,4,8),true,(104673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[209, 11, 262, 160, 44, 34, 288],⟨areaIndex (0,2,7),true,(112701/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[210, 12, 263, 161, 41, 11, 281],⟨areaIndex (1,2,7),true,(12993/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[211, 13, 264, 162, 210, 213],⟨areaIndex (3,4,7),false,(335111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[212, 256, 15, 30, 43, 13, 283],⟨areaIndex (1,2,8),true,(12993/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[213, 257, 16, 31, 212, 215],⟨areaIndex (3,4,8),false,(380309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[7, 35, 267, 268, 270, 265, 264],⟨areaIndex (4,5,7),true,(4019/31250)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(4019/31250)⟩, ⟨areaIndex (3,4,8),false,(380309/1000000)⟩, ⟨areaIndex (1,2,8),true,(12993/50000)⟩,
   ⟨areaIndex (3,4,7),false,(335111/1000000)⟩, ⟨areaIndex (1,2,7),true,(12993/50000)⟩, ⟨areaIndex (0,2,7),true,(112701/500000)⟩,
   ⟨areaIndex (3,4,8),true,(104673/500000)⟩, ⟨areaIndex (4,5,8),false,(22573/125000)⟩, ⟨areaIndex (3,8,9),false,(24289/50000)⟩,
   ⟨areaIndex (0,1,8),true,(106271/1000000)⟩, ⟨areaIndex (2,4,7),false,(550479/1000000)⟩, ⟨areaIndex (0,7,8),true,(11113/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 47,[269, 27],⟨areaIndex (2,3,4),true,(350057/500000)⟩⟩, .regular ⟨.polynomial 28,[6, 293, 279],⟨areaIndex (0,2,3),true,(205701/500000)⟩⟩,
   .regular ⟨.polynomial 48,[293, 30, 8],⟨areaIndex (0,3,4),true,(448413/1000000)⟩⟩, .regular ⟨.polynomial 29,[294, 15, 36],⟨areaIndex (0,3,5),true,(441073/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 15, 265],⟨areaIndex (0,5,7),true,(377637/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 288, 283],⟨areaIndex (1,2,3),true,(22293/50000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 47, 22, 5, 217],⟨areaIndex (1,2,4),true,(422901/1000000)⟩⟩, .regular ⟨.polynomial 63,[23, 26, 293, 48, 258],⟨areaIndex (2,5,9),true,(206333/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[293, 286, 291, 7, 260],⟨areaIndex (3,4,7),true,(94613/500000)⟩⟩, .regular ⟨.polynomial 7,[8, 279, 252, 223, 220],⟨areaIndex (3,4,9),true,(451893/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 275, 292, 29, 256],⟨areaIndex (2,4,5),true,(85321/500000)⟩⟩, .regular ⟨.polynomial 37,[310, 290, 7, 27, 259],⟨areaIndex (0,2,5),true,(261743/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(261743/1000000)⟩, ⟨areaIndex (2,4,5),true,(85321/500000)⟩, ⟨areaIndex (3,4,9),true,(451893/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(94613/500000)⟩, ⟨areaIndex (2,5,9),true,(206333/1000000)⟩, ⟨areaIndex (1,2,4),true,(422901/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(22293/50000)⟩, ⟨areaIndex (0,5,7),true,(377637/1000000)⟩, ⟨areaIndex (0,3,5),true,(441073/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(448413/1000000)⟩, ⟨areaIndex (0,2,3),true,(205701/500000)⟩, ⟨areaIndex (2,3,4),true,(350057/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 67,[28, 277, 294, 4, 27],⟨areaIndex (1,5,9),true,(481967/1000000)⟩⟩, .regular ⟨.polynomial 66,[291, 40, 33, 282, 16],⟨areaIndex (2,7,8),true,(112301/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 276, 289, 32, 15],⟨areaIndex (2,8,9),true,(71071/500000)⟩⟩, .regular ⟨.polynomial 50,[42, 274, 277, 276, 22],⟨areaIndex (7,8,9),true,(9953/100000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 306, 295, 316, 32, 13, 264],⟨areaIndex (0,2,4),true,(315789/1000000)⟩⟩, .regular ⟨.polynomial 38,[11, 45, 16, 26, 10, 308, 266],⟨areaIndex (0,2,8),true,(39999/200000)⟩⟩,
   .regular ⟨.polynomial 64,[184, 293, 279, 17, 287, 7, 28],⟨areaIndex (3,5,8),true,(177117/1000000)⟩⟩, .regular ⟨.polynomial 52,[301, 4, 284, 21, 6, 294, 265],⟨areaIndex (2,5,8),true,(147989/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[295, 288, 282, 298, 39, 289, 23],⟨areaIndex (2,8,9),true,(8907/62500)⟩⟩, .regular ⟨.polynomial 14,[15, 287, 194, 296, 37, 27, 232],⟨areaIndex (1,4,8),true,(106159/500000)⟩⟩,
   .regular ⟨.polynomial 55,[323, 284, 313, 44, 31, 12, 275],⟨areaIndex (1,3,8),true,(137397/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 284, 298, 18, 5, 23, 36],⟨areaIndex (0,4,8),true,(3729/25000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(3729/25000)⟩, ⟨areaIndex (1,3,8),true,(137397/1000000)⟩, ⟨areaIndex (1,4,8),true,(106159/500000)⟩,
   ⟨areaIndex (2,8,9),true,(8907/62500)⟩, ⟨areaIndex (2,5,8),true,(147989/1000000)⟩, ⟨areaIndex (3,5,8),true,(177117/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(39999/200000)⟩, ⟨areaIndex (0,2,4),true,(315789/1000000)⟩, ⟨areaIndex (7,8,9),true,(9953/100000)⟩,
   ⟨areaIndex (2,8,9),true,(71071/500000)⟩, ⟨areaIndex (2,7,8),true,(112301/1000000)⟩, ⟨areaIndex (1,5,9),true,(481967/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 56,[23, 285, 295, 10, 13, 293, 235],⟨areaIndex (4,7,8),true,(50399/500000)⟩⟩, .regular ⟨.polynomial 17,[19, 42, 198, 297, 41, 293, 236],⟨areaIndex (1,7,9),true,(249673/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 285, 316, 5, 14, 288, 41],⟨areaIndex (0,8,9),true,(44541/200000)⟩⟩, .regular ⟨.polynomial 58,[20, 286, 309, 6, 43, 289, 42],⟨areaIndex (1,8,9),true,(2539/8000)⟩⟩,
   .regular ⟨.polynomial 65,[319, 40, 9],⟨areaIndex (0,3,5),true,(55453/125000)⟩⟩, .regular ⟨.polynomial 59,[7, 1, 291],⟨areaIndex (1,4,9),true,(622693/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[308, 16, 299],⟨areaIndex (2,3,8),true,(298301/1000000)⟩⟩, .regular ⟨.polynomial 60,[306, 17, 6],⟨areaIndex (2,4,7),true,(306099/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[307, 11, 294],⟨areaIndex (2,4,9),true,(5133/15625)⟩⟩, .regular ⟨.polynomial 61,[302, 301, 17],⟨areaIndex (3,8,9),true,(28553/100000)⟩⟩,
   .regular ⟨.polynomial 62,[295, 293, 18],⟨areaIndex (5,7,9),true,(28553/100000)⟩⟩, .regular ⟨.polynomial 25,[29],⟨areaIndex (1,2,5),true,(22293/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(22293/50000)⟩, ⟨areaIndex (5,7,9),true,(28553/100000)⟩, ⟨areaIndex (3,8,9),true,(28553/100000)⟩,
   ⟨areaIndex (2,4,9),true,(5133/15625)⟩, ⟨areaIndex (2,4,7),true,(306099/1000000)⟩, ⟨areaIndex (2,3,8),true,(298301/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(622693/1000000)⟩, ⟨areaIndex (0,3,5),true,(55453/125000)⟩, ⟨areaIndex (1,8,9),true,(2539/8000)⟩,
   ⟨areaIndex (0,8,9),true,(44541/200000)⟩, ⟨areaIndex (1,7,9),true,(249673/1000000)⟩, ⟨areaIndex (4,7,8),true,(50399/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 27,[35],⟨areaIndex (2,4,5),false,(149943/500000)⟩⟩, .regular ⟨.polynomial 27,[26],⟨areaIndex (2,3,4),false,(414679/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[290, 316, 321, 42, 2, 249],⟨areaIndex (2,5,7),false,(302083/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[288, 45, 17, 16, 338, 10, 329],⟨areaIndex (0,5,8),true,(88121/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[287, 308, 14, 323, 49, 331, 13],⟨areaIndex (0,7,8),true,(111889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[3, 32, 9, 319, 3],⟨areaIndex (2,4,7),false,(136783/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[4, 48, 317, 11, 344, 343, 342],⟨areaIndex (0,1,8),true,(5317/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[5, 49, 318, 12, 286, 260],⟨areaIndex (3,8,9),false,(485069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[6, 50, 319, 13, 7, 258],⟨areaIndex (4,5,8),false,(179269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[6, 306, 31, 25, 44, 316, 36],⟨areaIndex (3,4,8),true,(26253/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[261, 11, 314, 212, 44, 34, 340],⟨areaIndex (0,2,7),true,(45687/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[262, 12, 315, 213, 41, 11, 333],⟨areaIndex (1,2,7),true,(8209/31250)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(8209/31250)⟩, ⟨areaIndex (0,2,7),true,(45687/200000)⟩, ⟨areaIndex (3,4,8),true,(26253/125000)⟩,
   ⟨areaIndex (4,5,8),false,(179269/1000000)⟩, ⟨areaIndex (3,8,9),false,(485069/1000000)⟩, ⟨areaIndex (0,1,8),true,(5317/50000)⟩,
   ⟨areaIndex (2,4,7),false,(136783/250000)⟩, ⟨areaIndex (0,7,8),true,(111889/1000000)⟩, ⟨areaIndex (0,5,8),true,(88121/500000)⟩,
   ⟨areaIndex (2,5,7),false,(302083/500000)⟩, ⟨areaIndex (2,3,4),false,(414679/500000)⟩, ⟨areaIndex (2,4,5),false,(149943/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[263, 13, 316, 214, 262, 265],⟨areaIndex (3,4,7),false,(167023/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[264, 308, 15, 30, 43, 13, 335],⟨areaIndex (1,2,8),true,(8209/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[265, 309, 16, 31, 264, 267],⟨areaIndex (3,4,8),false,(189787/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[7, 35, 319, 320, 322, 317, 316],⟨areaIndex (4,5,7),true,(6433/50000)⟩⟩,
   .regular ⟨.polynomial 47,[321, 27],⟨areaIndex (2,3,4),true,(87581/125000)⟩⟩, .regular ⟨.polynomial 28,[6, 345, 331],⟨areaIndex (0,2,3),true,(82887/200000)⟩⟩,
   .regular ⟨.polynomial 48,[345, 30, 8],⟨areaIndex (0,3,4),true,(56523/125000)⟩⟩, .regular ⟨.polynomial 29,[346, 15, 36],⟨areaIndex (0,3,5),true,(446359/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 15, 317],⟨areaIndex (0,5,7),true,(381131/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 340, 335],⟨areaIndex (1,2,3),true,(28043/62500)⟩⟩,
   .regular ⟨.polynomial 33,[0, 47, 22, 5, 269],⟨areaIndex (1,2,4),true,(428837/1000000)⟩⟩, .regular ⟨.polynomial 63,[23, 26, 345, 48, 310],⟨areaIndex (2,5,9),true,(13077/62500)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(13077/62500)⟩, ⟨areaIndex (1,2,4),true,(428837/1000000)⟩, ⟨areaIndex (1,2,3),true,(28043/62500)⟩,
   ⟨areaIndex (0,5,7),true,(381131/1000000)⟩, ⟨areaIndex (0,3,5),true,(446359/1000000)⟩, ⟨areaIndex (0,3,4),true,(56523/125000)⟩,
   ⟨areaIndex (0,2,3),true,(82887/200000)⟩, ⟨areaIndex (2,3,4),true,(87581/125000)⟩, ⟨areaIndex (4,5,7),true,(6433/50000)⟩,
   ⟨areaIndex (3,4,8),false,(189787/500000)⟩, ⟨areaIndex (1,2,8),true,(8209/31250)⟩, ⟨areaIndex (3,4,7),false,(167023/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 5,[345, 338, 343, 7, 312],⟨areaIndex (3,4,7),true,(94649/500000)⟩⟩, .regular ⟨.polynomial 7,[8, 331, 304, 275, 272],⟨areaIndex (3,4,9),true,(226151/500000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 327, 344, 29, 308],⟨areaIndex (2,4,5),true,(172611/1000000)⟩⟩, .regular ⟨.polynomial 37,[362, 342, 7, 27, 311],⟨areaIndex (0,2,5),true,(266171/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[28, 329, 346, 4, 27],⟨areaIndex (1,5,9),true,(488551/1000000)⟩⟩, .regular ⟨.polynomial 66,[343, 40, 33, 334, 16],⟨areaIndex (2,7,8),true,(56641/500000)⟩⟩,
   .regular ⟨.polynomial 10,[35, 328, 341, 32, 15],⟨areaIndex (2,8,9),true,(28609/200000)⟩⟩, .regular ⟨.polynomial 50,[42, 326, 329, 328, 22],⟨areaIndex (7,8,9),true,(100537/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 358, 347, 368, 32, 13, 316],⟨areaIndex (0,2,4),true,(159917/500000)⟩⟩, .regular ⟨.polynomial 38,[11, 45, 16, 26, 10, 360, 318],⟨areaIndex (0,2,8),true,(25343/125000)⟩⟩,
   .regular ⟨.polynomial 64,[236, 345, 331, 17, 339, 7, 28],⟨areaIndex (3,5,8),true,(89313/500000)⟩⟩, .regular ⟨.polynomial 52,[353, 4, 336, 21, 6, 346, 317],⟨areaIndex (2,5,8),true,(74831/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(74831/500000)⟩, ⟨areaIndex (3,5,8),true,(89313/500000)⟩, ⟨areaIndex (0,2,8),true,(25343/125000)⟩,
   ⟨areaIndex (0,2,4),true,(159917/500000)⟩, ⟨areaIndex (7,8,9),true,(100537/1000000)⟩, ⟨areaIndex (2,8,9),true,(28609/200000)⟩,
   ⟨areaIndex (2,7,8),true,(56641/500000)⟩, ⟨areaIndex (1,5,9),true,(488551/1000000)⟩, ⟨areaIndex (0,2,5),true,(266171/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(172611/1000000)⟩, ⟨areaIndex (3,4,9),true,(226151/500000)⟩, ⟨areaIndex (3,4,7),true,(94649/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 40,[347, 340, 334, 350, 39, 341, 23],⟨areaIndex (2,8,9),true,(71621/500000)⟩⟩, .regular ⟨.polynomial 14,[15, 339, 246, 348, 37, 27, 284],⟨areaIndex (1,4,8),true,(214003/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[375, 336, 365, 44, 31, 12, 327],⟨areaIndex (1,3,8),true,(6927/50000)⟩⟩, .regular ⟨.polynomial 42,[6, 336, 350, 18, 5, 23, 36],⟨areaIndex (0,4,8),true,(6043/40000)⟩⟩,
   .regular ⟨.polynomial 56,[23, 337, 347, 10, 13, 345, 287],⟨areaIndex (4,7,8),true,(20231/200000)⟩⟩, .regular ⟨.polynomial 17,[19, 42, 250, 349, 41, 345, 288],⟨areaIndex (1,7,9),true,(6293/25000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 337, 368, 5, 14, 340, 41],⟨areaIndex (0,8,9),true,(28269/125000)⟩⟩, .regular ⟨.polynomial 58,[20, 338, 361, 6, 43, 341, 42],⟨areaIndex (1,8,9),true,(20109/62500)⟩⟩,
   .regular ⟨.polynomial 65,[371, 40, 9],⟨areaIndex (0,3,5),true,(111967/250000)⟩⟩, .regular ⟨.polynomial 59,[7, 1, 343],⟨areaIndex (1,4,9),true,(628747/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[360, 16, 351],⟨areaIndex (2,3,8),true,(149641/500000)⟩⟩, .regular ⟨.polynomial 60,[358, 17, 6],⟨areaIndex (2,4,7),true,(307437/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(307437/1000000)⟩, ⟨areaIndex (2,3,8),true,(149641/500000)⟩, ⟨areaIndex (1,4,9),true,(628747/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(111967/250000)⟩, ⟨areaIndex (1,8,9),true,(20109/62500)⟩, ⟨areaIndex (0,8,9),true,(28269/125000)⟩,
   ⟨areaIndex (1,7,9),true,(6293/25000)⟩, ⟨areaIndex (4,7,8),true,(20231/200000)⟩, ⟨areaIndex (0,4,8),true,(6043/40000)⟩,
   ⟨areaIndex (1,3,8),true,(6927/50000)⟩, ⟨areaIndex (1,4,8),true,(214003/1000000)⟩, ⟨areaIndex (2,8,9),true,(71621/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 20,[359, 11, 346],⟨areaIndex (2,4,9),true,(164621/500000)⟩⟩, .regular ⟨.polynomial 61,[354, 353, 17],⟨areaIndex (3,8,9),true,(286537/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[347, 345, 18],⟨areaIndex (5,7,9),true,(286537/1000000)⟩⟩, .regular ⟨.polynomial 25,[29],⟨areaIndex (1,2,5),true,(28043/62500)⟩⟩,
   .regular ⟨.polynomial 27,[35],⟨areaIndex (2,4,5),false,(37419/125000)⟩⟩, .regular ⟨.polynomial 27,[26],⟨areaIndex (2,3,4),false,(827389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[342, 368, 373, 42, 2, 301],⟨areaIndex (2,5,7),false,(603787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[340, 45, 17, 16, 390, 10, 381],⟨areaIndex (0,5,8),true,(88959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[339, 360, 14, 375, 49, 383, 13],⟨areaIndex (0,7,8),true,(112353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[3, 32, 9, 371, 3],⟨areaIndex (2,4,7),false,(545091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[4, 48, 369, 11, 396, 395, 394],⟨areaIndex (0,1,8),true,(106387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[5, 49, 370, 12, 338, 312],⟨areaIndex (3,8,9),false,(96927/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(96927/200000)⟩, ⟨areaIndex (0,1,8),true,(106387/1000000)⟩, ⟨areaIndex (2,4,7),false,(545091/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(112353/1000000)⟩, ⟨areaIndex (0,5,8),true,(88959/500000)⟩, ⟨areaIndex (2,5,7),false,(603787/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(827389/1000000)⟩, ⟨areaIndex (2,4,5),false,(37419/125000)⟩, ⟨areaIndex (1,2,5),true,(28043/62500)⟩,
   ⟨areaIndex (5,7,9),true,(286537/1000000)⟩, ⟨areaIndex (3,8,9),true,(286537/1000000)⟩, ⟨areaIndex (2,4,9),true,(164621/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[6, 50, 371, 13, 7, 310],⟨areaIndex (4,5,8),false,(89173/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[6, 358, 31, 25, 44, 368, 36],⟨areaIndex (3,4,8),true,(6577/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[313, 11, 366, 264, 44, 34, 392],⟨areaIndex (0,2,7),true,(23047/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[314, 12, 367, 265, 41, 11, 385],⟨areaIndex (1,2,7),true,(264503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[315, 13, 368, 266, 314, 317],⟨areaIndex (3,4,7),false,(333277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[316, 360, 15, 30, 43, 13, 387],⟨areaIndex (1,2,8),true,(264503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[317, 361, 16, 31, 316, 319],⟨areaIndex (3,4,8),false,(379043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[7, 35, 371, 372, 374, 369, 368],⟨areaIndex (4,5,7),true,(32173/250000)⟩⟩,
   .regular ⟨.polynomial 47,[373, 27],⟨areaIndex (2,3,4),true,(140201/200000)⟩⟩, .regular ⟨.polynomial 28,[6, 397, 383],⟨areaIndex (0,2,3),true,(41647/100000)⟩⟩,
   .regular ⟨.polynomial 48,[397, 30, 8],⟨areaIndex (0,3,4),true,(454539/1000000)⟩⟩, .regular ⟨.polynomial 29,[398, 15, 36],⟨areaIndex (0,3,5),true,(56193/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(56193/125000)⟩, ⟨areaIndex (0,3,4),true,(454539/1000000)⟩, ⟨areaIndex (0,2,3),true,(41647/100000)⟩,
   ⟨areaIndex (2,3,4),true,(140201/200000)⟩, ⟨areaIndex (4,5,7),true,(32173/250000)⟩, ⟨areaIndex (3,4,8),false,(379043/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(264503/1000000)⟩, ⟨areaIndex (3,4,7),false,(333277/1000000)⟩, ⟨areaIndex (1,2,7),true,(264503/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(23047/100000)⟩, ⟨areaIndex (3,4,8),true,(6577/31250)⟩, ⟨areaIndex (4,5,8),false,(89173/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 30,[16, 15, 369],⟨areaIndex (0,5,7),true,(383271/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 392, 387],⟨areaIndex (1,2,3),true,(450503/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 47, 22, 5, 321],⟨areaIndex (1,2,4),true,(216259/500000)⟩⟩, .regular ⟨.polynomial 63,[23, 26, 397, 48, 362],⟨areaIndex (2,5,9),true,(13193/62500)⟩⟩,
   .regular ⟨.polynomial 5,[397, 390, 395, 7, 364],⟨areaIndex (3,4,7),true,(37869/200000)⟩⟩, .regular ⟨.polynomial 7,[8, 383, 356, 327, 324],⟨areaIndex (3,4,9),true,(18103/40000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 379, 396, 29, 360],⟨areaIndex (2,4,5),true,(86923/500000)⟩⟩, .regular ⟨.polynomial 37,[414, 394, 7, 27, 363],⟨areaIndex (0,2,5),true,(26889/100000)⟩⟩,
   .regular ⟨.polynomial 67,[28, 381, 398, 4, 27],⟨areaIndex (1,5,9),true,(492713/1000000)⟩⟩, .regular ⟨.polynomial 66,[395, 40, 33, 386, 16],⟨areaIndex (2,7,8),true,(3563/31250)⟩⟩,
   .regular ⟨.polynomial 10,[35, 380, 393, 32, 15],⟨areaIndex (2,8,9),true,(143733/1000000)⟩⟩, .regular ⟨.polynomial 50,[42, 378, 381, 380, 22],⟨areaIndex (7,8,9),true,(101243/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(101243/1000000)⟩, ⟨areaIndex (2,8,9),true,(143733/1000000)⟩, ⟨areaIndex (2,7,8),true,(3563/31250)⟩,
   ⟨areaIndex (1,5,9),true,(492713/1000000)⟩, ⟨areaIndex (0,2,5),true,(26889/100000)⟩, ⟨areaIndex (2,4,5),true,(86923/500000)⟩,
   ⟨areaIndex (3,4,9),true,(18103/40000)⟩, ⟨areaIndex (3,4,7),true,(37869/200000)⟩, ⟨areaIndex (2,5,9),true,(13193/62500)⟩,
   ⟨areaIndex (1,2,4),true,(216259/500000)⟩, ⟨areaIndex (1,2,3),true,(450503/1000000)⟩, ⟨areaIndex (0,5,7),true,(383271/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 51,[10, 410, 399, 420, 32, 13, 368],⟨areaIndex (0,2,4),true,(80591/250000)⟩⟩, .regular ⟨.polynomial 38,[11, 45, 16, 26, 10, 412, 370],⟨areaIndex (0,2,8),true,(204473/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[288, 397, 383, 17, 391, 7, 28],⟨areaIndex (3,5,8),true,(179567/1000000)⟩⟩, .regular ⟨.polynomial 52,[405, 4, 388, 21, 6, 398, 369],⟨areaIndex (2,5,8),true,(150743/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[399, 392, 386, 402, 39, 393, 23],⟨areaIndex (2,8,9),true,(4493/31250)⟩⟩, .regular ⟨.polynomial 14,[15, 391, 298, 400, 37, 27, 336],⟨areaIndex (1,4,8),true,(215061/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[427, 388, 417, 44, 31, 12, 379],⟨areaIndex (1,3,8),true,(139237/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 388, 402, 18, 5, 23, 36],⟨areaIndex (0,4,8),true,(152269/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[23, 389, 399, 10, 13, 397, 339],⟨areaIndex (4,7,8),true,(50697/500000)⟩⟩, .regular ⟨.polynomial 17,[19, 42, 302, 401, 41, 397, 340],⟨areaIndex (1,7,9),true,(253081/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 389, 420, 5, 14, 392, 41],⟨areaIndex (0,8,9),true,(3568/15625)⟩⟩, .regular ⟨.polynomial 58,[20, 390, 413, 6, 43, 393, 42],⟨areaIndex (1,8,9),true,(324529/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(324529/1000000)⟩, ⟨areaIndex (0,8,9),true,(3568/15625)⟩, ⟨areaIndex (1,7,9),true,(253081/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(50697/500000)⟩, ⟨areaIndex (0,4,8),true,(152269/1000000)⟩, ⟨areaIndex (1,3,8),true,(139237/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(215061/1000000)⟩, ⟨areaIndex (2,8,9),true,(4493/31250)⟩, ⟨areaIndex (2,5,8),true,(150743/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(179567/1000000)⟩, ⟨areaIndex (0,2,8),true,(204473/1000000)⟩, ⟨areaIndex (0,2,4),true,(80591/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 65,[423, 40, 9],⟨areaIndex (0,3,5),true,(90097/200000)⟩⟩, .regular ⟨.polynomial 59,[7, 1, 395],⟨areaIndex (1,4,9),true,(63259/100000)⟩⟩,
   .regular ⟨.polynomial 45,[412, 16, 403],⟨areaIndex (2,3,8),true,(18751/62500)⟩⟩, .regular ⟨.polynomial 60,[410, 17, 6],⟨areaIndex (2,4,7),true,(30841/100000)⟩⟩,
   .regular ⟨.polynomial 20,[411, 11, 398],⟨areaIndex (2,4,9),true,(20611/62500)⟩⟩, .regular ⟨.polynomial 68,[13, 19, 398],⟨areaIndex (2,5,7),true,(357759/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[407, 406, 18],⟨areaIndex (3,8,9),true,(287243/1000000)⟩⟩, .regular ⟨.polynomial 62,[400, 398, 19],⟨areaIndex (5,7,9),true,(287243/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[30],⟨areaIndex (1,2,5),true,(450503/1000000)⟩⟩, .regular ⟨.polynomial 27,[36],⟨areaIndex (2,4,5),false,(59799/200000)⟩⟩,
   .regular ⟨.polynomial 27,[27],⟨areaIndex (2,3,4),false,(413077/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[395, 421, 426, 43, 2, 354],⟨areaIndex (2,5,7),false,(75443/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(75443/125000)⟩, ⟨areaIndex (2,3,4),false,(413077/500000)⟩, ⟨areaIndex (2,4,5),false,(59799/200000)⟩,
   ⟨areaIndex (1,2,5),true,(450503/1000000)⟩, ⟨areaIndex (5,7,9),true,(287243/1000000)⟩, ⟨areaIndex (3,8,9),true,(287243/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(357759/1000000)⟩, ⟨areaIndex (2,4,9),true,(20611/62500)⟩, ⟨areaIndex (2,4,7),true,(30841/100000)⟩,
   ⟨areaIndex (2,3,8),true,(18751/62500)⟩, ⟨areaIndex (1,4,9),true,(63259/100000)⟩, ⟨areaIndex (0,3,5),true,(90097/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[393, 46, 18, 17, 443, 11, 434],⟨areaIndex (0,5,8),true,(178967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[392, 413, 15, 428, 50, 436, 14],⟨areaIndex (0,7,8),true,(2253/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[3, 33, 10, 424, 3],⟨areaIndex (2,4,7),false,(543809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[4, 49, 422, 12, 449, 448, 447],⟨areaIndex (0,1,8),true,(53209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[5, 50, 423, 13, 391, 365],⟨areaIndex (3,8,9),false,(242179/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[6, 51, 424, 14, 7, 363],⟨areaIndex (4,5,8),false,(11107/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[361, 316, 12, 428, 452, 451, 449],⟨areaIndex (0,1,7),true,(24773/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 412, 33, 27, 46, 422, 38],⟨areaIndex (3,4,8),true,(843/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[367, 12, 420, 318, 46, 36, 446],⟨areaIndex (0,2,7),true,(115911/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[368, 13, 421, 319, 43, 12, 439],⟨areaIndex (1,2,7),true,(265699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[369, 14, 422, 320, 368, 371],⟨areaIndex (3,4,7),false,(166369/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[370, 414, 16, 32, 45, 14, 441],⟨areaIndex (1,2,8),true,(265699/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(265699/1000000)⟩, ⟨areaIndex (3,4,7),false,(166369/500000)⟩, ⟨areaIndex (1,2,7),true,(265699/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(115911/500000)⟩, ⟨areaIndex (3,4,8),true,(843/4000)⟩, ⟨areaIndex (0,1,7),true,(24773/200000)⟩,
   ⟨areaIndex (4,5,8),false,(11107/62500)⟩, ⟨areaIndex (3,8,9),false,(242179/500000)⟩, ⟨areaIndex (0,1,8),true,(53209/500000)⟩,
   ⟨areaIndex (2,4,7),false,(543809/1000000)⟩, ⟨areaIndex (0,7,8),true,(2253/20000)⟩, ⟨areaIndex (0,5,8),true,(178967/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[371, 415, 17, 33, 370, 373],⟨areaIndex (3,4,8),false,(378671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[8, 37, 425, 426, 428, 423, 422],⟨areaIndex (4,5,7),true,(128713/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[427, 29],⟨areaIndex (2,3,4),true,(175311/250000)⟩⟩, .regular ⟨.polynomial 28,[6, 451, 437],⟨areaIndex (0,2,3),true,(208911/500000)⟩⟩,
   .regular ⟨.polynomial 48,[451, 32, 8],⟨areaIndex (0,3,4),true,(456019/1000000)⟩⟩, .regular ⟨.polynomial 29,[452, 16, 38],⟨areaIndex (0,3,5),true,(225767/500000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 16, 423],⟨areaIndex (0,5,7),true,(384617/1000000)⟩⟩, .regular ⟨.polynomial 31,[9, 446, 441],⟨areaIndex (1,2,3),true,(451699/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 49, 23, 5, 375],⟨areaIndex (1,2,4),true,(217441/500000)⟩⟩, .regular ⟨.polynomial 63,[24, 28, 451, 50, 416],⟨areaIndex (2,5,9),true,(53079/250000)⟩⟩,
   .regular ⟨.polynomial 5,[451, 444, 449, 7, 418],⟨areaIndex (3,4,7),true,(94689/500000)⟩⟩, .regular ⟨.polynomial 7,[8, 437, 410, 381, 378],⟨areaIndex (3,4,9),true,(226379/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(226379/500000)⟩, ⟨areaIndex (3,4,7),true,(94689/500000)⟩, ⟨areaIndex (2,5,9),true,(53079/250000)⟩,
   ⟨areaIndex (1,2,4),true,(217441/500000)⟩, ⟨areaIndex (1,2,3),true,(451699/1000000)⟩, ⟨areaIndex (0,5,7),true,(384617/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(225767/500000)⟩, ⟨areaIndex (0,3,4),true,(456019/1000000)⟩, ⟨areaIndex (0,2,3),true,(208911/500000)⟩,
   ⟨areaIndex (2,3,4),true,(175311/250000)⟩, ⟨areaIndex (4,5,7),true,(128713/1000000)⟩, ⟨areaIndex (3,4,8),false,(378671/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 36,[3, 433, 450, 31, 414],⟨areaIndex (2,4,5),true,(174647/1000000)⟩⟩, .regular ⟨.polynomial 37,[468, 448, 7, 28, 417],⟨areaIndex (0,2,5),true,(270619/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[29, 435, 452, 4, 28],⟨areaIndex (1,5,9),true,(495429/1000000)⟩⟩, .regular ⟨.polynomial 66,[449, 42, 35, 440, 16],⟨areaIndex (2,7,8),true,(114539/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 434, 447, 33, 15],⟨areaIndex (2,8,9),true,(36057/250000)⟩⟩, .regular ⟨.polynomial 50,[44, 432, 435, 434, 23],⟨areaIndex (7,8,9),true,(10173/100000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 464, 453, 474, 33, 13, 422],⟨areaIndex (0,2,4),true,(161991/500000)⟩⟩, .regular ⟨.polynomial 38,[11, 47, 16, 27, 10, 466, 424],⟨areaIndex (0,2,8),true,(205577/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[342, 451, 437, 17, 445, 7, 29],⟨areaIndex (3,5,8),true,(22521/125000)⟩⟩, .regular ⟨.polynomial 52,[459, 4, 442, 21, 6, 452, 423],⟨areaIndex (2,5,8),true,(151457/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 444, 351, 453, 37, 26, 389],⟨areaIndex (1,4,8),true,(215747/1000000)⟩⟩, .regular ⟨.polynomial 55,[480, 441, 470, 45, 31, 11, 432],⟨areaIndex (1,3,8),true,(139681/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(139681/1000000)⟩, ⟨areaIndex (1,4,8),true,(215747/1000000)⟩, ⟨areaIndex (2,5,8),true,(151457/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(22521/125000)⟩, ⟨areaIndex (0,2,8),true,(205577/1000000)⟩, ⟨areaIndex (0,2,4),true,(161991/500000)⟩,
   ⟨areaIndex (7,8,9),true,(10173/100000)⟩, ⟨areaIndex (2,8,9),true,(36057/250000)⟩, ⟨areaIndex (2,7,8),true,(114539/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(495429/1000000)⟩, ⟨areaIndex (0,2,5),true,(270619/1000000)⟩, ⟨areaIndex (2,4,5),true,(174647/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 42,[5, 441, 455, 17, 4, 22, 36],⟨areaIndex (0,4,8),true,(153029/1000000)⟩⟩, .regular ⟨.polynomial 56,[22, 442, 452, 9, 12, 450, 392],⟨areaIndex (4,7,8),true,(50777/500000)⟩⟩,
   .regular ⟨.polynomial 17,[18, 42, 355, 454, 41, 450, 393],⟨areaIndex (1,7,9),true,(253997/1000000)⟩⟩, .regular ⟨.polynomial 57,[8, 442, 473, 10, 13, 445, 41],⟨areaIndex (0,8,9),true,(114903/500000)⟩⟩,
   .regular ⟨.polynomial 65,[475, 39, 7],⟨areaIndex (0,3,5),true,(90427/200000)⟩⟩, .regular ⟨.polynomial 69,[470, 468, 30],⟨areaIndex (1,4,7),true,(236113/500000)⟩⟩,
   .regular ⟨.polynomial 45,[464, 14, 455],⟨areaIndex (2,3,8),true,(300539/1000000)⟩⟩, .regular ⟨.polynomial 60,[462, 15, 5],⟨areaIndex (2,4,7),true,(309093/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[463, 15, 450],⟨areaIndex (2,4,9),true,(82557/250000)⟩⟩, .regular ⟨.polynomial 61,[458, 457, 15],⟨areaIndex (3,8,9),true,(28773/100000)⟩⟩,
   .regular ⟨.polynomial 62,[451, 449, 16],⟨areaIndex (5,7,9),true,(28773/100000)⟩⟩, .regular ⟨.polynomial 25,[27],⟨areaIndex (1,2,5),true,(451699/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(451699/1000000)⟩, ⟨areaIndex (5,7,9),true,(28773/100000)⟩, ⟨areaIndex (3,8,9),true,(28773/100000)⟩,
   ⟨areaIndex (2,4,9),true,(82557/250000)⟩, ⟨areaIndex (2,4,7),true,(309093/1000000)⟩, ⟨areaIndex (2,3,8),true,(300539/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(236113/500000)⟩, ⟨areaIndex (0,3,5),true,(90427/200000)⟩, ⟨areaIndex (0,8,9),true,(114903/500000)⟩,
   ⟨areaIndex (1,7,9),true,(253997/1000000)⟩, ⟨areaIndex (4,7,8),true,(50777/500000)⟩, ⟨areaIndex (0,4,8),true,(153029/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 27,[33],⟨areaIndex (2,4,5),false,(74689/250000)⟩⟩, .regular ⟨.polynomial 27,[24],⟨areaIndex (2,3,4),false,(825353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[449, 42, 13, 485, 43, 477, 8],⟨areaIndex (1,7,8),true,(35851/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[447, 473, 478, 41, 3, 406],⟨areaIndex (2,5,7),false,(75423/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[445, 44, 17, 16, 495, 11, 486],⟨areaIndex (0,5,8),true,(179639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[444, 465, 14, 480, 49, 488, 13],⟨areaIndex (0,7,8),true,(56423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[4, 31, 10, 476, 4],⟨areaIndex (2,4,7),false,(21719/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[5, 47, 474, 12, 501, 500, 499],⟨areaIndex (0,1,8),true,(2661/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[6, 48, 475, 13, 8, 373, 482],⟨areaIndex (1,5,8),true,(50659/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, false⟩,[7, 49, 476, 14, 444, 418],⟨areaIndex (3,8,9),false,(242089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[8, 50, 477, 15, 9, 416],⟨areaIndex (4,5,8),false,(554/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 464, 31, 25, 44, 474, 36],⟨areaIndex (3,4,8),true,(210941/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(210941/1000000)⟩, ⟨areaIndex (4,5,8),false,(554/3125)⟩, ⟨areaIndex (3,8,9),false,(242089/500000)⟩,
   ⟨areaIndex (1,5,8),true,(50659/200000)⟩, ⟨areaIndex (0,1,8),true,(2661/25000)⟩, ⟨areaIndex (2,4,7),false,(21719/40000)⟩,
   ⟨areaIndex (0,7,8),true,(56423/500000)⟩, ⟨areaIndex (0,5,8),true,(179639/1000000)⟩, ⟨areaIndex (2,5,7),false,(75423/125000)⟩,
   ⟨areaIndex (1,7,8),true,(35851/250000)⟩, ⟨areaIndex (2,3,4),false,(825353/1000000)⟩, ⟨areaIndex (2,4,5),false,(74689/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[419, 13, 472, 370, 44, 34, 498],⟨areaIndex (0,2,7),true,(232721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[420, 14, 473, 371, 41, 13, 491],⟨areaIndex (1,2,7),true,(133249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[421, 15, 474, 372, 420, 423],⟨areaIndex (3,4,7),false,(166183/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[422, 466, 17, 30, 43, 15, 493],⟨areaIndex (1,2,8),true,(133249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[423, 467, 18, 31, 422, 425],⟨areaIndex (3,4,8),false,(189207/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,4,5, false⟩,[7, 35, 477, 478, 480, 475, 474],⟨areaIndex (4,5,7),true,(64363/500000)⟩⟩,
   .regular ⟨.polynomial 47,[479, 28],⟨areaIndex (2,3,4),true,(175351/250000)⟩⟩, .regular ⟨.polynomial 28,[6, 503, 489],⟨areaIndex (0,2,3),true,(418721/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[503, 31, 8],⟨areaIndex (0,3,4),true,(45697/100000)⟩⟩, .regular ⟨.polynomial 29,[504, 16, 36],⟨areaIndex (0,3,5),true,(452807/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 16, 475],⟨areaIndex (0,5,7),true,(77097/200000)⟩⟩, .regular ⟨.polynomial 31,[9, 498, 493],⟨areaIndex (1,2,3),true,(226249/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(226249/500000)⟩, ⟨areaIndex (0,5,7),true,(77097/200000)⟩, ⟨areaIndex (0,3,5),true,(452807/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(45697/100000)⟩, ⟨areaIndex (0,2,3),true,(418721/1000000)⟩, ⟨areaIndex (2,3,4),true,(175351/250000)⟩,
   ⟨areaIndex (4,5,7),true,(64363/500000)⟩, ⟨areaIndex (3,4,8),false,(189207/500000)⟩, ⟨areaIndex (1,2,8),true,(133249/500000)⟩,
   ⟨areaIndex (3,4,7),false,(166183/500000)⟩, ⟨areaIndex (1,2,7),true,(133249/500000)⟩, ⟨areaIndex (0,2,7),true,(232721/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 70,[15, 21, 477],⟨areaIndex (1,5,7),true,(489699/1000000)⟩⟩, .regular ⟨.polynomial 33,[1, 48, 25, 6, 428],⟨areaIndex (1,2,4),true,(436439/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[26, 29, 504, 49, 469],⟨areaIndex (2,5,9),true,(3331/15625)⟩⟩, .regular ⟨.polynomial 5,[504, 497, 502, 8, 471],⟨areaIndex (3,4,7),true,(189399/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 485, 502, 31, 466],⟨areaIndex (2,4,5),true,(87593/500000)⟩⟩, .regular ⟨.polynomial 37,[520, 500, 7, 29, 469],⟨areaIndex (0,2,5),true,(54349/200000)⟩⟩,
   .regular ⟨.polynomial 67,[30, 487, 504, 3, 29],⟨areaIndex (1,5,9),true,(1989/4000)⟩⟩, .regular ⟨.polynomial 66,[501, 41, 35, 492, 16],⟨areaIndex (2,7,8),true,(114903/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 486, 499, 34, 15],⟨areaIndex (2,8,9),true,(72287/500000)⟩⟩, .regular ⟨.polynomial 50,[43, 484, 487, 486, 22],⟨areaIndex (7,8,9),true,(102061/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 516, 505, 526, 34, 13, 474],⟨areaIndex (0,2,4),true,(162521/500000)⟩⟩, .regular ⟨.polynomial 38,[11, 46, 16, 27, 9, 518, 476],⟨areaIndex (0,2,8),true,(25787/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(25787/125000)⟩, ⟨areaIndex (0,2,4),true,(162521/500000)⟩, ⟨areaIndex (7,8,9),true,(102061/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(72287/500000)⟩, ⟨areaIndex (2,7,8),true,(114903/1000000)⟩, ⟨areaIndex (1,5,9),true,(1989/4000)⟩,
   ⟨areaIndex (0,2,5),true,(54349/200000)⟩, ⟨areaIndex (2,4,5),true,(87593/500000)⟩, ⟨areaIndex (3,4,7),true,(189399/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(3331/15625)⟩, ⟨areaIndex (1,2,4),true,(436439/1000000)⟩, ⟨areaIndex (1,5,7),true,(489699/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 64,[394, 503, 489, 17, 497, 7, 29],⟨areaIndex (3,5,8),true,(45141/250000)⟩⟩, .regular ⟨.polynomial 52,[511, 4, 494, 21, 6, 504, 475],⟨areaIndex (2,5,8),true,(2374/15625)⟩⟩,
   .regular ⟨.polynomial 14,[14, 496, 403, 505, 38, 26, 441],⟨areaIndex (1,4,8),true,(108101/500000)⟩⟩, .regular ⟨.polynomial 42,[4, 492, 506, 16, 3, 21, 35],⟨areaIndex (0,4,8),true,(6141/40000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 493, 503, 8, 11, 501, 443],⟨areaIndex (4,7,8),true,(101663/1000000)⟩⟩, .regular ⟨.polynomial 71,[21, 42, 19, 505, 11, 501, 444],⟨areaIndex (0,7,9),true,(51781/250000)⟩⟩,
   .regular ⟨.polynomial 17,[18, 43, 407, 506, 42, 502, 445],⟨areaIndex (1,7,9),true,(31827/125000)⟩⟩, .regular ⟨.polynomial 57,[8, 494, 525, 10, 13, 497, 42],⟨areaIndex (0,8,9),true,(115389/500000)⟩⟩,
   .regular ⟨.polynomial 58,[18, 495, 518, 11, 44, 498, 43],⟨areaIndex (1,8,9),true,(327617/1000000)⟩⟩, .regular ⟨.polynomial 72,[528, 5, 33],⟨areaIndex (0,3,4),true,(228733/500000)⟩⟩,
   .regular ⟨.polynomial 65,[529, 41, 9],⟨areaIndex (0,3,5),true,(453203/1000000)⟩⟩, .regular ⟨.polynomial 73,[531, 5, 507],⟨areaIndex (0,3,9),true,(98281/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(98281/250000)⟩, ⟨areaIndex (0,3,5),true,(453203/1000000)⟩, ⟨areaIndex (0,3,4),true,(228733/500000)⟩,
   ⟨areaIndex (1,8,9),true,(327617/1000000)⟩, ⟨areaIndex (0,8,9),true,(115389/500000)⟩, ⟨areaIndex (1,7,9),true,(31827/125000)⟩,
   ⟨areaIndex (0,7,9),true,(51781/250000)⟩, ⟨areaIndex (4,7,8),true,(101663/1000000)⟩, ⟨areaIndex (0,4,8),true,(6141/40000)⟩,
   ⟨areaIndex (1,4,8),true,(108101/500000)⟩, ⟨areaIndex (2,5,8),true,(2374/15625)⟩, ⟨areaIndex (3,5,8),true,(45141/250000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 74,[523, 5, 508],⟨areaIndex (1,3,9),true,(55077/125000)⟩⟩, .regular ⟨.polynomial 59,[10, 4, 503],⟨areaIndex (1,4,9),true,(636819/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[520, 18, 511],⟨areaIndex (2,3,8),true,(300903/1000000)⟩⟩, .regular ⟨.polynomial 60,[518, 19, 10],⟨areaIndex (2,4,7),true,(154783/500000)⟩⟩,
   .regular ⟨.polynomial 20,[519, 19, 506],⟨areaIndex (2,4,9),true,(165287/500000)⟩⟩, .regular ⟨.polynomial 68,[15, 21, 506],⟨areaIndex (2,5,7),true,(359839/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[515, 514, 20],⟨areaIndex (3,8,9),true,(288061/1000000)⟩⟩, .regular ⟨.polynomial 62,[508, 506, 21],⟨areaIndex (5,7,9),true,(288061/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[10],⟨areaIndex (0,1,3),false,(271267/500000)⟩⟩, .regular ⟨.polynomial 25,[33],⟨areaIndex (1,2,5),true,(226249/500000)⟩⟩,
   .regular ⟨.polynomial 27,[39],⟨areaIndex (2,4,5),false,(74649/250000)⟩⟩, .regular ⟨.polynomial 27,[30],⟨areaIndex (2,3,4),false,(412407/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(412407/500000)⟩, ⟨areaIndex (2,4,5),false,(74649/250000)⟩, ⟨areaIndex (1,2,5),true,(226249/500000)⟩,
   ⟨areaIndex (0,1,3),false,(271267/500000)⟩, ⟨areaIndex (5,7,9),true,(288061/1000000)⟩, ⟨areaIndex (3,8,9),true,(288061/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(359839/1000000)⟩, ⟨areaIndex (2,4,9),true,(165287/500000)⟩, ⟨areaIndex (2,4,7),true,(154783/500000)⟩,
   ⟨areaIndex (2,3,8),true,(300903/1000000)⟩, ⟨areaIndex (1,4,9),true,(636819/1000000)⟩, ⟨areaIndex (1,3,9),true,(55077/125000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[504, 530, 535, 46, 2, 463],⟨areaIndex (2,5,7),false,(603277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[500, 521, 18, 536, 53, 544, 17],⟨areaIndex (0,7,8),true,(112977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[2, 50, 529, 11, 4, 427, 536],⟨areaIndex (1,5,8),true,(63419/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 516, 31, 25, 44, 526, 35],⟨areaIndex (3,4,8),true,(52767/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[471, 8, 524, 422, 40, 6, 542],⟨areaIndex (1,2,7),true,(66759/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[472, 9, 525, 423, 472],⟨areaIndex (3,5,7),false,(101519/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[473, 517, 11, 29, 472, 475],⟨areaIndex (3,4,8),false,(1182/3125)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(1182/3125)⟩, ⟨areaIndex (3,5,7),false,(101519/250000)⟩, ⟨areaIndex (1,2,7),true,(66759/250000)⟩,
   ⟨areaIndex (3,4,8),true,(52767/250000)⟩, ⟨areaIndex (1,5,8),true,(63419/250000)⟩, ⟨areaIndex (0,7,8),true,(112977/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(603277/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),false,(271267/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(453203/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(98281/250000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(77097/200000)⟩,
   ⟨areaIndex (0,7,8),true,(112977/1000000)⟩, ⟨areaIndex (1,2,3),true,(226249/500000)⟩, ⟨areaIndex (1,2,7),true,(66759/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(55077/125000)⟩,
   ⟨areaIndex (1,4,9),true,(636819/1000000)⟩, ⟨areaIndex (1,5,7),true,(489699/1000000)⟩, ⟨areaIndex (1,5,8),true,(63419/250000)⟩,
   ⟨areaIndex (1,8,9),true,(327617/1000000)⟩, ⟨areaIndex (2,3,4),true,(175351/250000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(74649/250000)⟩, ⟨areaIndex (2,4,7),true,(154783/500000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(165287/500000)⟩, ⟨areaIndex (2,5,7),true,(359839/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,4,8),true,(52767/250000)⟩, ⟨areaIndex (3,4,8),false,(1182/3125)⟩,
   ⟨areaIndex (3,5,7),false,(101519/250000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,8,9),true,(288061/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(288061/1000000)⟩]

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
  have hsub : exported.all (state41.contains) = true := by decide +kernel
  intro e he
  exact hb42 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmmmmStage0
