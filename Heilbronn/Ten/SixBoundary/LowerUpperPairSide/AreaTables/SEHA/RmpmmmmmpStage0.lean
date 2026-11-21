module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmmmpStage0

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
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) false, Bracket.fact (5,7,9) false, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(17457911523/31250000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(191520843019/250000000000)⟩,
   ⟨areaIndex (2,4,9),false,(44485472321/62500000000)⟩, ⟨areaIndex (2,3,5),false,(955248121/1000000000)⟩, ⟨areaIndex (2,3,4),false,(214845689/250000000)⟩,
   ⟨areaIndex (1,5,9),false,(47431040747/50000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,3),false,(868416247101/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(72009/250000)⟩,
   ⟨areaIndex (0,1,3),false,(168758218317/250000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(105491/250000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(75914791053/125000000000)⟩,
   ⟨areaIndex (1,3,4),true,(177991/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(193167/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(81241781683/250000000000)⟩,
   ⟨areaIndex (0,2,4),true,(65740658001/250000000000)⟩, ⟨areaIndex (0,2,3),true,(176911468097/500000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (17457911523/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (191520843019/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (47431040747/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (868416247101/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (105491/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (193167/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (81241781683/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 1 5 2 3 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 0 3 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 3 5 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 3 4 2 5 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 4 8 1 2 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 9 1 2 3 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 0 2 3 4

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 9 1 2 3 4

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 9 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 8 9 2 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,5,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,3,4,7)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,3,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,4,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,4,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[(3,4,9),(3,8,9)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,4,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,3,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,2,3) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,4,7) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,4,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,5,9) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 0 8 1 2 3 4

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 1 3 2 4 5 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 3 4 5 8 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 2 5 1 3 8 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 4 8 0 2 3 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 4 9 2 3 7 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 5 8 1 3 4 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,3,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,4,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (1,4,7,8)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (2,3,7,8)

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (2,4,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (0,5,7) 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (2,3,4,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 1 3 2 4 7 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,3,4,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def terms62 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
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
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   clause62_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 38, 34],⟨areaIndex (3,4,7),false,(487383/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 38, 34],⟨areaIndex (3,4,8),false,(487383/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[67, 54, 64, 59, 19],⟨areaIndex (0,2,5),true,(114931/1000000)⟩⟩, .regular ⟨.polynomial 3,[68, 47, 65, 51, 21],⟨areaIndex (1,2,5),true,(122109/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 38, 61, 42, 9],⟨areaIndex (0,2,7),true,(71663/500000)⟩⟩, .regular ⟨.polynomial 5,[44, 38, 42, 40, 10],⟨areaIndex (2,5,8),true,(13677/125000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 44, 49, 46, 18],⟨areaIndex (3,4,7),true,(188407/1000000)⟩⟩, .regular ⟨.polynomial 7,[51, 45, 50, 46, 19],⟨areaIndex (3,5,7),true,(10899/62500)⟩⟩,
   .regular ⟨.polynomial 8,[65, 37, 60, 48, 23],⟨areaIndex (2,4,5),true,(107387/1000000)⟩⟩, .regular ⟨.polynomial 9,[49, 29, 42, 37, 12],⟨areaIndex (3,4,8),true,(31783/250000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 30, 43, 34, 8],⟨areaIndex (2,8,9),true,(53237/500000)⟩⟩, .regular ⟨.polynomial 11,[1, 7, 44, 55, 48, 53, 16],⟨areaIndex (1,5,8),true,(1181/10000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(1181/10000)⟩, ⟨areaIndex (2,8,9),true,(53237/500000)⟩, ⟨areaIndex (3,4,8),true,(31783/250000)⟩,
   ⟨areaIndex (2,4,5),true,(107387/1000000)⟩, ⟨areaIndex (3,5,7),true,(10899/62500)⟩, ⟨areaIndex (3,4,7),true,(188407/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(13677/125000)⟩, ⟨areaIndex (0,2,7),true,(71663/500000)⟩, ⟨areaIndex (1,2,5),true,(122109/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(114931/1000000)⟩, ⟨areaIndex (3,4,8),false,(487383/1000000)⟩, ⟨areaIndex (3,4,7),false,(487383/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[66, 44, 36, 69, 65, 45, 17],⟨areaIndex (0,8,9),true,(36439/250000)⟩⟩, .regular ⟨.polynomial 13,[32, 53, 37, 4, 40, 46, 16],⟨areaIndex (3,5,8),true,(84613/500000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 42, 33, 54, 3, 43, 16],⟨areaIndex (3,4,8),true,(137023/1000000)⟩⟩, .regular ⟨.polynomial 15,[63, 38, 59, 48, 11, 0, 19],⟨areaIndex (1,4,8),true,(25951/250000)⟩⟩,
   .regular ⟨.polynomial 16,[64, 37, 54, 57, 59, 48, 17],⟨areaIndex (1,2,7),true,(3283/25000)⟩⟩, .regular ⟨.polynomial 17,[75, 38, 73, 47, 74, 42, 22],⟨areaIndex (0,7,9),true,(101913/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[66, 39, 63, 48, 65, 43, 23],⟨areaIndex (1,7,9),true,(128143/1000000)⟩⟩, .regular ⟨.polynomial 19,[48, 49, 10, 44, 58, 40, 24],⟨areaIndex (5,7,9),true,(24197/250000)⟩⟩,
   .regular ⟨.polynomial 20,[60, 39, 49, 9, 11, 44, 24],⟨areaIndex (4,8,9),true,(6831/62500)⟩⟩, .regular ⟨.polynomial 21,[76, 3, 46],⟨areaIndex (0,3,9),true,(287913/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[71, 9, 41],⟨areaIndex (0,5,9),true,(82939/250000)⟩⟩, .regular ⟨.polynomial 23,[6, 66, 61],⟨areaIndex (1,2,3),true,(7933/25000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(7933/25000)⟩, ⟨areaIndex (0,5,9),true,(82939/250000)⟩, ⟨areaIndex (0,3,9),true,(287913/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(6831/62500)⟩, ⟨areaIndex (5,7,9),true,(24197/250000)⟩, ⟨areaIndex (1,7,9),true,(128143/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(101913/1000000)⟩, ⟨areaIndex (1,2,7),true,(3283/25000)⟩, ⟨areaIndex (1,4,8),true,(25951/250000)⟩,
   ⟨areaIndex (3,4,8),true,(137023/1000000)⟩, ⟨areaIndex (3,5,8),true,(84613/500000)⟩, ⟨areaIndex (0,8,9),true,(36439/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[69, 67, 23],⟨areaIndex (1,4,7),true,(317581/1000000)⟩⟩, .regular ⟨.polynomial 25,[68, 6, 50],⟨areaIndex (1,3,9),true,(314143/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[59, 15, 5],⟨areaIndex (2,4,9),true,(30877/100000)⟩⟩, .regular ⟨.polynomial 27,[20, 52, 48],⟨areaIndex (3,4,9),true,(374407/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[57],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .support 29 ⟨areaIndex (3,4,9), areaIndex (3,8,9), areaIndex (3,4,8), (1023/1000)⟩ [1, 29] ⟨areaIndex (3,4,8),true,(33989/200000)⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(7933/25000)⟩⟩, .regular ⟨.polynomial 31,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 32,[72],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[49, 71, 88, 28, 85, 24, 62],⟨areaIndex (4,5,7),true,(4727/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[49, 4, 84, 88, 95, 77, 9],⟨areaIndex (1,7,8),true,(118201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[50, 5, 85, 89, 94, 9, 76],⟨areaIndex (1,8,9),true,(154731/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(154731/1000000)⟩, ⟨areaIndex (1,7,8),true,(118201/1000000)⟩, ⟨areaIndex (4,5,7),true,(4727/50000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(7933/25000)⟩,
   ⟨areaIndex (3,4,8),true,(33989/200000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,4,9),true,(374407/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(30877/100000)⟩, ⟨areaIndex (1,3,9),true,(314143/1000000)⟩, ⟨areaIndex (1,4,7),true,(317581/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[49, 55, 23, 85, 87, 2, 57],⟨areaIndex (4,7,8),true,(28227/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[49, 75, 80, 20, 48, 47],⟨areaIndex (1,4,7),false,(379297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[50, 76, 81, 21, 80, 29, 67],⟨areaIndex (4,5,7),true,(96629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[47, 64, 20, 82, 99, 93, 26],⟨areaIndex (0,7,8),true,(99969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[2, 3, 5, 24, 86, 13, 70],⟨areaIndex (2,8,9),true,(6331/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[47, 60, 5, 29, 86, 70, 13],⟨areaIndex (3,4,8),true,(37743/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[47, 35, 76, 80, 107, 106, 105],⟨areaIndex (0,1,7),true,(59889/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[48, 1, 76, 80, 108, 107, 106],⟨areaIndex (0,1,8),true,(105589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[49, 2, 77, 81, 13, 88, 86],⟨areaIndex (1,5,8),true,(4129/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[50, 3, 78, 82, 84, 36],⟨areaIndex (2,5,8),true,(54983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[49, 25, 5, 79, 43, 98, 23],⟨areaIndex (0,5,8),true,(127563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[49, 66, 6, 1, 87, 76, 19],⟨areaIndex (3,4,8),true,(206353/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(206353/1000000)⟩, ⟨areaIndex (0,5,8),true,(127563/1000000)⟩, ⟨areaIndex (2,5,8),true,(54983/500000)⟩,
   ⟨areaIndex (1,5,8),true,(4129/20000)⟩, ⟨areaIndex (0,1,8),true,(105589/1000000)⟩, ⟨areaIndex (0,1,7),true,(59889/500000)⟩,
   ⟨areaIndex (3,4,8),true,(37743/200000)⟩, ⟨areaIndex (2,8,9),true,(6331/50000)⟩, ⟨areaIndex (0,7,8),true,(99969/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(96629/1000000)⟩, ⟨areaIndex (1,4,7),false,(379297/500000)⟩, ⟨areaIndex (4,7,8),true,(28227/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,4,7, true⟩,[50, 67, 7, 2, 82, 9, 69],⟨areaIndex (4,7,8),true,(116179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[50, 70, 74, 42, 35, 72, 68],⟨areaIndex (5,7,8),true,(51607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[21, 30, 75, 42, 26, 19, 96],⟨areaIndex (1,2,7),true,(73543/500000)⟩⟩, .regular ⟨.polynomial 33,[77, 2],⟨areaIndex (2,3,4),true,(716029/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[78, 2],⟨areaIndex (2,3,5),true,(87883/125000)⟩⟩, .regular ⟨.polynomial 35,[107, 6, 39],⟨areaIndex (0,3,5),true,(389789/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 97, 92],⟨areaIndex (1,2,3),true,(166543/500000)⟩⟩, .regular ⟨.polynomial 37,[88, 86, 6],⟨areaIndex (2,4,7),true,(302179/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[89, 15, 35],⟨areaIndex (2,4,9),true,(82229/250000)⟩⟩, .regular ⟨.polynomial 39,[11, 16, 76],⟨areaIndex (2,5,9),true,(164793/500000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 49, 27, 6, 26],⟨areaIndex (1,2,4),true,(36243/125000)⟩⟩, .regular ⟨.polynomial 41,[4, 3, 0, 97, 64],⟨areaIndex (1,2,7),true,(148497/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(148497/1000000)⟩, ⟨areaIndex (1,2,4),true,(36243/125000)⟩, ⟨areaIndex (2,5,9),true,(164793/500000)⟩,
   ⟨areaIndex (2,4,9),true,(82229/250000)⟩, ⟨areaIndex (2,4,7),true,(302179/1000000)⟩, ⟨areaIndex (1,2,3),true,(166543/500000)⟩,
   ⟨areaIndex (0,3,5),true,(389789/1000000)⟩, ⟨areaIndex (2,3,5),true,(87883/125000)⟩, ⟨areaIndex (2,3,4),true,(716029/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(73543/500000)⟩, ⟨areaIndex (5,7,8),true,(51607/500000)⟩, ⟨areaIndex (4,7,8),true,(116179/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[124, 12, 114, 105, 75],⟨areaIndex (1,3,8),true,(24507/200000)⟩⟩, .regular ⟨.polynomial 6,[106, 99, 104, 9, 73],⟨areaIndex (3,4,7),true,(191359/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[106, 100, 105, 9, 74],⟨areaIndex (3,5,7),true,(87799/500000)⟩⟩, .regular ⟨.polynomial 43,[120, 86, 115, 96, 30],⟨areaIndex (0,4,8),true,(13523/125000)⟩⟩,
   .regular ⟨.polynomial 44,[5, 93, 106, 12, 74],⟨areaIndex (2,4,5),true,(14347/125000)⟩⟩, .regular ⟨.polynomial 45,[127, 12, 11, 34, 74],⟨areaIndex (0,2,5),true,(190949/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 2, 14, 22, 7, 120, 76],⟨areaIndex (0,2,8),true,(30997/200000)⟩⟩, .regular ⟨.polynomial 47,[2, 6, 90, 12, 100, 111, 77],⟨areaIndex (2,5,8),true,(1419/12500)⟩⟩,
   .regular ⟨.polynomial 48,[91, 104, 87, 16, 90, 105, 36],⟨areaIndex (4,8,9),true,(111561/1000000)⟩⟩, .regular ⟨.polynomial 12,[123, 12, 93, 126, 47, 102, 74],⟨areaIndex (0,8,9),true,(76061/500000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 12, 94, 39, 44, 2, 38],⟨areaIndex (1,8,9),true,(90727/500000)⟩⟩, .regular ⟨.polynomial 50,[129, 94, 17, 104, 5, 23, 39],⟨areaIndex (0,4,8),true,(119689/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(119689/1000000)⟩, ⟨areaIndex (1,8,9),true,(90727/500000)⟩, ⟨areaIndex (0,8,9),true,(76061/500000)⟩,
   ⟨areaIndex (4,8,9),true,(111561/1000000)⟩, ⟨areaIndex (2,5,8),true,(1419/12500)⟩, ⟨areaIndex (0,2,8),true,(30997/200000)⟩,
   ⟨areaIndex (0,2,5),true,(190949/1000000)⟩, ⟨areaIndex (2,4,5),true,(14347/125000)⟩, ⟨areaIndex (0,4,8),true,(13523/125000)⟩,
   ⟨areaIndex (3,5,7),true,(87799/500000)⟩, ⟨areaIndex (3,4,7),true,(191359/1000000)⟩, ⟨areaIndex (1,3,8),true,(24507/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[17, 95, 116, 105, 41, 24, 40],⟨areaIndex (1,4,8),true,(168619/1000000)⟩⟩, .regular ⟨.polynomial 51,[111, 4, 99, 16, 110, 94, 74],⟨areaIndex (2,7,8),true,(48207/500000)⟩⟩,
   .regular ⟨.polynomial 52,[119, 93, 46, 29, 48, 97, 81],⟨areaIndex (3,5,8),true,(193137/1000000)⟩⟩, .regular ⟨.polynomial 18,[20, 96, 120, 105, 16, 100, 80],⟨areaIndex (1,7,9),true,(144469/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[105, 106, 11, 101, 23, 97, 81],⟨areaIndex (5,7,9),true,(12321/125000)⟩⟩, .regular ⟨.polynomial 20,[25, 96, 106, 36, 12, 101, 45],⟨areaIndex (4,8,9),true,(121707/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[132, 31, 3],⟨areaIndex (0,3,5),true,(4137/10000)⟩⟩, .regular ⟨.polynomial 54,[7, 39, 30],⟨areaIndex (0,4,7),true,(335837/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 123, 118],⟨areaIndex (1,2,3),true,(334497/1000000)⟩⟩, .regular ⟨.polynomial 25,[124, 5, 106],⟨areaIndex (1,3,9),true,(330469/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[9, 47, 33],⟨areaIndex (1,4,7),true,(402999/1000000)⟩⟩, .regular ⟨.polynomial 56,[121, 9, 109],⟨areaIndex (2,3,8),true,(141207/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(141207/500000)⟩, ⟨areaIndex (1,4,7),true,(402999/1000000)⟩, ⟨areaIndex (1,3,9),true,(330469/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(334497/1000000)⟩, ⟨areaIndex (0,4,7),true,(335837/1000000)⟩, ⟨areaIndex (0,3,5),true,(4137/10000)⟩,
   ⟨areaIndex (4,8,9),true,(121707/1000000)⟩, ⟨areaIndex (5,7,9),true,(12321/125000)⟩, ⟨areaIndex (1,7,9),true,(144469/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(193137/1000000)⟩, ⟨areaIndex (2,7,8),true,(48207/500000)⟩, ⟨areaIndex (1,4,8),true,(168619/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 57,[117, 10, 35],⟨areaIndex (2,4,7),true,(305593/1000000)⟩⟩, .regular ⟨.polynomial 26,[118, 44, 7],⟨areaIndex (2,4,9),true,(341327/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[24, 111, 107],⟨areaIndex (3,4,9),true,(377359/1000000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(334497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[103, 40, 16, 142, 45, 131, 5],⟨areaIndex (1,7,8),true,(67227/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[102, 108, 19, 42, 9, 50, 110],⟨areaIndex (4,7,8),true,(59643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[102, 128, 133, 30, 46, 23, 144],⟨areaIndex (0,7,8),true,(102993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[103, 129, 134, 31, 133, 26, 120],⟨areaIndex (4,5,7),true,(97619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[102, 44, 19, 31, 154, 13, 144],⟨areaIndex (0,5,8),true,(153467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[55, 3, 4, 20, 139, 7, 123],⟨areaIndex (2,8,9),true,(137013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[100, 113, 23, 49, 139, 123, 7],⟨areaIndex (3,4,8),true,(107783/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[101, 114, 24, 50, 12, 3, 116],⟨areaIndex (4,7,8),true,(62137/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(62137/500000)⟩, ⟨areaIndex (3,4,8),true,(107783/500000)⟩, ⟨areaIndex (2,8,9),true,(137013/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(153467/1000000)⟩, ⟨areaIndex (4,5,7),true,(97619/1000000)⟩, ⟨areaIndex (0,7,8),true,(102993/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(59643/500000)⟩, ⟨areaIndex (1,7,8),true,(67227/500000)⟩, ⟨areaIndex (1,2,5),true,(334497/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(377359/1000000)⟩, ⟨areaIndex (2,4,9),true,(341327/1000000)⟩, ⟨areaIndex (2,4,7),true,(305593/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[101, 34, 11, 134, 161, 160, 159],⟨areaIndex (0,1,7),true,(122199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[102, 2, 130, 13, 162, 161, 160],⟨areaIndex (0,1,8),true,(2641/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[103, 3, 131, 14, 10, 142, 140],⟨areaIndex (1,5,8),true,(217371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[104, 4, 132, 15, 46, 34],⟨areaIndex (2,5,8),true,(113801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[101, 121, 125, 38, 25, 123, 119],⟨areaIndex (5,7,8),true,(53209/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[72, 24, 126, 38, 20, 13, 147],⟨areaIndex (1,2,7),true,(151773/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[128, 6],⟨areaIndex (2,3,4),true,(181031/250000)⟩⟩, .regular ⟨.polynomial 34,[129, 2],⟨areaIndex (2,3,5),true,(176567/250000)⟩⟩,
   .regular ⟨.polynomial 35,[158, 11, 29],⟨areaIndex (0,3,5),true,(109901/250000)⟩⟩, .regular ⟨.polynomial 58,[12, 14, 4],⟨areaIndex (0,5,7),true,(181439/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 149, 144],⟨areaIndex (1,2,3),true,(337773/1000000)⟩⟩, .regular ⟨.polynomial 37,[140, 33, 11],⟨areaIndex (2,4,7),true,(39211/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(39211/125000)⟩, ⟨areaIndex (1,2,3),true,(337773/1000000)⟩, ⟨areaIndex (0,5,7),true,(181439/500000)⟩,
   ⟨areaIndex (0,3,5),true,(109901/250000)⟩, ⟨areaIndex (2,3,5),true,(176567/250000)⟩, ⟨areaIndex (2,3,4),true,(181031/250000)⟩,
   ⟨areaIndex (1,2,7),true,(151773/1000000)⟩, ⟨areaIndex (5,7,8),true,(53209/500000)⟩, ⟨areaIndex (2,5,8),true,(113801/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(217371/1000000)⟩, ⟨areaIndex (0,1,8),true,(2641/25000)⟩, ⟨areaIndex (0,1,7),true,(122199/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[141, 14, 30],⟨areaIndex (2,4,9),true,(8793/25000)⟩⟩, .regular ⟨.polynomial 39,[9, 15, 128],⟨areaIndex (2,5,9),true,(171907/500000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 45, 22, 7, 78],⟨areaIndex (1,2,4),true,(77449/250000)⟩⟩, .regular ⟨.polynomial 41,[4, 3, 0, 149, 116],⟨areaIndex (1,2,7),true,(156817/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[176, 17, 166, 157, 127],⟨areaIndex (1,3,8),true,(124439/1000000)⟩⟩, .regular ⟨.polynomial 6,[158, 151, 156, 10, 125],⟨areaIndex (3,4,7),true,(48111/250000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 143, 156, 11, 124],⟨areaIndex (2,4,5),true,(117797/1000000)⟩⟩, .regular ⟨.polynomial 45,[177, 11, 10, 27, 124],⟨areaIndex (0,2,5),true,(5371/25000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 44, 13, 18, 5, 170, 126],⟨areaIndex (0,2,8),true,(162959/1000000)⟩⟩, .regular ⟨.polynomial 47,[2, 4, 140, 10, 150, 161, 127],⟨areaIndex (2,5,8),true,(7167/62500)⟩⟩,
   .regular ⟨.polynomial 49,[5, 8, 142, 30, 36, 0, 86],⟨areaIndex (1,8,9),true,(38369/200000)⟩⟩, .regular ⟨.polynomial 50,[177, 142, 14, 152, 3, 24, 87],⟨areaIndex (0,4,8),true,(26483/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(26483/200000)⟩, ⟨areaIndex (1,8,9),true,(38369/200000)⟩, ⟨areaIndex (2,5,8),true,(7167/62500)⟩,
   ⟨areaIndex (0,2,8),true,(162959/1000000)⟩, ⟨areaIndex (0,2,5),true,(5371/25000)⟩, ⟨areaIndex (2,4,5),true,(117797/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(48111/250000)⟩, ⟨areaIndex (1,3,8),true,(124439/1000000)⟩, ⟨areaIndex (1,2,7),true,(156817/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(77449/250000)⟩, ⟨areaIndex (2,5,9),true,(171907/500000)⟩, ⟨areaIndex (2,4,9),true,(8793/25000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 15,[13, 143, 164, 153, 32, 25, 88],⟨areaIndex (1,4,8),true,(35281/200000)⟩⟩, .regular ⟨.polynomial 51,[159, 43, 147, 12, 37, 142, 122],⟨areaIndex (2,7,8),true,(101287/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[167, 141, 35, 23, 40, 145, 129],⟨areaIndex (3,5,8),true,(1601/8000)⟩⟩, .regular ⟨.polynomial 18,[16, 144, 168, 153, 12, 148, 128],⟨areaIndex (1,7,9),true,(36781/250000)⟩⟩,
   .regular ⟨.polynomial 20,[21, 143, 153, 30, 9, 148, 92],⟨areaIndex (4,8,9),true,(31133/250000)⟩⟩, .regular ⟨.polynomial 23,[13, 168, 163],⟨areaIndex (1,2,3),true,(342817/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[169, 2, 151],⟨areaIndex (1,3,9),true,(83281/250000)⟩⟩, .regular ⟨.polynomial 55,[6, 38, 31],⟨areaIndex (1,4,7),true,(435133/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[133, 166, 14],⟨areaIndex (2,4,7),false,(573939/1000000)⟩⟩, .regular ⟨.polynomial 56,[167, 7, 155],⟨areaIndex (2,3,8),true,(287287/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[163, 8, 34],⟨areaIndex (2,4,7),true,(318561/1000000)⟩⟩, .regular ⟨.polynomial 26,[164, 37, 6],⟨areaIndex (2,4,9),true,(70909/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(70909/200000)⟩, ⟨areaIndex (2,4,7),true,(318561/1000000)⟩, ⟨areaIndex (2,3,8),true,(287287/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(573939/1000000)⟩, ⟨areaIndex (1,4,7),true,(435133/1000000)⟩, ⟨areaIndex (1,3,9),true,(83281/250000)⟩,
   ⟨areaIndex (1,2,3),true,(342817/1000000)⟩, ⟨areaIndex (4,8,9),true,(31133/250000)⟩, ⟨areaIndex (1,7,9),true,(36781/250000)⟩,
   ⟨areaIndex (3,5,8),true,(1601/8000)⟩, ⟨areaIndex (2,7,8),true,(101287/1000000)⟩, ⟨areaIndex (1,4,8),true,(35281/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 27,[18, 157, 153],⟨areaIndex (3,4,9),true,(94611/250000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(342817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[149, 39, 14, 188, 37, 177, 6],⟨areaIndex (1,7,8),true,(34747/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[147, 173, 178, 23, 37, 18, 189],⟨areaIndex (0,7,8),true,(26017/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[148, 174, 179, 24, 2, 104],⟨areaIndex (2,5,7),false,(24719/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[149, 175, 180, 25, 179, 22, 166],⟨areaIndex (4,5,7),true,(12253/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[100, 42, 3, 17, 184, 6, 168],⟨areaIndex (2,8,9),true,(140919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[145, 158, 20, 40, 184, 168, 6],⟨areaIndex (3,4,8),true,(219089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[146, 159, 21, 41, 12, 2, 161],⟨areaIndex (4,7,8),true,(127557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[146, 27, 10, 179, 206, 205, 204],⟨areaIndex (0,1,7),true,(6169/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[147, 28, 11, 180, 16, 31],⟨areaIndex (1,2,7),true,(80301/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[148, 3, 176, 13, 208, 207, 206],⟨areaIndex (0,1,8),true,(6607/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(6607/62500)⟩, ⟨areaIndex (1,2,7),true,(80301/500000)⟩, ⟨areaIndex (0,1,7),true,(6169/50000)⟩,
   ⟨areaIndex (4,7,8),true,(127557/1000000)⟩, ⟨areaIndex (3,4,8),true,(219089/1000000)⟩, ⟨areaIndex (2,8,9),true,(140919/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(12253/125000)⟩, ⟨areaIndex (2,5,7),false,(24719/40000)⟩, ⟨areaIndex (0,7,8),true,(26017/250000)⟩,
   ⟨areaIndex (1,7,8),true,(34747/250000)⟩, ⟨areaIndex (1,2,5),true,(342817/1000000)⟩, ⟨areaIndex (3,4,9),true,(94611/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[149, 4, 177, 14, 10, 188, 186],⟨areaIndex (1,5,8),true,(22043/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[150, 5, 178, 15, 41, 30],⟨areaIndex (2,5,8),true,(115809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[17, 5, 24, 179, 30, 198, 40],⟨areaIndex (0,5,8),true,(163809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 46, 25, 1, 44, 176, 33],⟨areaIndex (3,4,8),true,(110159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[149, 169, 173, 34, 25, 171, 167],⟨areaIndex (5,7,8),true,(21471/200000)⟩⟩, .regular ⟨.polynomial 33,[175, 8],⟨areaIndex (2,3,4),true,(727407/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[176, 1],⟨areaIndex (2,3,5),true,(141441/200000)⟩⟩, .regular ⟨.polynomial 35,[205, 4, 28],⟨areaIndex (0,3,5),true,(228467/500000)⟩⟩,
   .regular ⟨.polynomial 58,[5, 16, 3],⟨areaIndex (0,5,7),true,(5863/15625)⟩⟩, .regular ⟨.polynomial 36,[10, 196, 191],⟨areaIndex (1,2,3),true,(173301/500000)⟩⟩,
   .regular ⟨.polynomial 37,[187, 32, 13],⟨areaIndex (2,4,7),true,(80461/250000)⟩⟩, .regular ⟨.polynomial 39,[9, 16, 174],⟨areaIndex (2,5,9),true,(10929/31250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(10929/31250)⟩, ⟨areaIndex (2,4,7),true,(80461/250000)⟩, ⟨areaIndex (1,2,3),true,(173301/500000)⟩,
   ⟨areaIndex (0,5,7),true,(5863/15625)⟩, ⟨areaIndex (0,3,5),true,(228467/500000)⟩, ⟨areaIndex (2,3,5),true,(141441/200000)⟩,
   ⟨areaIndex (2,3,4),true,(727407/1000000)⟩, ⟨areaIndex (5,7,8),true,(21471/200000)⟩, ⟨areaIndex (3,4,8),true,(110159/500000)⟩,
   ⟨areaIndex (0,5,8),true,(163809/1000000)⟩, ⟨areaIndex (2,5,8),true,(115809/1000000)⟩, ⟨areaIndex (1,5,8),true,(22043/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 40,[2, 41, 22, 6, 124],⟨areaIndex (1,2,4),true,(319951/1000000)⟩⟩, .regular ⟨.polynomial 41,[3, 2, 0, 195, 162],⟨areaIndex (1,2,7),true,(41107/250000)⟩⟩,
   .regular ⟨.polynomial 42,[222, 10, 212, 203, 173],⟨areaIndex (1,3,8),true,(125421/1000000)⟩⟩, .regular ⟨.polynomial 6,[204, 197, 202, 9, 171],⟨areaIndex (3,4,7),true,(48221/250000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 189, 202, 10, 170],⟨areaIndex (2,4,5),true,(59621/500000)⟩⟩, .regular ⟨.polynomial 45,[223, 10, 9, 27, 170],⟨areaIndex (0,2,5),true,(112311/500000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 42, 12, 18, 5, 216, 172],⟨areaIndex (0,2,8),true,(6823/40000)⟩⟩, .regular ⟨.polynomial 47,[2, 4, 186, 9, 196, 207, 173],⟨areaIndex (2,5,8),true,(57961/500000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 5, 23, 10, 197, 207, 174],⟨areaIndex (2,7,8),true,(26061/250000)⟩⟩, .regular ⟨.polynomial 49,[6, 9, 189, 31, 38, 1, 133],⟨areaIndex (1,8,9),true,(196389/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[224, 189, 14, 199, 4, 18, 134],⟨areaIndex (0,4,8),true,(68847/500000)⟩⟩, .regular ⟨.polynomial 15,[13, 190, 211, 200, 33, 19, 135],⟨areaIndex (1,4,8),true,(45271/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(45271/250000)⟩, ⟨areaIndex (0,4,8),true,(68847/500000)⟩, ⟨areaIndex (1,8,9),true,(196389/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(26061/250000)⟩, ⟨areaIndex (2,5,8),true,(57961/500000)⟩, ⟨areaIndex (0,2,8),true,(6823/40000)⟩,
   ⟨areaIndex (0,2,5),true,(112311/500000)⟩, ⟨areaIndex (2,4,5),true,(59621/500000)⟩, ⟨areaIndex (3,4,7),true,(48221/250000)⟩,
   ⟨areaIndex (1,3,8),true,(125421/1000000)⟩, ⟨areaIndex (1,2,7),true,(41107/250000)⟩, ⟨areaIndex (1,2,4),true,(319951/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 52,[213, 187, 35, 23, 41, 191, 175],⟨areaIndex (3,5,8),true,(201959/1000000)⟩⟩, .regular ⟨.polynomial 18,[15, 190, 214, 199, 12, 194, 174],⟨areaIndex (1,7,9),true,(149179/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 189, 199, 31, 9, 194, 138],⟨areaIndex (4,8,9),true,(62857/500000)⟩⟩, .regular ⟨.polynomial 23,[13, 214, 209],⟨areaIndex (1,2,3),true,(87607/250000)⟩⟩,
   .regular ⟨.polynomial 25,[215, 2, 197],⟨areaIndex (1,3,9),true,(335179/1000000)⟩⟩, .regular ⟨.polynomial 55,[5, 38, 32],⟨areaIndex (1,4,7),true,(447629/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[179, 212, 14],⟨areaIndex (2,4,7),false,(573499/1000000)⟩⟩, .regular ⟨.polynomial 56,[213, 10, 201],⟨areaIndex (2,3,8),true,(72561/250000)⟩⟩,
   .regular ⟨.polynomial 57,[209, 11, 35],⟨areaIndex (2,4,7),true,(324801/1000000)⟩⟩, .regular ⟨.polynomial 26,[210, 38, 6],⟨areaIndex (2,4,9),true,(359633/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 203, 199],⟨areaIndex (3,4,9),true,(94721/250000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(87607/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(87607/250000)⟩, ⟨areaIndex (3,4,9),true,(94721/250000)⟩, ⟨areaIndex (2,4,9),true,(359633/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(324801/1000000)⟩, ⟨areaIndex (2,3,8),true,(72561/250000)⟩, ⟨areaIndex (2,4,7),false,(573499/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(447629/1000000)⟩, ⟨areaIndex (1,3,9),true,(335179/1000000)⟩, ⟨areaIndex (1,2,3),true,(87607/250000)⟩,
   ⟨areaIndex (4,8,9),true,(62857/500000)⟩, ⟨areaIndex (1,7,9),true,(149179/1000000)⟩, ⟨areaIndex (3,5,8),true,(201959/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[195, 32, 13, 234, 38, 223, 6],⟨areaIndex (1,7,8),true,(140871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[193, 219, 224, 23, 37, 18, 235],⟨areaIndex (0,7,8),true,(52549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[194, 220, 225, 24, 2, 150],⟨areaIndex (2,5,7),false,(123391/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[195, 221, 226, 25, 225, 22, 212],⟨areaIndex (4,5,7),true,(98217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[146, 43, 3, 16, 230, 6, 214],⟨areaIndex (2,8,9),true,(142513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[191, 204, 19, 40, 11, 1, 206],⟨areaIndex (4,7,8),true,(64423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[191, 26, 9, 224, 251, 250, 249],⟨areaIndex (0,1,7),true,(30987/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[192, 27, 10, 225, 15, 30],⟨areaIndex (1,2,7),true,(167067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[193, 40, 221, 12, 253, 252, 251],⟨areaIndex (0,1,8),true,(21151/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[194, 41, 222, 13, 9, 233, 231],⟨areaIndex (1,5,8),true,(696/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[195, 42, 223, 14, 39, 29],⟨areaIndex (2,5,8),true,(116803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[16, 5, 26, 224, 29, 243, 38],⟨areaIndex (0,5,8),true,(84169/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(84169/500000)⟩, ⟨areaIndex (2,5,8),true,(116803/1000000)⟩, ⟨areaIndex (1,5,8),true,(696/3125)⟩,
   ⟨areaIndex (0,1,8),true,(21151/200000)⟩, ⟨areaIndex (1,2,7),true,(167067/1000000)⟩, ⟨areaIndex (0,1,7),true,(30987/250000)⟩,
   ⟨areaIndex (4,7,8),true,(64423/500000)⟩, ⟨areaIndex (2,8,9),true,(142513/1000000)⟩, ⟨areaIndex (4,5,7),true,(98217/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(123391/200000)⟩, ⟨areaIndex (0,7,8),true,(52549/500000)⟩, ⟨areaIndex (1,7,8),true,(140871/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 43, 27, 1, 42, 221, 32],⟨areaIndex (3,4,8),true,(222301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[194, 214, 218, 33, 24, 216, 212],⟨areaIndex (5,7,8),true,(107601/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[220, 8],⟨areaIndex (2,3,4),true,(91087/125000)⟩⟩, .regular ⟨.polynomial 34,[221, 1],⟨areaIndex (2,3,5),true,(707451/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[250, 4, 27],⟨areaIndex (0,3,5),true,(463297/1000000)⟩⟩, .regular ⟨.polynomial 58,[5, 15, 3],⟨areaIndex (0,5,7),true,(381037/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 241, 236],⟨areaIndex (1,2,3),true,(353067/1000000)⟩⟩, .regular ⟨.polynomial 37,[232, 34, 13],⟨areaIndex (2,4,7),true,(32609/100000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 15, 219],⟨areaIndex (2,5,9),true,(88079/250000)⟩⟩, .regular ⟨.polynomial 40,[2, 40, 21, 6, 169],⟨areaIndex (1,2,4),true,(65591/200000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 2, 0, 240, 207],⟨areaIndex (1,2,7),true,(8473/50000)⟩⟩, .regular ⟨.polynomial 5,[7, 236, 27, 42, 208],⟨areaIndex (2,5,8),true,(11683/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(11683/100000)⟩, ⟨areaIndex (1,2,7),true,(8473/50000)⟩, ⟨areaIndex (1,2,4),true,(65591/200000)⟩,
   ⟨areaIndex (2,5,9),true,(88079/250000)⟩, ⟨areaIndex (2,4,7),true,(32609/100000)⟩, ⟨areaIndex (1,2,3),true,(353067/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(381037/1000000)⟩, ⟨areaIndex (0,3,5),true,(463297/1000000)⟩, ⟨areaIndex (2,3,5),true,(707451/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(91087/125000)⟩, ⟨areaIndex (5,7,8),true,(107601/1000000)⟩, ⟨areaIndex (3,4,8),true,(222301/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 42,[268, 11, 258, 249, 219],⟨areaIndex (1,3,8),true,(12583/100000)⟩⟩, .regular ⟨.polynomial 6,[250, 243, 248, 10, 217],⟨areaIndex (3,4,7),true,(6033/31250)⟩⟩,
   .regular ⟨.polynomial 44,[4, 235, 248, 11, 216],⟨areaIndex (2,4,5),true,(60113/500000)⟩⟩, .regular ⟨.polynomial 45,[269, 11, 10, 27, 216],⟨areaIndex (0,2,5),true,(23041/100000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 41, 13, 19, 6, 262, 218],⟨areaIndex (0,2,8),true,(43659/250000)⟩⟩, .regular ⟨.polynomial 60,[9, 4, 23, 10, 242, 252, 219],⟨areaIndex (2,7,8),true,(5321/50000)⟩⟩,
   .regular ⟨.polynomial 49,[5, 9, 234, 30, 37, 6, 178],⟨areaIndex (1,8,9),true,(39969/200000)⟩⟩, .regular ⟨.polynomial 50,[269, 234, 14, 244, 3, 18, 179],⟨areaIndex (0,4,8),true,(4383/31250)⟩⟩,
   .regular ⟨.polynomial 15,[13, 235, 256, 245, 32, 19, 180],⟨areaIndex (1,4,8),true,(184361/1000000)⟩⟩, .regular ⟨.polynomial 52,[258, 232, 34, 23, 40, 236, 220],⟨areaIndex (3,5,8),true,(50813/250000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 235, 259, 244, 12, 239, 219],⟨areaIndex (1,7,9),true,(30149/200000)⟩⟩, .regular ⟨.polynomial 20,[20, 234, 244, 30, 8, 239, 183],⟨areaIndex (4,8,9),true,(15789/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(15789/125000)⟩, ⟨areaIndex (1,7,9),true,(30149/200000)⟩, ⟨areaIndex (3,5,8),true,(50813/250000)⟩,
   ⟨areaIndex (1,4,8),true,(184361/1000000)⟩, ⟨areaIndex (0,4,8),true,(4383/31250)⟩, ⟨areaIndex (1,8,9),true,(39969/200000)⟩,
   ⟨areaIndex (2,7,8),true,(5321/50000)⟩, ⟨areaIndex (0,2,8),true,(43659/250000)⟩, ⟨areaIndex (0,2,5),true,(23041/100000)⟩,
   ⟨areaIndex (2,4,5),true,(60113/500000)⟩, ⟨areaIndex (3,4,7),true,(6033/31250)⟩, ⟨areaIndex (1,3,8),true,(12583/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 23,[13, 259, 254],⟨areaIndex (1,2,3),true,(17773/50000)⟩⟩, .regular ⟨.polynomial 25,[260, 2, 242],⟨areaIndex (1,3,9),true,(67349/200000)⟩⟩,
   .regular ⟨.polynomial 55,[5, 37, 32],⟨areaIndex (1,4,7),true,(227039/500000)⟩⟩, .regular ⟨.polynomial 59,[224, 257, 13],⟨areaIndex (2,4,7),false,(573327/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[258, 10, 246],⟨areaIndex (2,3,8),true,(14621/50000)⟩⟩, .regular ⟨.polynomial 57,[254, 11, 35],⟨areaIndex (2,4,7),true,(164133/500000)⟩⟩,
   .regular ⟨.polynomial 26,[255, 37, 6],⟨areaIndex (2,4,9),true,(14473/40000)⟩⟩, .regular ⟨.polynomial 27,[17, 248, 244],⟨areaIndex (3,4,9),true,(23691/62500)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(17773/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[240, 32, 13, 279, 38, 268, 6],⟨areaIndex (1,7,8),true,(7091/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[238, 264, 269, 23, 37, 17, 280],⟨areaIndex (0,7,8),true,(6603/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[239, 265, 270, 24, 2, 195],⟨areaIndex (2,5,7),false,(15407/25000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(15407/25000)⟩, ⟨areaIndex (0,7,8),true,(6603/62500)⟩, ⟨areaIndex (1,7,8),true,(7091/50000)⟩,
   ⟨areaIndex (1,2,5),true,(17773/50000)⟩, ⟨areaIndex (3,4,9),true,(23691/62500)⟩, ⟨areaIndex (2,4,9),true,(14473/40000)⟩,
   ⟨areaIndex (2,4,7),true,(164133/500000)⟩, ⟨areaIndex (2,3,8),true,(14621/50000)⟩, ⟨areaIndex (2,4,7),false,(573327/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(227039/500000)⟩, ⟨areaIndex (1,3,9),true,(67349/200000)⟩, ⟨areaIndex (1,2,3),true,(17773/50000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[240, 266, 271, 25, 270, 21, 257],⟨areaIndex (4,5,7),true,(98349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[191, 43, 3, 16, 275, 6, 259],⟨areaIndex (2,8,9),true,(143257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[236, 249, 19, 40, 11, 1, 251],⟨areaIndex (4,7,8),true,(5181/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[236, 25, 9, 269, 296, 295, 294],⟨areaIndex (0,1,7),true,(15533/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[237, 26, 10, 270, 15, 30],⟨areaIndex (1,2,7),true,(42817/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[238, 40, 266, 12, 298, 297, 296],⟨areaIndex (0,1,8),true,(105787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[239, 41, 267, 13, 9, 278, 276],⟨areaIndex (1,5,8),true,(224587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[240, 42, 268, 14, 39, 28],⟨areaIndex (2,5,8),true,(117467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[16, 5, 26, 269, 28, 288, 38],⟨areaIndex (0,5,8),true,(85383/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 43, 27, 1, 42, 266, 31],⟨areaIndex (3,4,8),true,(111531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[239, 259, 263, 32, 24, 261, 257],⟨areaIndex (5,7,8),true,(53887/500000)⟩⟩, .regular ⟨.polynomial 33,[265, 8],⟨areaIndex (2,3,4),true,(1167/1600)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(1167/1600)⟩, ⟨areaIndex (5,7,8),true,(53887/500000)⟩, ⟨areaIndex (3,4,8),true,(111531/500000)⟩,
   ⟨areaIndex (0,5,8),true,(85383/500000)⟩, ⟨areaIndex (2,5,8),true,(117467/1000000)⟩, ⟨areaIndex (1,5,8),true,(224587/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(105787/1000000)⟩, ⟨areaIndex (1,2,7),true,(42817/250000)⟩, ⟨areaIndex (0,1,7),true,(15533/125000)⟩,
   ⟨areaIndex (4,7,8),true,(5181/40000)⟩, ⟨areaIndex (2,8,9),true,(143257/1000000)⟩, ⟨areaIndex (4,5,7),true,(98349/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 34,[266, 1],⟨areaIndex (2,3,5),true,(88453/125000)⟩⟩, .regular ⟨.polynomial 35,[295, 4, 27],⟨areaIndex (0,3,5),true,(233509/500000)⟩⟩,
   .regular ⟨.polynomial 58,[5, 15, 3],⟨areaIndex (0,5,7),true,(96047/250000)⟩⟩, .regular ⟨.polynomial 36,[10, 286, 281],⟨areaIndex (1,2,3),true,(89317/250000)⟩⟩,
   .regular ⟨.polynomial 37,[277, 34, 13],⟨areaIndex (2,4,7),true,(65789/200000)⟩⟩, .regular ⟨.polynomial 39,[9, 15, 264],⟨areaIndex (2,5,9),true,(88431/250000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 39, 21, 6, 214],⟨areaIndex (1,2,4),true,(83301/250000)⟩⟩, .regular ⟨.polynomial 41,[3, 2, 0, 285, 252],⟨areaIndex (1,2,7),true,(172809/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 281, 27, 41, 253],⟨areaIndex (2,5,8),true,(58743/500000)⟩⟩, .regular ⟨.polynomial 42,[313, 11, 303, 294, 264],⟨areaIndex (1,3,8),true,(31497/250000)⟩⟩,
   .regular ⟨.polynomial 6,[295, 288, 293, 10, 262],⟨areaIndex (3,4,7),true,(193147/1000000)⟩⟩, .regular ⟨.polynomial 44,[4, 280, 293, 11, 261],⟨areaIndex (2,4,5),true,(30213/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(30213/250000)⟩, ⟨areaIndex (3,4,7),true,(193147/1000000)⟩, ⟨areaIndex (1,3,8),true,(31497/250000)⟩,
   ⟨areaIndex (2,5,8),true,(58743/500000)⟩, ⟨areaIndex (1,2,7),true,(172809/1000000)⟩, ⟨areaIndex (1,2,4),true,(83301/250000)⟩,
   ⟨areaIndex (2,5,9),true,(88431/250000)⟩, ⟨areaIndex (2,4,7),true,(65789/200000)⟩, ⟨areaIndex (1,2,3),true,(89317/250000)⟩,
   ⟨areaIndex (0,5,7),true,(96047/250000)⟩, ⟨areaIndex (0,3,5),true,(233509/500000)⟩, ⟨areaIndex (2,3,5),true,(88453/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 45,[314, 11, 10, 27, 261],⟨areaIndex (0,2,5),true,(58529/250000)⟩⟩, .regular ⟨.polynomial 46,[9, 41, 13, 19, 6, 307, 263],⟨areaIndex (0,2,8),true,(176959/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 4, 23, 10, 287, 297, 264],⟨areaIndex (2,7,8),true,(26939/250000)⟩⟩, .regular ⟨.polynomial 49,[5, 9, 279, 30, 37, 6, 223],⟨areaIndex (1,8,9),true,(12631/62500)⟩⟩,
   .regular ⟨.polynomial 50,[314, 279, 14, 289, 3, 18, 224],⟨areaIndex (0,4,8),true,(70871/500000)⟩⟩, .regular ⟨.polynomial 15,[13, 280, 301, 290, 32, 19, 225],⟨areaIndex (1,4,8),true,(46581/250000)⟩⟩,
   .regular ⟨.polynomial 52,[303, 277, 34, 23, 40, 281, 265],⟨areaIndex (3,5,8),true,(204249/1000000)⟩⟩, .regular ⟨.polynomial 18,[15, 280, 304, 289, 12, 284, 264],⟨areaIndex (1,7,9),true,(151767/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 279, 289, 30, 8, 284, 228],⟨areaIndex (4,8,9),true,(126651/1000000)⟩⟩, .regular ⟨.polynomial 23,[13, 304, 299],⟨areaIndex (1,2,3),true,(358809/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[305, 2, 287],⟨areaIndex (1,3,9),true,(337767/1000000)⟩⟩, .regular ⟨.polynomial 55,[5, 37, 32],⟨areaIndex (1,4,7),true,(457669/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(457669/1000000)⟩, ⟨areaIndex (1,3,9),true,(337767/1000000)⟩, ⟨areaIndex (1,2,3),true,(358809/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(126651/1000000)⟩, ⟨areaIndex (1,7,9),true,(151767/1000000)⟩, ⟨areaIndex (3,5,8),true,(204249/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(46581/250000)⟩, ⟨areaIndex (0,4,8),true,(70871/500000)⟩, ⟨areaIndex (1,8,9),true,(12631/62500)⟩,
   ⟨areaIndex (2,7,8),true,(26939/250000)⟩, ⟨areaIndex (0,2,8),true,(176959/1000000)⟩, ⟨areaIndex (0,2,5),true,(58529/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 59,[269, 302, 13],⟨areaIndex (2,4,7),false,(143309/250000)⟩⟩, .regular ⟨.polynomial 56,[303, 10, 291],⟨areaIndex (2,3,8),true,(73439/250000)⟩⟩,
   .regular ⟨.polynomial 57,[299, 11, 35],⟨areaIndex (2,4,7),true,(330281/1000000)⟩⟩, .regular ⟨.polynomial 26,[300, 37, 6],⟨areaIndex (2,4,9),true,(90727/250000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 293, 289],⟨areaIndex (3,4,9),true,(379147/1000000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(358809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[285, 32, 13, 324, 38, 313, 6],⟨areaIndex (1,7,8),true,(142337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[283, 309, 314, 23, 37, 17, 325],⟨areaIndex (0,7,8),true,(26491/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[284, 310, 315, 24, 2, 240],⟨areaIndex (2,5,7),false,(76979/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[285, 311, 316, 25, 315, 21, 302],⟨areaIndex (4,5,7),true,(98433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[236, 43, 3, 16, 320, 6, 304],⟨areaIndex (2,8,9),true,(143643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[281, 294, 19, 40, 11, 1, 296],⟨areaIndex (4,7,8),true,(32477/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(32477/250000)⟩, ⟨areaIndex (2,8,9),true,(143643/1000000)⟩, ⟨areaIndex (4,5,7),true,(98433/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(76979/125000)⟩, ⟨areaIndex (0,7,8),true,(26491/250000)⟩, ⟨areaIndex (1,7,8),true,(142337/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(358809/1000000)⟩, ⟨areaIndex (3,4,9),true,(379147/1000000)⟩, ⟨areaIndex (2,4,9),true,(90727/250000)⟩,
   ⟨areaIndex (2,4,7),true,(330281/1000000)⟩, ⟨areaIndex (2,3,8),true,(73439/250000)⟩, ⟨areaIndex (2,4,7),false,(143309/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[281, 25, 9, 314, 341, 340, 339],⟨areaIndex (0,1,7),true,(124447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[282, 26, 10, 315, 15, 30],⟨areaIndex (1,2,7),true,(173957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[283, 40, 311, 12, 343, 342, 341],⟨areaIndex (0,1,8),true,(105807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[284, 41, 312, 13, 9, 323, 321],⟨areaIndex (1,5,8),true,(225677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[285, 42, 313, 14, 39, 28],⟨areaIndex (2,5,8),true,(58943/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[16, 5, 26, 314, 28, 333, 38],⟨areaIndex (0,5,8),true,(172221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 43, 27, 1, 42, 311, 31],⟨areaIndex (3,4,8),true,(223539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[284, 304, 308, 32, 24, 306, 302],⟨areaIndex (5,7,8),true,(26977/250000)⟩⟩,
   .regular ⟨.polynomial 33,[310, 8],⟨areaIndex (2,3,4),true,(364879/500000)⟩⟩, .regular ⟨.polynomial 34,[311, 1],⟨areaIndex (2,3,5),true,(353879/500000)⟩⟩,
   .regular ⟨.polynomial 35,[340, 4, 27],⟨areaIndex (0,3,5),true,(46947/100000)⟩⟩, .regular ⟨.polynomial 58,[5, 15, 3],⟨areaIndex (0,5,7),true,(386093/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(386093/1000000)⟩, ⟨areaIndex (0,3,5),true,(46947/100000)⟩, ⟨areaIndex (2,3,5),true,(353879/500000)⟩,
   ⟨areaIndex (2,3,4),true,(364879/500000)⟩, ⟨areaIndex (5,7,8),true,(26977/250000)⟩, ⟨areaIndex (3,4,8),true,(223539/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(172221/1000000)⟩, ⟨areaIndex (2,5,8),true,(58943/500000)⟩, ⟨areaIndex (1,5,8),true,(225677/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(105807/1000000)⟩, ⟨areaIndex (1,2,7),true,(173957/1000000)⟩, ⟨areaIndex (0,1,7),true,(124447/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 36,[10, 331, 326],⟨areaIndex (1,2,3),true,(359957/1000000)⟩⟩, .regular ⟨.polynomial 37,[322, 34, 13],⟨areaIndex (2,4,7),true,(41333/125000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 15, 309],⟨areaIndex (2,5,9),true,(354529/1000000)⟩⟩, .regular ⟨.polynomial 40,[2, 39, 21, 6, 259],⟨areaIndex (1,2,4),true,(168327/500000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 2, 0, 330, 297],⟨areaIndex (1,2,7),true,(43733/250000)⟩⟩, .regular ⟨.polynomial 5,[7, 326, 27, 41, 298],⟨areaIndex (2,5,8),true,(117901/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[358, 11, 348, 339, 309],⟨areaIndex (1,3,8),true,(63043/500000)⟩⟩, .regular ⟨.polynomial 6,[340, 333, 338, 10, 307],⟨areaIndex (3,4,7),true,(193199/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 325, 338, 11, 306],⟨areaIndex (2,4,5),true,(15157/125000)⟩⟩, .regular ⟨.polynomial 45,[359, 11, 10, 27, 306],⟨areaIndex (0,2,5),true,(236597/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 41, 13, 19, 6, 352, 308],⟨areaIndex (0,2,8),true,(178399/1000000)⟩⟩, .regular ⟨.polynomial 60,[9, 4, 23, 10, 332, 342, 309],⟨areaIndex (2,7,8),true,(54289/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(54289/500000)⟩, ⟨areaIndex (0,2,8),true,(178399/1000000)⟩, ⟨areaIndex (0,2,5),true,(236597/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(15157/125000)⟩, ⟨areaIndex (3,4,7),true,(193199/1000000)⟩, ⟨areaIndex (1,3,8),true,(63043/500000)⟩,
   ⟨areaIndex (2,5,8),true,(117901/1000000)⟩, ⟨areaIndex (1,2,7),true,(43733/250000)⟩, ⟨areaIndex (1,2,4),true,(168327/500000)⟩,
   ⟨areaIndex (2,5,9),true,(354529/1000000)⟩, ⟨areaIndex (2,4,7),true,(41333/125000)⟩, ⟨areaIndex (1,2,3),true,(359957/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 49,[5, 9, 324, 30, 37, 6, 268],⟨areaIndex (1,8,9),true,(203563/1000000)⟩⟩, .regular ⟨.polynomial 50,[359, 324, 14, 334, 3, 18, 269],⟨areaIndex (0,4,8),true,(17841/125000)⟩⟩,
   .regular ⟨.polynomial 15,[13, 325, 346, 335, 32, 19, 270],⟨areaIndex (1,4,8),true,(46903/250000)⟩⟩, .regular ⟨.polynomial 52,[348, 322, 34, 23, 40, 326, 310],⟨areaIndex (3,5,8),true,(5121/25000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 325, 349, 334, 12, 329, 309],⟨areaIndex (1,7,9),true,(9527/62500)⟩⟩, .regular ⟨.polynomial 20,[20, 324, 334, 30, 8, 329, 273],⟨areaIndex (4,8,9),true,(63427/500000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 349, 344],⟨areaIndex (1,2,3),true,(90233/250000)⟩⟩, .regular ⟨.polynomial 25,[350, 2, 332],⟨areaIndex (1,3,9),true,(5288/15625)⟩⟩,
   .regular ⟨.polynomial 55,[5, 37, 32],⟨areaIndex (1,4,7),true,(459857/1000000)⟩⟩, .regular ⟨.polynomial 59,[314, 347, 13],⟨areaIndex (2,4,7),false,(8956/15625)⟩⟩,
   .regular ⟨.polynomial 56,[348, 10, 336],⟨areaIndex (2,3,8),true,(147289/500000)⟩⟩, .regular ⟨.polynomial 57,[344, 11, 35],⟨areaIndex (2,4,7),true,(165743/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(165743/500000)⟩, ⟨areaIndex (2,3,8),true,(147289/500000)⟩, ⟨areaIndex (2,4,7),false,(8956/15625)⟩,
   ⟨areaIndex (1,4,7),true,(459857/1000000)⟩, ⟨areaIndex (1,3,9),true,(5288/15625)⟩, ⟨areaIndex (1,2,3),true,(90233/250000)⟩,
   ⟨areaIndex (4,8,9),true,(63427/500000)⟩, ⟨areaIndex (1,7,9),true,(9527/62500)⟩, ⟨areaIndex (3,5,8),true,(5121/25000)⟩,
   ⟨areaIndex (1,4,8),true,(46903/250000)⟩, ⟨areaIndex (0,4,8),true,(17841/125000)⟩, ⟨areaIndex (1,8,9),true,(203563/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 26,[345, 37, 6],⟨areaIndex (2,4,9),true,(363497/1000000)⟩⟩, .regular ⟨.polynomial 27,[17, 338, 334],⟨areaIndex (3,4,9),true,(379199/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(90233/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[330, 32, 13, 369, 38, 358, 6],⟨areaIndex (1,7,8),true,(142649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[328, 354, 359, 23, 37, 17, 370],⟨areaIndex (0,7,8),true,(1327/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[329, 355, 360, 24, 2, 285],⟨areaIndex (2,5,7),false,(615547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[330, 356, 361, 25, 360, 21, 347],⟨areaIndex (4,5,7),true,(98487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[281, 43, 3, 16, 365, 6, 349],⟨areaIndex (2,8,9),true,(28773/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[326, 339, 19, 40, 11, 1, 341],⟨areaIndex (4,7,8),true,(130143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[326, 25, 9, 359, 386, 385, 384],⟨areaIndex (0,1,7),true,(124557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[327, 26, 10, 360, 15, 30],⟨areaIndex (1,2,7),true,(43913/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[328, 40, 356, 12, 388, 387, 386],⟨areaIndex (0,1,8),true,(105819/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(105819/1000000)⟩, ⟨areaIndex (1,2,7),true,(43913/250000)⟩, ⟨areaIndex (0,1,7),true,(124557/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(130143/1000000)⟩, ⟨areaIndex (2,8,9),true,(28773/200000)⟩, ⟨areaIndex (4,5,7),true,(98487/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(615547/1000000)⟩, ⟨areaIndex (0,7,8),true,(1327/12500)⟩, ⟨areaIndex (1,7,8),true,(142649/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(90233/250000)⟩, ⟨areaIndex (3,4,9),true,(379199/1000000)⟩, ⟨areaIndex (2,4,9),true,(363497/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[329, 41, 357, 13, 9, 368, 366],⟨areaIndex (1,5,8),true,(22637/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[330, 42, 358, 14, 39, 28],⟨areaIndex (2,5,8),true,(23631/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[16, 5, 26, 359, 28, 378, 38],⟨areaIndex (0,5,8),true,(86579/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 43, 27, 1, 42, 356, 31],⟨areaIndex (3,4,8),true,(223859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[329, 349, 353, 32, 24, 351, 347],⟨areaIndex (5,7,8),true,(107987/1000000)⟩⟩, .regular ⟨.polynomial 33,[355, 8],⟨areaIndex (2,3,4),true,(729993/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[356, 1],⟨areaIndex (2,3,5),true,(707837/1000000)⟩⟩, .regular ⟨.polynomial 35,[385, 4, 27],⟨areaIndex (0,3,5),true,(235499/500000)⟩⟩,
   .regular ⟨.polynomial 58,[5, 15, 3],⟨areaIndex (0,5,7),true,(77461/200000)⟩⟩, .regular ⟨.polynomial 36,[10, 376, 371],⟨areaIndex (1,2,3),true,(90413/250000)⟩⟩,
   .regular ⟨.polynomial 37,[367, 34, 13],⟨areaIndex (2,4,7),true,(331721/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 15, 354],⟨areaIndex (2,5,9),true,(17751/50000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(17751/50000)⟩, ⟨areaIndex (2,4,7),true,(331721/1000000)⟩, ⟨areaIndex (1,2,3),true,(90413/250000)⟩,
   ⟨areaIndex (0,5,7),true,(77461/200000)⟩, ⟨areaIndex (0,3,5),true,(235499/500000)⟩, ⟨areaIndex (2,3,5),true,(707837/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(729993/1000000)⟩, ⟨areaIndex (5,7,8),true,(107987/1000000)⟩, ⟨areaIndex (3,4,8),true,(223859/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(86579/500000)⟩, ⟨areaIndex (2,5,8),true,(23631/200000)⟩, ⟨areaIndex (1,5,8),true,(22637/100000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 40,[2, 39, 21, 6, 304],⟨areaIndex (1,2,4),true,(169421/500000)⟩⟩, .regular ⟨.polynomial 41,[3, 2, 0, 375, 342],⟨areaIndex (1,2,7),true,(35253/200000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 371, 27, 41, 343],⟨areaIndex (2,5,8),true,(29541/250000)⟩⟩, .regular ⟨.polynomial 42,[403, 11, 393, 384, 354],⟨areaIndex (1,3,8),true,(15769/125000)⟩⟩,
   .regular ⟨.polynomial 6,[385, 378, 383, 10, 352],⟨areaIndex (3,4,7),true,(19323/100000)⟩⟩, .regular ⟨.polynomial 44,[4, 370, 383, 11, 351],⟨areaIndex (2,4,5),true,(15189/125000)⟩⟩,
   .regular ⟨.polynomial 45,[404, 11, 10, 27, 351],⟨areaIndex (0,2,5),true,(29771/125000)⟩⟩, .regular ⟨.polynomial 46,[9, 41, 13, 19, 6, 397, 353],⟨areaIndex (0,2,8),true,(179331/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[9, 4, 23, 10, 377, 387, 354],⟨areaIndex (2,7,8),true,(109093/1000000)⟩⟩, .regular ⟨.polynomial 49,[5, 9, 369, 30, 37, 6, 313],⟨areaIndex (1,8,9),true,(40899/200000)⟩⟩,
   .regular ⟨.polynomial 50,[404, 369, 14, 379, 3, 18, 314],⟨areaIndex (0,4,8),true,(35839/250000)⟩⟩, .regular ⟨.polynomial 15,[13, 370, 391, 380, 32, 19, 315],⟨areaIndex (1,4,8),true,(47109/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(47109/250000)⟩, ⟨areaIndex (0,4,8),true,(35839/250000)⟩, ⟨areaIndex (1,8,9),true,(40899/200000)⟩,
   ⟨areaIndex (2,7,8),true,(109093/1000000)⟩, ⟨areaIndex (0,2,8),true,(179331/1000000)⟩, ⟨areaIndex (0,2,5),true,(29771/125000)⟩,
   ⟨areaIndex (2,4,5),true,(15189/125000)⟩, ⟨areaIndex (3,4,7),true,(19323/100000)⟩, ⟨areaIndex (1,3,8),true,(15769/125000)⟩,
   ⟨areaIndex (2,5,8),true,(29541/250000)⟩, ⟨areaIndex (1,2,7),true,(35253/200000)⟩, ⟨areaIndex (1,2,4),true,(169421/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 52,[393, 367, 34, 23, 40, 371, 355],⟨areaIndex (3,5,8),true,(6413/31250)⟩⟩, .regular ⟨.polynomial 18,[15, 370, 394, 379, 12, 374, 354],⟨areaIndex (1,7,9),true,(38213/250000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 369, 379, 30, 8, 374, 318],⟨areaIndex (4,8,9),true,(126979/1000000)⟩⟩, .regular ⟨.polynomial 23,[13, 394, 389],⟨areaIndex (1,2,3),true,(72453/200000)⟩⟩,
   .regular ⟨.polynomial 25,[395, 2, 377],⟨areaIndex (1,3,9),true,(84713/250000)⟩⟩, .regular ⟨.polynomial 55,[5, 37, 32],⟨areaIndex (1,4,7),true,(115307/250000)⟩⟩,
   .regular ⟨.polynomial 59,[359, 392, 13],⟨areaIndex (2,4,7),false,(573153/1000000)⟩⟩, .regular ⟨.polynomial 56,[393, 10, 381],⟨areaIndex (2,3,8),true,(295093/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[389, 11, 35],⟨areaIndex (2,4,7),true,(83059/250000)⟩⟩, .regular ⟨.polynomial 26,[390, 37, 6],⟨areaIndex (2,4,9),true,(90961/250000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 383, 379],⟨areaIndex (3,4,9),true,(37923/100000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(72453/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(72453/200000)⟩, ⟨areaIndex (3,4,9),true,(37923/100000)⟩, ⟨areaIndex (2,4,9),true,(90961/250000)⟩,
   ⟨areaIndex (2,4,7),true,(83059/250000)⟩, ⟨areaIndex (2,3,8),true,(295093/1000000)⟩, ⟨areaIndex (2,4,7),false,(573153/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(115307/250000)⟩, ⟨areaIndex (1,3,9),true,(84713/250000)⟩, ⟨areaIndex (1,2,3),true,(72453/200000)⟩,
   ⟨areaIndex (4,8,9),true,(126979/1000000)⟩, ⟨areaIndex (1,7,9),true,(38213/250000)⟩, ⟨areaIndex (3,5,8),true,(6413/31250)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[375, 32, 13, 414, 38, 403, 6],⟨areaIndex (1,7,8),true,(28569/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[373, 399, 404, 23, 37, 17, 415],⟨areaIndex (0,7,8),true,(53143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[374, 400, 405, 24, 2, 330],⟨areaIndex (2,5,7),false,(76921/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[375, 401, 406, 25, 405, 21, 392],⟨areaIndex (4,5,7),true,(98521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[326, 43, 3, 16, 410, 6, 394],⟨areaIndex (2,8,9),true,(18/125)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[371, 384, 19, 40, 11, 1, 386],⟨areaIndex (4,7,8),true,(13029/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[371, 25, 9, 404, 431, 430, 429],⟨areaIndex (0,1,7),true,(997/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[372, 26, 10, 405, 15, 30],⟨areaIndex (1,2,7),true,(176719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[373, 40, 401, 12, 8, 412, 410],⟨areaIndex (1,5,8),true,(56703/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[374, 41, 402, 13, 38, 27],⟨areaIndex (2,5,8),true,(29581/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[15, 4, 25, 403, 27, 422, 37],⟨areaIndex (0,5,8),true,(173753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 42, 26, 1, 41, 400, 30],⟨areaIndex (3,4,8),true,(112027/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(112027/500000)⟩, ⟨areaIndex (0,5,8),true,(173753/1000000)⟩, ⟨areaIndex (2,5,8),true,(29581/250000)⟩,
   ⟨areaIndex (1,5,8),true,(56703/250000)⟩, ⟨areaIndex (1,2,7),true,(176719/1000000)⟩, ⟨areaIndex (0,1,7),true,(997/8000)⟩,
   ⟨areaIndex (4,7,8),true,(13029/100000)⟩, ⟨areaIndex (2,8,9),true,(18/125)⟩, ⟨areaIndex (4,5,7),true,(98521/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(76921/125000)⟩, ⟨areaIndex (0,7,8),true,(53143/500000)⟩, ⟨areaIndex (1,7,8),true,(28569/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[373, 393, 397, 31, 23, 395, 391],⟨areaIndex (5,7,8),true,(108037/1000000)⟩⟩, .regular ⟨.polynomial 33,[399, 7],⟨areaIndex (2,3,4),true,(36507/50000)⟩⟩,
   .regular ⟨.polynomial 34,[400, 1],⟨areaIndex (2,3,5),true,(707887/1000000)⟩⟩, .regular ⟨.polynomial 35,[429, 4, 26],⟨areaIndex (0,3,5),true,(471969/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[5, 14, 3],⟨areaIndex (0,5,7),true,(97019/250000)⟩⟩, .regular ⟨.polynomial 36,[9, 420, 415],⟨areaIndex (1,2,3),true,(362719/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[411, 33, 12],⟨areaIndex (2,4,7),true,(332383/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 14, 398],⟨areaIndex (2,5,9),true,(88831/250000)⟩⟩,
   .regular ⟨.polynomial 40,[2, 38, 20, 6, 348],⟨areaIndex (1,2,4),true,(340219/1000000)⟩⟩, .regular ⟨.polynomial 41,[3, 2, 0, 419, 386],⟨areaIndex (1,2,7),true,(88553/500000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 415, 26, 40, 387],⟨areaIndex (2,5,8),true,(11833/100000)⟩⟩, .regular ⟨.polynomial 42,[447, 11, 437, 428, 398],⟨areaIndex (1,3,8),true,(126193/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(126193/1000000)⟩, ⟨areaIndex (2,5,8),true,(11833/100000)⟩, ⟨areaIndex (1,2,7),true,(88553/500000)⟩,
   ⟨areaIndex (1,2,4),true,(340219/1000000)⟩, ⟨areaIndex (2,5,9),true,(88831/250000)⟩, ⟨areaIndex (2,4,7),true,(332383/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(362719/1000000)⟩, ⟨areaIndex (0,5,7),true,(97019/250000)⟩, ⟨areaIndex (0,3,5),true,(471969/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(707887/1000000)⟩, ⟨areaIndex (2,3,4),true,(36507/50000)⟩, ⟨areaIndex (5,7,8),true,(108037/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 6,[429, 422, 427, 10, 396],⟨areaIndex (3,4,7),true,(773/4000)⟩⟩, .regular ⟨.polynomial 44,[4, 414, 427, 11, 395],⟨areaIndex (2,4,5),true,(15209/125000)⟩⟩,
   .regular ⟨.polynomial 45,[448, 11, 10, 26, 395],⟨areaIndex (0,2,5),true,(119581/500000)⟩⟩, .regular ⟨.polynomial 60,[8, 3, 21, 9, 420, 430, 397],⟨areaIndex (2,7,8),true,(13677/125000)⟩⟩,
   .regular ⟨.polynomial 49,[4, 8, 412, 28, 35, 5, 356],⟨areaIndex (1,8,9),true,(5127/25000)⟩⟩, .regular ⟨.polynomial 50,[447, 412, 13, 422, 2, 17, 357],⟨areaIndex (0,4,8),true,(17969/125000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 413, 434, 423, 30, 18, 358],⟨areaIndex (1,4,8),true,(188953/1000000)⟩⟩, .regular ⟨.polynomial 52,[436, 410, 32, 22, 38, 414, 398],⟨areaIndex (3,5,8),true,(41091/200000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 413, 437, 422, 11, 417, 397],⟨areaIndex (1,7,9),true,(38279/250000)⟩⟩, .regular ⟨.polynomial 23,[11, 436, 431],⟨areaIndex (1,2,3),true,(181553/500000)⟩⟩,
   .regular ⟨.polynomial 25,[437, 1, 419],⟨areaIndex (1,3,9),true,(84779/250000)⟩⟩, .regular ⟨.polynomial 55,[4, 34, 29],⟨areaIndex (1,4,7),true,(57761/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(57761/125000)⟩, ⟨areaIndex (1,3,9),true,(84779/250000)⟩, ⟨areaIndex (1,2,3),true,(181553/500000)⟩,
   ⟨areaIndex (1,7,9),true,(38279/250000)⟩, ⟨areaIndex (3,5,8),true,(41091/200000)⟩, ⟨areaIndex (1,4,8),true,(188953/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(17969/125000)⟩, ⟨areaIndex (1,8,9),true,(5127/25000)⟩, ⟨areaIndex (2,7,8),true,(13677/125000)⟩,
   ⟨areaIndex (0,2,5),true,(119581/500000)⟩, ⟨areaIndex (2,4,5),true,(15209/125000)⟩, ⟨areaIndex (3,4,7),true,(773/4000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 59,[401, 434, 11],⟨areaIndex (2,4,7),false,(573133/1000000)⟩⟩, .regular ⟨.polynomial 56,[435, 9, 423],⟨areaIndex (2,3,8),true,(36927/125000)⟩⟩,
   .regular ⟨.polynomial 57,[431, 10, 32],⟨areaIndex (2,4,7),true,(166353/500000)⟩⟩, .regular ⟨.polynomial 27,[14, 424, 420],⟨areaIndex (3,4,9),true,(1517/4000)⟩⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(181553/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[416, 29, 11, 455, 34, 444, 5],⟨areaIndex (1,7,8),true,(142967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[414, 440, 445, 20, 1, 370],⟨areaIndex (2,5,7),false,(76907/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[415, 441, 446, 21, 445, 17, 432],⟨areaIndex (4,5,7),true,(98543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[410, 423, 15, 35, 8, 0, 425],⟨areaIndex (4,7,8),true,(65191/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[410, 20, 6, 443, 11, 24],⟨areaIndex (1,2,7),true,(11087/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[411, 34, 439, 8, 471, 470, 469],⟨areaIndex (0,1,8),true,(13229/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[412, 35, 440, 9, 6, 451, 449],⟨areaIndex (1,5,8),true,(22709/100000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(22709/100000)⟩, ⟨areaIndex (0,1,8),true,(13229/125000)⟩, ⟨areaIndex (1,2,7),true,(11087/62500)⟩,
   ⟨areaIndex (4,7,8),true,(65191/500000)⟩, ⟨areaIndex (4,5,7),true,(98543/1000000)⟩, ⟨areaIndex (2,5,7),false,(76907/125000)⟩,
   ⟨areaIndex (1,7,8),true,(142967/1000000)⟩, ⟨areaIndex (1,2,5),true,(181553/500000)⟩, ⟨areaIndex (3,4,9),true,(1517/4000)⟩,
   ⟨areaIndex (2,4,7),true,(166353/500000)⟩, ⟨areaIndex (2,3,8),true,(36927/125000)⟩, ⟨areaIndex (2,4,7),false,(573133/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[413, 36, 441, 10, 33, 22],⟨areaIndex (2,5,8),true,(11843/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,4), 8,0,5, true⟩,[12, 4, 21, 442, 22, 461, 32],⟨areaIndex (0,5,8),true,(174131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[7, 37, 22, 1, 36, 439, 25],⟨areaIndex (3,4,8),true,(14011/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[412, 432, 436, 26, 19, 434, 430],⟨areaIndex (5,7,8),true,(108069/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[438, 7],⟨areaIndex (2,3,4),true,(91279/125000)⟩⟩, .regular ⟨.polynomial 34,[439, 1],⟨areaIndex (2,3,5),true,(707919/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[468, 4, 22],⟨areaIndex (0,3,5),true,(236293/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 458, 453],⟨areaIndex (1,2,3),true,(5678/15625)⟩⟩,
   .regular ⟨.polynomial 37,[449, 28, 11],⟨areaIndex (2,4,7),true,(166399/500000)⟩⟩, .regular ⟨.polynomial 40,[1, 31, 16, 4, 385],⟨areaIndex (1,2,4),true,(341087/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 1, 0, 456, 423],⟨areaIndex (1,2,7),true,(35527/200000)⟩⟩, .regular ⟨.polynomial 42,[483, 8, 473, 464, 434],⟨areaIndex (1,3,8),true,(63109/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(63109/500000)⟩, ⟨areaIndex (1,2,7),true,(35527/200000)⟩, ⟨areaIndex (1,2,4),true,(341087/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(166399/500000)⟩, ⟨areaIndex (1,2,3),true,(5678/15625)⟩, ⟨areaIndex (0,3,5),true,(236293/500000)⟩,
   ⟨areaIndex (2,3,5),true,(707919/1000000)⟩, ⟨areaIndex (2,3,4),true,(91279/125000)⟩, ⟨areaIndex (5,7,8),true,(108069/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(14011/62500)⟩, ⟨areaIndex (0,5,8),true,(174131/1000000)⟩, ⟨areaIndex (2,5,8),true,(11843/100000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 6,[465, 458, 463, 7, 432],⟨areaIndex (3,4,7),true,(96631/500000)⟩⟩, .regular ⟨.polynomial 44,[3, 450, 463, 8, 431],⟨areaIndex (2,4,5),true,(121773/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[484, 8, 7, 21, 431],⟨areaIndex (0,2,5),true,(14987/62500)⟩⟩, .regular ⟨.polynomial 46,[7, 33, 10, 16, 5, 477, 433],⟨areaIndex (0,2,8),true,(180297/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[7, 4, 19, 8, 457, 467, 434],⟨areaIndex (2,7,8),true,(5481/50000)⟩⟩, .regular ⟨.polynomial 50,[483, 448, 10, 458, 2, 14, 393],⟨areaIndex (0,4,8),true,(36001/250000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 449, 470, 459, 25, 15, 394],⟨areaIndex (1,4,8),true,(94639/500000)⟩⟩, .regular ⟨.polynomial 52,[472, 446, 27, 19, 32, 450, 434],⟨areaIndex (3,5,8),true,(41121/200000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 449, 473, 458, 10, 453, 433],⟨areaIndex (1,7,9),true,(153283/1000000)⟩⟩, .regular ⟨.polynomial 61,[483, 3, 18],⟨areaIndex (0,3,4),true,(23059/50000)⟩⟩,
   .regular ⟨.polynomial 53,[484, 20, 2],⟨areaIndex (0,3,5),true,(14773/31250)⟩⟩, .regular ⟨.polynomial 23,[12, 474, 469],⟨areaIndex (1,2,3),true,(72727/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(72727/200000)⟩, ⟨areaIndex (0,3,5),true,(14773/31250)⟩, ⟨areaIndex (0,3,4),true,(23059/50000)⟩,
   ⟨areaIndex (1,7,9),true,(153283/1000000)⟩, ⟨areaIndex (3,5,8),true,(41121/200000)⟩, ⟨areaIndex (1,4,8),true,(94639/500000)⟩,
   ⟨areaIndex (0,4,8),true,(36001/250000)⟩, ⟨areaIndex (2,7,8),true,(5481/50000)⟩, ⟨areaIndex (0,2,8),true,(180297/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(14987/62500)⟩, ⟨areaIndex (2,4,5),true,(121773/1000000)⟩, ⟨areaIndex (3,4,7),true,(96631/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 55,[5, 30, 27],⟨areaIndex (1,4,7),true,(462627/1000000)⟩⟩, .regular ⟨.polynomial 56,[471, 8, 459],⟨areaIndex (2,3,8),true,(14781/50000)⟩⟩,
   .regular ⟨.polynomial 57,[467, 9, 29],⟨areaIndex (2,4,7),true,(166501/500000)⟩⟩, .regular ⟨.polynomial 27,[14, 460, 456],⟨areaIndex (3,4,9),true,(189631/500000)⟩⟩,
   .regular ⟨.polynomial 62,[6],⟨areaIndex (0,1,3),false,(26941/50000)⟩⟩, .regular ⟨.polynomial 30,[5],⟨areaIndex (1,2,5),true,(72727/200000)⟩⟩,
   .regular ⟨.polynomial 31,[24],⟨areaIndex (3,4,5),false,(292081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[451, 477, 482, 20, 32, 15, 493],⟨areaIndex (0,7,8),true,(106417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[452, 478, 483, 21, 2, 408],⟨areaIndex (2,5,7),false,(123037/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[446, 20, 6, 479, 9, 23],⟨areaIndex (1,2,7),true,(22227/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[447, 31, 475, 8, 28, 20],⟨areaIndex (2,5,8),true,(118497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 31, 18, 0, 30, 472, 22],⟨areaIndex (3,4,8),true,(112127/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(112127/500000)⟩, ⟨areaIndex (2,5,8),true,(118497/1000000)⟩, ⟨areaIndex (1,2,7),true,(22227/125000)⟩,
   ⟨areaIndex (2,5,7),false,(123037/200000)⟩, ⟨areaIndex (0,7,8),true,(106417/1000000)⟩, ⟨areaIndex (3,4,5),false,(292081/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(72727/200000)⟩, ⟨areaIndex (0,1,3),false,(26941/50000)⟩, ⟨areaIndex (3,4,9),true,(189631/500000)⟩,
   ⟨areaIndex (2,4,7),true,(166501/500000)⟩, ⟨areaIndex (2,3,8),true,(14781/50000)⟩, ⟨areaIndex (1,4,7),true,(462627/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[445, 465, 469, 23, 16, 467, 463],⟨areaIndex (5,7,8),true,(108089/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(108089/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(26941/50000)⟩, ⟨areaIndex (0,3,5),true,(14773/31250)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(106417/1000000)⟩, ⟨areaIndex (1,2,3),true,(72727/200000)⟩,
   ⟨areaIndex (1,2,7),true,(22227/125000)⟩, ⟨areaIndex (1,4,7),true,(462627/1000000)⟩, ⟨areaIndex (1,7,9),true,(153283/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(91279/125000)⟩, ⟨areaIndex (2,4,7),true,(166501/500000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(292081/1000000)⟩, ⟨areaIndex (3,4,8),true,(112127/500000)⟩, ⟨areaIndex (3,4,9),true,(189631/500000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(108089/1000000)⟩]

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
  have hsub : exported.all (state37.contains) = true := by decide +kernel
  intro e he
  exact hb38 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmmmpStage0
