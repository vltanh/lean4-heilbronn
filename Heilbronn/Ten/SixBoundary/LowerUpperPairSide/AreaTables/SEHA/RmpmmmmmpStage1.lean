module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(16477/31250)), ((21139/200000),(245483/1000000)), ((101323/200000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(245483/1000000)), ((643147/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((284161/500000),(881851/1000000)), ((58351/250000),(683183/1000000)), ((307647/1000000),(638133/1000000)), ((181213/500000),(182061/250000)), ((71/100),(1)), ((119863/1000000),(126011/250000))]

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
  [⟨areaIndex (3,8,9),false,(544976663361/1000000000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(37437062553/50000000000)⟩,
   ⟨areaIndex (2,4,9),false,(4346664503/6250000000)⟩, ⟨areaIndex (2,3,5),false,(190576961/200000000)⟩, ⟨areaIndex (2,3,4),false,(10712743/12500000)⟩,
   ⟨areaIndex (1,5,9),false,(47378996529/50000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,3),false,(107753815459/125000000000)⟩, ⟨areaIndex (0,1,4),false,(245483/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(64475005933/500000000000)⟩,
   ⟨areaIndex (1,4,9),true,(464517/1000000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(317021508731/500000000000)⟩, ⟨areaIndex (1,3,4),true,(754517/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(65283/250000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(24024659713/250000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(47439658439/125000000000)⟩, ⟨areaIndex (0,2,4),true,(922575991/3125000000)⟩,
   ⟨areaIndex (0,2,3),true,(36617819977/100000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (544976663361/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (37437062553/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (4346664503/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (190576961/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (10712743/12500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (47378996529/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (107753815459/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (245483/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (64475005933/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (464517/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (317021508731/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (754517/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (65283/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (24024659713/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (47439658439/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (922575991/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (36617819977/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,4,7) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 0 3 8 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 4 0 5 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 1 3 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 4 3 5 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 5 1 2 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 4 9 1 2 3 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 0 2 3 4

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 9 1 2 3 4

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 9 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 8 9 1 3 4 5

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

def relation34 : Relation := .fan (0,5,7) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (1,2,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,4,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,4,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,5,9) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 0 8 1 2 3 4

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 1 3 2 4 5 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 1 3 2 4 7 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 5 1 3 8 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 4 8 1 2 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 5 7 0 2 4 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 5 8 1 3 4 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 8 9 2 3 4 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,3,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,4,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (1,4,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (2,3,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (2,4,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def terms55 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation56 : Relation := .fan (0,3,5) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 4 8 0 2 3 5

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,3,4,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def terms61 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   clause55_holds S hs,
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   clause61_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[50, 48, 21],⟨areaIndex (0,4,7),true,(141049/500000)⟩⟩, .regular ⟨.polynomial 1,[6, 36, 34],⟨areaIndex (3,4,7),false,(24251/50000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 36, 34],⟨areaIndex (3,4,8),false,(24251/50000)⟩⟩, .regular ⟨.polynomial 3,[67, 54, 64, 59, 20],⟨areaIndex (0,2,5),true,(36769/250000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 37, 60, 39, 9],⟨areaIndex (0,2,7),true,(37811/250000)⟩⟩, .regular ⟨.polynomial 5,[52, 37, 51, 39, 10],⟨areaIndex (1,2,8),true,(57643/500000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 33, 59, 50, 21],⟨areaIndex (1,3,8),true,(103887/1000000)⟩⟩, .regular ⟨.polynomial 7,[51, 42, 49, 44, 19],⟨areaIndex (3,4,7),true,(194109/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 43, 50, 44, 20],⟨areaIndex (3,5,7),true,(35593/200000)⟩⟩, .regular ⟨.polynomial 9,[65, 37, 60, 46, 24],⟨areaIndex (2,4,5),true,(3469/31250)⟩⟩,
   .regular ⟨.polynomial 10,[44, 29, 42, 33, 7],⟨areaIndex (2,8,9),true,(106993/1000000)⟩⟩, .regular ⟨.polynomial 11,[64, 42, 34, 67, 63, 43, 16],⟨areaIndex (0,8,9),true,(156661/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(156661/1000000)⟩, ⟨areaIndex (2,8,9),true,(106993/1000000)⟩, ⟨areaIndex (2,4,5),true,(3469/31250)⟩,
   ⟨areaIndex (3,5,7),true,(35593/200000)⟩, ⟨areaIndex (3,4,7),true,(194109/1000000)⟩, ⟨areaIndex (1,3,8),true,(103887/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(57643/500000)⟩, ⟨areaIndex (0,2,7),true,(37811/250000)⟩, ⟨areaIndex (0,2,5),true,(36769/250000)⟩,
   ⟨areaIndex (3,4,8),false,(24251/50000)⟩, ⟨areaIndex (3,4,7),false,(24251/50000)⟩, ⟨areaIndex (0,4,7),true,(141049/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[30, 68, 0, 2, 61, 44, 15],⟨areaIndex (0,5,8),true,(3181/31250)⟩⟩, .regular ⟨.polynomial 13,[6, 44, 36, 59, 54, 45, 18],⟨areaIndex (1,8,9),true,(74553/500000)⟩⟩,
   .regular ⟨.polynomial 14,[32, 51, 37, 4, 40, 46, 17],⟨areaIndex (3,5,8),true,(34929/200000)⟩⟩, .regular ⟨.polynomial 15,[61, 0, 47, 58, 9, 43, 19],⟨areaIndex (1,4,8),true,(120993/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[63, 36, 51, 55, 58, 47, 17],⟨areaIndex (1,2,7),true,(137023/1000000)⟩⟩, .regular ⟨.polynomial 17,[74, 37, 72, 46, 73, 41, 22],⟨areaIndex (0,7,9),true,(28239/250000)⟩⟩,
   .regular ⟨.polynomial 18,[65, 38, 62, 47, 64, 42, 23],⟨areaIndex (1,7,9),true,(140489/1000000)⟩⟩, .regular ⟨.polynomial 19,[47, 48, 9, 43, 55, 39, 24],⟨areaIndex (5,7,9),true,(97447/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 38, 48, 6, 60, 43, 29],⟨areaIndex (4,8,9),true,(28663/250000)⟩⟩, .regular ⟨.polynomial 21,[75, 3, 45],⟨areaIndex (0,3,9),true,(74739/250000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 10, 40],⟨areaIndex (0,5,9),true,(351453/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 65, 58],⟨areaIndex (1,2,3),true,(323023/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(323023/1000000)⟩, ⟨areaIndex (0,5,9),true,(351453/1000000)⟩, ⟨areaIndex (0,3,9),true,(74739/250000)⟩,
   ⟨areaIndex (4,8,9),true,(28663/250000)⟩, ⟨areaIndex (5,7,9),true,(97447/1000000)⟩, ⟨areaIndex (1,7,9),true,(140489/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(28239/250000)⟩, ⟨areaIndex (1,2,7),true,(137023/1000000)⟩, ⟨areaIndex (1,4,8),true,(120993/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(34929/200000)⟩, ⟨areaIndex (1,8,9),true,(74553/500000)⟩, ⟨areaIndex (0,5,8),true,(3181/31250)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[68, 66, 22],⟨areaIndex (1,4,7),true,(362497/1000000)⟩⟩, .regular ⟨.polynomial 25,[67, 6, 49],⟨areaIndex (1,3,9),true,(326489/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[58, 15, 5],⟨areaIndex (2,4,9),true,(62929/200000)⟩⟩, .regular ⟨.polynomial 27,[19, 51, 47],⟨areaIndex (3,4,9),true,(380109/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[56],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .support 29 ⟨areaIndex (3,4,9), areaIndex (3,8,9), areaIndex (3,4,8), (1023/1000)⟩ [1, 29] ⟨areaIndex (3,4,8),true,(35523/200000)⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(323023/1000000)⟩⟩, .regular ⟨.polynomial 31,[59],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 32,[69],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[49, 68, 87, 28, 84, 23, 61],⟨areaIndex (4,5,7),true,(47471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[49, 4, 84, 87, 94, 76, 9],⟨areaIndex (1,7,8),true,(61621/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[50, 5, 85, 88, 93, 9, 74],⟨areaIndex (1,8,9),true,(32353/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(32353/200000)⟩, ⟨areaIndex (1,7,8),true,(61621/500000)⟩, ⟨areaIndex (4,5,7),true,(47471/500000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(323023/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(35523/200000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,4,9),true,(380109/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(62929/200000)⟩, ⟨areaIndex (1,3,9),true,(326489/1000000)⟩, ⟨areaIndex (1,4,7),true,(362497/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[49, 54, 24, 23, 35, 2, 56],⟨areaIndex (4,7,8),true,(56663/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[49, 72, 79, 20, 48, 47],⟨areaIndex (1,4,7),false,(379297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[50, 73, 80, 21, 7, 6],⟨areaIndex (2,5,7),false,(620627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[51, 74, 81, 22, 79, 29, 67],⟨areaIndex (4,5,7),true,(48557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[48, 64, 21, 82, 99, 93, 28],⟨areaIndex (0,7,8),true,(10141/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[3, 4, 6, 25, 86, 14, 70],⟨areaIndex (2,8,9),true,(8063/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[48, 60, 6, 80, 86, 70, 14],⟨areaIndex (3,4,8),true,(39399/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[49, 61, 7, 81, 18, 3, 63],⟨areaIndex (4,7,8),true,(15019/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[49, 36, 77, 79, 108, 107, 106],⟨areaIndex (0,1,7),true,(29963/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[50, 2, 77, 79, 109, 108, 107],⟨areaIndex (0,1,8),true,(13203/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[51, 3, 78, 80, 15, 89, 86],⟨areaIndex (1,5,8),true,(26623/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[52, 4, 79, 81, 83, 37],⟨areaIndex (2,5,8),true,(13931/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(13931/125000)⟩, ⟨areaIndex (1,5,8),true,(26623/125000)⟩, ⟨areaIndex (0,1,8),true,(13203/125000)⟩,
   ⟨areaIndex (0,1,7),true,(29963/250000)⟩, ⟨areaIndex (4,7,8),true,(15019/125000)⟩, ⟨areaIndex (3,4,8),true,(39399/200000)⟩,
   ⟨areaIndex (2,8,9),true,(8063/62500)⟩, ⟨areaIndex (0,7,8),true,(10141/100000)⟩, ⟨areaIndex (4,5,7),true,(48557/500000)⟩,
   ⟨areaIndex (2,5,7),false,(620627/1000000)⟩, ⟨areaIndex (1,4,7),false,(379297/500000)⟩, ⟨areaIndex (4,7,8),true,(56663/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[51, 27, 6, 80, 44, 99, 25],⟨areaIndex (0,5,8),true,(5459/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[51, 67, 7, 1, 86, 77, 21],⟨areaIndex (3,4,8),true,(13149/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[51, 70, 74, 42, 35, 72, 68],⟨areaIndex (5,7,8),true,(5197/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[22, 31, 75, 42, 27, 20, 96],⟨areaIndex (1,2,7),true,(148653/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[77, 8],⟨areaIndex (2,3,4),true,(360001/500000)⟩⟩, .regular ⟨.polynomial 34,[4, 12, 2],⟨areaIndex (0,5,7),true,(13673/40000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 96, 89],⟨areaIndex (1,2,3),true,(334653/1000000)⟩⟩, .regular ⟨.polynomial 36,[87, 85, 11],⟨areaIndex (2,4,7),true,(38269/125000)⟩⟩,
   .regular ⟨.polynomial 37,[88, 14, 35],⟨areaIndex (2,4,9),true,(16833/50000)⟩⟩, .regular ⟨.polynomial 38,[9, 15, 75],⟨areaIndex (2,5,9),true,(20841/62500)⟩⟩,
   .regular ⟨.polynomial 39,[3, 48, 27, 5, 26],⟨areaIndex (1,2,4),true,(148691/500000)⟩⟩, .regular ⟨.polynomial 6,[122, 9, 112, 103, 74],⟨areaIndex (1,3,8),true,(128143/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(128143/1000000)⟩, ⟨areaIndex (1,2,4),true,(148691/500000)⟩, ⟨areaIndex (2,5,9),true,(20841/62500)⟩,
   ⟨areaIndex (2,4,9),true,(16833/50000)⟩, ⟨areaIndex (2,4,7),true,(38269/125000)⟩, ⟨areaIndex (1,2,3),true,(334653/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(13673/40000)⟩, ⟨areaIndex (2,3,4),true,(360001/500000)⟩, ⟨areaIndex (1,2,7),true,(148653/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(5197/50000)⟩, ⟨areaIndex (3,4,8),true,(13149/62500)⟩, ⟨areaIndex (0,5,8),true,(5459/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 7,[104, 95, 102, 7, 72],⟨areaIndex (3,4,7),true,(98797/500000)⟩⟩, .regular ⟨.polynomial 40,[117, 83, 112, 93, 28],⟨areaIndex (0,4,8),true,(117989/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 90, 102, 9, 72],⟨areaIndex (2,4,5),true,(116019/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 1, 10, 17, 4, 116, 73],⟨areaIndex (0,2,8),true,(80057/500000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 4, 86, 9, 96, 107, 74],⟨areaIndex (2,5,8),true,(1467/12500)⟩⟩, .regular ⟨.polynomial 44,[9, 5, 21, 10, 97, 107, 75],⟨areaIndex (2,7,8),true,(197/2000)⟩⟩,
   .regular ⟨.polynomial 11,[119, 9, 89, 122, 44, 98, 71],⟨areaIndex (0,8,9),true,(165083/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 9, 90, 36, 41, 2, 35],⟨areaIndex (1,8,9),true,(188721/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 90, 111, 100, 37, 18, 36],⟨areaIndex (1,4,8),true,(174253/1000000)⟩⟩, .regular ⟨.polynomial 16,[14, 89, 104, 108, 111, 12, 70],⟨areaIndex (1,2,7),true,(152207/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[126, 19, 102, 16, 6, 30, 31],⟨areaIndex (0,4,8),true,(125719/1000000)⟩⟩, .regular ⟨.polynomial 48,[115, 89, 43, 24, 45, 93, 78],⟨areaIndex (3,5,8),true,(10147/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(10147/50000)⟩, ⟨areaIndex (0,4,8),true,(125719/1000000)⟩, ⟨areaIndex (1,2,7),true,(152207/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(174253/1000000)⟩, ⟨areaIndex (1,8,9),true,(188721/1000000)⟩, ⟨areaIndex (0,8,9),true,(165083/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(197/2000)⟩, ⟨areaIndex (2,5,8),true,(1467/12500)⟩, ⟨areaIndex (0,2,8),true,(80057/500000)⟩,
   ⟨areaIndex (2,4,5),true,(116019/1000000)⟩, ⟨areaIndex (0,4,8),true,(117989/1000000)⟩, ⟨areaIndex (3,4,7),true,(98797/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[17, 92, 116, 101, 13, 96, 77],⟨areaIndex (1,7,9),true,(75231/500000)⟩⟩, .regular ⟨.polynomial 49,[20, 91, 101, 31, 10, 96, 41],⟨areaIndex (4,8,9),true,(61371/500000)⟩⟩,
   .regular ⟨.polynomial 50,[127, 25, 2],⟨areaIndex (0,3,5),true,(86483/200000)⟩⟩, .regular ⟨.polynomial 51,[4, 34, 31],⟨areaIndex (0,4,7),true,(347281/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 118, 111],⟨areaIndex (1,2,3),true,(338207/1000000)⟩⟩, .regular ⟨.polynomial 25,[119, 4, 101],⟨areaIndex (1,3,9),true,(168231/500000)⟩⟩,
   .regular ⟨.polynomial 52,[9, 43, 34],⟨areaIndex (1,4,7),true,(417647/1000000)⟩⟩, .regular ⟨.polynomial 53,[114, 13, 104],⟨areaIndex (2,3,8),true,(569/2000)⟩⟩,
   .regular ⟨.polynomial 54,[112, 14, 36],⟨areaIndex (2,4,7),true,(77913/250000)⟩⟩, .regular ⟨.polynomial 26,[113, 39, 7],⟨areaIndex (2,4,9),true,(1379/4000)⟩⟩,
   .regular ⟨.polynomial 27,[21, 106, 102],⟨areaIndex (3,4,9),true,(191797/500000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(338207/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(338207/1000000)⟩, ⟨areaIndex (3,4,9),true,(191797/500000)⟩, ⟨areaIndex (2,4,9),true,(1379/4000)⟩,
   ⟨areaIndex (2,4,7),true,(77913/250000)⟩, ⟨areaIndex (2,3,8),true,(569/2000)⟩, ⟨areaIndex (1,4,7),true,(417647/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(168231/500000)⟩, ⟨areaIndex (1,2,3),true,(338207/1000000)⟩, ⟨areaIndex (0,4,7),true,(347281/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(86483/200000)⟩, ⟨areaIndex (4,8,9),true,(61371/500000)⟩, ⟨areaIndex (1,7,9),true,(75231/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[99, 34, 13, 137, 39, 126, 5],⟨areaIndex (1,7,8),true,(136247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[98, 103, 18, 36, 9, 45, 105],⟨areaIndex (4,7,8),true,(377/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[98, 121, 128, 16, 126, 23, 114],⟨areaIndex (4,5,7),true,(19557/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[97, 37, 18, 27, 148, 12, 138],⟨areaIndex (0,5,8),true,(79567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[50, 2, 3, 19, 133, 6, 117],⟨areaIndex (2,8,9),true,(27643/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[95, 107, 21, 42, 133, 117, 6],⟨areaIndex (3,4,8),true,(5581/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[96, 108, 22, 43, 11, 3, 110],⟨areaIndex (4,7,8),true,(25163/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[96, 30, 10, 126, 155, 154, 153],⟨areaIndex (0,1,7),true,(122833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[97, 31, 11, 127, 15, 33],⟨areaIndex (1,2,7),true,(77629/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[98, 3, 125, 13, 9, 136, 133],⟨areaIndex (1,5,8),true,(111797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[95, 114, 118, 33, 22, 116, 112],⟨areaIndex (5,7,8),true,(26933/250000)⟩⟩, .regular ⟨.polynomial 33,[120, 4],⟨areaIndex (2,3,4),true,(145133/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(145133/200000)⟩, ⟨areaIndex (5,7,8),true,(26933/250000)⟩, ⟨areaIndex (1,5,8),true,(111797/500000)⟩,
   ⟨areaIndex (1,2,7),true,(77629/500000)⟩, ⟨areaIndex (0,1,7),true,(122833/1000000)⟩, ⟨areaIndex (4,7,8),true,(25163/200000)⟩,
   ⟨areaIndex (3,4,8),true,(5581/25000)⟩, ⟨areaIndex (2,8,9),true,(27643/200000)⟩, ⟨areaIndex (0,5,8),true,(79567/500000)⟩,
   ⟨areaIndex (4,5,7),true,(19557/200000)⟩, ⟨areaIndex (4,7,8),true,(377/3125)⟩, ⟨areaIndex (1,7,8),true,(136247/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 55,[121, 1],⟨areaIndex (2,3,5),true,(353791/500000)⟩⟩, .regular ⟨.polynomial 56,[150, 9, 25],⟨areaIndex (0,3,5),true,(227537/500000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 140, 133],⟨areaIndex (1,2,3),true,(170629/500000)⟩⟩, .regular ⟨.polynomial 36,[131, 33, 8],⟨areaIndex (2,4,7),true,(63463/200000)⟩⟩,
   .regular ⟨.polynomial 38,[35, 11, 118],⟨areaIndex (2,5,9),true,(13943/40000)⟩⟩, .regular ⟨.polynomial 39,[2, 38, 17, 5, 69],⟨areaIndex (1,2,4),true,(314241/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[3, 2, 0, 137, 107],⟨areaIndex (1,2,7),true,(40113/250000)⟩⟩, .regular ⟨.polynomial 6,[166, 13, 156, 147, 118],⟨areaIndex (1,3,8),true,(327/2500)⟩⟩,
   .regular ⟨.polynomial 7,[148, 139, 146, 8, 116],⟨areaIndex (3,4,7),true,(12397/62500)⟩⟩, .regular ⟨.polynomial 41,[3, 133, 145, 9, 115],⟨areaIndex (2,4,5),true,(59221/500000)⟩⟩,
   .regular ⟨.polynomial 58,[167, 9, 8, 22, 115],⟨areaIndex (0,2,5),true,(44379/200000)⟩⟩, .regular ⟨.polynomial 43,[1, 3, 129, 8, 139, 150, 117],⟨areaIndex (2,5,8),true,(59373/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(59373/500000)⟩, ⟨areaIndex (0,2,5),true,(44379/200000)⟩, ⟨areaIndex (2,4,5),true,(59221/500000)⟩,
   ⟨areaIndex (3,4,7),true,(12397/62500)⟩, ⟨areaIndex (1,3,8),true,(327/2500)⟩, ⟨areaIndex (1,2,7),true,(40113/250000)⟩,
   ⟨areaIndex (1,2,4),true,(314241/1000000)⟩, ⟨areaIndex (2,5,9),true,(13943/40000)⟩, ⟨areaIndex (2,4,7),true,(63463/200000)⟩,
   ⟨areaIndex (1,2,3),true,(170629/500000)⟩, ⟨areaIndex (0,3,5),true,(227537/500000)⟩, ⟨areaIndex (2,3,5),true,(353791/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 44,[8, 4, 17, 9, 140, 150, 118],⟨areaIndex (2,7,8),true,(104091/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 8, 132, 25, 31, 1, 77],⟨areaIndex (1,8,9),true,(198353/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[167, 132, 12, 142, 3, 20, 78],⟨areaIndex (0,4,8),true,(69411/500000)⟩⟩, .regular ⟨.polynomial 46,[12, 133, 154, 143, 27, 21, 79],⟨areaIndex (1,4,8),true,(91623/500000)⟩⟩,
   .regular ⟨.polynomial 48,[156, 130, 29, 18, 34, 134, 119],⟨areaIndex (3,5,8),true,(104679/500000)⟩⟩, .regular ⟨.polynomial 18,[14, 133, 157, 142, 11, 137, 118],⟨areaIndex (1,7,9),true,(9563/62500)⟩⟩,
   .regular ⟨.polynomial 49,[18, 132, 142, 25, 8, 137, 82],⟨areaIndex (4,8,9),true,(31253/250000)⟩⟩, .regular ⟨.polynomial 50,[168, 27, 2],⟨areaIndex (0,3,5),true,(115373/250000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 158, 151],⟨areaIndex (1,2,3),true,(86613/250000)⟩⟩, .regular ⟨.polynomial 25,[159, 3, 141],⟨areaIndex (1,3,9),true,(5297/15625)⟩⟩,
   .regular ⟨.polynomial 52,[6, 33, 27],⟨areaIndex (1,4,7),true,(111327/250000)⟩⟩, .regular ⟨.polynomial 53,[154, 10, 144],⟨areaIndex (2,3,8),true,(290091/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(290091/1000000)⟩, ⟨areaIndex (1,4,7),true,(111327/250000)⟩, ⟨areaIndex (1,3,9),true,(5297/15625)⟩,
   ⟨areaIndex (1,2,3),true,(86613/250000)⟩, ⟨areaIndex (0,3,5),true,(115373/250000)⟩, ⟨areaIndex (4,8,9),true,(31253/250000)⟩,
   ⟨areaIndex (1,7,9),true,(9563/62500)⟩, ⟨areaIndex (3,5,8),true,(104679/500000)⟩, ⟨areaIndex (1,4,8),true,(91623/500000)⟩,
   ⟨areaIndex (0,4,8),true,(69411/500000)⟩, ⟨areaIndex (1,8,9),true,(198353/1000000)⟩, ⟨areaIndex (2,7,8),true,(104091/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 54,[152, 11, 29],⟨areaIndex (2,4,7),true,(161453/500000)⟩⟩, .regular ⟨.polynomial 26,[153, 32, 6],⟨areaIndex (2,4,9),true,(356227/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 146, 142],⟨areaIndex (3,4,9),true,(12011/31250)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(86613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[139, 34, 13, 177, 32, 166, 5],⟨areaIndex (1,7,8),true,(140571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[137, 160, 167, 22, 165, 19, 153],⟨areaIndex (4,5,7),true,(9811/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[136, 36, 14, 22, 187, 10, 177],⟨areaIndex (0,5,8),true,(33701/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[89, 36, 2, 15, 172, 5, 156],⟨areaIndex (2,8,9),true,(141777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[134, 146, 18, 34, 172, 156, 5],⟨areaIndex (3,4,8),true,(14167/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[135, 147, 19, 35, 10, 3, 149],⟨areaIndex (4,7,8),true,(64323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[135, 25, 9, 165, 194, 193, 192],⟨areaIndex (0,1,7),true,(123861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[136, 26, 10, 166, 14, 29],⟨areaIndex (1,2,7),true,(32927/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(32927/200000)⟩, ⟨areaIndex (0,1,7),true,(123861/1000000)⟩, ⟨areaIndex (4,7,8),true,(64323/500000)⟩,
   ⟨areaIndex (3,4,8),true,(14167/62500)⟩, ⟨areaIndex (2,8,9),true,(141777/1000000)⟩, ⟨areaIndex (0,5,8),true,(33701/200000)⟩,
   ⟨areaIndex (4,5,7),true,(9811/100000)⟩, ⟨areaIndex (1,7,8),true,(140571/1000000)⟩, ⟨areaIndex (1,2,5),true,(86613/250000)⟩,
   ⟨areaIndex (3,4,9),true,(12011/31250)⟩, ⟨areaIndex (2,4,9),true,(356227/1000000)⟩, ⟨areaIndex (2,4,7),true,(161453/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[137, 3, 164, 12, 8, 175, 172],⟨areaIndex (1,5,8),true,(113353/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[134, 153, 157, 28, 20, 155, 151],⟨areaIndex (5,7,8),true,(6787/62500)⟩⟩,
   .regular ⟨.polynomial 33,[159, 4],⟨areaIndex (2,3,4),true,(45531/62500)⟩⟩, .regular ⟨.polynomial 55,[160, 1],⟨areaIndex (2,3,5),true,(354221/500000)⟩⟩,
   .regular ⟨.polynomial 56,[189, 9, 23],⟨areaIndex (0,3,5),true,(470863/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 179, 172],⟨areaIndex (1,2,3),true,(70127/200000)⟩⟩,
   .regular ⟨.polynomial 36,[170, 29, 8],⟨areaIndex (2,4,7),true,(325737/1000000)⟩⟩, .regular ⟨.polynomial 38,[31, 11, 157],⟨areaIndex (2,5,9),true,(353523/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 34, 16, 5, 108],⟨areaIndex (1,2,4),true,(40507/125000)⟩⟩, .regular ⟨.polynomial 57,[3, 2, 0, 176, 146],⟨areaIndex (1,2,7),true,(84217/500000)⟩⟩,
   .regular ⟨.polynomial 6,[205, 13, 195, 186, 157],⟨areaIndex (1,3,8),true,(131509/1000000)⟩⟩, .regular ⟨.polynomial 7,[187, 178, 185, 8, 155],⟨areaIndex (3,4,7),true,(49683/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(49683/250000)⟩, ⟨areaIndex (1,3,8),true,(131509/1000000)⟩, ⟨areaIndex (1,2,7),true,(84217/500000)⟩,
   ⟨areaIndex (1,2,4),true,(40507/125000)⟩, ⟨areaIndex (2,5,9),true,(353523/1000000)⟩, ⟨areaIndex (2,4,7),true,(325737/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(70127/200000)⟩, ⟨areaIndex (0,3,5),true,(470863/1000000)⟩, ⟨areaIndex (2,3,5),true,(354221/500000)⟩,
   ⟨areaIndex (2,3,4),true,(45531/62500)⟩, ⟨areaIndex (5,7,8),true,(6787/62500)⟩, ⟨areaIndex (1,5,8),true,(113353/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 41,[3, 172, 184, 9, 154],⟨areaIndex (2,4,5),true,(119797/1000000)⟩⟩, .regular ⟨.polynomial 58,[206, 9, 8, 21, 154],⟨areaIndex (0,2,5),true,(23129/100000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 3, 168, 8, 178, 189, 156],⟨areaIndex (2,5,8),true,(60007/500000)⟩⟩, .regular ⟨.polynomial 44,[8, 4, 17, 9, 179, 189, 157],⟨areaIndex (2,7,8),true,(10801/100000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 8, 171, 24, 30, 1, 116],⟨areaIndex (1,8,9),true,(202687/1000000)⟩⟩, .regular ⟨.polynomial 59,[206, 171, 12, 181, 3, 20, 117],⟨areaIndex (0,4,8),true,(143629/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 172, 193, 182, 26, 21, 118],⟨areaIndex (1,4,8),true,(187547/1000000)⟩⟩, .regular ⟨.polynomial 48,[195, 169, 28, 18, 33, 173, 158],⟨areaIndex (3,5,8),true,(4223/20000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 172, 196, 181, 11, 176, 157],⟨areaIndex (1,7,9),true,(155091/1000000)⟩⟩, .regular ⟨.polynomial 49,[18, 171, 181, 25, 8, 176, 121],⟨areaIndex (4,8,9),true,(31521/250000)⟩⟩,
   .regular ⟨.polynomial 50,[207, 27, 2],⟨areaIndex (0,3,5),true,(94531/200000)⟩⟩, .regular ⟨.polynomial 23,[13, 197, 190],⟨areaIndex (1,2,3),true,(177217/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(177217/500000)⟩, ⟨areaIndex (0,3,5),true,(94531/200000)⟩, ⟨areaIndex (4,8,9),true,(31521/250000)⟩,
   ⟨areaIndex (1,7,9),true,(155091/1000000)⟩, ⟨areaIndex (3,5,8),true,(4223/20000)⟩, ⟨areaIndex (1,4,8),true,(187547/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(143629/1000000)⟩, ⟨areaIndex (1,8,9),true,(202687/1000000)⟩, ⟨areaIndex (2,7,8),true,(10801/100000)⟩,
   ⟨areaIndex (2,5,8),true,(60007/500000)⟩, ⟨areaIndex (0,2,5),true,(23129/100000)⟩, ⟨areaIndex (2,4,5),true,(119797/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[198, 3, 180],⟨areaIndex (1,3,9),true,(341091/1000000)⟩⟩, .regular ⟨.polynomial 52,[6, 32, 27],⟨areaIndex (1,4,7),true,(114191/250000)⟩⟩,
   .regular ⟨.polynomial 53,[193, 10, 183],⟨areaIndex (2,3,8),true,(29401/100000)⟩⟩, .regular ⟨.polynomial 54,[191, 11, 29],⟨areaIndex (2,4,7),true,(41207/125000)⟩⟩,
   .regular ⟨.polynomial 26,[192, 32, 6],⟨areaIndex (2,4,9),true,(360861/1000000)⟩⟩, .regular ⟨.polynomial 27,[17, 185, 181],⟨areaIndex (3,4,9),true,(96183/250000)⟩⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(177217/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[178, 34, 13, 216, 32, 205, 5],⟨areaIndex (1,7,8),true,(142261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[176, 199, 206, 22, 204, 19, 192],⟨areaIndex (4,5,7),true,(24573/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[175, 36, 14, 22, 226, 10, 216],⟨areaIndex (0,5,8),true,(86309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[128, 36, 2, 15, 211, 5, 195],⟨areaIndex (2,8,9),true,(2238/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[173, 185, 18, 34, 211, 195, 5],⟨areaIndex (3,4,8),true,(5693/25000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(5693/25000)⟩, ⟨areaIndex (2,8,9),true,(2238/15625)⟩, ⟨areaIndex (0,5,8),true,(86309/500000)⟩,
   ⟨areaIndex (4,5,7),true,(24573/250000)⟩, ⟨areaIndex (1,7,8),true,(142261/1000000)⟩, ⟨areaIndex (1,2,5),true,(177217/500000)⟩,
   ⟨areaIndex (3,4,9),true,(96183/250000)⟩, ⟨areaIndex (2,4,9),true,(360861/1000000)⟩, ⟨areaIndex (2,4,7),true,(41207/125000)⟩,
   ⟨areaIndex (2,3,8),true,(29401/100000)⟩, ⟨areaIndex (1,4,7),true,(114191/250000)⟩, ⟨areaIndex (1,3,9),true,(341091/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[174, 186, 19, 35, 10, 3, 188],⟨areaIndex (4,7,8),true,(129833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[174, 25, 9, 204, 233, 232, 231],⟨areaIndex (0,1,7),true,(124477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[175, 26, 10, 205, 14, 29],⟨areaIndex (1,2,7),true,(171499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[176, 3, 203, 12, 8, 214, 211],⟨areaIndex (1,5,8),true,(229121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[173, 192, 196, 28, 20, 194, 190],⟨areaIndex (5,7,8),true,(3401/31250)⟩⟩, .regular ⟨.polynomial 33,[198, 4],⟨areaIndex (2,3,4),true,(729683/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[199, 1],⟨areaIndex (2,3,5),true,(354341/500000)⟩⟩, .regular ⟨.polynomial 56,[228, 9, 23],⟨areaIndex (0,3,5),true,(14899/31250)⟩⟩,
   .regular ⟨.polynomial 35,[5, 218, 211],⟨areaIndex (1,2,3),true,(357499/1000000)⟩⟩, .regular ⟨.polynomial 36,[209, 29, 8],⟨areaIndex (2,4,7),true,(330843/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[31, 11, 196],⟨areaIndex (2,5,9),true,(178123/500000)⟩⟩, .regular ⟨.polynomial 39,[2, 34, 16, 5, 147],⟨areaIndex (1,2,4),true,(332361/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(332361/1000000)⟩, ⟨areaIndex (2,5,9),true,(178123/500000)⟩, ⟨areaIndex (2,4,7),true,(330843/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(357499/1000000)⟩, ⟨areaIndex (0,3,5),true,(14899/31250)⟩, ⟨areaIndex (2,3,5),true,(354341/500000)⟩,
   ⟨areaIndex (2,3,4),true,(729683/1000000)⟩, ⟨areaIndex (5,7,8),true,(3401/31250)⟩, ⟨areaIndex (1,5,8),true,(229121/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(171499/1000000)⟩, ⟨areaIndex (0,1,7),true,(124477/1000000)⟩, ⟨areaIndex (4,7,8),true,(129833/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 57,[3, 2, 0, 215, 185],⟨areaIndex (1,2,7),true,(87037/500000)⟩⟩, .regular ⟨.polynomial 6,[244, 13, 234, 225, 196],⟨areaIndex (1,3,8),true,(5269/40000)⟩⟩,
   .regular ⟨.polynomial 7,[226, 217, 224, 8, 194],⟨areaIndex (3,4,7),true,(198891/1000000)⟩⟩, .regular ⟨.polynomial 41,[3, 211, 223, 9, 193],⟨areaIndex (2,4,5),true,(120801/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[245, 9, 8, 21, 193],⟨areaIndex (0,2,5),true,(118611/500000)⟩⟩, .regular ⟨.polynomial 43,[1, 3, 207, 8, 217, 228, 195],⟨areaIndex (2,5,8),true,(15113/125000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 4, 17, 9, 218, 228, 196],⟨areaIndex (2,7,8),true,(55151/500000)⟩⟩, .regular ⟨.polynomial 45,[5, 8, 210, 24, 30, 1, 155],⟨areaIndex (1,8,9),true,(25779/125000)⟩⟩,
   .regular ⟨.polynomial 59,[245, 210, 12, 220, 3, 20, 156],⟨areaIndex (0,4,8),true,(145991/1000000)⟩⟩, .regular ⟨.polynomial 46,[12, 211, 232, 221, 26, 21, 157],⟨areaIndex (1,4,8),true,(2979/15625)⟩⟩,
   .regular ⟨.polynomial 48,[234, 208, 28, 18, 33, 212, 197],⟨areaIndex (3,5,8),true,(106251/500000)⟩⟩, .regular ⟨.polynomial 18,[14, 211, 235, 220, 11, 215, 196],⟨areaIndex (1,7,9),true,(156737/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(156737/1000000)⟩, ⟨areaIndex (3,5,8),true,(106251/500000)⟩, ⟨areaIndex (1,4,8),true,(2979/15625)⟩,
   ⟨areaIndex (0,4,8),true,(145991/1000000)⟩, ⟨areaIndex (1,8,9),true,(25779/125000)⟩, ⟨areaIndex (2,7,8),true,(55151/500000)⟩,
   ⟨areaIndex (2,5,8),true,(15113/125000)⟩, ⟨areaIndex (0,2,5),true,(118611/500000)⟩, ⟨areaIndex (2,4,5),true,(120801/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(198891/1000000)⟩, ⟨areaIndex (1,3,8),true,(5269/40000)⟩, ⟨areaIndex (1,2,7),true,(87037/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 49,[18, 210, 220, 25, 8, 215, 160],⟨areaIndex (4,8,9),true,(15833/125000)⟩⟩, .regular ⟨.polynomial 50,[246, 27, 2],⟨areaIndex (0,3,5),true,(11953/25000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 236, 229],⟨areaIndex (1,2,3),true,(180037/500000)⟩⟩, .regular ⟨.polynomial 25,[237, 3, 219],⟨areaIndex (1,3,9),true,(342737/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 32, 27],⟨areaIndex (1,4,7),true,(1851/4000)⟩⟩, .regular ⟨.polynomial 53,[232, 10, 222],⟨areaIndex (2,3,8),true,(148151/500000)⟩⟩,
   .regular ⟨.polynomial 54,[230, 11, 29],⟨areaIndex (2,4,7),true,(66627/200000)⟩⟩, .regular ⟨.polynomial 26,[231, 32, 6],⟨areaIndex (2,4,9),true,(22681/62500)⟩⟩,
   .regular ⟨.polynomial 27,[17, 224, 220],⟨areaIndex (3,4,9),true,(384891/1000000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(180037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[217, 34, 13, 255, 32, 244, 5],⟨areaIndex (1,7,8),true,(143141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[215, 238, 245, 22, 243, 19, 231],⟨areaIndex (4,5,7),true,(49213/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(49213/500000)⟩, ⟨areaIndex (1,7,8),true,(143141/1000000)⟩, ⟨areaIndex (1,2,5),true,(180037/500000)⟩,
   ⟨areaIndex (3,4,9),true,(384891/1000000)⟩, ⟨areaIndex (2,4,9),true,(22681/62500)⟩, ⟨areaIndex (2,4,7),true,(66627/200000)⟩,
   ⟨areaIndex (2,3,8),true,(148151/500000)⟩, ⟨areaIndex (1,4,7),true,(1851/4000)⟩, ⟨areaIndex (1,3,9),true,(342737/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(180037/500000)⟩, ⟨areaIndex (0,3,5),true,(11953/25000)⟩, ⟨areaIndex (4,8,9),true,(15833/125000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[214, 36, 14, 22, 265, 10, 255],⟨areaIndex (0,5,8),true,(175103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[167, 36, 2, 15, 250, 5, 234],⟨areaIndex (2,8,9),true,(143927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[212, 224, 18, 34, 250, 234, 5],⟨areaIndex (3,4,8),true,(114251/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[213, 225, 19, 35, 10, 3, 227],⟨areaIndex (4,7,8),true,(130469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[213, 25, 9, 243, 272, 271, 270],⟨areaIndex (0,1,7),true,(24959/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[214, 26, 10, 244, 14, 29],⟨areaIndex (1,2,7),true,(176031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[215, 3, 242, 12, 8, 253, 250],⟨areaIndex (1,5,8),true,(57713/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[212, 231, 235, 28, 20, 233, 229],⟨areaIndex (5,7,8),true,(109013/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[237, 4],⟨areaIndex (2,3,4),true,(730319/1000000)⟩⟩, .regular ⟨.polynomial 55,[238, 1],⟨areaIndex (2,3,5),true,(708863/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[267, 9, 23],⟨areaIndex (0,3,5),true,(96121/200000)⟩⟩, .regular ⟨.polynomial 35,[5, 257, 250],⟨areaIndex (1,2,3),true,(362031/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(362031/1000000)⟩, ⟨areaIndex (0,3,5),true,(96121/200000)⟩, ⟨areaIndex (2,3,5),true,(708863/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(730319/1000000)⟩, ⟨areaIndex (5,7,8),true,(109013/1000000)⟩, ⟨areaIndex (1,5,8),true,(57713/250000)⟩,
   ⟨areaIndex (1,2,7),true,(176031/1000000)⟩, ⟨areaIndex (0,1,7),true,(24959/200000)⟩, ⟨areaIndex (4,7,8),true,(130469/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(114251/500000)⟩, ⟨areaIndex (2,8,9),true,(143927/1000000)⟩, ⟨areaIndex (0,5,8),true,(175103/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 36,[248, 29, 8],⟨areaIndex (2,4,7),true,(333771/1000000)⟩⟩, .regular ⟨.polynomial 38,[31, 11, 235],⟨areaIndex (2,5,9),true,(357831/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 34, 16, 5, 186],⟨areaIndex (1,2,4),true,(6763/20000)⟩⟩, .regular ⟨.polynomial 57,[3, 2, 0, 254, 224],⟨areaIndex (1,2,7),true,(177689/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[283, 13, 273, 264, 235],⟨areaIndex (1,3,8),true,(131887/1000000)⟩⟩, .regular ⟨.polynomial 7,[265, 256, 263, 8, 233],⟨areaIndex (3,4,7),true,(3109/15625)⟩⟩,
   .regular ⟨.polynomial 41,[3, 250, 262, 9, 232],⟨areaIndex (2,4,5),true,(60739/500000)⟩⟩, .regular ⟨.polynomial 58,[284, 9, 8, 21, 232],⟨areaIndex (0,2,5),true,(4827/20000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 3, 246, 8, 256, 267, 234],⟨areaIndex (2,5,8),true,(121497/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 4, 17, 9, 257, 267, 235],⟨areaIndex (2,7,8),true,(11171/100000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 8, 249, 24, 30, 1, 194],⟨areaIndex (1,8,9),true,(3261/15625)⟩⟩, .regular ⟨.polynomial 59,[284, 249, 12, 259, 3, 20, 195],⟨areaIndex (0,4,8),true,(147629/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(147629/1000000)⟩, ⟨areaIndex (1,8,9),true,(3261/15625)⟩, ⟨areaIndex (2,7,8),true,(11171/100000)⟩,
   ⟨areaIndex (2,5,8),true,(121497/1000000)⟩, ⟨areaIndex (0,2,5),true,(4827/20000)⟩, ⟨areaIndex (2,4,5),true,(60739/500000)⟩,
   ⟨areaIndex (3,4,7),true,(3109/15625)⟩, ⟨areaIndex (1,3,8),true,(131887/1000000)⟩, ⟨areaIndex (1,2,7),true,(177689/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(6763/20000)⟩, ⟨areaIndex (2,5,9),true,(357831/1000000)⟩, ⟨areaIndex (2,4,7),true,(333771/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 46,[12, 250, 271, 260, 26, 21, 196],⟨areaIndex (1,4,8),true,(192847/1000000)⟩⟩, .regular ⟨.polynomial 48,[273, 247, 28, 18, 33, 251, 236],⟨areaIndex (3,5,8),true,(213459/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 250, 274, 259, 11, 254, 235],⟨areaIndex (1,7,9),true,(157857/1000000)⟩⟩, .regular ⟨.polynomial 49,[18, 249, 259, 25, 8, 254, 199],⟨areaIndex (4,8,9),true,(127009/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[285, 27, 2],⟨areaIndex (0,3,5),true,(240781/500000)⟩⟩, .regular ⟨.polynomial 23,[13, 275, 268],⟨areaIndex (1,2,3),true,(363689/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[276, 3, 258],⟨areaIndex (1,3,9),true,(343857/1000000)⟩⟩, .regular ⟨.polynomial 52,[6, 32, 27],⟨areaIndex (1,4,7),true,(466457/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[271, 10, 261],⟨areaIndex (2,3,8),true,(29771/100000)⟩⟩, .regular ⟨.polynomial 54,[269, 11, 29],⟨areaIndex (2,4,7),true,(335179/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[270, 32, 6],⟨areaIndex (2,4,9),true,(11373/31250)⟩⟩, .regular ⟨.polynomial 27,[17, 263, 259],⟨areaIndex (3,4,9),true,(24061/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(24061/62500)⟩, ⟨areaIndex (2,4,9),true,(11373/31250)⟩, ⟨areaIndex (2,4,7),true,(335179/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(29771/100000)⟩, ⟨areaIndex (1,4,7),true,(466457/1000000)⟩, ⟨areaIndex (1,3,9),true,(343857/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(363689/1000000)⟩, ⟨areaIndex (0,3,5),true,(240781/500000)⟩, ⟨areaIndex (4,8,9),true,(127009/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(157857/1000000)⟩, ⟨areaIndex (3,5,8),true,(213459/1000000)⟩, ⟨areaIndex (1,4,8),true,(192847/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(363689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[256, 34, 13, 294, 32, 283, 5],⟨areaIndex (1,7,8),true,(71837/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[254, 277, 284, 22, 282, 19, 270],⟨areaIndex (4,5,7),true,(98517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[253, 36, 14, 22, 304, 10, 294],⟨areaIndex (0,5,8),true,(176789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[206, 36, 2, 15, 289, 5, 273],⟨areaIndex (2,8,9),true,(144313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[251, 263, 18, 34, 289, 273, 5],⟨areaIndex (3,4,8),true,(3579/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[252, 264, 19, 35, 10, 3, 266],⟨areaIndex (4,7,8),true,(130867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[252, 25, 9, 282, 311, 310, 309],⟨areaIndex (0,1,7),true,(124981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[253, 26, 10, 283, 14, 29],⟨areaIndex (1,2,7),true,(44733/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[254, 3, 281, 12, 8, 292, 289],⟨areaIndex (1,5,8),true,(231983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[251, 270, 274, 28, 20, 272, 268],⟨areaIndex (5,7,8),true,(54571/500000)⟩⟩, .regular ⟨.polynomial 33,[276, 4],⟨areaIndex (2,3,4),true,(730717/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(730717/1000000)⟩, ⟨areaIndex (5,7,8),true,(54571/500000)⟩, ⟨areaIndex (1,5,8),true,(231983/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(44733/250000)⟩, ⟨areaIndex (0,1,7),true,(124981/1000000)⟩, ⟨areaIndex (4,7,8),true,(130867/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(3579/15625)⟩, ⟨areaIndex (2,8,9),true,(144313/1000000)⟩, ⟨areaIndex (0,5,8),true,(176789/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(98517/1000000)⟩, ⟨areaIndex (1,7,8),true,(71837/500000)⟩, ⟨areaIndex (1,2,5),true,(363689/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 55,[277, 1],⟨areaIndex (2,3,5),true,(11078/15625)⟩⟩, .regular ⟨.polynomial 56,[306, 9, 23],⟨areaIndex (0,3,5),true,(30203/62500)⟩⟩,
   .regular ⟨.polynomial 35,[5, 296, 289],⟨areaIndex (1,2,3),true,(91233/250000)⟩⟩, .regular ⟨.polynomial 36,[287, 29, 8],⟨areaIndex (2,4,7),true,(335577/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[31, 11, 274],⟨areaIndex (2,5,9),true,(35881/100000)⟩⟩, .regular ⟨.polynomial 39,[2, 34, 16, 5, 225],⟨areaIndex (1,2,4),true,(341879/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[3, 2, 0, 293, 263],⟨areaIndex (1,2,7),true,(179993/1000000)⟩⟩, .regular ⟨.polynomial 6,[322, 13, 312, 303, 274],⟨areaIndex (1,3,8),true,(132001/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[304, 295, 302, 8, 272],⟨areaIndex (3,4,7),true,(199029/1000000)⟩⟩, .regular ⟨.polynomial 41,[3, 289, 301, 9, 271],⟨areaIndex (2,4,5),true,(121913/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[323, 9, 8, 21, 271],⟨areaIndex (0,2,5),true,(244087/1000000)⟩⟩, .regular ⟨.polynomial 43,[1, 3, 285, 8, 295, 306, 273],⟨areaIndex (2,5,8),true,(121879/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(121879/1000000)⟩, ⟨areaIndex (0,2,5),true,(244087/1000000)⟩, ⟨areaIndex (2,4,5),true,(121913/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(199029/1000000)⟩, ⟨areaIndex (1,3,8),true,(132001/1000000)⟩, ⟨areaIndex (1,2,7),true,(179993/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(341879/1000000)⟩, ⟨areaIndex (2,5,9),true,(35881/100000)⟩, ⟨areaIndex (2,4,7),true,(335577/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(91233/250000)⟩, ⟨areaIndex (0,3,5),true,(30203/62500)⟩, ⟨areaIndex (2,3,5),true,(11078/15625)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 44,[8, 4, 17, 9, 296, 306, 274],⟨areaIndex (2,7,8),true,(28151/250000)⟩⟩, .regular ⟨.polynomial 45,[5, 8, 288, 24, 30, 1, 233],⟨areaIndex (1,8,9),true,(210299/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[323, 288, 12, 298, 3, 20, 234],⟨areaIndex (0,4,8),true,(74369/500000)⟩⟩, .regular ⟨.polynomial 46,[12, 289, 310, 299, 26, 21, 235],⟨areaIndex (1,4,8),true,(194277/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[312, 286, 28, 18, 33, 290, 275],⟨areaIndex (3,5,8),true,(53521/250000)⟩⟩, .regular ⟨.polynomial 18,[14, 289, 313, 298, 11, 293, 274],⟨areaIndex (1,7,9),true,(9911/62500)⟩⟩,
   .regular ⟨.polynomial 49,[18, 288, 298, 25, 8, 293, 238],⟨areaIndex (4,8,9),true,(127223/1000000)⟩⟩, .regular ⟨.polynomial 50,[324, 27, 2],⟨areaIndex (0,3,5),true,(483873/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 314, 307],⟨areaIndex (1,2,3),true,(365993/1000000)⟩⟩, .regular ⟨.polynomial 25,[315, 3, 297],⟨areaIndex (1,3,9),true,(5384/15625)⟩⟩,
   .regular ⟨.polynomial 52,[6, 32, 27],⟨areaIndex (1,4,7),true,(234409/500000)⟩⟩, .regular ⟨.polynomial 53,[310, 10, 300],⟨areaIndex (2,3,8),true,(74651/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(74651/250000)⟩, ⟨areaIndex (1,4,7),true,(234409/500000)⟩, ⟨areaIndex (1,3,9),true,(5384/15625)⟩,
   ⟨areaIndex (1,2,3),true,(365993/1000000)⟩, ⟨areaIndex (0,3,5),true,(483873/1000000)⟩, ⟨areaIndex (4,8,9),true,(127223/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(9911/62500)⟩, ⟨areaIndex (3,5,8),true,(53521/250000)⟩, ⟨areaIndex (1,4,8),true,(194277/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(74369/500000)⟩, ⟨areaIndex (1,8,9),true,(210299/1000000)⟩, ⟨areaIndex (2,7,8),true,(28151/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 54,[308, 11, 29],⟨areaIndex (2,4,7),true,(336471/1000000)⟩⟩, .regular ⟨.polynomial 26,[309, 32, 6],⟨areaIndex (2,4,9),true,(45567/125000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 302, 298],⟨areaIndex (3,4,9),true,(385029/1000000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(365993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[295, 34, 13, 333, 32, 322, 5],⟨areaIndex (1,7,8),true,(36003/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[293, 316, 323, 22, 321, 19, 309],⟨areaIndex (4,5,7),true,(3943/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[292, 36, 14, 22, 343, 10, 333],⟨areaIndex (0,5,8),true,(22239/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[245, 36, 2, 15, 328, 5, 312],⟨areaIndex (2,8,9),true,(36137/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[290, 302, 18, 34, 328, 312, 5],⟨areaIndex (3,4,8),true,(229417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[291, 303, 19, 35, 10, 3, 305],⟨areaIndex (4,7,8),true,(131121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[291, 25, 9, 321, 350, 349, 348],⟨areaIndex (0,1,7),true,(125099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[292, 26, 10, 322, 14, 29],⟨areaIndex (1,2,7),true,(18079/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(18079/100000)⟩, ⟨areaIndex (0,1,7),true,(125099/1000000)⟩, ⟨areaIndex (4,7,8),true,(131121/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(229417/1000000)⟩, ⟨areaIndex (2,8,9),true,(36137/250000)⟩, ⟨areaIndex (0,5,8),true,(22239/125000)⟩,
   ⟨areaIndex (4,5,7),true,(3943/40000)⟩, ⟨areaIndex (1,7,8),true,(36003/250000)⟩, ⟨areaIndex (1,2,5),true,(365993/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(385029/1000000)⟩, ⟨areaIndex (2,4,9),true,(45567/125000)⟩, ⟨areaIndex (2,4,7),true,(336471/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[293, 3, 320, 12, 8, 331, 328],⟨areaIndex (1,5,8),true,(58177/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[290, 309, 313, 28, 20, 311, 307],⟨areaIndex (5,7,8),true,(4369/40000)⟩⟩,
   .regular ⟨.polynomial 33,[315, 4],⟨areaIndex (2,3,4),true,(730971/1000000)⟩⟩, .regular ⟨.polynomial 55,[316, 1],⟨areaIndex (2,3,5),true,(28363/40000)⟩⟩,
   .regular ⟨.polynomial 56,[345, 9, 23],⟨areaIndex (0,3,5),true,(121249/250000)⟩⟩, .regular ⟨.polynomial 35,[5, 335, 328],⟨areaIndex (1,2,3),true,(36679/100000)⟩⟩,
   .regular ⟨.polynomial 36,[326, 29, 8],⟨areaIndex (2,4,7),true,(13469/40000)⟩⟩, .regular ⟨.polynomial 38,[31, 11, 313],⟨areaIndex (2,5,9),true,(359427/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 34, 16, 5, 264],⟨areaIndex (1,2,4),true,(344263/1000000)⟩⟩, .regular ⟨.polynomial 57,[3, 2, 0, 332, 302],⟨areaIndex (1,2,7),true,(18147/100000)⟩⟩,
   .regular ⟨.polynomial 6,[361, 13, 351, 342, 313],⟨areaIndex (1,3,8),true,(33019/250000)⟩⟩, .regular ⟨.polynomial 7,[343, 334, 341, 8, 311],⟨areaIndex (3,4,7),true,(199063/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(199063/1000000)⟩, ⟨areaIndex (1,3,8),true,(33019/250000)⟩, ⟨areaIndex (1,2,7),true,(18147/100000)⟩,
   ⟨areaIndex (1,2,4),true,(344263/1000000)⟩, ⟨areaIndex (2,5,9),true,(359427/1000000)⟩, ⟨areaIndex (2,4,7),true,(13469/40000)⟩,
   ⟨areaIndex (1,2,3),true,(36679/100000)⟩, ⟨areaIndex (0,3,5),true,(121249/250000)⟩, ⟨areaIndex (2,3,5),true,(28363/40000)⟩,
   ⟨areaIndex (2,3,4),true,(730971/1000000)⟩, ⟨areaIndex (5,7,8),true,(4369/40000)⟩, ⟨areaIndex (1,5,8),true,(58177/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 41,[3, 328, 340, 9, 310],⟨areaIndex (2,4,5),true,(122191/1000000)⟩⟩, .regular ⟨.polynomial 58,[362, 9, 8, 21, 310],⟨areaIndex (0,2,5),true,(49173/200000)⟩⟩,
   .regular ⟨.polynomial 43,[1, 3, 324, 8, 334, 345, 312],⟨areaIndex (2,5,8),true,(122123/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 4, 17, 9, 335, 345, 313],⟨areaIndex (2,7,8),true,(56589/500000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 8, 327, 24, 30, 1, 272],⟨areaIndex (1,8,9),true,(52829/250000)⟩⟩, .regular ⟨.polynomial 59,[362, 327, 12, 337, 3, 20, 273],⟨areaIndex (0,4,8),true,(29893/200000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 328, 349, 338, 26, 21, 274],⟨areaIndex (1,4,8),true,(39039/200000)⟩⟩, .regular ⟨.polynomial 48,[351, 325, 28, 18, 33, 329, 314],⟨areaIndex (3,5,8),true,(53621/250000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 328, 352, 337, 11, 332, 313],⟨areaIndex (1,7,9),true,(159037/1000000)⟩⟩, .regular ⟨.polynomial 49,[18, 327, 337, 25, 8, 332, 277],⟨areaIndex (4,8,9),true,(63679/500000)⟩⟩,
   .regular ⟨.polynomial 50,[363, 27, 2],⟨areaIndex (0,3,5),true,(121349/250000)⟩⟩, .regular ⟨.polynomial 23,[13, 353, 346],⟨areaIndex (1,2,3),true,(36747/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(36747/100000)⟩, ⟨areaIndex (0,3,5),true,(121349/250000)⟩, ⟨areaIndex (4,8,9),true,(63679/500000)⟩,
   ⟨areaIndex (1,7,9),true,(159037/1000000)⟩, ⟨areaIndex (3,5,8),true,(53621/250000)⟩, ⟨areaIndex (1,4,8),true,(39039/200000)⟩,
   ⟨areaIndex (0,4,8),true,(29893/200000)⟩, ⟨areaIndex (1,8,9),true,(52829/250000)⟩, ⟨areaIndex (2,7,8),true,(56589/500000)⟩,
   ⟨areaIndex (2,5,8),true,(122123/1000000)⟩, ⟨areaIndex (0,2,5),true,(49173/200000)⟩, ⟨areaIndex (2,4,5),true,(122191/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 25,[354, 3, 336],⟨areaIndex (1,3,9),true,(345037/1000000)⟩⟩, .regular ⟨.polynomial 52,[6, 32, 27],⟨areaIndex (1,4,7),true,(58791/125000)⟩⟩,
   .regular ⟨.polynomial 53,[349, 10, 339],⟨areaIndex (2,3,8),true,(149589/500000)⟩⟩, .regular ⟨.polynomial 54,[347, 11, 29],⟨areaIndex (2,4,7),true,(337299/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[348, 32, 6],⟨areaIndex (2,4,9),true,(182453/500000)⟩⟩, .regular ⟨.polynomial 27,[17, 341, 337],⟨areaIndex (3,4,9),true,(385063/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(36747/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[334, 34, 13, 372, 32, 361, 5],⟨areaIndex (1,7,8),true,(36057/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[332, 355, 362, 22, 360, 19, 348],⟨areaIndex (4,5,7),true,(24653/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[331, 36, 14, 22, 382, 10, 372],⟨areaIndex (0,5,8),true,(89323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[284, 36, 2, 15, 367, 5, 351],⟨areaIndex (2,8,9),true,(18087/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[329, 341, 18, 34, 367, 351, 5],⟨areaIndex (3,4,8),true,(229649/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(229649/1000000)⟩, ⟨areaIndex (2,8,9),true,(18087/125000)⟩, ⟨areaIndex (0,5,8),true,(89323/500000)⟩,
   ⟨areaIndex (4,5,7),true,(24653/250000)⟩, ⟨areaIndex (1,7,8),true,(36057/250000)⟩, ⟨areaIndex (1,2,5),true,(36747/100000)⟩,
   ⟨areaIndex (3,4,9),true,(385063/1000000)⟩, ⟨areaIndex (2,4,9),true,(182453/500000)⟩, ⟨areaIndex (2,4,7),true,(337299/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(149589/500000)⟩, ⟨areaIndex (1,4,7),true,(58791/125000)⟩, ⟨areaIndex (1,3,9),true,(345037/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[330, 342, 19, 35, 10, 3, 344],⟨areaIndex (4,7,8),true,(32821/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[330, 25, 9, 360, 389, 388, 387],⟨areaIndex (0,1,7),true,(5007/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[331, 26, 10, 361, 14, 29],⟨areaIndex (1,2,7),true,(181983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[332, 3, 359, 12, 8, 370, 367],⟨areaIndex (1,5,8),true,(116587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[329, 348, 352, 28, 20, 350, 346],⟨areaIndex (5,7,8),true,(109279/1000000)⟩⟩, .regular ⟨.polynomial 33,[354, 4],⟨areaIndex (2,3,4),true,(365567/500000)⟩⟩,
   .regular ⟨.polynomial 55,[355, 1],⟨areaIndex (2,3,5),true,(709129/1000000)⟩⟩, .regular ⟨.polynomial 56,[384, 9, 23],⟨areaIndex (0,3,5),true,(48613/100000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 374, 367],⟨areaIndex (1,2,3),true,(367983/1000000)⟩⟩, .regular ⟨.polynomial 36,[365, 29, 8],⟨areaIndex (2,4,7),true,(168731/500000)⟩⟩,
   .regular ⟨.polynomial 38,[31, 11, 352],⟨areaIndex (2,5,9),true,(359819/1000000)⟩⟩, .regular ⟨.polynomial 39,[2, 34, 16, 5, 303],⟨areaIndex (1,2,4),true,(5403/15625)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(5403/15625)⟩, ⟨areaIndex (2,5,9),true,(359819/1000000)⟩, ⟨areaIndex (2,4,7),true,(168731/500000)⟩,
   ⟨areaIndex (1,2,3),true,(367983/1000000)⟩, ⟨areaIndex (0,3,5),true,(48613/100000)⟩, ⟨areaIndex (2,3,5),true,(709129/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(365567/500000)⟩, ⟨areaIndex (5,7,8),true,(109279/1000000)⟩, ⟨areaIndex (1,5,8),true,(116587/500000)⟩,
   ⟨areaIndex (1,2,7),true,(181983/1000000)⟩, ⟨areaIndex (0,1,7),true,(5007/40000)⟩, ⟨areaIndex (4,7,8),true,(32821/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 57,[3, 2, 0, 371, 341],⟨areaIndex (1,2,7),true,(182421/1000000)⟩⟩, .regular ⟨.polynomial 6,[400, 13, 390, 381, 352],⟨areaIndex (1,3,8),true,(33031/250000)⟩⟩,
   .regular ⟨.polynomial 7,[382, 373, 380, 8, 350],⟨areaIndex (3,4,7),true,(39817/200000)⟩⟩, .regular ⟨.polynomial 41,[3, 367, 379, 9, 349],⟨areaIndex (2,4,5),true,(122369/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[401, 9, 8, 21, 349],⟨areaIndex (0,2,5),true,(49403/200000)⟩⟩, .regular ⟨.polynomial 43,[1, 3, 363, 8, 373, 384, 351],⟨areaIndex (2,5,8),true,(3057/25000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 4, 17, 9, 374, 384, 352],⟨areaIndex (2,7,8),true,(113547/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 8, 366, 24, 30, 1, 311],⟨areaIndex (1,8,9),true,(211969/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[401, 366, 12, 376, 3, 20, 312],⟨areaIndex (0,4,8),true,(29987/200000)⟩⟩, .regular ⟨.polynomial 46,[12, 367, 388, 377, 26, 21, 313],⟨areaIndex (1,4,8),true,(39157/200000)⟩⟩,
   .regular ⟨.polynomial 48,[390, 364, 28, 18, 33, 368, 353],⟨areaIndex (3,5,8),true,(107371/500000)⟩⟩, .regular ⟨.polynomial 18,[14, 367, 391, 376, 11, 371, 352],⟨areaIndex (1,7,9),true,(39833/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(39833/250000)⟩, ⟨areaIndex (3,5,8),true,(107371/500000)⟩, ⟨areaIndex (1,4,8),true,(39157/200000)⟩,
   ⟨areaIndex (0,4,8),true,(29987/200000)⟩, ⟨areaIndex (1,8,9),true,(211969/1000000)⟩, ⟨areaIndex (2,7,8),true,(113547/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(3057/25000)⟩, ⟨areaIndex (0,2,5),true,(49403/200000)⟩, ⟨areaIndex (2,4,5),true,(122369/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(39817/200000)⟩, ⟨areaIndex (1,3,8),true,(33031/250000)⟩, ⟨areaIndex (1,2,7),true,(182421/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 49,[18, 366, 376, 25, 8, 371, 316],⟨areaIndex (4,8,9),true,(25489/200000)⟩⟩, .regular ⟨.polynomial 50,[402, 27, 2],⟨areaIndex (0,3,5),true,(121597/250000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 392, 385],⟨areaIndex (1,2,3),true,(368421/1000000)⟩⟩, .regular ⟨.polynomial 25,[393, 3, 375],⟨areaIndex (1,3,9),true,(86333/250000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 32, 27],⟨areaIndex (1,4,7),true,(471297/1000000)⟩⟩, .regular ⟨.polynomial 53,[388, 10, 378],⟨areaIndex (2,3,8),true,(299547/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[386, 11, 29],⟨areaIndex (2,4,7),true,(337831/1000000)⟩⟩, .regular ⟨.polynomial 26,[387, 32, 6],⟨areaIndex (2,4,9),true,(365141/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 380, 376],⟨areaIndex (3,4,9),true,(77017/200000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(368421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[373, 34, 13, 411, 32, 400, 5],⟨areaIndex (1,7,8),true,(144367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[371, 394, 401, 22, 399, 19, 387],⟨areaIndex (4,5,7),true,(24659/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(24659/250000)⟩, ⟨areaIndex (1,7,8),true,(144367/1000000)⟩, ⟨areaIndex (1,2,5),true,(368421/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(77017/200000)⟩, ⟨areaIndex (2,4,9),true,(365141/1000000)⟩, ⟨areaIndex (2,4,7),true,(337831/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(299547/1000000)⟩, ⟨areaIndex (1,4,7),true,(471297/1000000)⟩, ⟨areaIndex (1,3,9),true,(86333/250000)⟩,
   ⟨areaIndex (1,2,3),true,(368421/1000000)⟩, ⟨areaIndex (0,3,5),true,(121597/250000)⟩, ⟨areaIndex (4,8,9),true,(25489/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[370, 36, 14, 22, 421, 10, 411],⟨areaIndex (0,5,8),true,(89561/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,2,9, false⟩,[323, 36, 2, 15, 406, 5, 390],⟨areaIndex (2,8,9),true,(14479/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[368, 380, 18, 34, 406, 390, 5],⟨areaIndex (3,4,8),true,(114899/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[369, 381, 19, 35, 10, 3, 383],⟨areaIndex (4,7,8),true,(32847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[369, 25, 9, 399, 13, 28],⟨areaIndex (1,2,7),true,(5711/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[370, 2, 397, 11, 429, 428, 427],⟨areaIndex (0,1,8),true,(13241/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[371, 3, 398, 12, 8, 409, 406],⟨areaIndex (1,5,8),true,(9339/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[368, 387, 391, 28, 20, 389, 385],⟨areaIndex (5,7,8),true,(54657/500000)⟩⟩,
   .regular ⟨.polynomial 33,[393, 4],⟨areaIndex (2,3,4),true,(365619/500000)⟩⟩, .regular ⟨.polynomial 55,[394, 1],⟨areaIndex (2,3,5),true,(177291/250000)⟩⟩,
   .regular ⟨.polynomial 56,[423, 9, 23],⟨areaIndex (0,3,5),true,(30429/62500)⟩⟩, .regular ⟨.polynomial 35,[6, 413, 406],⟨areaIndex (1,2,3),true,(23047/62500)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(23047/62500)⟩, ⟨areaIndex (0,3,5),true,(30429/62500)⟩, ⟨areaIndex (2,3,5),true,(177291/250000)⟩,
   ⟨areaIndex (2,3,4),true,(365619/500000)⟩, ⟨areaIndex (5,7,8),true,(54657/500000)⟩, ⟨areaIndex (1,5,8),true,(9339/40000)⟩,
   ⟨areaIndex (0,1,8),true,(13241/125000)⟩, ⟨areaIndex (1,2,7),true,(5711/31250)⟩, ⟨areaIndex (4,7,8),true,(32847/250000)⟩,
   ⟨areaIndex (3,4,8),true,(114899/500000)⟩, ⟨areaIndex (2,8,9),true,(14479/100000)⟩, ⟨areaIndex (0,5,8),true,(89561/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 36,[404, 29, 8],⟨areaIndex (2,4,7),true,(67587/200000)⟩⟩, .regular ⟨.polynomial 38,[31, 11, 391],⟨areaIndex (2,5,9),true,(36007/100000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 34, 16, 5, 342],⟨areaIndex (1,2,4),true,(346777/1000000)⟩⟩, .regular ⟨.polynomial 57,[3, 2, 0, 410, 380],⟨areaIndex (1,2,7),true,(91517/500000)⟩⟩,
   .regular ⟨.polynomial 6,[439, 13, 429, 420, 391],⟨areaIndex (1,3,8),true,(26431/200000)⟩⟩, .regular ⟨.polynomial 7,[421, 412, 419, 8, 389],⟨areaIndex (3,4,7),true,(199099/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 406, 418, 9, 388],⟨areaIndex (2,4,5),true,(30621/250000)⟩⟩, .regular ⟨.polynomial 58,[440, 9, 8, 21, 388],⟨areaIndex (0,2,5),true,(123879/500000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 35, 11, 14, 5, 433, 390],⟨areaIndex (0,2,8),true,(92249/500000)⟩⟩, .regular ⟨.polynomial 43,[2, 4, 403, 9, 413, 424, 391],⟨areaIndex (2,5,8),true,(122381/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 5, 18, 10, 414, 424, 392],⟨areaIndex (2,7,8),true,(14223/125000)⟩⟩, .regular ⟨.polynomial 45,[6, 9, 406, 25, 31, 1, 351],⟨areaIndex (1,8,9),true,(53097/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(53097/250000)⟩, ⟨areaIndex (2,7,8),true,(14223/125000)⟩, ⟨areaIndex (2,5,8),true,(122381/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(92249/500000)⟩, ⟨areaIndex (0,2,5),true,(123879/500000)⟩, ⟨areaIndex (2,4,5),true,(30621/250000)⟩,
   ⟨areaIndex (3,4,7),true,(199099/1000000)⟩, ⟨areaIndex (1,3,8),true,(26431/200000)⟩, ⟨areaIndex (1,2,7),true,(91517/500000)⟩,
   ⟨areaIndex (1,2,4),true,(346777/1000000)⟩, ⟨areaIndex (2,5,9),true,(36007/100000)⟩, ⟨areaIndex (2,4,7),true,(67587/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 59,[441, 406, 13, 416, 4, 21, 352],⟨areaIndex (0,4,8),true,(150239/1000000)⟩⟩, .regular ⟨.polynomial 46,[13, 407, 428, 417, 27, 22, 353],⟨areaIndex (1,4,8),true,(39233/200000)⟩⟩,
   .regular ⟨.polynomial 48,[430, 404, 29, 19, 34, 408, 393],⟨areaIndex (3,5,8),true,(53727/250000)⟩⟩, .regular ⟨.polynomial 18,[15, 407, 431, 416, 12, 411, 392],⟨areaIndex (1,7,9),true,(79761/500000)⟩⟩,
   .regular ⟨.polynomial 60,[441, 3, 25],⟨areaIndex (0,3,4),true,(473037/1000000)⟩⟩, .regular ⟨.polynomial 50,[442, 28, 2],⟨areaIndex (0,3,5),true,(48703/100000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 432, 425],⟨areaIndex (1,2,3),true,(184517/500000)⟩⟩, .regular ⟨.polynomial 52,[5, 32, 27],⟨areaIndex (1,4,7),true,(5899/12500)⟩⟩,
   .regular ⟨.polynomial 54,[424, 9, 28],⟨areaIndex (2,4,7),true,(84543/250000)⟩⟩, .regular ⟨.polynomial 27,[15, 417, 413],⟨areaIndex (3,4,9),true,(385099/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[5],⟨areaIndex (0,1,3),false,(526963/1000000)⟩⟩, .regular ⟨.polynomial 31,[25],⟨areaIndex (3,4,5),false,(72709/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(72709/250000)⟩, ⟨areaIndex (0,1,3),false,(526963/1000000)⟩, ⟨areaIndex (3,4,9),true,(385099/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(84543/250000)⟩, ⟨areaIndex (1,4,7),true,(5899/12500)⟩, ⟨areaIndex (1,2,3),true,(184517/500000)⟩,
   ⟨areaIndex (0,3,5),true,(48703/100000)⟩, ⟨areaIndex (0,3,4),true,(473037/1000000)⟩, ⟨areaIndex (1,7,9),true,(79761/500000)⟩,
   ⟨areaIndex (3,5,8),true,(53727/250000)⟩, ⟨areaIndex (1,4,8),true,(39233/200000)⟩, ⟨areaIndex (0,4,8),true,(150239/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[408, 431, 438, 20, 30, 15, 449],⟨areaIndex (0,7,8),true,(106993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[403, 415, 13, 30, 441, 425, 3],⟨areaIndex (3,4,8),true,(114947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[403, 20, 5, 433, 7, 23],⟨areaIndex (1,2,7),true,(11453/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[400, 419, 423, 21, 12, 421, 417],⟨areaIndex (5,7,8),true,(13667/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(13667/125000)⟩, ⟨areaIndex (1,2,7),true,(11453/62500)⟩, ⟨areaIndex (3,4,8),true,(114947/500000)⟩,
   ⟨areaIndex (0,7,8),true,(106993/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(526963/1000000)⟩, ⟨areaIndex (0,3,5),true,(48703/100000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(106993/1000000)⟩, ⟨areaIndex (1,2,3),true,(184517/500000)⟩,
   ⟨areaIndex (1,2,7),true,(11453/62500)⟩, ⟨areaIndex (1,4,7),true,(5899/12500)⟩, ⟨areaIndex (1,7,9),true,(79761/500000)⟩,
   ⟨areaIndex (2,3,4),true,(365619/500000)⟩, ⟨areaIndex (2,4,7),true,(84543/250000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(72709/250000)⟩, ⟨areaIndex (3,4,8),true,(114947/500000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,8),true,(13667/125000)⟩]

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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmmmpStage1
