module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLLmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(377123/1000000)), ((21139/200000),(78551/200000)), ((29401/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((132513/1000000),(78551/200000)), ((804441/1000000),(1)), ((118337/1000000),(608197/1000000)), ((71331/500000),(380137/500000)), ((181947/250000),(439509/500000)), ((81109/250000),(68031/100000)), ((103551/500000),(628923/1000000)), ((62711/200000),(79783/100000)), ((436289/500000),(1)), ((119863/1000000),(236433/500000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true,
   Bracket.fact (1,5,6) false, Bracket.fact (0,3,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (5,7,9) false,
   Bracket.fact (6,7,9) false, Bracket.fact (4,6,7) true, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,8) true, Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false, Bracket.fact (6,7,8) true,
   Bracket.fact (6,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(399493623/500000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(12250866633/20000000000)⟩,
   ⟨areaIndex (2,3,8),false,(70623024709/100000000000)⟩, ⟨areaIndex (2,3,5),false,(37265707/40000000)⟩, ⟨areaIndex (2,3,4),false,(101431673/125000000)⟩,
   ⟨areaIndex (1,5,9),false,(94428457187/100000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(411492664307/500000000000)⟩, ⟨areaIndex (0,2,3),false,(844250376029/1000000000000)⟩,
   ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩, ⟨areaIndex (5,6,7),true,(279/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(207339475071/500000000000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(7265262631/10000000000)⟩,
   ⟨areaIndex (1,3,4),true,(121449/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93217071451/250000000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(82953031773/200000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(6281788259/20000000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(54454742967/500000000000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (399493623/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (12250866633/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (70623024709/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (37265707/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (101431673/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (94428457187/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (411492664307/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (844250376029/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (207339475071/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (7265262631/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (121449/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (93217071451/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (82953031773/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (6281788259/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (54454742967/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,4,6⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,6⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 1 2 3 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 3 2 5 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 3 4 5 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 5 9 2 3 6 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 9 0 2 3 4

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 9 2 3 4 5

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,6,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,5,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (3,4,7,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (3,5,7,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (2,3,6) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,5,9) 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (5,6,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 0 3 2 5 7 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,3,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,3,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,8,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 5 9 0 1 3 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,2,3,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 2 3 1 5 7 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (1,3,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .six 2 5 1 3 8 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 40, 35],⟨areaIndex (3,5,7),false,(559643/1000000)⟩⟩, .regular ⟨.polynomial 1,[62, 57, 60, 58, 15],⟨areaIndex (0,4,6),true,(61069/500000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 38, 43, 40, 6],⟨areaIndex (2,4,6),true,(124947/1000000)⟩⟩, .regular ⟨.polynomial 3,[46, 36, 42, 41, 7],⟨areaIndex (2,4,9),true,(30407/200000)⟩⟩,
   .regular ⟨.polynomial 4,[70, 44, 66, 53, 14],⟨areaIndex (0,3,7),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 5,[67, 29, 60, 44, 8],⟨areaIndex (0,3,9),true,(57283/200000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 46, 55, 49, 16],⟨areaIndex (3,4,7),true,(136943/1000000)⟩⟩, .regular ⟨.polynomial 7,[57, 47, 56, 49, 17],⟨areaIndex (3,5,7),true,(95179/500000)⟩⟩,
   .regular ⟨.polynomial 8,[73, 45, 69, 56, 17],⟨areaIndex (0,4,8),true,(96239/1000000)⟩⟩, .regular ⟨.polynomial 9,[47, 39, 5, 40, 14],⟨areaIndex (4,5,9),true,(14169/125000)⟩⟩,
   .regular ⟨.polynomial 10,[70, 26, 64, 44, 12],⟨areaIndex (0,5,8),true,(52149/500000)⟩⟩, .regular ⟨.polynomial 11,[64, 27, 56, 45, 13],⟨areaIndex (1,5,8),true,(73863/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(73863/500000)⟩, ⟨areaIndex (0,5,8),true,(52149/500000)⟩, ⟨areaIndex (4,5,9),true,(14169/125000)⟩,
   ⟨areaIndex (0,4,8),true,(96239/1000000)⟩, ⟨areaIndex (3,5,7),true,(95179/500000)⟩, ⟨areaIndex (3,4,7),true,(136943/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(57283/200000)⟩, ⟨areaIndex (0,3,7),true,(130387/1000000)⟩, ⟨areaIndex (2,4,9),true,(30407/200000)⟩,
   ⟨areaIndex (2,4,6),true,(124947/1000000)⟩, ⟨areaIndex (0,4,6),true,(61069/500000)⟩, ⟨areaIndex (3,5,7),false,(559643/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 28, 46, 41, 14],⟨areaIndex (3,5,8),true,(73863/500000)⟩⟩, .regular ⟨.polynomial 13,[62, 48, 59, 53, 12],⟨areaIndex (1,2,7),true,(16169/100000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 81, 49, 80, 54, 78, 18],⟨areaIndex (0,1,7),true,(55919/500000)⟩⟩, .regular ⟨.polynomial 15,[49, 9, 31, 77, 48, 70, 27],⟨areaIndex (2,8,9),true,(33269/250000)⟩⟩,
   .regular ⟨.polynomial 16,[39, 55, 37, 58, 6, 56, 21],⟨areaIndex (5,7,9),true,(25797/250000)⟩⟩, .regular ⟨.polynomial 17,[58, 0, 45, 50, 57, 35, 17],⟨areaIndex (2,6,7),true,(50491/500000)⟩⟩,
   .regular ⟨.polynomial 18,[80, 39, 75, 50, 79, 43, 23],⟨areaIndex (0,7,9),true,(206613/1000000)⟩⟩, .regular ⟨.polynomial 19,[50, 51, 57, 44, 61, 40, 24],⟨areaIndex (5,7,9),true,(122173/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 1, 45],⟨areaIndex (0,3,9),true,(43/100)⟩⟩, .regular ⟨.polynomial 21,[61, 3, 49],⟨areaIndex (2,3,6),true,(143491/500000)⟩⟩,
   .regular ⟨.polynomial 22,[56, 6, 38],⟨areaIndex (2,5,9),true,(79769/250000)⟩⟩, .regular ⟨.polynomial 23,[16, 48, 44],⟨areaIndex (3,4,9),true,(322943/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(322943/1000000)⟩, ⟨areaIndex (2,5,9),true,(79769/250000)⟩, ⟨areaIndex (2,3,6),true,(143491/500000)⟩,
   ⟨areaIndex (0,3,9),true,(43/100)⟩, ⟨areaIndex (5,7,9),true,(122173/1000000)⟩, ⟨areaIndex (0,7,9),true,(206613/1000000)⟩,
   ⟨areaIndex (2,6,7),true,(50491/500000)⟩, ⟨areaIndex (5,7,9),true,(25797/250000)⟩, ⟨areaIndex (2,8,9),true,(33269/250000)⟩,
   ⟨areaIndex (0,1,7),true,(55919/500000)⟩, ⟨areaIndex (1,2,7),true,(16169/100000)⟩, ⟨areaIndex (3,5,8),true,(73863/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[16, 49, 4],⟨areaIndex (3,5,9),true,(405531/1000000)⟩⟩, .regular ⟨.polynomial 25,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 26,[64],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[39, 14, 16, 82, 12, 76, 73],⟨areaIndex (1,7,8),true,(79833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[38, 68, 77, 14, 36, 35],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[0, 49, 73, 76, 81, 6, 61],⟨areaIndex (2,6,9),true,(118369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[1, 47, 2, 18, 82, 7, 62],⟨areaIndex (2,8,9),true,(68277/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[33, 47, 0, 65, 73, 6],⟨areaIndex (3,5,8),true,(166937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[33, 53, 57, 25, 74, 70, 9],⟨areaIndex (2,5,7),true,(8563/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[34, 54, 58, 26, 11, 30, 3],⟨areaIndex (2,6,7),true,(28369/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[35, 55, 59, 27, 2, 56, 50],⟨areaIndex (5,7,8),true,(102907/1000000)⟩⟩, .regular ⟨.polynomial 27,[61, 0],⟨areaIndex (2,3,5),true,(702757/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(702757/1000000)⟩, ⟨areaIndex (5,7,8),true,(102907/1000000)⟩, ⟨areaIndex (2,6,7),true,(28369/200000)⟩,
   ⟨areaIndex (2,5,7),true,(8563/25000)⟩, ⟨areaIndex (3,5,8),true,(166937/1000000)⟩, ⟨areaIndex (2,8,9),true,(68277/500000)⟩,
   ⟨areaIndex (2,6,9),true,(118369/1000000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩, ⟨areaIndex (1,7,8),true,(79833/500000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(405531/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 28,[76, 2, 64],⟨areaIndex (2,3,6),true,(65569/200000)⟩⟩, .regular ⟨.polynomial 29,[71, 6, 53],⟨areaIndex (2,5,9),true,(161277/500000)⟩⟩,
   .regular ⟨.polynomial 30,[57, 3, 53],⟨areaIndex (5,6,7),true,(288907/1000000)⟩⟩, .regular ⟨.polynomial 2,[82, 75, 2, 77, 13],⟨areaIndex (2,4,6),true,(143367/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[90, 80, 89, 4, 50],⟨areaIndex (3,5,7),true,(47883/250000)⟩⟩, .regular ⟨.polynomial 31,[8, 96, 6, 103, 75, 36, 53],⟨areaIndex (2,7,8),true,(131113/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[76, 21, 58, 104, 4, 97, 54],⟨areaIndex (2,8,9),true,(3057/20000)⟩⟩, .regular ⟨.polynomial 18,[105, 64, 100, 75, 104, 68, 16],⟨areaIndex (0,7,9),true,(116267/500000)⟩⟩,
   .regular ⟨.polynomial 19,[75, 76, 82, 69, 8, 65, 17],⟨areaIndex (5,7,9),true,(13863/100000)⟩⟩, .regular ⟨.polynomial 20,[40, 1, 70],⟨areaIndex (0,3,9),true,(455921/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[86, 4, 72],⟨areaIndex (2,3,8),true,(317113/1000000)⟩⟩, .regular ⟨.polynomial 22,[81, 4, 63],⟨areaIndex (2,5,9),true,(6777/20000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(6777/20000)⟩, ⟨areaIndex (2,3,8),true,(317113/1000000)⟩, ⟨areaIndex (0,3,9),true,(455921/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(13863/100000)⟩, ⟨areaIndex (0,7,9),true,(116267/500000)⟩, ⟨areaIndex (2,8,9),true,(3057/20000)⟩,
   ⟨areaIndex (2,7,8),true,(131113/1000000)⟩, ⟨areaIndex (3,5,7),true,(47883/250000)⟩, ⟨areaIndex (2,4,6),true,(143367/1000000)⟩,
   ⟨areaIndex (5,6,7),true,(288907/1000000)⟩, ⟨areaIndex (2,5,9),true,(161277/500000)⟩, ⟨areaIndex (2,3,6),true,(65569/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 24,[7, 73, 3],⟨areaIndex (3,5,9),true,(211581/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,7,9, true⟩,[62, 86, 40, 107, 5, 81, 70],⟨areaIndex (7,8,9),true,(108767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[21, 11, 94, 97, 102, 2, 82],⟨areaIndex (2,6,9),true,(30147/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[53, 67, 8, 85, 15, 2],⟨areaIndex (3,5,8),true,(170943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[53, 73, 77, 45, 15, 12, 1],⟨areaIndex (2,6,7),true,(75707/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[54, 74, 78, 46, 6, 90, 10],⟨areaIndex (2,7,8),true,(67421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[55, 75, 79, 47, 2, 76, 70],⟨areaIndex (5,7,8),true,(25861/250000)⟩⟩, .regular ⟨.polynomial 27,[81, 0],⟨areaIndex (2,3,5),true,(351647/500000)⟩⟩,
   .regular ⟨.polynomial 28,[96, 3, 84],⟨areaIndex (2,3,6),true,(168707/500000)⟩⟩, .regular ⟨.polynomial 33,[97, 3, 83],⟨areaIndex (2,3,8),true,(160421/500000)⟩⟩,
   .regular ⟨.polynomial 34,[84, 83, 8],⟨areaIndex (3,8,9),true,(294767/1000000)⟩⟩, .regular ⟨.polynomial 30,[78, 4, 74],⟨areaIndex (5,6,7),true,(72361/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,6,7),true,(72361/250000)⟩, ⟨areaIndex (3,8,9),true,(294767/1000000)⟩, ⟨areaIndex (2,3,8),true,(160421/500000)⟩,
   ⟨areaIndex (2,3,6),true,(168707/500000)⟩, ⟨areaIndex (2,3,5),true,(351647/500000)⟩, ⟨areaIndex (5,7,8),true,(25861/250000)⟩,
   ⟨areaIndex (2,7,8),true,(67421/500000)⟩, ⟨areaIndex (2,6,7),true,(75707/500000)⟩, ⟨areaIndex (3,5,8),true,(170943/1000000)⟩,
   ⟨areaIndex (2,6,9),true,(30147/250000)⟩, ⟨areaIndex (7,8,9),true,(108767/1000000)⟩, ⟨areaIndex (3,5,9),true,(211581/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[103, 96, 3, 98, 34],⟨areaIndex (2,4,6),true,(14631/100000)⟩⟩, .regular ⟨.polynomial 7,[111, 101, 110, 5, 71],⟨areaIndex (3,5,7),true,(47901/250000)⟩⟩,
   .regular ⟨.polynomial 15,[96, 16, 78, 124, 14, 117, 74],⟨areaIndex (2,8,9),true,(157311/1000000)⟩⟩, .regular ⟨.polynomial 19,[94, 95, 101, 88, 7, 84, 36],⟨areaIndex (5,7,9),true,(138699/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[98, 1, 80],⟨areaIndex (2,5,9),true,(343311/1000000)⟩⟩, .regular ⟨.polynomial 24,[3, 90, 1],⟨areaIndex (3,5,9),true,(423303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 6,3,5, true⟩,[79, 5, 64, 125, 78, 40, 97],⟨areaIndex (3,5,6),false,(394611/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[38, 7, 111, 114, 119, 2, 99],⟨areaIndex (2,6,9),true,(1892/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[70, 84, 5, 102, 12, 2],⟨areaIndex (3,5,8),true,(85523/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[70, 90, 94, 62, 13, 107, 4],⟨areaIndex (2,5,7),true,(348547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[71, 91, 95, 63, 13, 9, 2],⟨areaIndex (2,6,7),true,(9591/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[72, 92, 96, 64, 13, 108, 8],⟨areaIndex (2,7,8),true,(68111/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(68111/500000)⟩, ⟨areaIndex (2,6,7),true,(9591/62500)⟩, ⟨areaIndex (2,5,7),true,(348547/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(85523/500000)⟩, ⟨areaIndex (2,6,9),true,(1892/15625)⟩, ⟨areaIndex (3,5,6),false,(394611/500000)⟩,
   ⟨areaIndex (3,5,9),true,(423303/1000000)⟩, ⟨areaIndex (2,5,9),true,(343311/1000000)⟩, ⟨areaIndex (5,7,9),true,(138699/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(157311/1000000)⟩, ⟨areaIndex (3,5,7),true,(47901/250000)⟩, ⟨areaIndex (2,4,6),true,(14631/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[73, 93, 97, 65, 3, 94, 88],⟨areaIndex (5,7,8),true,(51729/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,1, false⟩,[6, 92, 100, 4, 139, 137, 136],⟨areaIndex (0,1,8),true,(114917/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[100, 1],⟨areaIndex (2,3,5),true,(175827/250000)⟩⟩, .regular ⟨.polynomial 0,[49, 115, 5],⟨areaIndex (3,5,7),false,(465453/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[116, 5, 104],⟨areaIndex (2,3,6),true,(5304/15625)⟩⟩, .regular ⟨.polynomial 33,[117, 5, 103],⟨areaIndex (2,3,8),true,(161111/500000)⟩⟩,
   .regular ⟨.polynomial 30,[97, 5, 93],⟨areaIndex (5,6,7),true,(144729/500000)⟩⟩, .regular ⟨.polynomial 2,[122, 115, 2, 117, 53],⟨areaIndex (2,4,6),true,(73469/500000)⟩⟩,
   .regular ⟨.polynomial 7,[130, 120, 129, 5, 90],⟨areaIndex (3,5,7),true,(95803/500000)⟩⟩, .regular ⟨.polynomial 13,[130, 11, 127, 121, 5],⟨areaIndex (1,2,7),true,(104153/500000)⟩⟩,
   .regular ⟨.polynomial 15,[116, 36, 98, 144, 17, 137, 94],⟨areaIndex (2,8,9),true,(78891/500000)⟩⟩, .regular ⟨.polynomial 19,[114, 115, 121, 108, 8, 104, 56],⟨areaIndex (5,7,9),true,(138701/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(138701/1000000)⟩, ⟨areaIndex (2,8,9),true,(78891/500000)⟩, ⟨areaIndex (1,2,7),true,(104153/500000)⟩,
   ⟨areaIndex (3,5,7),true,(95803/500000)⟩, ⟨areaIndex (2,4,6),true,(73469/500000)⟩, ⟨areaIndex (5,6,7),true,(144729/500000)⟩,
   ⟨areaIndex (2,3,8),true,(161111/500000)⟩, ⟨areaIndex (2,3,6),true,(5304/15625)⟩, ⟨areaIndex (3,5,7),false,(465453/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(175827/250000)⟩, ⟨areaIndex (0,1,8),true,(114917/1000000)⟩, ⟨areaIndex (5,7,8),true,(51729/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[118, 1, 100],⟨areaIndex (2,5,9),true,(171891/500000)⟩⟩, .regular ⟨.polynomial 24,[4, 110, 1],⟨areaIndex (3,5,9),true,(423307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 6,3,5, true⟩,[99, 6, 84, 145, 98, 60, 117],⟨areaIndex (3,5,6),false,(789201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[97, 127, 136, 5, 13, 145, 142],⟨areaIndex (0,7,8),true,(60431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[59, 9, 132, 135, 140, 3, 120],⟨areaIndex (2,6,9),true,(121141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,3,4, false⟩,[60, 10, 133, 136, 140, 120, 82],⟨areaIndex (3,4,6),true,(138769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[92, 106, 7, 124, 15, 4],⟨areaIndex (3,5,8),true,(171049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[92, 112, 116, 84, 16, 129, 6],⟨areaIndex (2,5,7),true,(174321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[93, 113, 117, 85, 15, 12, 3],⟨areaIndex (2,6,7),true,(153853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[94, 114, 118, 86, 15, 130, 10],⟨areaIndex (2,7,8),true,(273/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[95, 115, 119, 87, 3, 116, 110],⟨areaIndex (5,7,8),true,(103459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,6), 8,0,1, false⟩,[8, 114, 122, 4, 161, 159, 158],⟨areaIndex (0,1,8),true,(57459/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(57459/500000)⟩, ⟨areaIndex (5,7,8),true,(103459/1000000)⟩, ⟨areaIndex (2,7,8),true,(273/2000)⟩,
   ⟨areaIndex (2,6,7),true,(153853/1000000)⟩, ⟨areaIndex (2,5,7),true,(174321/500000)⟩, ⟨areaIndex (3,5,8),true,(171049/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(138769/500000)⟩, ⟨areaIndex (2,6,9),true,(121141/1000000)⟩, ⟨areaIndex (0,7,8),true,(60431/500000)⟩,
   ⟨areaIndex (3,5,6),false,(789201/1000000)⟩, ⟨areaIndex (3,5,9),true,(423307/1000000)⟩, ⟨areaIndex (2,5,9),true,(171891/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[122, 1],⟨areaIndex (2,3,5),true,(703309/1000000)⟩⟩, .regular ⟨.polynomial 0,[71, 137, 5],⟨areaIndex (3,5,7),false,(232679/500000)⟩⟩,
   .regular ⟨.polynomial 28,[138, 5, 126],⟨areaIndex (2,3,6),true,(339853/1000000)⟩⟩, .regular ⟨.polynomial 33,[139, 5, 125],⟨areaIndex (2,3,8),true,(129/400)⟩⟩,
   .regular ⟨.polynomial 30,[119, 5, 115],⟨areaIndex (5,6,7),true,(289459/1000000)⟩⟩, .regular ⟨.polynomial 2,[144, 137, 2, 139, 75],⟨areaIndex (2,4,6),true,(7353/50000)⟩⟩,
   .regular ⟨.polynomial 13,[151, 10, 148, 142, 4],⟨areaIndex (1,2,7),true,(208367/1000000)⟩⟩, .regular ⟨.polynomial 15,[137, 57, 119, 165, 18, 158, 115],⟨areaIndex (2,8,9),true,(19729/125000)⟩⟩,
   .regular ⟨.polynomial 35,[170, 120, 159, 149, 8, 18, 115],⟨areaIndex (1,3,8),true,(79041/500000)⟩⟩, .regular ⟨.polynomial 36,[2, 154, 145],⟨areaIndex (1,2,3),true,(394367/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[140, 2, 122],⟨areaIndex (2,5,9),true,(42979/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 6,2,9, false⟩,[78, 6, 151, 154, 159, 0, 139],⟨areaIndex (2,6,9),true,(121147/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(121147/1000000)⟩, ⟨areaIndex (2,5,9),true,(42979/125000)⟩, ⟨areaIndex (1,2,3),true,(394367/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(79041/500000)⟩, ⟨areaIndex (2,8,9),true,(19729/125000)⟩, ⟨areaIndex (1,2,7),true,(208367/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(7353/50000)⟩, ⟨areaIndex (5,6,7),true,(289459/1000000)⟩, ⟨areaIndex (2,3,8),true,(129/400)⟩,
   ⟨areaIndex (2,3,6),true,(339853/1000000)⟩, ⟨areaIndex (3,5,7),false,(232679/500000)⟩, ⟨areaIndex (2,3,5),true,(703309/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[109, 129, 133, 101, 11, 146, 1],⟨areaIndex (2,5,7),true,(87163/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[110, 130, 134, 102, 10, 7, 1],⟨areaIndex (2,6,7),true,(153927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[111, 131, 135, 103, 10, 147, 6],⟨areaIndex (2,7,8),true,(136547/1000000)⟩⟩, .regular ⟨.polynomial 0,[85, 151, 2],⟨areaIndex (3,5,7),false,(116337/250000)⟩⟩,
   .regular ⟨.polynomial 28,[152, 2, 140],⟨areaIndex (2,3,6),true,(339927/1000000)⟩⟩, .regular ⟨.polynomial 2,[156, 149, 0, 151, 87],⟨areaIndex (2,4,6),true,(147083/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[163, 5, 160, 154, 2],⟨areaIndex (1,2,7),true,(104187/500000)⟩⟩, .regular ⟨.polynomial 15,[149, 69, 131, 177, 8, 170, 127],⟨areaIndex (2,8,9),true,(157837/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[162, 155, 32, 10, 161, 156, 90],⟨areaIndex (1,7,9),true,(202627/1000000)⟩⟩, .regular ⟨.polynomial 36,[2, 166, 157],⟨areaIndex (1,2,3),true,(197187/500000)⟩⟩,
   .regular ⟨.polynomial 38,[167, 1, 143],⟨areaIndex (1,3,9),true,(388627/1000000)⟩⟩, .regular ⟨.polynomial 22,[153, 3, 135],⟨areaIndex (2,5,9),true,(343837/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(343837/1000000)⟩, ⟨areaIndex (1,3,9),true,(388627/1000000)⟩, ⟨areaIndex (1,2,3),true,(197187/500000)⟩,
   ⟨areaIndex (1,7,9),true,(202627/1000000)⟩, ⟨areaIndex (2,8,9),true,(157837/1000000)⟩, ⟨areaIndex (1,2,7),true,(104187/500000)⟩,
   ⟨areaIndex (2,4,6),true,(147083/1000000)⟩, ⟨areaIndex (2,3,6),true,(339927/1000000)⟩, ⟨areaIndex (3,5,7),false,(116337/250000)⟩,
   ⟨areaIndex (2,7,8),true,(136547/1000000)⟩, ⟨areaIndex (2,6,7),true,(153927/1000000)⟩, ⟨areaIndex (2,5,7),true,(87163/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 39,[2],⟨areaIndex (1,2,5),true,(197187/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[131, 161, 170, 6, 0, 95],⟨areaIndex (2,5,7),false,(305533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[0, 27, 11, 156, 1, 168],⟨areaIndex (1,5,8),true,(172393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[124, 144, 148, 116, 10, 9, 15],⟨areaIndex (2,6,7),true,(7697/50000)⟩⟩,
   .regular ⟨.polynomial 28,[164, 0, 152],⟨areaIndex (2,3,6),true,(16997/50000)⟩⟩, .regular ⟨.polynomial 2,[168, 161, 0, 163, 99],⟨areaIndex (2,4,6),true,(147087/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[21, 6, 67, 5, 7, 160, 100],⟨areaIndex (1,8,9),true,(227943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[133, 143, 0, 4, 178, 158, 103],⟨areaIndex (3,4,8),true,(92813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[129, 149, 153, 121, 3, 2, 20],⟨areaIndex (2,6,7),true,(76971/500000)⟩⟩, .regular ⟨.polynomial 28,[169, 0, 157],⟨areaIndex (2,3,6),true,(169971/500000)⟩⟩,
   .regular ⟨.polynomial 2,[173, 166, 0, 168, 104],⟨areaIndex (2,4,6),true,(9193/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,6, true⟩,[132, 152, 156, 124, 1, 0, 23],⟨areaIndex (2,6,7),true,(153943/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,6,7),true,(153943/1000000)⟩, ⟨areaIndex (2,4,6),true,(9193/62500)⟩, ⟨areaIndex (2,3,6),true,(169971/500000)⟩,
   ⟨areaIndex (2,6,7),true,(76971/500000)⟩, ⟨areaIndex (3,4,8),true,(92813/500000)⟩, ⟨areaIndex (1,8,9),true,(227943/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(147087/1000000)⟩, ⟨areaIndex (2,3,6),true,(16997/50000)⟩, ⟨areaIndex (2,6,7),true,(7697/50000)⟩,
   ⟨areaIndex (1,5,8),true,(172393/1000000)⟩, ⟨areaIndex (2,5,7),false,(305533/500000)⟩, ⟨areaIndex (1,2,5),true,(197187/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[172, 0, 160],⟨areaIndex (2,3,6),true,(339943/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(339943/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(455921/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(60431/500000)⟩, ⟨areaIndex (0,7,9),true,(116267/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩,
   ⟨areaIndex (2,3,6),true,(339943/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,6),true,(138769/500000)⟩, ⟨areaIndex (3,4,8),true,(92813/500000)⟩,
   ⟨areaIndex (3,8,9),true,(294767/1000000)⟩, ⟨areaIndex (5,7,8),true,(103459/1000000)⟩]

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
  have hsub : exported.all (state11.contains) = true := by decide +kernel
  intro e he
  exact hb12 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmpmmStage0
