module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmpLLmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(377123/1000000)), ((21139/200000),(78551/200000)), ((29401/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((132513/1000000),(78551/200000)), ((804441/1000000),(1)), ((118337/1000000),(608197/1000000)), ((71331/500000),(380137/500000)), ((181947/250000),(439509/500000)), ((81109/250000),(68031/100000)), ((103551/500000),(628923/1000000)), ((313503/1000000),(797841/1000000)), ((436289/500000),(1)), ((119863/1000000),(11823/25000))]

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
   Bracket.fact (1,5,6) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (2,6,7) false, Bracket.fact (3,5,6) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,9) true, Bracket.fact (4,8,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (5,7,9) false, Bracket.fact (6,7,9) false,
   Bracket.fact (4,6,7) true, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(612583023/1000000000)⟩, ⟨areaIndex (2,3,5),false,(37265707/40000000)⟩,
   ⟨areaIndex (2,3,4),false,(101431673/125000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(439025828051/500000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(386828132733/500000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(207339475071/500000000000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(7265262631/10000000000)⟩, ⟨areaIndex (1,3,4),true,(121449/200000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(93217071451/250000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(213659/500000)⟩, ⟨areaIndex (0,3,4),true,(82953031773/200000000000)⟩,
   ⟨areaIndex (0,2,9),true,(51137367037/500000000000)⟩, ⟨areaIndex (0,2,5),true,(6281788259/20000000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(9544613699/20000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(108857196279/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (612583023/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (439025828051/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (386828132733/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (207339475071/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (93217071451/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (213659/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (82953031773/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (51137367037/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (6281788259/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (9544613699/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (108857196279/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,2,8,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 3 2 5 8 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 5 0 3 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 5 7 0 1 3 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 8 0 2 4 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (1,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (2,5,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (2,5,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,4,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (3,5,7,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (2,3,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,5,9) 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 3 1 5 7 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,3,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 30, 26],⟨areaIndex (3,5,7),false,(559643/1000000)⟩⟩, .regular ⟨.polynomial 1,[33, 25, 30, 29, 3],⟨areaIndex (2,4,9),true,(30407/200000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 32, 38, 34, 9],⟨areaIndex (3,4,7),true,(136943/1000000)⟩⟩, .regular ⟨.polynomial 3,[40, 33, 39, 34, 10],⟨areaIndex (3,5,7),true,(95179/500000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 17, 46, 29, 5],⟨areaIndex (0,5,8),true,(104291/1000000)⟩⟩, .regular ⟨.polynomial 5,[45, 18, 38, 30, 6],⟨areaIndex (1,5,8),true,(147717/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 19, 31, 27, 7],⟨areaIndex (3,5,8),true,(147717/1000000)⟩⟩, .regular ⟨.polynomial 7,[43, 33, 41, 37, 6],⟨areaIndex (1,2,7),true,(16169/100000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 52, 21, 59, 32, 53, 19],⟨areaIndex (2,8,9),true,(27347/250000)⟩⟩, .regular ⟨.polynomial 9,[54, 33, 27, 58, 53, 34, 11],⟨areaIndex (0,8,9),true,(74881/500000)⟩⟩,
   .regular ⟨.polynomial 10,[65, 24, 55, 44, 62, 6, 19],⟨areaIndex (1,3,8),true,(126893/1000000)⟩⟩, .regular ⟨.polynomial 11,[61, 23, 9, 52, 59, 27, 21],⟨areaIndex (2,7,8),true,(100203/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(100203/1000000)⟩, ⟨areaIndex (1,3,8),true,(126893/1000000)⟩, ⟨areaIndex (0,8,9),true,(74881/500000)⟩,
   ⟨areaIndex (2,8,9),true,(27347/250000)⟩, ⟨areaIndex (1,2,7),true,(16169/100000)⟩, ⟨areaIndex (3,5,8),true,(147717/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(147717/1000000)⟩, ⟨areaIndex (0,5,8),true,(104291/1000000)⟩, ⟨areaIndex (3,5,7),true,(95179/500000)⟩,
   ⟨areaIndex (3,4,7),true,(136943/1000000)⟩, ⟨areaIndex (2,4,9),true,(30407/200000)⟩, ⟨areaIndex (3,5,7),false,(559643/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34, 35, 40, 31, 43, 27, 15],⟨areaIndex (5,7,9),true,(122173/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 49, 43],⟨areaIndex (1,2,3),true,(34769/100000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 2, 34],⟨areaIndex (2,3,8),true,(286203/1000000)⟩⟩, .regular ⟨.polynomial 15,[40, 3, 29],⟨areaIndex (2,5,7),true,(286203/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 7, 29],⟨areaIndex (2,5,9),true,(73847/250000)⟩⟩, .regular ⟨.polynomial 17,[14, 36, 32],⟨areaIndex (3,4,9),true,(322943/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 37, 5],⟨areaIndex (3,5,9),true,(405531/1000000)⟩⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (1,2,5),true,(34769/100000)⟩⟩,
   .regular ⟨.polynomial 20,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 21,[49],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[33, 15, 17, 67, 75, 58, 56],⟨areaIndex (1,7,8),true,(79583/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[31, 36, 13, 18, 70, 45, 5],⟨areaIndex (3,4,8),true,(77123/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(77123/500000)⟩, ⟨areaIndex (1,7,8),true,(79583/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(34769/100000)⟩, ⟨areaIndex (3,5,9),true,(405531/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(322943/1000000)⟩, ⟨areaIndex (2,5,9),true,(73847/250000)⟩, ⟨areaIndex (2,5,7),true,(286203/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(286203/1000000)⟩, ⟨areaIndex (1,2,3),true,(34769/100000)⟩, ⟨areaIndex (5,7,9),true,(122173/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[31, 54, 60, 16, 30, 28],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[32, 55, 61, 17, 5, 4],⟨areaIndex (2,5,7),false,(308661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[31, 2, 61, 15, 80, 72, 69],⟨areaIndex (0,5,8),true,(128409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[2, 41, 4, 21, 66, 10, 50],⟨areaIndex (2,8,9),true,(32967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[7, 24, 12, 58, 84, 83, 82],⟨areaIndex (0,1,7),true,(29423/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[30, 42, 1, 54, 60, 10],⟨areaIndex (3,5,8),true,(83463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[30, 45, 49, 27, 61, 58, 13],⟨areaIndex (2,5,7),true,(168923/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[31, 46, 50, 28, 16, 58, 3],⟨areaIndex (2,7,8),true,(126559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[32, 47, 51, 29, 2, 49, 45],⟨areaIndex (5,7,8),true,(51453/500000)⟩⟩, .regular ⟨.polynomial 22,[53, 0],⟨areaIndex (2,3,5),true,(175689/250000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 64, 3],⟨areaIndex (3,5,7),false,(238077/500000)⟩⟩, .regular ⟨.polynomial 23,[65, 3, 55],⟨areaIndex (2,3,8),true,(312559/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(312559/1000000)⟩, ⟨areaIndex (3,5,7),false,(238077/500000)⟩, ⟨areaIndex (2,3,5),true,(175689/250000)⟩,
   ⟨areaIndex (5,7,8),true,(51453/500000)⟩, ⟨areaIndex (2,7,8),true,(126559/1000000)⟩, ⟨areaIndex (2,5,7),true,(168923/500000)⟩,
   ⟨areaIndex (3,5,8),true,(83463/500000)⟩, ⟨areaIndex (0,1,7),true,(29423/250000)⟩, ⟨areaIndex (2,8,9),true,(32967/250000)⟩,
   ⟨areaIndex (0,5,8),true,(128409/1000000)⟩, ⟨areaIndex (2,5,7),false,(308661/500000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[61, 8, 49],⟨areaIndex (2,5,9),true,(79467/250000)⟩⟩, .regular ⟨.polynomial 3,[74, 67, 73, 3, 44],⟨areaIndex (3,5,7),true,(47883/250000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 5, 72, 63, 12],⟨areaIndex (1,5,8),true,(16251/100000)⟩⟩, .regular ⟨.polynomial 6,[5, 52, 64, 20, 40],⟨areaIndex (3,5,8),true,(33651/200000)⟩⟩,
   .regular ⟨.polynomial 7,[76, 9, 74, 70, 5],⟨areaIndex (1,2,7),true,(100767/500000)⟩⟩, .regular ⟨.polynomial 12,[63, 64, 69, 60, 7, 56, 19],⟨areaIndex (5,7,9),true,(13863/100000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 78, 72],⟨areaIndex (1,2,3),true,(193767/500000)⟩⟩, .regular ⟨.polynomial 18,[5, 62, 1],⟨areaIndex (3,5,9),true,(211581/500000)⟩⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (1,2,5),true,(193767/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[56, 5, 18, 90, 16, 81, 79],⟨areaIndex (1,7,8),true,(6449/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[53, 76, 82, 5, 1, 25],⟨areaIndex (2,5,7),false,(305991/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[22, 14, 1, 8, 86, 10, 70],⟨areaIndex (2,8,9),true,(17093/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(17093/125000)⟩, ⟨areaIndex (2,5,7),false,(305991/500000)⟩, ⟨areaIndex (1,7,8),true,(6449/40000)⟩,
   ⟨areaIndex (1,2,5),true,(193767/500000)⟩, ⟨areaIndex (3,5,9),true,(211581/500000)⟩, ⟨areaIndex (1,2,3),true,(193767/500000)⟩,
   ⟨areaIndex (5,7,9),true,(13863/100000)⟩, ⟨areaIndex (1,2,7),true,(100767/500000)⟩, ⟨areaIndex (3,5,8),true,(33651/200000)⟩,
   ⟨areaIndex (1,5,8),true,(16251/100000)⟩, ⟨areaIndex (3,5,7),true,(47883/250000)⟩, ⟨areaIndex (2,5,9),true,(79467/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[27, 10, 17, 78, 104, 103, 102],⟨areaIndex (0,1,7),true,(122147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[50, 62, 1, 74, 15, 5],⟨areaIndex (3,5,8),true,(42733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[50, 65, 69, 47, 16, 78, 13],⟨areaIndex (2,5,7),true,(68691/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[51, 66, 70, 48, 15, 78, 3],⟨areaIndex (2,7,8),true,(131053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[52, 67, 71, 49, 2, 69, 65],⟨areaIndex (5,7,8),true,(103443/1000000)⟩⟩, .regular ⟨.polynomial 22,[73, 0],⟨areaIndex (2,3,5),true,(703293/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[33, 84, 3],⟨areaIndex (3,5,7),false,(94109/200000)⟩⟩, .regular ⟨.polynomial 23,[85, 3, 75],⟨areaIndex (2,3,8),true,(317053/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[81, 8, 69],⟨areaIndex (2,5,9),true,(40343/125000)⟩⟩, .regular ⟨.polynomial 3,[94, 87, 93, 3, 64],⟨areaIndex (3,5,7),true,(47901/250000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 5, 92, 83, 11],⟨areaIndex (1,5,8),true,(21371/125000)⟩⟩, .regular ⟨.polynomial 6,[5, 72, 84, 15, 60],⟨areaIndex (3,5,8),true,(85507/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(85507/500000)⟩, ⟨areaIndex (1,5,8),true,(21371/125000)⟩, ⟨areaIndex (3,5,7),true,(47901/250000)⟩,
   ⟨areaIndex (2,5,9),true,(40343/125000)⟩, ⟨areaIndex (2,3,8),true,(317053/1000000)⟩, ⟨areaIndex (3,5,7),false,(94109/200000)⟩,
   ⟨areaIndex (2,3,5),true,(703293/1000000)⟩, ⟨areaIndex (5,7,8),true,(103443/1000000)⟩, ⟨areaIndex (2,7,8),true,(131053/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(68691/200000)⟩, ⟨areaIndex (3,5,8),true,(42733/250000)⟩, ⟨areaIndex (0,1,7),true,(122147/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 7,[96, 9, 94, 90, 5],⟨areaIndex (1,2,7),true,(41009/200000)⟩⟩, .regular ⟨.polynomial 12,[83, 84, 89, 80, 7, 76, 39],⟨areaIndex (5,7,9),true,(138699/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 98, 92],⟨areaIndex (1,2,3),true,(78209/200000)⟩⟩, .regular ⟨.polynomial 18,[5, 82, 1],⟨areaIndex (3,5,9),true,(423303/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (1,2,5),true,(78209/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[76, 5, 38, 110, 16, 101, 99],⟨areaIndex (1,7,8),true,(20271/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[73, 96, 102, 5, 1, 45],⟨areaIndex (2,5,7),false,(76439/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[42, 14, 1, 8, 106, 10, 90],⟨areaIndex (2,8,9),true,(68977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[47, 10, 17, 98, 124, 123, 122],⟨areaIndex (0,1,7),true,(122631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[70, 82, 1, 94, 15, 5],⟨areaIndex (3,5,8),true,(34207/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[70, 85, 89, 67, 16, 98, 13],⟨areaIndex (2,5,7),true,(344489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[71, 86, 90, 68, 15, 98, 3],⟨areaIndex (2,7,8),true,(65947/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(65947/500000)⟩, ⟨areaIndex (2,5,7),true,(344489/1000000)⟩, ⟨areaIndex (3,5,8),true,(34207/200000)⟩,
   ⟨areaIndex (0,1,7),true,(122631/1000000)⟩, ⟨areaIndex (2,8,9),true,(68977/500000)⟩, ⟨areaIndex (2,5,7),false,(76439/125000)⟩,
   ⟨areaIndex (1,7,8),true,(20271/125000)⟩, ⟨areaIndex (1,2,5),true,(78209/200000)⟩, ⟨areaIndex (3,5,9),true,(423303/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(78209/200000)⟩, ⟨areaIndex (5,7,9),true,(138699/1000000)⟩, ⟨areaIndex (1,2,7),true,(41009/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[72, 87, 91, 69, 2, 89, 85],⟨areaIndex (5,7,8),true,(103457/1000000)⟩⟩, .regular ⟨.polynomial 22,[93, 0],⟨areaIndex (2,3,5),true,(703307/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[53, 104, 3],⟨areaIndex (3,5,7),false,(469511/1000000)⟩⟩, .regular ⟨.polynomial 24,[100, 7, 88],⟨areaIndex (2,5,9),true,(161977/500000)⟩⟩,
   .regular ⟨.polynomial 3,[113, 106, 112, 2, 83],⟨areaIndex (3,5,7),true,(38321/200000)⟩⟩, .regular ⟨.polynomial 25,[12, 4, 111, 102, 10],⟨areaIndex (1,5,8),true,(85851/500000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 91, 103, 14, 79],⟨areaIndex (3,5,8),true,(171037/1000000)⟩⟩, .regular ⟨.polynomial 7,[115, 8, 113, 109, 4],⟨areaIndex (1,2,7),true,(102851/500000)⟩⟩,
   .regular ⟨.polynomial 12,[102, 103, 108, 99, 6, 95, 58],⟨areaIndex (5,7,9),true,(138701/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 117, 111],⟨areaIndex (1,2,3),true,(195851/500000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 101, 1],⟨areaIndex (3,5,9),true,(211653/500000)⟩⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (1,2,5),true,(195851/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(195851/500000)⟩, ⟨areaIndex (3,5,9),true,(211653/500000)⟩, ⟨areaIndex (1,2,3),true,(195851/500000)⟩,
   ⟨areaIndex (5,7,9),true,(138701/1000000)⟩, ⟨areaIndex (1,2,7),true,(102851/500000)⟩, ⟨areaIndex (3,5,8),true,(171037/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(85851/500000)⟩, ⟨areaIndex (3,5,7),true,(38321/200000)⟩, ⟨areaIndex (2,5,9),true,(161977/500000)⟩,
   ⟨areaIndex (3,5,7),false,(469511/1000000)⟩, ⟨areaIndex (2,3,5),true,(703307/1000000)⟩, ⟨areaIndex (5,7,8),true,(103457/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[95, 5, 57, 129, 15, 120, 118],⟨areaIndex (1,7,8),true,(162263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[92, 115, 121, 5, 1, 64],⟨areaIndex (2,5,7),false,(19107/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[61, 13, 1, 8, 125, 10, 109],⟨areaIndex (2,8,9),true,(69109/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[66, 10, 16, 117, 143, 142, 141],⟨areaIndex (0,1,7),true,(767/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[2, 15, 16, 113, 4, 122],⟨areaIndex (1,5,8),true,(85919/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[90, 102, 2, 114, 15, 6],⟨areaIndex (3,5,8),true,(85519/500000)⟩⟩,
   .regular ⟨.polynomial 24,[115, 3, 103],⟨areaIndex (2,5,9),true,(162109/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[102, 1, 64, 136, 3, 127, 125],⟨areaIndex (1,7,8),true,(4057/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[67, 19, 0, 3, 131, 1, 115],⟨areaIndex (2,8,9),true,(69137/500000)⟩⟩, .regular ⟨.polynomial 24,[118, 0, 106],⟨areaIndex (2,5,9),true,(162137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[94, 109, 113, 91, 20, 122, 0],⟨areaIndex (2,5,7),true,(344793/1000000)⟩⟩, .regular ⟨.polynomial 0,[74, 125, 0],⟨areaIndex (3,5,7),false,(469207/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(469207/1000000)⟩, ⟨areaIndex (2,5,7),true,(344793/1000000)⟩, ⟨areaIndex (2,5,9),true,(162137/500000)⟩,
   ⟨areaIndex (2,8,9),true,(69137/500000)⟩, ⟨areaIndex (1,7,8),true,(4057/25000)⟩, ⟨areaIndex (2,5,9),true,(162109/500000)⟩,
   ⟨areaIndex (3,5,8),true,(85519/500000)⟩, ⟨areaIndex (1,5,8),true,(85919/500000)⟩, ⟨areaIndex (0,1,7),true,(767/6250)⟩,
   ⟨areaIndex (2,8,9),true,(69109/500000)⟩, ⟨areaIndex (2,5,7),false,(19107/31250)⟩, ⟨areaIndex (1,7,8),true,(162263/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 7,[132, 1, 130, 126, 0],⟨areaIndex (1,2,7),true,(41179/200000)⟩⟩, .regular ⟨.polynomial 13,[0, 133, 127],⟨areaIndex (1,2,3),true,(78379/200000)⟩⟩,
   .regular ⟨.polynomial 26,[132, 127, 17, 0, 131, 128, 77],⟨areaIndex (1,7,9),true,(202249/1000000)⟩⟩, .regular ⟨.polynomial 27,[135, 0, 118],⟨areaIndex (1,3,9),true,(388249/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(388249/1000000)⟩, ⟨areaIndex (1,7,9),true,(202249/1000000)⟩, ⟨areaIndex (1,2,3),true,(78379/200000)⟩,
   ⟨areaIndex (1,2,7),true,(41179/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(388249/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state8.contains) = true := by decide +kernel
  intro e he
  exact hb9 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmpllmpmStage1
