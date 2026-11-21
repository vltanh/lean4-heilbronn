module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmmpmmpL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmplStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(317247/500000)), ((21139/200000),(78551/200000)), ((499733/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(78551/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((113017/250000),(881851/1000000)), ((47009/200000),(683183/1000000)), ((39739/200000),(634027/1000000)), ((77367/250000),(809719/1000000)), ((71/100),(1)), ((119863/1000000),(127599/250000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(126147362757/200000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (2,5,9),false,(188832181067/250000000000)⟩, ⟨areaIndex (2,3,5),false,(953524831/1000000000)⟩, ⟨areaIndex (2,3,4),false,(428829733/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(47412565261/50000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(411492664307/500000000000)⟩, ⟨areaIndex (0,2,3),false,(437364510981/500000000000)⟩, ⟨areaIndex (0,1,3),false,(74152209403/100000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(207339475071/500000000000)⟩, ⟨areaIndex (1,8,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(63449/200000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(121449/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(181416092567/500000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (126147362757/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (188832181067/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (953524831/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (428829733/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (47412565261/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (437364510981/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (74152209403/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (207339475071/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (63449/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (181416092567/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 0 3 2 5 8 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 8 1 2 3 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 4 0 3 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 4 3 5 8 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 3 0 4 7 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 4 7 2 3 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 9 1 2 3 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 1 2 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 9 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 8 9 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,2,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,2,3,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,5,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,4,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (3,5,7,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[(3,4,9),(3,8,9)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,4,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 8) (e := 9) (sg := true) (by decide) (by decide +kernel)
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

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (0,3,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,4,7) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,5,7) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (1,2,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (1,2,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,4,7) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,3,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,5,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,8,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 2 4 0 1 3 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 2 5 0 3 8 9

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 5 1 3 8 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 7 9 0 2 3 4

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 5 1 3 4 9

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 4 9 0 1 3 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 5 8 1 3 4 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hbox hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[72, 50, 69, 54, 20],⟨areaIndex (1,2,5),true,(55501/500000)⟩⟩, .regular ⟨.polynomial 1,[66, 36, 65, 41, 5],⟨areaIndex (0,2,7),true,(57617/500000)⟩⟩,
   .regular ⟨.polynomial 2,[44, 35, 40, 39, 6],⟨areaIndex (2,4,9),true,(74273/500000)⟩⟩, .regular ⟨.polynomial 3,[54, 43, 52, 45, 15],⟨areaIndex (3,4,7),true,(136943/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 44, 53, 45, 16],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 5,[39, 66, 26, 70, 38, 67, 21],⟨areaIndex (2,8,9),true,(973/10000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 61, 47, 73, 5, 68, 14],⟨areaIndex (0,2,8),true,(25453/250000)⟩⟩, .regular ⟨.polynomial 7,[69, 52, 33, 77, 68, 53, 16],⟨areaIndex (0,8,9),true,(47489/500000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 59, 34, 56, 37, 54, 15],⟨areaIndex (3,5,8),true,(25027/200000)⟩⟩, .regular ⟨.polynomial 9,[68, 47, 32, 74, 66, 49, 14],⟨areaIndex (0,7,9),true,(1997/20000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 33, 43, 6, 48, 35, 11],⟨areaIndex (2,4,7),true,(68417/500000)⟩⟩, .regular ⟨.polynomial 11,[65, 34, 51, 56, 60, 8, 13],⟨areaIndex (1,2,7),true,(49903/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(49903/500000)⟩, ⟨areaIndex (2,4,7),true,(68417/500000)⟩, ⟨areaIndex (0,7,9),true,(1997/20000)⟩,
   ⟨areaIndex (3,5,8),true,(25027/200000)⟩, ⟨areaIndex (0,8,9),true,(47489/500000)⟩, ⟨areaIndex (0,2,8),true,(25453/250000)⟩,
   ⟨areaIndex (2,8,9),true,(973/10000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩, ⟨areaIndex (3,4,7),true,(136943/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(74273/500000)⟩, ⟨areaIndex (0,2,7),true,(57617/500000)⟩, ⟨areaIndex (1,2,5),true,(55501/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[66, 35, 63, 43, 65, 39, 17],⟨areaIndex (1,7,9),true,(7897/62500)⟩⟩, .regular ⟨.polynomial 13,[43, 44, 50, 40, 54, 36, 18],⟨areaIndex (5,7,9),true,(115591/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 35, 44, 8, 51, 40, 18],⟨areaIndex (4,8,9),true,(131569/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 73, 51],⟨areaIndex (0,2,4),true,(71953/250000)⟩⟩,
   .regular ⟨.polynomial 16,[79, 6, 43],⟨areaIndex (0,3,9),true,(5717/20000)⟩⟩, .regular ⟨.polynomial 17,[5, 66, 57],⟨areaIndex (1,2,3),true,(142903/500000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 5, 45],⟨areaIndex (1,3,9),true,(9761/31250)⟩⟩, .regular ⟨.polynomial 19,[65, 62, 4],⟨areaIndex (1,4,9),true,(317569/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[54, 14, 41],⟨areaIndex (2,5,9),true,(2833/10000)⟩⟩, .regular ⟨.polynomial 21,[17, 48, 44],⟨areaIndex (3,4,9),true,(322943/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 49, 8],⟨areaIndex (3,5,9),true,(191403/500000)⟩⟩, .regular ⟨.polynomial 23,[53],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,5,9),true,(191403/500000)⟩, ⟨areaIndex (3,4,9),true,(322943/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(2833/10000)⟩, ⟨areaIndex (1,4,9),true,(317569/1000000)⟩, ⟨areaIndex (1,3,9),true,(9761/31250)⟩,
   ⟨areaIndex (1,2,3),true,(142903/500000)⟩, ⟨areaIndex (0,3,9),true,(5717/20000)⟩, ⟨areaIndex (0,2,4),true,(71953/250000)⟩,
   ⟨areaIndex (4,8,9),true,(131569/1000000)⟩, ⟨areaIndex (5,7,9),true,(115591/1000000)⟩, ⟨areaIndex (1,7,9),true,(7897/62500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 24 ⟨areaIndex (3,4,9), areaIndex (3,8,9), areaIndex (3,4,8), (1023/1000)⟩ [2, 24] ⟨areaIndex (3,4,8),true,(12383/100000)⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (1,2,5),true,(142903/500000)⟩⟩,
   .regular ⟨.polynomial 26,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 27,[64],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[47, 68, 91, 26, 88, 65, 58],⟨areaIndex (4,5,7),true,(4511/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[46, 4, 87, 91, 101, 11, 82],⟨areaIndex (1,2,8),true,(33877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[47, 5, 88, 92, 98, 79, 77],⟨areaIndex (1,7,8),true,(7117/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[48, 6, 89, 93, 97, 12, 11],⟨areaIndex (1,8,9),true,(28563/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[47, 59, 22, 95, 104, 14, 84],⟨areaIndex (1,2,7),true,(117457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[46, 54, 25, 88, 92, 4, 56],⟨areaIndex (4,7,8),true,(114787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[46, 74, 83, 1, 101, 27, 96],⟨areaIndex (0,7,8),true,(4709/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,4, false⟩,[47, 75, 84, 2, 46, 44],⟨areaIndex (1,4,7),false,(379297/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(379297/500000)⟩, ⟨areaIndex (0,7,8),true,(4709/50000)⟩, ⟨areaIndex (4,7,8),true,(114787/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(117457/1000000)⟩, ⟨areaIndex (1,8,9),true,(28563/200000)⟩, ⟨areaIndex (1,7,8),true,(7117/62500)⟩,
   ⟨areaIndex (1,2,8),true,(33877/250000)⟩, ⟨areaIndex (4,5,7),true,(4511/40000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(142903/500000)⟩, ⟨areaIndex (3,4,8),true,(12383/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,1,5, false⟩,[48, 76, 85, 3, 46, 44],⟨areaIndex (1,5,7),false,(414383/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[49, 77, 86, 4, 85, 74, 67],⟨areaIndex (4,5,7),true,(59813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,3, true⟩,[49, 74, 84, 8, 50, 10],⟨areaIndex (2,3,8),false,(631343/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[50, 75, 85, 9, 26, 70, 62],⟨areaIndex (7,8,9),true,(96997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[4, 6, 9, 86, 109, 100, 96],⟨areaIndex (0,5,8),true,(57901/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[4, 63, 10, 85, 93, 20, 72],⟨areaIndex (2,8,9),true,(119147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[48, 63, 10, 86, 93, 72, 20],⟨areaIndex (3,4,8),true,(82993/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[49, 64, 11, 87, 90, 5, 66],⟨areaIndex (4,7,8),true,(28813/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,4, false⟩,[16, 40, 33, 84, 55, 53],⟨areaIndex (1,4,7),false,(756459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[18, 40, 80, 85, 117, 116, 114],⟨areaIndex (0,1,7),true,(11707/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[19, 37, 80, 85, 118, 117, 115],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,5, false⟩,[8, 75, 79, 87, 84, 77, 71],⟨areaIndex (4,5,7),true,(60199/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(60199/500000)⟩, ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (0,1,7),true,(11707/100000)⟩,
   ⟨areaIndex (1,4,7),false,(756459/1000000)⟩, ⟨areaIndex (4,7,8),true,(28813/250000)⟩, ⟨areaIndex (3,4,8),true,(82993/500000)⟩,
   ⟨areaIndex (2,8,9),true,(119147/1000000)⟩, ⟨areaIndex (0,5,8),true,(57901/500000)⟩, ⟨areaIndex (7,8,9),true,(96997/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(631343/1000000)⟩, ⟨areaIndex (4,5,7),true,(59813/500000)⟩, ⟨areaIndex (1,5,7),false,(414383/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[51, 69, 6, 82, 89, 25],⟨areaIndex (3,5,8),true,(132581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[51, 72, 76, 45, 90, 86, 28],⟨areaIndex (2,5,7),true,(16773/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[52, 73, 77, 46, 89, 86, 8],⟨areaIndex (2,7,8),true,(30771/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[53, 74, 78, 47, 2, 75, 72],⟨areaIndex (5,7,8),true,(1536/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[28, 38, 79, 47, 34, 26, 104],⟨areaIndex (1,2,7),true,(144093/1000000)⟩⟩, .regular ⟨.polynomial 28,[81, 1],⟨areaIndex (2,3,5),true,(349077/500000)⟩⟩,
   .regular ⟨.polynomial 29,[116, 112, 11],⟨areaIndex (0,3,4),true,(175993/500000)⟩⟩, .regular ⟨.polynomial 30,[117, 14, 6],⟨areaIndex (0,3,5),true,(341383/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[114, 21, 12],⟨areaIndex (0,4,7),true,(9451/31250)⟩⟩, .regular ⟨.polynomial 32,[16, 22, 5],⟨areaIndex (0,5,7),true,(154143/500000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 107, 98],⟨areaIndex (1,2,3),true,(330093/1000000)⟩⟩, .regular ⟨.polynomial 34,[29, 105, 95],⟨areaIndex (1,2,4),true,(80377/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(80377/250000)⟩, ⟨areaIndex (1,2,3),true,(330093/1000000)⟩, ⟨areaIndex (0,5,7),true,(154143/500000)⟩,
   ⟨areaIndex (0,4,7),true,(9451/31250)⟩, ⟨areaIndex (0,3,5),true,(341383/1000000)⟩, ⟨areaIndex (0,3,4),true,(175993/500000)⟩,
   ⟨areaIndex (2,3,5),true,(349077/500000)⟩, ⟨areaIndex (1,2,7),true,(144093/1000000)⟩, ⟨areaIndex (5,7,8),true,(1536/15625)⟩,
   ⟨areaIndex (2,7,8),true,(30771/250000)⟩, ⟨areaIndex (2,5,7),true,(16773/50000)⟩, ⟨areaIndex (3,5,8),true,(132581/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[106, 29, 16],⟨areaIndex (1,4,7),true,(80531/250000)⟩⟩, .regular ⟨.polynomial 36,[101, 10, 89],⟨areaIndex (2,3,8),true,(77271/250000)⟩⟩,
   .regular ⟨.polynomial 37,[96, 20, 83],⟨areaIndex (2,5,9),true,(305147/1000000)⟩⟩, .regular ⟨.polynomial 38,[91, 90, 23],⟨areaIndex (3,8,9),true,(282997/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 14, 38, 104, 37],⟨areaIndex (1,2,7),true,(4731/31250)⟩⟩, .regular ⟨.polynomial 4,[115, 105, 114, 11, 77],⟨areaIndex (3,5,7),true,(43693/250000)⟩⟩,
   .regular ⟨.polynomial 40,[135, 12, 10, 40, 74],⟨areaIndex (0,2,5),true,(16411/100000)⟩⟩, .regular ⟨.polynomial 41,[41, 18, 117, 101, 40],⟨areaIndex (1,5,8),true,(1299/12500)⟩⟩,
   .regular ⟨.polynomial 6,[9, 27, 14, 21, 42, 130, 76],⟨areaIndex (0,2,8),true,(68339/500000)⟩⟩, .regular ⟨.polynomial 8,[90, 120, 5, 117, 46, 115, 76],⟨areaIndex (3,5,8),true,(136403/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[141, 106, 132, 10, 23, 112, 88],⟨areaIndex (1,3,8),true,(53293/500000)⟩⟩, .regular ⟨.polynomial 43,[133, 8, 7, 4, 54, 105, 44],⟨areaIndex (0,8,9),true,(111803/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(111803/1000000)⟩, ⟨areaIndex (1,3,8),true,(53293/500000)⟩, ⟨areaIndex (3,5,8),true,(136403/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(68339/500000)⟩, ⟨areaIndex (1,5,8),true,(1299/12500)⟩, ⟨areaIndex (0,2,5),true,(16411/100000)⟩,
   ⟨areaIndex (3,5,7),true,(43693/250000)⟩, ⟨areaIndex (1,2,7),true,(4731/31250)⟩, ⟨areaIndex (3,8,9),true,(282997/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(305147/1000000)⟩, ⟨areaIndex (2,3,8),true,(77271/250000)⟩, ⟨areaIndex (1,4,7),true,(80531/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[1, 9, 8, 46, 53, 106, 45],⟨areaIndex (1,8,9),true,(78531/500000)⟩⟩, .regular ⟨.polynomial 45,[138, 96, 18, 104, 57, 100, 45],⟨areaIndex (0,7,9),true,(64663/500000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 97, 125, 105, 14, 101, 46],⟨areaIndex (1,7,9),true,(1299/8000)⟩⟩, .regular ⟨.polynomial 13,[105, 106, 112, 102, 21, 98, 47],⟨areaIndex (5,7,9),true,(34509/250000)⟩⟩,
   .regular ⟨.polynomial 14,[118, 97, 106, 34, 113, 12, 49],⟨areaIndex (4,8,9),true,(35447/250000)⟩⟩, .regular ⟨.polynomial 16,[140, 3, 104],⟨areaIndex (0,3,9),true,(157663/500000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 127, 118],⟨areaIndex (1,2,3),true,(21087/62500)⟩⟩, .regular ⟨.polynomial 18,[128, 4, 106],⟨areaIndex (1,3,9),true,(2787/8000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (1,2,5),true,(21087/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[98, 38, 139, 143, 35, 130, 20],⟨areaIndex (1,7,8),true,(30883/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[98, 12, 41, 144, 154, 3, 1],⟨areaIndex (1,2,8),true,(150979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[96, 104, 11, 42, 26, 35, 106],⟨areaIndex (4,7,8),true,(11861/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(11861/100000)⟩, ⟨areaIndex (1,2,8),true,(150979/1000000)⟩, ⟨areaIndex (1,7,8),true,(30883/250000)⟩,
   ⟨areaIndex (1,2,5),true,(21087/62500)⟩, ⟨areaIndex (1,3,9),true,(2787/8000)⟩, ⟨areaIndex (1,2,3),true,(21087/62500)⟩,
   ⟨areaIndex (0,3,9),true,(157663/500000)⟩, ⟨areaIndex (4,8,9),true,(35447/250000)⟩, ⟨areaIndex (5,7,9),true,(34509/250000)⟩,
   ⟨areaIndex (1,7,9),true,(1299/8000)⟩, ⟨areaIndex (0,7,9),true,(64663/500000)⟩, ⟨areaIndex (1,8,9),true,(78531/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[96, 124, 133, 19, 37, 15, 146],⟨areaIndex (0,7,8),true,(12491/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[97, 125, 134, 20, 4, 58],⟨areaIndex (2,5,7),false,(309351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[97, 122, 132, 3, 11, 117, 109],⟨areaIndex (7,8,9),true,(20263/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[42, 3, 5, 133, 156, 147, 29],⟨areaIndex (0,5,8),true,(119467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[51, 36, 6, 20, 140, 25, 119],⟨areaIndex (2,8,9),true,(124621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[95, 110, 16, 21, 140, 119, 67],⟨areaIndex (3,4,8),true,(84317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[96, 111, 17, 22, 29, 42, 113],⟨areaIndex (4,7,8),true,(120009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[64, 25, 41, 131, 163, 162, 160],⟨areaIndex (0,1,7),true,(121941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[6, 40, 41, 126, 38, 26],⟨areaIndex (3,5,8),true,(68599/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[95, 116, 120, 89, 39, 130, 30],⟨areaIndex (2,5,7),true,(42541/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[96, 117, 121, 90, 32, 130, 5],⟨areaIndex (2,7,8),true,(32049/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[97, 118, 122, 91, 2, 119, 116],⟨areaIndex (5,7,8),true,(49461/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(49461/500000)⟩, ⟨areaIndex (2,7,8),true,(32049/250000)⟩, ⟨areaIndex (2,5,7),true,(42541/125000)⟩,
   ⟨areaIndex (3,5,8),true,(68599/500000)⟩, ⟨areaIndex (0,1,7),true,(121941/1000000)⟩, ⟨areaIndex (4,7,8),true,(120009/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(84317/500000)⟩, ⟨areaIndex (2,8,9),true,(124621/1000000)⟩, ⟨areaIndex (0,5,8),true,(119467/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(20263/200000)⟩, ⟨areaIndex (2,5,7),false,(309351/500000)⟩, ⟨areaIndex (0,7,8),true,(12491/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[72, 20, 123, 30, 17, 15, 148],⟨areaIndex (1,2,7),true,(41183/250000)⟩⟩, .regular ⟨.polynomial 28,[125, 1],⟨areaIndex (2,3,5),true,(174693/250000)⟩⟩,
   .regular ⟨.polynomial 30,[160, 10, 5],⟨areaIndex (0,3,5),true,(69933/200000)⟩⟩, .regular ⟨.polynomial 31,[157, 14, 8],⟨areaIndex (0,4,7),true,(312937/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 15, 4],⟨areaIndex (0,5,7),true,(318317/1000000)⟩⟩, .regular ⟨.polynomial 33,[4, 150, 141],⟨areaIndex (1,2,3),true,(87683/250000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 148, 138],⟨areaIndex (1,2,4),true,(336979/1000000)⟩⟩, .regular ⟨.polynomial 35,[149, 21, 12],⟨areaIndex (1,4,7),true,(336541/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[144, 9, 132],⟨areaIndex (2,3,8),true,(78549/250000)⟩⟩, .regular ⟨.polynomial 37,[139, 16, 126],⟨areaIndex (2,5,9),true,(310621/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[134, 133, 19],⟨areaIndex (3,8,9),true,(57463/200000)⟩⟩, .regular ⟨.polynomial 39,[5, 13, 26, 147, 80],⟨areaIndex (1,2,7),true,(166197/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(166197/1000000)⟩, ⟨areaIndex (3,8,9),true,(57463/200000)⟩, ⟨areaIndex (2,5,9),true,(310621/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(78549/250000)⟩, ⟨areaIndex (1,4,7),true,(336541/1000000)⟩, ⟨areaIndex (1,2,4),true,(336979/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(87683/250000)⟩, ⟨areaIndex (0,5,7),true,(318317/1000000)⟩, ⟨areaIndex (0,4,7),true,(312937/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(69933/200000)⟩, ⟨areaIndex (2,3,5),true,(174693/250000)⟩, ⟨areaIndex (1,2,7),true,(41183/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 4,[158, 148, 157, 10, 120],⟨areaIndex (3,5,7),true,(34971/200000)⟩⟩, .regular ⟨.polynomial 40,[178, 11, 10, 28, 117],⟨areaIndex (0,2,5),true,(23097/125000)⟩⟩,
   .regular ⟨.polynomial 41,[29, 17, 160, 144, 83],⟨areaIndex (1,5,8),true,(56589/500000)⟩⟩, .regular ⟨.polynomial 6,[9, 23, 13, 64, 30, 173, 119],⟨areaIndex (0,2,8),true,(72649/500000)⟩⟩,
   .regular ⟨.polynomial 42,[183, 148, 174, 9, 65, 154, 130],⟨areaIndex (1,3,8),true,(54167/500000)⟩⟩, .regular ⟨.polynomial 43,[175, 7, 6, 3, 35, 147, 86],⟨areaIndex (0,8,9),true,(61357/500000)⟩⟩,
   .regular ⟨.polynomial 46,[165, 8, 92, 33, 34, 151, 87],⟨areaIndex (1,4,9),true,(54407/125000)⟩⟩, .regular ⟨.polynomial 44,[2, 9, 8, 34, 35, 149, 88],⟨areaIndex (1,8,9),true,(179699/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[187, 39, 178, 1, 69, 94, 130],⟨areaIndex (1,3,8),true,(110647/1000000)⟩⟩, .regular ⟨.polynomial 48,[168, 138, 95, 6, 37, 141, 124],⟨areaIndex (3,5,8),true,(70123/500000)⟩⟩,
   .regular ⟨.polynomial 12,[16, 141, 169, 149, 15, 145, 90],⟨areaIndex (1,7,9),true,(167033/1000000)⟩⟩, .regular ⟨.polynomial 13,[149, 150, 156, 146, 21, 142, 91],⟨areaIndex (5,7,9),true,(34529/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(34529/250000)⟩, ⟨areaIndex (1,7,9),true,(167033/1000000)⟩, ⟨areaIndex (3,5,8),true,(70123/500000)⟩,
   ⟨areaIndex (1,3,8),true,(110647/1000000)⟩, ⟨areaIndex (1,8,9),true,(179699/1000000)⟩, ⟨areaIndex (1,4,9),true,(54407/125000)⟩,
   ⟨areaIndex (0,8,9),true,(61357/500000)⟩, ⟨areaIndex (1,3,8),true,(54167/500000)⟩, ⟨areaIndex (0,2,8),true,(72649/500000)⟩,
   ⟨areaIndex (1,5,8),true,(56589/500000)⟩, ⟨areaIndex (0,2,5),true,(23097/125000)⟩, ⟨areaIndex (3,5,7),true,(34971/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 14,[162, 141, 150, 31, 157, 13, 93],⟨areaIndex (4,8,9),true,(143677/1000000)⟩⟩, .regular ⟨.polynomial 17,[13, 170, 161],⟨areaIndex (1,2,3),true,(352197/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[171, 3, 149],⟨areaIndex (1,3,9),true,(353033/1000000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (1,2,5),true,(352197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[141, 34, 182, 186, 32, 173, 20],⟨areaIndex (1,7,8),true,(63109/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[141, 7, 37, 187, 197, 3, 1],⟨areaIndex (1,2,8),true,(15557/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,4,7, true⟩,[139, 147, 12, 38, 26, 78, 149],⟨areaIndex (4,7,8),true,(120059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[139, 167, 176, 19, 80, 15, 189],⟨areaIndex (0,7,8),true,(101083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[139, 164, 174, 2, 9, 159, 151],⟨areaIndex (7,8,9),true,(101873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[84, 2, 4, 175, 198, 189, 28],⟨areaIndex (0,5,8),true,(1207/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[93, 34, 5, 19, 182, 24, 161],⟨areaIndex (2,8,9),true,(63071/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[137, 152, 15, 20, 182, 161, 109],⟨areaIndex (3,4,8),true,(170879/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(170879/1000000)⟩, ⟨areaIndex (2,8,9),true,(63071/500000)⟩, ⟨areaIndex (0,5,8),true,(1207/10000)⟩,
   ⟨areaIndex (7,8,9),true,(101873/1000000)⟩, ⟨areaIndex (0,7,8),true,(101083/1000000)⟩, ⟨areaIndex (4,7,8),true,(120059/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(15557/100000)⟩, ⟨areaIndex (1,7,8),true,(63109/500000)⟩, ⟨areaIndex (1,2,5),true,(352197/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(353033/1000000)⟩, ⟨areaIndex (1,2,3),true,(352197/1000000)⟩, ⟨areaIndex (4,8,9),true,(143677/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[138, 153, 16, 21, 28, 84, 155],⟨areaIndex (4,7,8),true,(122077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[106, 24, 39, 173, 205, 204, 202],⟨areaIndex (0,1,7),true,(122361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[107, 16, 168, 29, 12, 10],⟨areaIndex (1,2,8),true,(79059/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[108, 17, 169, 30, 11, 185],⟨areaIndex (1,5,8),true,(116601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[138, 159, 163, 132, 38, 173, 30],⟨areaIndex (2,5,7),true,(341491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[139, 160, 164, 133, 32, 173, 6],⟨areaIndex (2,7,8),true,(129181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[140, 161, 165, 134, 20, 162, 159],⟨areaIndex (5,7,8),true,(99331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[115, 19, 166, 30, 17, 15, 191],⟨areaIndex (1,2,7),true,(10569/62500)⟩⟩,
   .regular ⟨.polynomial 28,[168, 1],⟨areaIndex (2,3,5),true,(699181/1000000)⟩⟩, .regular ⟨.polynomial 32,[11, 13, 2],⟨areaIndex (0,5,7),true,(160557/500000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 191, 182],⟨areaIndex (1,2,3),true,(11097/31250)⟩⟩, .regular ⟨.polynomial 34,[8, 189, 179],⟨areaIndex (1,2,4),true,(172059/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(172059/500000)⟩, ⟨areaIndex (1,2,3),true,(11097/31250)⟩, ⟨areaIndex (0,5,7),true,(160557/500000)⟩,
   ⟨areaIndex (2,3,5),true,(699181/1000000)⟩, ⟨areaIndex (1,2,7),true,(10569/62500)⟩, ⟨areaIndex (5,7,8),true,(99331/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(129181/1000000)⟩, ⟨areaIndex (2,5,7),true,(341491/1000000)⟩, ⟨areaIndex (1,5,8),true,(116601/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(79059/500000)⟩, ⟨areaIndex (0,1,7),true,(122361/1000000)⟩, ⟨areaIndex (4,7,8),true,(122077/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[190, 19, 11],⟨areaIndex (1,4,7),true,(68259/200000)⟩⟩, .regular ⟨.polynomial 36,[185, 7, 173],⟨areaIndex (2,3,8),true,(315181/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[180, 15, 167],⟨areaIndex (2,5,9),true,(156071/500000)⟩⟩, .regular ⟨.polynomial 38,[175, 174, 18],⟨areaIndex (3,8,9),true,(287873/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 11, 24, 188, 121],⟨areaIndex (1,2,7),true,(169811/1000000)⟩⟩, .regular ⟨.polynomial 49,[6, 183, 25, 3, 122],⟨areaIndex (1,2,8),true,(79399/500000)⟩⟩,
   .regular ⟨.polynomial 4,[200, 190, 199, 9, 162],⟨areaIndex (3,5,7),true,(174909/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 21, 10, 104, 27, 213, 159],⟨areaIndex (0,2,8),true,(1477/10000)⟩⟩,
   .regular ⟨.polynomial 46,[203, 5, 130, 28, 29, 189, 125],⟨areaIndex (1,4,9),true,(442979/1000000)⟩⟩, .regular ⟨.polynomial 44,[36, 6, 5, 29, 30, 187, 126],⟨areaIndex (1,8,9),true,(186061/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[225, 33, 216, 1, 107, 132, 168],⟨areaIndex (1,3,8),true,(111831/1000000)⟩⟩, .regular ⟨.polynomial 48,[206, 176, 133, 19, 32, 179, 162],⟨areaIndex (3,5,8),true,(70983/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(70983/500000)⟩, ⟨areaIndex (1,3,8),true,(111831/1000000)⟩, ⟨areaIndex (1,8,9),true,(186061/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(442979/1000000)⟩, ⟨areaIndex (0,2,8),true,(1477/10000)⟩, ⟨areaIndex (3,5,7),true,(174909/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(79399/500000)⟩, ⟨areaIndex (1,2,7),true,(169811/1000000)⟩, ⟨areaIndex (3,8,9),true,(287873/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(156071/500000)⟩, ⟨areaIndex (2,3,8),true,(315181/1000000)⟩, ⟨areaIndex (1,4,7),true,(68259/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 12,[13, 179, 207, 187, 12, 183, 128],⟨areaIndex (1,7,9),true,(168517/1000000)⟩⟩, .regular ⟨.polynomial 14,[199, 178, 187, 26, 194, 9, 130],⟨areaIndex (4,8,9),true,(28801/200000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 207, 198],⟨areaIndex (1,2,3),true,(355811/1000000)⟩⟩, .regular ⟨.polynomial 18,[208, 2, 186],⟨areaIndex (1,3,9),true,(354517/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (1,2,5),true,(355811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[178, 29, 219, 223, 27, 210, 16],⟨areaIndex (1,7,8),true,(31729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[174, 202, 211, 13, 115, 10, 224],⟨areaIndex (0,7,8),true,(20281/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[174, 199, 209, 13, 6, 194, 186],⟨areaIndex (7,8,9),true,(102051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[119, 31, 2, 210, 233, 224, 22],⟨areaIndex (0,5,8),true,(30261/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[128, 26, 3, 29, 217, 18, 196],⟨areaIndex (2,8,9),true,(126559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[172, 187, 12, 30, 217, 196, 144],⟨areaIndex (3,4,8),true,(171709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[173, 188, 13, 31, 22, 119, 190],⟨areaIndex (4,7,8),true,(122727/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(122727/1000000)⟩, ⟨areaIndex (3,4,8),true,(171709/1000000)⟩, ⟨areaIndex (2,8,9),true,(126559/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(30261/250000)⟩, ⟨areaIndex (7,8,9),true,(102051/1000000)⟩, ⟨areaIndex (0,7,8),true,(20281/200000)⟩,
   ⟨areaIndex (1,7,8),true,(31729/250000)⟩, ⟨areaIndex (1,2,5),true,(355811/1000000)⟩, ⟨areaIndex (1,3,9),true,(354517/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(355811/1000000)⟩, ⟨areaIndex (4,8,9),true,(28801/200000)⟩, ⟨areaIndex (1,7,9),true,(168517/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[141, 17, 31, 208, 240, 239, 237],⟨areaIndex (0,1,7),true,(61231/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[142, 18, 32, 209, 10, 8],⟨areaIndex (1,2,7),true,(10653/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[143, 14, 204, 24, 11, 9],⟨areaIndex (1,2,8),true,(160127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[144, 15, 205, 25, 10, 221],⟨areaIndex (1,5,8),true,(23567/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[174, 195, 199, 168, 31, 209, 25],⟨areaIndex (2,5,7),true,(170923/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[175, 196, 200, 169, 27, 209, 7],⟨areaIndex (2,7,8),true,(25879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[176, 197, 201, 170, 18, 198, 195],⟨areaIndex (5,7,8),true,(99561/1000000)⟩⟩, .regular ⟨.polynomial 28,[203, 0],⟨areaIndex (2,3,5),true,(699411/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 13, 1],⟨areaIndex (0,5,7),true,(32201/100000)⟩⟩, .regular ⟨.polynomial 33,[7, 226, 217],⟨areaIndex (1,2,3),true,(11139/31250)⟩⟩,
   .regular ⟨.polynomial 34,[7, 224, 214],⟨areaIndex (1,2,4),true,(346127/1000000)⟩⟩, .regular ⟨.polynomial 35,[225, 17, 11],⟨areaIndex (1,4,7),true,(342643/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(342643/1000000)⟩, ⟨areaIndex (1,2,4),true,(346127/1000000)⟩, ⟨areaIndex (1,2,3),true,(11139/31250)⟩,
   ⟨areaIndex (0,5,7),true,(32201/100000)⟩, ⟨areaIndex (2,3,5),true,(699411/1000000)⟩, ⟨areaIndex (5,7,8),true,(99561/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(25879/200000)⟩, ⟨areaIndex (2,5,7),true,(170923/500000)⟩, ⟨areaIndex (1,5,8),true,(23567/200000)⟩,
   ⟨areaIndex (1,2,8),true,(160127/1000000)⟩, ⟨areaIndex (1,2,7),true,(10653/62500)⟩, ⟨areaIndex (0,1,7),true,(61231/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 36,[220, 6, 208],⟨areaIndex (2,3,8),true,(63079/200000)⟩⟩, .regular ⟨.polynomial 37,[215, 15, 202],⟨areaIndex (2,5,9),true,(312559/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[210, 209, 18],⟨areaIndex (3,8,9),true,(288051/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 10, 22, 223, 156],⟨areaIndex (1,2,7),true,(170827/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 218, 23, 3, 157],⟨areaIndex (1,2,8),true,(40069/250000)⟩⟩, .regular ⟨.polynomial 4,[235, 225, 234, 9, 197],⟨areaIndex (3,5,7),true,(8747/50000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 21, 10, 139, 25, 248, 194],⟨areaIndex (0,2,8),true,(148351/1000000)⟩⟩, .regular ⟨.polynomial 46,[238, 5, 165, 26, 27, 224, 160],⟨areaIndex (1,4,9),true,(445001/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[33, 6, 5, 27, 28, 222, 161],⟨areaIndex (1,8,9),true,(187889/1000000)⟩⟩, .regular ⟨.polynomial 47,[260, 31, 251, 1, 142, 167, 203],⟨areaIndex (1,3,8),true,(28027/250000)⟩⟩,
   .regular ⟨.polynomial 48,[241, 211, 168, 18, 30, 214, 197],⟨areaIndex (3,5,8),true,(71283/500000)⟩⟩, .regular ⟨.polynomial 12,[13, 214, 242, 222, 12, 218, 163],⟨areaIndex (1,7,9),true,(3379/20000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(3379/20000)⟩, ⟨areaIndex (3,5,8),true,(71283/500000)⟩, ⟨areaIndex (1,3,8),true,(28027/250000)⟩,
   ⟨areaIndex (1,8,9),true,(187889/1000000)⟩, ⟨areaIndex (1,4,9),true,(445001/1000000)⟩, ⟨areaIndex (0,2,8),true,(148351/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(8747/50000)⟩, ⟨areaIndex (1,2,8),true,(40069/250000)⟩, ⟨areaIndex (1,2,7),true,(170827/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(288051/1000000)⟩, ⟨areaIndex (2,5,9),true,(312559/1000000)⟩, ⟨areaIndex (2,3,8),true,(63079/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 14,[234, 213, 222, 26, 229, 9, 165],⟨areaIndex (4,8,9),true,(72051/500000)⟩⟩, .regular ⟨.polynomial 17,[9, 242, 233],⟨areaIndex (1,2,3),true,(356827/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[243, 2, 221],⟨areaIndex (1,3,9),true,(7099/20000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (1,2,5),true,(356827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[213, 29, 254, 258, 27, 245, 16],⟨areaIndex (1,7,8),true,(63559/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[209, 237, 246, 13, 150, 10, 259],⟨areaIndex (0,7,8),true,(25373/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[209, 234, 244, 13, 6, 229, 221],⟨areaIndex (7,8,9),true,(102103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[154, 31, 2, 245, 268, 259, 22],⟨areaIndex (0,5,8),true,(60577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[163, 25, 3, 28, 252, 18, 231],⟨areaIndex (2,8,9),true,(31669/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[207, 222, 12, 29, 252, 231, 179],⟨areaIndex (3,4,8),true,(21501/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[208, 223, 13, 30, 22, 154, 225],⟨areaIndex (4,7,8),true,(3841/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[176, 17, 30, 243, 275, 274, 272],⟨areaIndex (0,1,7),true,(30623/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(30623/250000)⟩, ⟨areaIndex (4,7,8),true,(3841/31250)⟩, ⟨areaIndex (3,4,8),true,(21501/125000)⟩,
   ⟨areaIndex (2,8,9),true,(31669/250000)⟩, ⟨areaIndex (0,5,8),true,(60577/500000)⟩, ⟨areaIndex (7,8,9),true,(102103/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(25373/250000)⟩, ⟨areaIndex (1,7,8),true,(63559/500000)⟩, ⟨areaIndex (1,2,5),true,(356827/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(7099/20000)⟩, ⟨areaIndex (1,2,3),true,(356827/1000000)⟩, ⟨areaIndex (4,8,9),true,(72051/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[177, 18, 31, 244, 10, 8],⟨areaIndex (1,2,7),true,(85537/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[178, 14, 239, 24, 11, 9],⟨areaIndex (1,2,8),true,(40167/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[179, 15, 240, 25, 10, 256],⟨areaIndex (1,5,8),true,(11823/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[209, 230, 234, 203, 31, 244, 25],⟨areaIndex (2,5,7),true,(341959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[210, 231, 235, 204, 27, 244, 7],⟨areaIndex (2,7,8),true,(129447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[211, 232, 236, 205, 18, 233, 230],⟨areaIndex (5,7,8),true,(49821/500000)⟩⟩,
   .regular ⟨.polynomial 28,[238, 0],⟨areaIndex (2,3,5),true,(174873/250000)⟩⟩, .regular ⟨.polynomial 32,[11, 13, 1],⟨areaIndex (0,5,7),true,(20143/62500)⟩⟩,
   .regular ⟨.polynomial 33,[7, 261, 252],⟨areaIndex (1,2,3),true,(178537/500000)⟩⟩, .regular ⟨.polynomial 34,[7, 259, 249],⟨areaIndex (1,2,4),true,(86667/250000)⟩⟩,
   .regular ⟨.polynomial 35,[260, 17, 11],⟨areaIndex (1,4,7),true,(34303/100000)⟩⟩, .regular ⟨.polynomial 36,[255, 6, 243],⟨areaIndex (2,3,8),true,(315447/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(315447/1000000)⟩, ⟨areaIndex (1,4,7),true,(34303/100000)⟩, ⟨areaIndex (1,2,4),true,(86667/250000)⟩,
   ⟨areaIndex (1,2,3),true,(178537/500000)⟩, ⟨areaIndex (0,5,7),true,(20143/62500)⟩, ⟨areaIndex (2,3,5),true,(174873/250000)⟩,
   ⟨areaIndex (5,7,8),true,(49821/500000)⟩, ⟨areaIndex (2,7,8),true,(129447/1000000)⟩, ⟨areaIndex (2,5,7),true,(341959/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(11823/100000)⟩, ⟨areaIndex (1,2,8),true,(40167/250000)⟩, ⟨areaIndex (1,2,7),true,(85537/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 37,[250, 15, 237],⟨areaIndex (2,5,9),true,(78169/250000)⟩⟩, .regular ⟨.polynomial 38,[245, 244, 18],⟨areaIndex (3,8,9),true,(288103/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 10, 22, 258, 191],⟨areaIndex (1,2,7),true,(42803/250000)⟩⟩, .regular ⟨.polynomial 49,[6, 253, 23, 3, 192],⟨areaIndex (1,2,8),true,(80357/500000)⟩⟩,
   .regular ⟨.polynomial 4,[270, 260, 269, 9, 232],⟨areaIndex (3,5,7),true,(174951/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 21, 10, 174, 25, 283, 229],⟨areaIndex (0,2,8),true,(148571/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[273, 5, 200, 26, 27, 259, 195],⟨areaIndex (1,4,9),true,(17823/40000)⟩⟩, .regular ⟨.polynomial 44,[33, 6, 5, 27, 28, 257, 196],⟨areaIndex (1,8,9),true,(94193/500000)⟩⟩,
   .regular ⟨.polynomial 47,[295, 31, 286, 1, 177, 202, 238],⟨areaIndex (1,3,8),true,(28047/250000)⟩⟩, .regular ⟨.polynomial 48,[276, 246, 203, 18, 30, 249, 232],⟨areaIndex (3,5,8),true,(71377/500000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 249, 277, 257, 12, 253, 198],⟨areaIndex (1,7,9),true,(1691/10000)⟩⟩, .regular ⟨.polynomial 14,[269, 248, 257, 26, 264, 9, 200],⟨areaIndex (4,8,9),true,(14413/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(14413/100000)⟩, ⟨areaIndex (1,7,9),true,(1691/10000)⟩, ⟨areaIndex (3,5,8),true,(71377/500000)⟩,
   ⟨areaIndex (1,3,8),true,(28047/250000)⟩, ⟨areaIndex (1,8,9),true,(94193/500000)⟩, ⟨areaIndex (1,4,9),true,(17823/40000)⟩,
   ⟨areaIndex (0,2,8),true,(148571/1000000)⟩, ⟨areaIndex (3,5,7),true,(174951/1000000)⟩, ⟨areaIndex (1,2,8),true,(80357/500000)⟩,
   ⟨areaIndex (1,2,7),true,(42803/250000)⟩, ⟨areaIndex (3,8,9),true,(288103/1000000)⟩, ⟨areaIndex (2,5,9),true,(78169/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 17,[9, 277, 268],⟨areaIndex (1,2,3),true,(89303/250000)⟩⟩, .regular ⟨.polynomial 18,[278, 2, 256],⟨areaIndex (1,3,9),true,(3551/10000)⟩⟩,
   .regular ⟨.polynomial 25,[1],⟨areaIndex (1,2,5),true,(89303/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[248, 29, 289, 293, 27, 280, 16],⟨areaIndex (1,7,8),true,(63589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[244, 272, 281, 13, 185, 10, 294],⟨areaIndex (0,7,8),true,(101521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[244, 269, 279, 13, 6, 264, 256],⟨areaIndex (7,8,9),true,(102121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[189, 31, 2, 280, 303, 294, 22],⟨areaIndex (0,5,8),true,(30297/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[198, 25, 3, 28, 287, 18, 266],⟨areaIndex (2,8,9),true,(12671/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[242, 257, 12, 29, 287, 266, 214],⟨areaIndex (3,4,8),true,(21513/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[243, 258, 13, 30, 22, 189, 260],⟨areaIndex (4,7,8),true,(30741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[211, 17, 30, 278, 310, 309, 307],⟨areaIndex (0,1,7),true,(61251/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[212, 18, 31, 279, 10, 8],⟨areaIndex (1,2,7),true,(171303/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(171303/1000000)⟩, ⟨areaIndex (0,1,7),true,(61251/500000)⟩, ⟨areaIndex (4,7,8),true,(30741/250000)⟩,
   ⟨areaIndex (3,4,8),true,(21513/125000)⟩, ⟨areaIndex (2,8,9),true,(12671/100000)⟩, ⟨areaIndex (0,5,8),true,(30297/250000)⟩,
   ⟨areaIndex (7,8,9),true,(102121/1000000)⟩, ⟨areaIndex (0,7,8),true,(101521/1000000)⟩, ⟨areaIndex (1,7,8),true,(63589/500000)⟩,
   ⟨areaIndex (1,2,5),true,(89303/250000)⟩, ⟨areaIndex (1,3,9),true,(3551/10000)⟩, ⟨areaIndex (1,2,3),true,(89303/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[213, 14, 274, 24, 11, 9],⟨areaIndex (1,2,8),true,(80431/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[214, 15, 275, 25, 10, 291],⟨areaIndex (1,5,8),true,(23673/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[244, 265, 269, 238, 31, 279, 25],⟨areaIndex (2,5,7),true,(341993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[245, 266, 270, 239, 27, 279, 7],⟨areaIndex (2,7,8),true,(6473/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[246, 267, 271, 240, 18, 268, 265],⟨areaIndex (5,7,8),true,(99667/1000000)⟩⟩, .regular ⟨.polynomial 28,[273, 0],⟨areaIndex (2,3,5),true,(699517/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 13, 1],⟨areaIndex (0,5,7),true,(40297/125000)⟩⟩, .regular ⟨.polynomial 33,[7, 296, 287],⟨areaIndex (1,2,3),true,(357303/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 294, 284],⟨areaIndex (1,2,4),true,(173431/500000)⟩⟩, .regular ⟨.polynomial 35,[295, 17, 11],⟨areaIndex (1,4,7),true,(171571/500000)⟩⟩,
   .regular ⟨.polynomial 36,[290, 6, 278],⟨areaIndex (2,3,8),true,(15773/50000)⟩⟩, .regular ⟨.polynomial 37,[285, 15, 272],⟨areaIndex (2,5,9),true,(31271/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(31271/100000)⟩, ⟨areaIndex (2,3,8),true,(15773/50000)⟩, ⟨areaIndex (1,4,7),true,(171571/500000)⟩,
   ⟨areaIndex (1,2,4),true,(173431/500000)⟩, ⟨areaIndex (1,2,3),true,(357303/1000000)⟩, ⟨areaIndex (0,5,7),true,(40297/125000)⟩,
   ⟨areaIndex (2,3,5),true,(699517/1000000)⟩, ⟨areaIndex (5,7,8),true,(99667/1000000)⟩, ⟨areaIndex (2,7,8),true,(6473/50000)⟩,
   ⟨areaIndex (2,5,7),true,(341993/1000000)⟩, ⟨areaIndex (1,5,8),true,(23673/200000)⟩, ⟨areaIndex (1,2,8),true,(80431/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 38,[280, 279, 18],⟨areaIndex (3,8,9),true,(288121/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 10, 22, 293, 226],⟨areaIndex (1,2,7),true,(171351/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 288, 23, 3, 227],⟨areaIndex (1,2,8),true,(40219/250000)⟩⟩, .regular ⟨.polynomial 4,[305, 295, 304, 9, 267],⟨areaIndex (3,5,7),true,(87477/500000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 21, 10, 209, 25, 318, 264],⟨areaIndex (0,2,8),true,(2973/20000)⟩⟩, .regular ⟨.polynomial 46,[308, 5, 235, 26, 27, 294, 230],⟨areaIndex (1,4,9),true,(445781/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[33, 6, 5, 27, 28, 292, 231],⟨areaIndex (1,8,9),true,(188563/1000000)⟩⟩, .regular ⟨.polynomial 47,[330, 31, 321, 1, 212, 237, 273],⟨areaIndex (1,3,8),true,(22443/200000)⟩⟩,
   .regular ⟨.polynomial 48,[311, 281, 238, 18, 30, 284, 267],⟨areaIndex (3,5,8),true,(71409/500000)⟩⟩, .regular ⟨.polynomial 12,[13, 284, 312, 292, 12, 288, 233],⟨areaIndex (1,7,9),true,(33831/200000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 311, 302],⟨areaIndex (1,2,3),true,(357351/1000000)⟩⟩, .regular ⟨.polynomial 18,[312, 1, 290],⟨areaIndex (1,3,9),true,(71031/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(71031/200000)⟩, ⟨areaIndex (1,2,3),true,(357351/1000000)⟩, ⟨areaIndex (1,7,9),true,(33831/200000)⟩,
   ⟨areaIndex (3,5,8),true,(71409/500000)⟩, ⟨areaIndex (1,3,8),true,(22443/200000)⟩, ⟨areaIndex (1,8,9),true,(188563/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(445781/1000000)⟩, ⟨areaIndex (0,2,8),true,(2973/20000)⟩, ⟨areaIndex (3,5,7),true,(87477/500000)⟩,
   ⟨areaIndex (1,2,8),true,(40219/250000)⟩, ⟨areaIndex (1,2,7),true,(171351/1000000)⟩, ⟨areaIndex (3,8,9),true,(288121/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 25,[1],⟨areaIndex (1,2,5),true,(357351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[282, 28, 323, 327, 26, 314, 15],⟨areaIndex (1,7,8),true,(31799/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[278, 306, 315, 12, 219, 9, 328],⟨areaIndex (0,7,8),true,(25383/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[278, 303, 313, 12, 5, 298, 290],⟨areaIndex (7,8,9),true,(6383/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[223, 30, 2, 314, 337, 328, 21],⟨areaIndex (0,5,8),true,(121199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[232, 24, 3, 27, 321, 17, 300],⟨areaIndex (2,8,9),true,(396/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[276, 291, 11, 28, 321, 300, 248],⟨areaIndex (3,4,8),true,(172137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[277, 292, 12, 29, 21, 223, 294],⟨areaIndex (4,7,8),true,(6149/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[245, 16, 29, 312, 344, 343, 341],⟨areaIndex (0,1,7),true,(24501/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[246, 17, 30, 313, 10, 8],⟨areaIndex (1,2,7),true,(171383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[247, 13, 308, 23, 11, 9],⟨areaIndex (1,2,8),true,(16093/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[248, 14, 309, 24, 10, 325],⟨areaIndex (1,5,8),true,(29603/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(29603/250000)⟩, ⟨areaIndex (1,2,8),true,(16093/100000)⟩, ⟨areaIndex (1,2,7),true,(171383/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(24501/200000)⟩, ⟨areaIndex (4,7,8),true,(6149/50000)⟩, ⟨areaIndex (3,4,8),true,(172137/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(396/3125)⟩, ⟨areaIndex (0,5,8),true,(121199/1000000)⟩, ⟨areaIndex (7,8,9),true,(6383/62500)⟩,
   ⟨areaIndex (0,7,8),true,(25383/250000)⟩, ⟨areaIndex (1,7,8),true,(31799/250000)⟩, ⟨areaIndex (1,2,5),true,(357351/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[278, 299, 303, 272, 30, 313, 24],⟨areaIndex (2,5,7),true,(342003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[279, 300, 304, 273, 26, 313, 7],⟨areaIndex (2,7,8),true,(16183/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[280, 301, 305, 274, 17, 302, 299],⟨areaIndex (5,7,8),true,(3987/40000)⟩⟩, .regular ⟨.polynomial 28,[307, 0],⟨areaIndex (2,3,5),true,(27981/40000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 13, 1],⟨areaIndex (0,5,7),true,(161203/500000)⟩⟩, .regular ⟨.polynomial 33,[7, 330, 321],⟨areaIndex (1,2,3),true,(357383/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7, 328, 318],⟨areaIndex (1,2,4),true,(34693/100000)⟩⟩, .regular ⟨.polynomial 35,[329, 17, 11],⟨areaIndex (1,4,7),true,(42897/125000)⟩⟩,
   .regular ⟨.polynomial 36,[324, 6, 312],⟨areaIndex (2,3,8),true,(39433/125000)⟩⟩, .regular ⟨.polynomial 37,[319, 15, 306],⟨areaIndex (2,5,9),true,(3909/12500)⟩⟩,
   .regular ⟨.polynomial 38,[314, 313, 18],⟨areaIndex (3,8,9),true,(4502/15625)⟩⟩, .regular ⟨.polynomial 39,[5, 10, 22, 327, 260],⟨areaIndex (1,2,7),true,(171399/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(171399/1000000)⟩, ⟨areaIndex (3,8,9),true,(4502/15625)⟩, ⟨areaIndex (2,5,9),true,(3909/12500)⟩,
   ⟨areaIndex (2,3,8),true,(39433/125000)⟩, ⟨areaIndex (1,4,7),true,(42897/125000)⟩, ⟨areaIndex (1,2,4),true,(34693/100000)⟩,
   ⟨areaIndex (1,2,3),true,(357383/1000000)⟩, ⟨areaIndex (0,5,7),true,(161203/500000)⟩, ⟨areaIndex (2,3,5),true,(27981/40000)⟩,
   ⟨areaIndex (5,7,8),true,(3987/40000)⟩, ⟨areaIndex (2,7,8),true,(16183/125000)⟩, ⟨areaIndex (2,5,7),true,(342003/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 4,[338, 328, 337, 8, 300],⟨areaIndex (3,5,7),true,(43739/250000)⟩⟩, .regular ⟨.polynomial 6,[7, 20, 9, 242, 24, 351, 297],⟨areaIndex (0,2,8),true,(148677/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[30, 4, 3, 25, 26, 324, 263],⟨areaIndex (1,8,9),true,(94313/500000)⟩⟩, .regular ⟨.polynomial 48,[342, 312, 269, 15, 27, 315, 298],⟨areaIndex (3,5,8),true,(142841/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 315, 343, 323, 9, 319, 264],⟨areaIndex (1,7,9),true,(84587/500000)⟩⟩, .regular ⟨.polynomial 17,[5, 342, 333],⟨areaIndex (1,2,3),true,(357399/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[343, 1, 321],⟨areaIndex (1,3,9),true,(177587/500000)⟩⟩, .regular ⟨.polynomial 25,[1],⟨areaIndex (1,2,5),true,(357399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[313, 25, 354, 358, 23, 345, 12],⟨areaIndex (1,7,8),true,(63601/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[309, 337, 346, 9, 250, 7, 359],⟨areaIndex (0,7,8),true,(3173/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[253, 26, 1, 344, 367, 358, 17],⟨areaIndex (0,5,8),true,(121203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,2,9, false⟩,[262, 20, 2, 23, 351, 13, 330],⟨areaIndex (2,8,9),true,(126723/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(126723/1000000)⟩, ⟨areaIndex (0,5,8),true,(121203/1000000)⟩, ⟨areaIndex (0,7,8),true,(3173/31250)⟩,
   ⟨areaIndex (1,7,8),true,(63601/500000)⟩, ⟨areaIndex (1,2,5),true,(357399/1000000)⟩, ⟨areaIndex (1,3,9),true,(177587/500000)⟩,
   ⟨areaIndex (1,2,3),true,(357399/1000000)⟩, ⟨areaIndex (1,7,9),true,(84587/500000)⟩, ⟨areaIndex (3,5,8),true,(142841/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(94313/500000)⟩, ⟨areaIndex (0,2,8),true,(148677/1000000)⟩, ⟨areaIndex (3,5,7),true,(43739/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[306, 321, 9, 24, 351, 330, 278],⟨areaIndex (3,4,8),true,(43037/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,4,7, true⟩,[307, 322, 10, 25, 17, 253, 324],⟨areaIndex (4,7,8),true,(61493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[275, 13, 25, 342, 374, 373, 371],⟨areaIndex (0,1,7),true,(61253/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[276, 14, 26, 343, 9, 7],⟨areaIndex (1,2,7),true,(17141/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[277, 12, 338, 19, 10, 8],⟨areaIndex (1,2,8),true,(160953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[278, 13, 339, 20, 9, 355],⟨areaIndex (1,5,8),true,(29607/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[308, 329, 333, 302, 26, 343, 20],⟨areaIndex (2,5,7),true,(171003/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[309, 330, 334, 303, 22, 343, 7],⟨areaIndex (2,7,8),true,(25893/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[310, 331, 335, 304, 16, 332, 329],⟨areaIndex (5,7,8),true,(49839/500000)⟩⟩, .regular ⟨.polynomial 28,[337, 0],⟨areaIndex (2,3,5),true,(87441/125000)⟩⟩,
   .regular ⟨.polynomial 32,[11, 12, 1],⟨areaIndex (0,5,7),true,(322417/1000000)⟩⟩, .regular ⟨.polynomial 33,[7, 360, 351],⟨areaIndex (1,2,3),true,(35741/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(35741/100000)⟩, ⟨areaIndex (0,5,7),true,(322417/1000000)⟩, ⟨areaIndex (2,3,5),true,(87441/125000)⟩,
   ⟨areaIndex (5,7,8),true,(49839/500000)⟩, ⟨areaIndex (2,7,8),true,(25893/200000)⟩, ⟨areaIndex (2,5,7),true,(171003/500000)⟩,
   ⟨areaIndex (1,5,8),true,(29607/250000)⟩, ⟨areaIndex (1,2,8),true,(160953/1000000)⟩, ⟨areaIndex (1,2,7),true,(17141/100000)⟩,
   ⟨areaIndex (0,1,7),true,(61253/500000)⟩, ⟨areaIndex (4,7,8),true,(61493/500000)⟩, ⟨areaIndex (3,4,8),true,(43037/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 34,[7, 358, 348],⟨areaIndex (1,2,4),true,(346953/1000000)⟩⟩, .regular ⟨.polynomial 35,[359, 16, 11],⟨areaIndex (1,4,7),true,(85797/250000)⟩⟩,
   .regular ⟨.polynomial 36,[354, 6, 342],⟨areaIndex (2,3,8),true,(63093/200000)⟩⟩, .regular ⟨.polynomial 37,[349, 15, 336],⟨areaIndex (2,5,9),true,(312723/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[4, 9, 20, 356, 289],⟨areaIndex (1,2,7),true,(21427/125000)⟩⟩, .regular ⟨.polynomial 49,[5, 351, 21, 2, 290],⟨areaIndex (1,2,8),true,(80477/500000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 19, 8, 271, 22, 380, 326],⟨areaIndex (0,2,8),true,(148687/1000000)⟩⟩, .regular ⟨.polynomial 48,[370, 340, 297, 13, 24, 343, 326],⟨areaIndex (3,5,8),true,(2232/15625)⟩⟩,
   .regular ⟨.polynomial 12,[8, 343, 371, 351, 7, 347, 292],⟨areaIndex (1,7,9),true,(169181/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 370, 361],⟨areaIndex (1,2,3),true,(44677/125000)⟩⟩,
   .regular ⟨.polynomial 25,[0],⟨areaIndex (1,2,5),true,(44677/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[340, 22, 381, 385, 20, 372, 9],⟨areaIndex (1,7,8),true,(31801/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(31801/250000)⟩, ⟨areaIndex (1,2,5),true,(44677/125000)⟩, ⟨areaIndex (1,2,3),true,(44677/125000)⟩,
   ⟨areaIndex (1,7,9),true,(169181/1000000)⟩, ⟨areaIndex (3,5,8),true,(2232/15625)⟩, ⟨areaIndex (0,2,8),true,(148687/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(80477/500000)⟩, ⟨areaIndex (1,2,7),true,(21427/125000)⟩, ⟨areaIndex (2,5,9),true,(312723/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(63093/200000)⟩, ⟨areaIndex (1,4,7),true,(85797/250000)⟩, ⟨areaIndex (1,2,4),true,(346953/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[336, 364, 373, 7, 277, 5, 386],⟨areaIndex (0,7,8),true,(101537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,7,9, true⟩,[336, 361, 371, 7, 4, 356, 348],⟨areaIndex (7,8,9),true,(102131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[281, 24, 2, 372, 395, 386, 15],⟨areaIndex (0,5,8),true,(30301/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[300, 38, 20, 367, 5, 4],⟨areaIndex (1,2,7),true,(8571/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[301, 8, 362, 13, 6, 5],⟨areaIndex (1,2,8),true,(160961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,5, true⟩,[331, 352, 356, 325, 19, 366, 13],⟨areaIndex (2,5,7),true,(342007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,5,8, false⟩,[332, 353, 357, 326, 10, 354, 351],⟨areaIndex (5,7,8),true,(99679/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 6, 0],⟨areaIndex (0,5,7),true,(16121/50000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 381, 372],⟨areaIndex (1,2,3),true,(17871/50000)⟩⟩, .regular ⟨.polynomial 34,[4, 379, 369],⟨areaIndex (1,2,4),true,(346961/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[362, 361, 8],⟨areaIndex (3,8,9),true,(288131/1000000)⟩⟩, .regular ⟨.polynomial 39,[2, 5, 12, 375, 308],⟨areaIndex (1,2,7),true,(85711/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(85711/500000)⟩, ⟨areaIndex (3,8,9),true,(288131/1000000)⟩, ⟨areaIndex (1,2,4),true,(346961/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(17871/50000)⟩, ⟨areaIndex (0,5,7),true,(16121/50000)⟩, ⟨areaIndex (5,7,8),true,(99679/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(342007/1000000)⟩, ⟨areaIndex (1,2,8),true,(160961/1000000)⟩, ⟨areaIndex (1,2,7),true,(8571/50000)⟩,
   ⟨areaIndex (0,5,8),true,(30301/250000)⟩, ⟨areaIndex (7,8,9),true,(102131/1000000)⟩, ⟨areaIndex (0,7,8),true,(101537/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 12,[3, 359, 387, 367, 2, 363, 308],⟨areaIndex (1,7,9),true,(169183/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 386, 377],⟨areaIndex (1,2,3),true,(178711/500000)⟩⟩,
   .regular ⟨.polynomial 18,[387, 1, 365],⟨areaIndex (1,3,9),true,(355183/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(355183/1000000)⟩, ⟨areaIndex (1,2,3),true,(178711/500000)⟩, ⟨areaIndex (1,7,9),true,(169183/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(16121/50000)⟩, ⟨areaIndex (1,2,3),true,(178711/500000)⟩, ⟨areaIndex (1,3,9),true,(355183/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(169183/1000000)⟩, ⟨areaIndex (2,5,7),true,(342007/1000000)⟩, ⟨areaIndex (3,8,9),true,(288131/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmplStage1
