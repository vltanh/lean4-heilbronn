module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmmmmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(85713/125000)), ((21139/200000),(32829/62500)), ((57751/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(113659/200000)), ((434159/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((250631/1000000),(721891/1000000)), ((212863/1000000),(32693/50000)), ((143181/500000),(907/1000)), ((10213/20000),(907/1000)), ((71/100),(1)), ((119863/1000000),(288161/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(18611346133/25000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (3,4,5),false,(57618055923/100000000000)⟩, ⟨areaIndex (2,3,9),false,(52934176113/125000000000)⟩, ⟨areaIndex (2,3,5),false,(119629157/125000000)⟩,
   ⟨areaIndex (2,3,4),false,(861167891/1000000000)⟩, ⟨areaIndex (1,5,9),false,(95521935379/100000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(113659/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(111789466501/250000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (0,2,4),false,(422013039817/500000000000)⟩,
   ⟨areaIndex (0,2,3),false,(55049591487/62500000000)⟩, ⟨areaIndex (0,1,2),false,(33251586933/62500000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(209059794031/500000000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(13268823337/31250000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (18611346133/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (57618055923/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (52934176113/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119629157/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (861167891/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95521935379/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (113659/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (111789466501/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (422013039817/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (55049591487/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (33251586933/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (209059794031/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (13268823337/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 7 1 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 7 1 3 4 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 7 2 3 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,4,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,4,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[(1,3,4),(0,1,3)]), ((-20164/15625),[(1,3,4)]), ((20164/15625),[(0,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-20164/15625),[(1,3,4)]), ((-20164/15625),[(1,4,9)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 1)
        (c := 2) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,4) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 4) (W 1) (W 2) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (1,2,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((1156/625),[(2,5,9)]), ((-1156/625),[(2,4,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,2,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (0,4,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (0,5,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (0,8,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,2,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,2,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,3,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,8,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,4,5) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,5,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (3,4,9) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,1,4,8,9⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 5 0 3 4 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 3 7 0 1 4 5

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 3 8 0 4 5 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 3 8 2 4 5 9

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 4 8 0 3 5 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 4 8 2 3 5 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,3,4,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,4,7,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,2,4,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def terms56 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation57 : Relation := .fan (3,4,5) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 1 7 0 3 4 5

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 1 7 2 3 4 9

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (1,7,8,9)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (3,4,5,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (2,5,8) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def terms67 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation68 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 2 5 1 3 4 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 5 8 2 3 4 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (1,5,7,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def terms72 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hbox hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   clause67_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   clause72_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 47, 29],⟨areaIndex (1,3,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 0,[13, 50, 30],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 1,[58, 50, 55, 54, 10],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 2,[55, 47, 53, 50, 2],⟨areaIndex (1,4,7),true,(25833/250000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 32, 56, 43, 10],⟨areaIndex (1,3,9),true,(6733/62500)⟩⟩, .regular ⟨.polynomial 4,[56, 33, 0, 36, 17],⟨areaIndex (3,5,9),true,(166073/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[47, 33, 46, 35, 9],⟨areaIndex (2,3,8),true,(2813/25000)⟩⟩, .regular ⟨.polynomial 6,[80, 38, 70, 59, 26],⟨areaIndex (1,4,5),true,(4431/40000)⟩⟩,
   .regular ⟨.polynomial 7,[60, 32, 54, 37, 10],⟨areaIndex (1,4,8),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 8,[72, 3, 69, 40, 9],⟨areaIndex (0,3,5),true,(125307/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[48, 4, 44, 41, 15],⟨areaIndex (4,5,9),true,(519/4000)⟩⟩, .regular ⟨.polynomial 10,[60, 35, 53, 40, 9],⟨areaIndex (3,8,9),true,(19871/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(19871/200000)⟩, ⟨areaIndex (4,5,9),true,(519/4000)⟩, ⟨areaIndex (0,3,5),true,(125307/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(130387/1000000)⟩, ⟨areaIndex (1,4,5),true,(4431/40000)⟩, ⟨areaIndex (2,3,8),true,(2813/25000)⟩,
   ⟨areaIndex (3,5,9),true,(166073/1000000)⟩, ⟨areaIndex (1,3,9),true,(6733/62500)⟩, ⟨areaIndex (1,4,7),true,(25833/250000)⟩,
   ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,4,8),false,(104461/200000)⟩, ⟨areaIndex (1,3,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[51, 1, 46, 40, 13],⟨areaIndex (2,4,9),true,(110437/1000000)⟩⟩, .regular ⟨.polynomial 12,[65, 74, 44, 84, 5, 79, 24],⟨areaIndex (0,4,7),true,(101791/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[66, 47, 42, 69, 9, 51, 22],⟨areaIndex (2,3,7),true,(56193/500000)⟩⟩, .regular ⟨.polynomial 14,[9, 52, 49, 45, 54, 41, 20],⟨areaIndex (4,7,9),true,(106511/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[28, 7, 45],⟨areaIndex (1,3,8),false,(335459/500000)⟩⟩, .regular ⟨.polynomial 16,[13, 60, 1],⟨areaIndex (1,4,9),true,(302843/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 54, 47],⟨areaIndex (2,3,4),true,(7463/25000)⟩⟩, .regular ⟨.polynomial 18,[48, 7, 43],⟨areaIndex (3,4,9),true,(57071/200000)⟩⟩,
   .regular ⟨.polynomial 19,[87],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩, .regular ⟨.polynomial 19,[95],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 20,[74],⟨areaIndex (0,1,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (4,5,9),false,(297391/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(297391/500000)⟩, ⟨areaIndex (0,1,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (3,4,9),true,(57071/200000)⟩, ⟨areaIndex (2,3,4),true,(7463/25000)⟩,
   ⟨areaIndex (1,4,9),true,(302843/1000000)⟩, ⟨areaIndex (1,3,8),false,(335459/500000)⟩, ⟨areaIndex (4,7,9),true,(106511/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(56193/500000)⟩, ⟨areaIndex (0,4,7),true,(101791/1000000)⟩, ⟨areaIndex (2,4,9),true,(110437/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[55],⟨areaIndex (3,5,9),false,(601137/1000000)⟩⟩, .support 23 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [55, 28] ⟨areaIndex (3,5,7),true,(121859/1000000)⟩,
   .regular ⟨.polynomial 24,[57],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(17537/25000)⟩⟩,
   .regular ⟨.polynomial 25,[66],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[50, 14, 95, 98, 92, 67, 60],⟨areaIndex (4,5,7),true,(66139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[50, 67, 16, 99, 94, 69, 10],⟨areaIndex (3,7,9),true,(134689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[51, 68, 17, 100, 88, 63, 55],⟨areaIndex (7,8,9),true,(56747/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, true⟩,[10, 61, 94, 97, 50, 49],⟨areaIndex (0,8,9),false,(150923/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[11, 62, 95, 98, 101, 72, 20],⟨areaIndex (2,8,9),true,(95249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[50, 57, 92, 95, 99, 61, 22],⟨areaIndex (3,7,8),true,(93671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[2, 3, 93, 94, 110, 89, 88],⟨areaIndex (1,2,7),true,(57961/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(57961/500000)⟩, ⟨areaIndex (3,7,8),true,(93671/1000000)⟩, ⟨areaIndex (2,8,9),true,(95249/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(150923/200000)⟩, ⟨areaIndex (7,8,9),true,(56747/500000)⟩, ⟨areaIndex (3,7,9),true,(134689/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(66139/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(17537/25000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (3,5,7),true,(121859/1000000)⟩, ⟨areaIndex (3,5,9),false,(601137/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[50, 73, 32, 0, 78, 2, 60],⟨areaIndex (7,8,9),true,(57797/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[49, 66, 28, 86, 32, 17],⟨areaIndex (3,8,9),true,(50113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[49, 12, 83, 88, 91, 77, 72],⟨areaIndex (2,7,9),true,(110469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[22, 4, 83, 89, 112, 106, 101],⟨areaIndex (0,4,7),true,(24111/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[23, 5, 84, 90, 92, 31],⟨areaIndex (1,4,7),true,(114273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[49, 25, 84, 0, 113, 104, 101],⟨areaIndex (0,5,7),true,(58383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[49, 65, 85, 87, 94, 73, 22],⟨areaIndex (3,4,7),true,(320023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[50, 66, 86, 88, 92, 70, 5],⟨areaIndex (3,7,8),true,(27953/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[51, 67, 87, 89, 35, 69, 68],⟨areaIndex (4,7,8),true,(96639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[16, 74, 81, 38, 113, 63, 62],⟨areaIndex (0,8,9),false,(742619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[17, 75, 82, 39, 99, 56, 54],⟨areaIndex (1,8,9),false,(742401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[20, 21, 82, 32, 122, 121, 119],⟨areaIndex (0,1,7),true,(116991/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(116991/1000000)⟩, ⟨areaIndex (1,8,9),false,(742401/1000000)⟩, ⟨areaIndex (0,8,9),false,(742619/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(96639/1000000)⟩, ⟨areaIndex (3,7,8),true,(27953/250000)⟩, ⟨areaIndex (3,4,7),true,(320023/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(58383/500000)⟩, ⟨areaIndex (1,4,7),true,(114273/1000000)⟩, ⟨areaIndex (0,4,7),true,(24111/200000)⟩,
   ⟨areaIndex (2,7,9),true,(110469/1000000)⟩, ⟨areaIndex (3,8,9),true,(50113/500000)⟩, ⟨areaIndex (7,8,9),true,(57797/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[51, 73, 75, 77, 114, 8, 6],⟨areaIndex (0,7,8),true,(101283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[52, 74, 76, 78, 88, 36, 83],⟨areaIndex (2,8,9),true,(31459/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[52, 74, 12, 79, 40, 113, 110],⟨areaIndex (0,5,8),true,(61127/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[53, 75, 13, 80, 63, 46],⟨areaIndex (1,3,8),false,(128037/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,4, true⟩,[54, 76, 14, 81, 104, 34],⟨areaIndex (1,4,8),true,(66791/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[55, 77, 15, 82, 38, 90, 14],⟨areaIndex (2,7,8),true,(48969/500000)⟩⟩,
   .support 26 ⟨areaIndex (1,3,4), areaIndex (0,1,3), areaIndex (0,3,4), (20164/15625)⟩ [106, 33] ⟨areaIndex (0,3,4),true,(153131/500000)⟩, .support 27 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [107, 57] ⟨areaIndex (1,4,9),true,(160391/500000)⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [90, 28] ⟨areaIndex (2,4,9),true,(86593/500000)⟩, .regular ⟨.polynomial 29,[101, 12],⟨areaIndex (1,3,4),true,(696489/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 124, 108],⟨areaIndex (0,1,3),true,(302991/1000000)⟩⟩, .regular ⟨.polynomial 31,[128, 19, 96],⟨areaIndex (0,2,4),true,(61311/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(61311/200000)⟩, ⟨areaIndex (0,1,3),true,(302991/1000000)⟩, ⟨areaIndex (1,3,4),true,(696489/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(86593/500000)⟩, ⟨areaIndex (1,4,9),true,(160391/500000)⟩, ⟨areaIndex (0,3,4),true,(153131/500000)⟩,
   ⟨areaIndex (2,7,8),true,(48969/500000)⟩, ⟨areaIndex (1,4,8),true,(66791/500000)⟩, ⟨areaIndex (1,3,8),false,(128037/200000)⟩,
   ⟨areaIndex (0,5,8),true,(61127/500000)⟩, ⟨areaIndex (2,8,9),true,(31459/250000)⟩, ⟨areaIndex (0,7,8),true,(101283/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 32,[126, 118, 29],⟨areaIndex (0,3,9),true,(320689/1000000)⟩⟩, .regular ⟨.polynomial 33,[21, 119, 45],⟨areaIndex (0,4,9),true,(160033/500000)⟩⟩,
   .regular ⟨.polynomial 34,[20, 120, 85],⟨areaIndex (0,5,9),true,(151383/500000)⟩⟩, .regular ⟨.polynomial 35,[14, 121, 26],⟨areaIndex (0,8,9),true,(309877/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 23, 101],⟨areaIndex (1,2,4),true,(64639/200000)⟩⟩, .regular ⟨.polynomial 37,[29, 109, 11],⟨areaIndex (1,2,8),true,(15343/50000)⟩⟩,
   .regular ⟨.polynomial 38,[116, 110, 22],⟨areaIndex (1,3,8),true,(74453/250000)⟩⟩, .regular ⟨.polynomial 39,[111, 110, 30],⟨areaIndex (1,8,9),true,(150797/500000)⟩⟩,
   .regular ⟨.polynomial 40,[105, 103, 38],⟨areaIndex (2,4,5),true,(159139/500000)⟩⟩, .regular ⟨.polynomial 41,[104, 30, 92],⟨areaIndex (2,5,9),true,(296469/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[99, 32, 94],⟨areaIndex (3,4,9),true,(143113/500000)⟩⟩, .regular ⟨.polynomial 43,[146, 134, 143, 11, 48],⟨areaIndex (0,2,5),true,(121433/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(121433/1000000)⟩, ⟨areaIndex (3,4,9),true,(143113/500000)⟩, ⟨areaIndex (2,5,9),true,(296469/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(159139/500000)⟩, ⟨areaIndex (1,8,9),true,(150797/500000)⟩, ⟨areaIndex (1,3,8),true,(74453/250000)⟩,
   ⟨areaIndex (1,2,8),true,(15343/50000)⟩, ⟨areaIndex (1,2,4),true,(64639/200000)⟩, ⟨areaIndex (0,8,9),true,(309877/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(151383/500000)⟩, ⟨areaIndex (0,4,9),true,(160033/500000)⟩, ⟨areaIndex (0,3,9),true,(320689/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[13, 135, 144, 17, 49],⟨areaIndex (0,3,5),true,(37033/200000)⟩⟩, .regular ⟨.polynomial 1,[8, 68, 126, 15, 81],⟨areaIndex (1,2,3),true,(348/3125)⟩⟩,
   .regular ⟨.polynomial 2,[16, 118, 124, 21, 22],⟨areaIndex (1,4,7),true,(15073/125000)⟩⟩, .regular ⟨.polynomial 3,[1, 4, 17, 114, 46],⟨areaIndex (1,3,9),true,(67023/500000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 5, 0, 105, 88],⟨areaIndex (3,8,9),true,(21851/200000)⟩⟩, .regular ⟨.polynomial 46,[117, 6, 116, 108, 48],⟨areaIndex (3,5,9),true,(100987/500000)⟩⟩,
   .regular ⟨.polynomial 6,[151, 109, 141, 20, 56],⟨areaIndex (1,4,5),true,(65369/500000)⟩⟩, .regular ⟨.polynomial 7,[21, 103, 23, 108, 81],⟨areaIndex (1,4,8),true,(426/3125)⟩⟩,
   .regular ⟨.polynomial 9,[11, 2, 10, 111, 53],⟨areaIndex (4,5,9),true,(203881/1000000)⟩⟩, .regular ⟨.polynomial 47,[26, 116, 38, 9, 147, 12, 54],⟨areaIndex (0,4,7),true,(134457/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 43, 11, 46, 6, 119, 90],⟨areaIndex (2,3,7),true,(68537/500000)⟩⟩, .regular ⟨.polynomial 48,[4, 149, 146, 133, 155, 40, 60],⟨areaIndex (3,5,7),true,(8263/50000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(8263/50000)⟩, ⟨areaIndex (2,3,7),true,(68537/500000)⟩, ⟨areaIndex (0,4,7),true,(134457/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(203881/1000000)⟩, ⟨areaIndex (1,4,8),true,(426/3125)⟩, ⟨areaIndex (1,4,5),true,(65369/500000)⟩,
   ⟨areaIndex (3,5,9),true,(100987/500000)⟩, ⟨areaIndex (3,8,9),true,(21851/200000)⟩, ⟨areaIndex (1,3,9),true,(67023/500000)⟩,
   ⟨areaIndex (1,4,7),true,(15073/125000)⟩, ⟨areaIndex (1,2,3),true,(348/3125)⟩, ⟨areaIndex (0,3,5),true,(37033/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 49,[147, 7, 21, 113, 22, 111, 60],⟨areaIndex (0,3,8),true,(28617/250000)⟩⟩, .regular ⟨.polynomial 50,[16, 8, 15, 114, 28, 112, 61],⟨areaIndex (2,3,8),true,(131899/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 123, 16, 43, 125, 56, 59],⟨areaIndex (4,7,9),true,(34941/200000)⟩⟩, .regular ⟨.polynomial 51,[14, 111, 24, 116, 26, 112, 62],⟨areaIndex (0,4,8),true,(125099/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[128, 112, 18, 117, 127, 113, 63],⟨areaIndex (2,4,8),true,(124939/1000000)⟩⟩, .regular ⟨.polynomial 53,[4, 1, 118],⟨areaIndex (0,3,4),true,(332567/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 148, 3],⟨areaIndex (0,4,9),true,(201081/500000)⟩⟩, .regular ⟨.polynomial 55,[55, 16, 128],⟨areaIndex (1,2,4),true,(164753/500000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 3, 121],⟨areaIndex (2,3,4),true,(174919/500000)⟩⟩, .regular ⟨.polynomial 18,[122, 16, 117],⟨areaIndex (3,4,9),true,(59051/200000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (0,1,3),false,(667433/1000000)⟩⟩, .regular ⟨.polynomial 19,[36],⟨areaIndex (0,3,4),false,(697009/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(697009/1000000)⟩, ⟨areaIndex (0,1,3),false,(667433/1000000)⟩, ⟨areaIndex (3,4,9),true,(59051/200000)⟩,
   ⟨areaIndex (2,3,4),true,(174919/500000)⟩, ⟨areaIndex (1,2,4),true,(164753/500000)⟩, ⟨areaIndex (0,4,9),true,(201081/500000)⟩,
   ⟨areaIndex (0,3,4),true,(332567/1000000)⟩, ⟨areaIndex (2,4,8),true,(124939/1000000)⟩, ⟨areaIndex (0,4,8),true,(125099/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(34941/200000)⟩, ⟨areaIndex (2,3,8),true,(131899/1000000)⟩, ⟨areaIndex (0,3,8),true,(28617/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 20,[38],⟨areaIndex (0,1,4),false,(303511/1000000)⟩⟩, .regular ⟨.polynomial 21,[16],⟨areaIndex (3,4,9),false,(21133/31250)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(292441/500000)⟩⟩, .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [33, 47] ⟨areaIndex (1,2,3),true,(114829/1000000)⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(325081/500000)⟩⟩, .regular ⟨.polynomial 25,[32],⟨areaIndex (2,3,4),false,(340861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[123, 19, 168, 171, 165, 33, 133],⟨areaIndex (4,5,7),true,(5457/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[123, 140, 21, 172, 42, 142, 9],⟨areaIndex (3,7,9),true,(140373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[124, 141, 22, 173, 40, 54, 128],⟨areaIndex (7,8,9),true,(122127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[59, 0, 163, 56, 180, 39, 158],⟨areaIndex (1,2,7),true,(59891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[120, 143, 31, 0, 38, 56, 130],⟨areaIndex (7,8,9),true,(61553/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[119, 136, 27, 40, 31, 13],⟨areaIndex (3,8,9),true,(56131/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(56131/500000)⟩, ⟨areaIndex (7,8,9),true,(61553/500000)⟩, ⟨areaIndex (1,2,7),true,(59891/500000)⟩,
   ⟨areaIndex (7,8,9),true,(122127/1000000)⟩, ⟨areaIndex (3,7,9),true,(140373/1000000)⟩, ⟨areaIndex (4,5,7),true,(5457/40000)⟩,
   ⟨areaIndex (2,3,4),false,(340861/500000)⟩, ⟨areaIndex (2,4,5),false,(325081/500000)⟩, ⟨areaIndex (1,2,3),true,(114829/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(292441/500000)⟩, ⟨areaIndex (3,4,9),false,(21133/31250)⟩, ⟨areaIndex (0,1,4),false,(303511/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[119, 24, 153, 158, 161, 147, 38],⟨areaIndex (2,7,9),true,(11211/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[57, 65, 153, 159, 51, 29],⟨areaIndex (1,4,7),true,(60491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[117, 133, 153, 155, 52, 141, 16],⟨areaIndex (3,4,7),true,(321229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[118, 134, 154, 156, 44, 138, 3],⟨areaIndex (3,7,8),true,(22963/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[119, 135, 155, 157, 32, 137, 136],⟨areaIndex (4,7,8),true,(97217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[66, 6, 156, 157, 186, 25, 22],⟨areaIndex (0,4,7),true,(145263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[67, 7, 157, 158, 186, 63, 51],⟨areaIndex (0,5,7),true,(122941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[13, 144, 26, 29, 183, 133, 132],⟨areaIndex (0,8,9),false,(730339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[14, 145, 27, 30, 16, 128],⟨areaIndex (1,3,8),false,(592741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[15, 146, 28, 31, 25, 59],⟨areaIndex (1,4,8),true,(43149/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[16, 147, 29, 32, 171, 128, 126],⟨areaIndex (1,8,9),false,(72473/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[17, 148, 30, 33, 50, 150],⟨areaIndex (4,5,8),true,(94551/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(94551/1000000)⟩, ⟨areaIndex (1,8,9),false,(72473/100000)⟩, ⟨areaIndex (1,4,8),true,(43149/250000)⟩,
   ⟨areaIndex (1,3,8),false,(592741/1000000)⟩, ⟨areaIndex (0,8,9),false,(730339/1000000)⟩, ⟨areaIndex (0,5,7),true,(122941/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(145263/1000000)⟩, ⟨areaIndex (4,7,8),true,(97217/1000000)⟩, ⟨areaIndex (3,7,8),true,(22963/200000)⟩,
   ⟨areaIndex (3,4,7),true,(321229/1000000)⟩, ⟨areaIndex (1,4,7),true,(60491/500000)⟩, ⟨areaIndex (2,7,9),true,(11211/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[93, 36, 155, 37, 195, 61, 192],⟨areaIndex (0,1,7),true,(60043/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[20, 18, 156, 158, 94, 152],⟨areaIndex (3,5,7),false,(237413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[125, 2, 149, 151, 188, 8, 7],⟨areaIndex (0,7,8),true,(26567/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[126, 3, 150, 152, 162, 66, 53],⟨areaIndex (2,8,9),true,(4337/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[26, 148, 16, 153, 51, 187, 61],⟨areaIndex (0,5,8),true,(67261/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[27, 149, 17, 154, 165, 56, 55],⟨areaIndex (2,5,8),true,(316819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[28, 150, 18, 155, 43, 163, 17],⟨areaIndex (2,7,8),true,(101689/1000000)⟩⟩, .support 26 ⟨areaIndex (1,3,4), areaIndex (0,1,3), areaIndex (0,3,4), (20164/15625)⟩ [69, 32] ⟨areaIndex (0,3,4),true,(336271/1000000)⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [58, 27] ⟨areaIndex (2,4,9),true,(38451/200000)⟩, .regular ⟨.polynomial 29,[173, 16],⟨areaIndex (1,3,4),true,(697067/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 196, 180],⟨areaIndex (0,1,3),true,(153043/500000)⟩⟩, .regular ⟨.polynomial 31,[200, 17, 168],⟨areaIndex (0,2,4),true,(331263/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(331263/1000000)⟩, ⟨areaIndex (0,1,3),true,(153043/500000)⟩, ⟨areaIndex (1,3,4),true,(697067/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(38451/200000)⟩, ⟨areaIndex (0,3,4),true,(336271/1000000)⟩, ⟨areaIndex (2,7,8),true,(101689/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(316819/1000000)⟩, ⟨areaIndex (0,5,8),true,(67261/500000)⟩, ⟨areaIndex (2,8,9),true,(4337/31250)⟩,
   ⟨areaIndex (0,7,8),true,(26567/250000)⟩, ⟨areaIndex (3,5,7),false,(237413/500000)⟩, ⟨areaIndex (0,1,7),true,(60043/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 32,[198, 190, 28],⟨areaIndex (0,3,9),true,(326373/1000000)⟩⟩, .regular ⟨.polynomial 33,[19, 191, 46],⟨areaIndex (0,4,9),true,(51621/125000)⟩⟩,
   .regular ⟨.polynomial 34,[19, 192, 157],⟨areaIndex (0,5,9),true,(308941/1000000)⟩⟩, .regular ⟨.polynomial 35,[12, 193, 28],⟨areaIndex (0,8,9),true,(161187/500000)⟩⟩,
   .regular ⟨.polynomial 36,[30, 26, 173],⟨areaIndex (1,2,4),true,(83441/250000)⟩⟩, .regular ⟨.polynomial 37,[31, 181, 10],⟨areaIndex (1,2,8),true,(314471/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[188, 182, 26],⟨areaIndex (1,3,8),true,(60163/200000)⟩⟩, .regular ⟨.polynomial 40,[176, 174, 36],⟨areaIndex (2,4,5),true,(12897/40000)⟩⟩,
   .regular ⟨.polynomial 41,[175, 31, 163],⟨areaIndex (2,5,9),true,(29811/100000)⟩⟩, .regular ⟨.polynomial 57,[170, 168, 21],⟨areaIndex (3,4,5),true,(280551/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[171, 34, 166],⟨areaIndex (3,4,9),true,(149131/500000)⟩⟩, .regular ⟨.polynomial 43,[218, 206, 215, 11, 46],⟨areaIndex (0,2,5),true,(13/100)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(13/100)⟩, ⟨areaIndex (3,4,9),true,(149131/500000)⟩, ⟨areaIndex (3,4,5),true,(280551/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(29811/100000)⟩, ⟨areaIndex (2,4,5),true,(12897/40000)⟩, ⟨areaIndex (1,3,8),true,(60163/200000)⟩,
   ⟨areaIndex (1,2,8),true,(314471/1000000)⟩, ⟨areaIndex (1,2,4),true,(83441/250000)⟩, ⟨areaIndex (0,8,9),true,(161187/500000)⟩,
   ⟨areaIndex (0,5,9),true,(308941/1000000)⟩, ⟨areaIndex (0,4,9),true,(51621/125000)⟩, ⟨areaIndex (0,3,9),true,(326373/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 44,[13, 207, 216, 16, 47],⟨areaIndex (0,3,5),true,(196827/1000000)⟩⟩, .regular ⟨.polynomial 58,[14, 66, 217, 15, 156],⟨areaIndex (0,1,4),true,(21177/200000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 70, 199, 16, 154],⟨areaIndex (1,2,3),true,(30629/250000)⟩⟩, .regular ⟨.polynomial 2,[17, 191, 197, 29, 30],⟨areaIndex (1,4,7),true,(2132/15625)⟩⟩,
   .regular ⟨.polynomial 3,[1, 5, 18, 187, 46],⟨areaIndex (1,3,9),true,(29739/200000)⟩⟩, .regular ⟨.polynomial 45,[10, 6, 0, 178, 161],⟨areaIndex (3,8,9),true,(28947/250000)⟩⟩,
   .regular ⟨.polynomial 46,[190, 7, 189, 8, 48],⟨areaIndex (3,5,9),true,(44241/200000)⟩⟩, .regular ⟨.polynomial 6,[5, 9, 214, 21, 55],⟨areaIndex (1,4,5),true,(135627/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[15, 181, 22, 63, 50],⟨areaIndex (1,4,8),true,(173283/1000000)⟩⟩, .regular ⟨.polynomial 60,[13, 182, 64, 11, 51],⟨areaIndex (4,5,8),true,(95401/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[14, 11, 25, 12, 52],⟨areaIndex (4,5,9),true,(27523/125000)⟩⟩, .regular ⟨.polynomial 62,[13, 34, 218, 205, 10, 7, 59],⟨areaIndex (1,5,7),true,(3971/40000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(3971/40000)⟩, ⟨areaIndex (4,5,9),true,(27523/125000)⟩, ⟨areaIndex (4,5,8),true,(95401/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(173283/1000000)⟩, ⟨areaIndex (1,4,5),true,(135627/1000000)⟩, ⟨areaIndex (3,5,9),true,(44241/200000)⟩,
   ⟨areaIndex (3,8,9),true,(28947/250000)⟩, ⟨areaIndex (1,3,9),true,(29739/200000)⟩, ⟨areaIndex (1,4,7),true,(2132/15625)⟩,
   ⟨areaIndex (1,2,3),true,(30629/250000)⟩, ⟨areaIndex (0,1,4),true,(21177/200000)⟩, ⟨areaIndex (0,3,5),true,(196827/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 63,[13, 50, 27, 206, 195, 8, 54],⟨areaIndex (1,7,9),true,(97247/1000000)⟩⟩, .regular ⟨.polynomial 13,[27, 48, 14, 51, 8, 194, 165],⟨areaIndex (2,3,7),true,(35699/250000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 224, 221, 208, 230, 47, 36],⟨areaIndex (0,1,4),true,(21539/200000)⟩⟩, .regular ⟨.polynomial 48,[7, 225, 222, 209, 231, 48, 62],⟨areaIndex (3,5,7),true,(168483/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[223, 10, 25, 189, 26, 187, 61],⟨areaIndex (0,3,8),true,(133199/1000000)⟩⟩, .regular ⟨.polynomial 50,[21, 11, 20, 190, 32, 188, 62],⟨areaIndex (2,3,8),true,(141801/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 199, 21, 51, 201, 59, 135],⟨areaIndex (4,7,9),true,(178947/1000000)⟩⟩, .regular ⟨.polynomial 51,[18, 187, 28, 192, 30, 9, 138],⟨areaIndex (0,4,8),true,(130041/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[204, 188, 23, 193, 203, 10, 139],⟨areaIndex (2,4,8),true,(31391/250000)⟩⟩, .regular ⟨.polynomial 53,[4, 1, 194],⟨areaIndex (0,3,4),true,(4453/12500)⟩⟩,
   .regular ⟨.polynomial 54,[52, 224, 3],⟨areaIndex (0,4,9),true,(41721/100000)⟩⟩, .regular ⟨.polynomial 55,[61, 19, 204],⟨areaIndex (1,2,4),true,(34923/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(34923/100000)⟩, ⟨areaIndex (0,4,9),true,(41721/100000)⟩, ⟨areaIndex (0,3,4),true,(4453/12500)⟩,
   ⟨areaIndex (2,4,8),true,(31391/250000)⟩, ⟨areaIndex (0,4,8),true,(130041/1000000)⟩, ⟨areaIndex (4,7,9),true,(178947/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(141801/1000000)⟩, ⟨areaIndex (0,3,8),true,(133199/1000000)⟩, ⟨areaIndex (3,5,7),true,(168483/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(21539/200000)⟩, ⟨areaIndex (2,3,7),true,(35699/250000)⟩, ⟨areaIndex (1,7,9),true,(97247/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 64,[212, 11, 61],⟨areaIndex (1,8,9),true,(313353/1000000)⟩⟩, .regular ⟨.polynomial 17,[7, 4, 198],⟨areaIndex (2,3,4),true,(72073/200000)⟩⟩,
   .regular ⟨.polynomial 65,[199, 197, 16],⟨areaIndex (3,4,5),true,(281401/1000000)⟩⟩, .regular ⟨.polynomial 18,[200, 21, 195],⟨areaIndex (3,4,9),true,(75447/250000)⟩⟩,
   .regular ⟨.polynomial 19,[41],⟨areaIndex (0,3,4),false,(346957/500000)⟩⟩, .regular ⟨.polynomial 20,[43],⟨areaIndex (0,1,4),false,(302933/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15],⟨areaIndex (1,3,4),false,(178461/200000)⟩⟩, .regular ⟨.polynomial 21,[20],⟨areaIndex (3,4,9),false,(659953/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(578349/1000000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (3,5,9),false,(37421/62500)⟩⟩,
   .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [40, 61] ⟨areaIndex (1,2,3),true,(132261/1000000)⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,5),false,(718599/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(718599/1000000)⟩, ⟨areaIndex (1,2,3),true,(132261/1000000)⟩, ⟨areaIndex (3,5,9),false,(37421/62500)⟩,
   ⟨areaIndex (4,5,9),false,(578349/1000000)⟩, ⟨areaIndex (3,4,9),false,(659953/1000000)⟩, ⟨areaIndex (1,3,4),false,(178461/200000)⟩,
   ⟨areaIndex (0,1,4),false,(302933/1000000)⟩, ⟨areaIndex (0,3,4),false,(346957/500000)⟩, ⟨areaIndex (3,4,9),true,(75447/250000)⟩,
   ⟨areaIndex (3,4,5),true,(281401/1000000)⟩, ⟨areaIndex (2,3,4),true,(72073/200000)⟩, ⟨areaIndex (1,8,9),true,(313353/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(127927/200000)⟩⟩, .regular ⟨.polynomial 25,[41],⟨areaIndex (2,3,4),false,(27103/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[203, 24, 248, 251, 245, 42, 11],⟨areaIndex (4,5,7),true,(34279/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[204, 25, 249, 252, 58, 57, 210],⟨areaIndex (5,7,8),true,(123363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[204, 221, 70, 253, 48, 60, 208],⟨areaIndex (7,8,9),true,(126153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[12, 214, 21, 24, 41, 5, 4],⟨areaIndex (2,5,8),false,(589711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[70, 1, 244, 63, 261, 48, 239],⟨areaIndex (1,2,7),true,(121201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[201, 224, 39, 0, 18, 63, 211],⟨areaIndex (7,8,9),true,(127463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[13, 217, 35, 49, 39, 16],⟨areaIndex (3,8,9),true,(29309/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[200, 29, 33, 239, 242, 228, 48],⟨areaIndex (2,7,9),true,(14033/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[73, 78, 234, 240, 60, 37],⟨areaIndex (1,4,7),true,(34139/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[198, 214, 34, 35, 61, 20, 19],⟨areaIndex (3,4,7),true,(80997/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(80997/250000)⟩, ⟨areaIndex (1,4,7),true,(34139/250000)⟩, ⟨areaIndex (2,7,9),true,(14033/125000)⟩,
   ⟨areaIndex (3,8,9),true,(29309/250000)⟩, ⟨areaIndex (7,8,9),true,(127463/1000000)⟩, ⟨areaIndex (1,2,7),true,(121201/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(589711/1000000)⟩, ⟨areaIndex (7,8,9),true,(126153/1000000)⟩, ⟨areaIndex (5,7,8),true,(123363/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(34279/250000)⟩, ⟨areaIndex (2,3,4),false,(27103/40000)⟩, ⟨areaIndex (2,4,5),false,(127927/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[199, 215, 35, 36, 53, 219, 3],⟨areaIndex (3,7,8),true,(115751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[200, 216, 36, 37, 40, 39, 217],⟨areaIndex (4,7,8),true,(5053/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,4, true⟩,[75, 6, 37, 238, 35, 30, 27],⟨areaIndex (0,4,7),true,(150411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[76, 7, 38, 239, 267, 70, 60],⟨areaIndex (0,5,7),true,(126281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[14, 225, 31, 34, 264, 214, 213],⟨areaIndex (0,8,9),false,(91167/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[15, 226, 32, 35, 18, 22],⟨areaIndex (1,3,8),false,(586323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[16, 227, 33, 36, 30, 68],⟨areaIndex (1,4,8),true,(177109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[17, 228, 34, 37, 252, 209, 207],⟨areaIndex (1,8,9),false,(723517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[18, 229, 35, 38, 60, 29],⟨areaIndex (4,5,8),true,(96401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[21, 41, 236, 43, 276, 70, 273],⟨areaIndex (0,1,7),true,(120577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[21, 19, 237, 239, 241, 30, 51],⟨areaIndex (3,7,9),true,(141997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[17, 19, 76, 238, 23, 230],⟨areaIndex (3,5,7),false,(466693/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(466693/1000000)⟩, ⟨areaIndex (3,7,9),true,(141997/1000000)⟩, ⟨areaIndex (0,1,7),true,(120577/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(96401/1000000)⟩, ⟨areaIndex (1,8,9),false,(723517/1000000)⟩, ⟨areaIndex (1,4,8),true,(177109/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(586323/1000000)⟩, ⟨areaIndex (0,8,9),false,(91167/125000)⟩, ⟨areaIndex (0,5,7),true,(126281/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(150411/1000000)⟩, ⟨areaIndex (4,7,8),true,(5053/50000)⟩, ⟨areaIndex (3,7,8),true,(115751/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[207, 3, 231, 233, 270, 9, 8],⟨areaIndex (0,7,8),true,(53819/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[208, 4, 232, 234, 72, 38, 70],⟨areaIndex (0,8,9),true,(329333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[209, 5, 233, 235, 245, 77, 65],⟨areaIndex (2,8,9),true,(71063/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[31, 231, 18, 236, 62, 270, 72],⟨areaIndex (0,5,8),true,(138061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[32, 232, 19, 237, 248, 68, 67],⟨areaIndex (2,5,8),true,(319341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[33, 233, 20, 238, 51, 246, 19],⟨areaIndex (2,7,8),true,(102731/1000000)⟩⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [69, 29] ⟨areaIndex (2,4,9),true,(24377/125000)⟩, .regular ⟨.polynomial 29,[255, 17],⟨areaIndex (1,3,4),true,(70091/100000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 278, 262],⟨areaIndex (0,1,3),true,(306577/1000000)⟩⟩, .regular ⟨.polynomial 31,[282, 18, 250],⟨areaIndex (0,2,4),true,(336411/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[280, 272, 11],⟨areaIndex (0,3,9),true,(327997/1000000)⟩⟩, .regular ⟨.polynomial 33,[20, 273, 52],⟨areaIndex (0,4,9),true,(211179/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(211179/500000)⟩, ⟨areaIndex (0,3,9),true,(327997/1000000)⟩, ⟨areaIndex (0,2,4),true,(336411/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(306577/1000000)⟩, ⟨areaIndex (1,3,4),true,(70091/100000)⟩, ⟨areaIndex (2,4,9),true,(24377/125000)⟩,
   ⟨areaIndex (2,7,8),true,(102731/1000000)⟩, ⟨areaIndex (2,5,8),true,(319341/1000000)⟩, ⟨areaIndex (0,5,8),true,(138061/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(71063/500000)⟩, ⟨areaIndex (0,8,9),true,(329333/1000000)⟩, ⟨areaIndex (0,7,8),true,(53819/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 34,[20, 274, 239],⟨areaIndex (0,5,9),true,(312281/1000000)⟩⟩, .regular ⟨.polynomial 36,[30, 26, 254],⟨areaIndex (1,2,4),true,(350757/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[31, 262, 8],⟨areaIndex (1,2,8),true,(79233/250000)⟩⟩, .regular ⟨.polynomial 38,[269, 263, 26],⟨areaIndex (1,3,8),true,(301751/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[257, 255, 37],⟨areaIndex (2,4,5),true,(80779/250000)⟩⟩, .regular ⟨.polynomial 41,[256, 31, 244],⟨areaIndex (2,5,9),true,(37283/125000)⟩⟩,
   .regular ⟨.polynomial 57,[251, 249, 21],⟨areaIndex (3,4,5),true,(282401/1000000)⟩⟩, .regular ⟨.polynomial 42,[252, 34, 247],⟨areaIndex (3,4,9),true,(75809/250000)⟩⟩,
   .regular ⟨.polynomial 43,[299, 287, 296, 10, 50],⟨areaIndex (0,2,5),true,(32957/250000)⟩⟩, .regular ⟨.polynomial 44,[12, 288, 297, 59, 51],⟨areaIndex (0,3,5),true,(203483/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[13, 74, 298, 14, 237],⟨areaIndex (0,1,4),true,(6739/62500)⟩⟩, .regular ⟨.polynomial 2,[15, 271, 277, 28, 29],⟨areaIndex (1,4,7),true,(139267/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(139267/1000000)⟩, ⟨areaIndex (0,1,4),true,(6739/62500)⟩, ⟨areaIndex (0,3,5),true,(203483/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(32957/250000)⟩, ⟨areaIndex (3,4,9),true,(75809/250000)⟩, ⟨areaIndex (3,4,5),true,(282401/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(37283/125000)⟩, ⟨areaIndex (2,4,5),true,(80779/250000)⟩, ⟨areaIndex (1,3,8),true,(301751/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(79233/250000)⟩, ⟨areaIndex (1,2,4),true,(350757/1000000)⟩, ⟨areaIndex (0,5,9),true,(312281/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 3,[49, 4, 16, 267, 46],⟨areaIndex (1,3,9),true,(155393/1000000)⟩⟩, .regular ⟨.polynomial 45,[9, 5, 0, 258, 54],⟨areaIndex (3,8,9),true,(118741/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[270, 6, 269, 7, 48],⟨areaIndex (3,5,9),true,(112941/500000)⟩⟩, .regular ⟨.polynomial 6,[4, 8, 294, 19, 58],⟨areaIndex (1,4,5),true,(68909/500000)⟩⟩,
   .regular ⟨.polynomial 59,[14, 261, 20, 67, 50],⟨areaIndex (1,4,8),true,(178031/1000000)⟩⟩, .regular ⟨.polynomial 60,[12, 262, 68, 10, 51],⟨areaIndex (4,5,8),true,(96681/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[13, 10, 23, 11, 52],⟨areaIndex (4,5,9),true,(225883/1000000)⟩⟩, .regular ⟨.polynomial 62,[12, 33, 298, 285, 9, 7, 62],⟨areaIndex (1,5,7),true,(102373/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 49, 25, 286, 275, 8, 54],⟨areaIndex (1,7,9),true,(50061/500000)⟩⟩, .regular ⟨.polynomial 13,[25, 47, 13, 50, 8, 274, 245],⟨areaIndex (2,3,7),true,(72621/500000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 304, 301, 288, 310, 46, 34],⟨areaIndex (0,1,4),true,(55279/500000)⟩⟩, .regular ⟨.polynomial 48,[7, 305, 302, 289, 311, 47, 65],⟨areaIndex (3,5,7),true,(42581/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(42581/250000)⟩, ⟨areaIndex (0,1,4),true,(55279/500000)⟩, ⟨areaIndex (2,3,7),true,(72621/500000)⟩,
   ⟨areaIndex (1,7,9),true,(50061/500000)⟩, ⟨areaIndex (1,5,7),true,(102373/1000000)⟩, ⟨areaIndex (4,5,9),true,(225883/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(96681/1000000)⟩, ⟨areaIndex (1,4,8),true,(178031/1000000)⟩, ⟨areaIndex (1,4,5),true,(68909/500000)⟩,
   ⟨areaIndex (3,5,9),true,(112941/500000)⟩, ⟨areaIndex (3,8,9),true,(118741/1000000)⟩, ⟨areaIndex (1,3,9),true,(155393/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 49,[303, 10, 23, 269, 24, 267, 63],⟨areaIndex (0,3,8),true,(5489/40000)⟩⟩, .regular ⟨.polynomial 50,[20, 11, 19, 270, 30, 268, 64],⟨areaIndex (2,3,8),true,(145659/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 279, 20, 50, 281, 59, 62],⟨areaIndex (4,7,9),true,(90727/500000)⟩⟩, .regular ⟨.polynomial 51,[17, 267, 26, 272, 28, 9, 65],⟨areaIndex (0,4,8),true,(5323/40000)⟩⟩,
   .regular ⟨.polynomial 52,[284, 268, 22, 273, 283, 10, 66],⟨areaIndex (2,4,8),true,(126291/1000000)⟩⟩, .regular ⟨.polynomial 53,[4, 1, 274],⟨areaIndex (0,3,4),true,(3633/10000)⟩⟩,
   .regular ⟨.polynomial 55,[59, 18, 283],⟨areaIndex (1,2,4),true,(88367/250000)⟩⟩, .regular ⟨.polynomial 64,[291, 10, 59],⟨areaIndex (1,8,9),true,(64117/200000)⟩⟩,
   .regular ⟨.polynomial 17,[6, 3, 277],⟨areaIndex (2,3,4),true,(7299/20000)⟩⟩, .regular ⟨.polynomial 65,[278, 276, 15],⟨areaIndex (3,4,5),true,(282681/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[279, 20, 274],⟨areaIndex (3,4,9),true,(304741/1000000)⟩⟩, .regular ⟨.polynomial 19,[38],⟨areaIndex (0,3,4),false,(693423/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(693423/1000000)⟩, ⟨areaIndex (3,4,9),true,(304741/1000000)⟩, ⟨areaIndex (3,4,5),true,(282681/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(7299/20000)⟩, ⟨areaIndex (1,8,9),true,(64117/200000)⟩, ⟨areaIndex (1,2,4),true,(88367/250000)⟩,
   ⟨areaIndex (0,3,4),true,(3633/10000)⟩, ⟨areaIndex (2,4,8),true,(126291/1000000)⟩, ⟨areaIndex (0,4,8),true,(5323/40000)⟩,
   ⟨areaIndex (4,7,9),true,(90727/500000)⟩, ⟨areaIndex (2,3,8),true,(145659/1000000)⟩, ⟨areaIndex (0,3,8),true,(5489/40000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 20,[40],⟨areaIndex (0,1,4),false,(29909/100000)⟩⟩, .regular ⟨.polynomial 20,[14],⟨areaIndex (1,3,4),false,(444721/500000)⟩⟩,
   .regular ⟨.polynomial 21,[19],⟨areaIndex (3,4,9),false,(327127/500000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(143849/250000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (3,5,9),false,(37341/62500)⟩⟩, .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [38, 59] ⟨areaIndex (1,2,3),true,(27057/200000)⟩,
   .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,5),false,(717319/1000000)⟩⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(12701/20000)⟩⟩,
   .regular ⟨.polynomial 25,[39],⟨areaIndex (2,3,4),false,(169221/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[282, 23, 327, 330, 324, 40, 11],⟨areaIndex (4,5,7),true,(34331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[283, 24, 328, 331, 54, 53, 289],⟨areaIndex (5,7,8),true,(124329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[283, 300, 68, 332, 57, 56, 287],⟨areaIndex (7,8,9),true,(25559/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(25559/200000)⟩, ⟨areaIndex (5,7,8),true,(124329/1000000)⟩, ⟨areaIndex (4,5,7),true,(34331/250000)⟩,
   ⟨areaIndex (2,3,4),false,(169221/250000)⟩, ⟨areaIndex (2,4,5),false,(12701/20000)⟩, ⟨areaIndex (2,3,5),false,(717319/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(27057/200000)⟩, ⟨areaIndex (3,5,9),false,(37341/62500)⟩, ⟨areaIndex (4,5,9),false,(143849/250000)⟩,
   ⟨areaIndex (3,4,9),false,(327127/500000)⟩, ⟨areaIndex (1,3,4),false,(444721/500000)⟩, ⟨areaIndex (0,1,4),false,(29909/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[12, 293, 20, 23, 39, 5, 4],⟨areaIndex (2,5,8),false,(293577/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[68, 1, 323, 60, 340, 46, 318],⟨areaIndex (1,2,7),true,(60777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[280, 303, 38, 0, 18, 59, 290],⟨areaIndex (7,8,9),true,(129097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[13, 296, 34, 47, 38, 16],⟨areaIndex (3,8,9),true,(119633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[279, 28, 32, 318, 321, 307, 46],⟨areaIndex (2,7,9),true,(112279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[71, 76, 313, 319, 30, 23, 25],⟨areaIndex (0,4,7),true,(77109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[72, 77, 314, 320, 58, 37],⟨areaIndex (1,4,7),true,(139413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[278, 294, 34, 35, 59, 21, 20],⟨areaIndex (3,4,7),true,(325763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[279, 295, 35, 36, 52, 299, 4],⟨areaIndex (3,7,8),true,(58089/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[280, 296, 36, 37, 40, 39, 297],⟨areaIndex (4,7,8),true,(3177/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[74, 7, 37, 318, 346, 66, 57],⟨areaIndex (0,5,7),true,(127421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[14, 304, 30, 33, 343, 293, 292],⟨areaIndex (0,8,9),false,(364541/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(364541/500000)⟩, ⟨areaIndex (0,5,7),true,(127421/1000000)⟩, ⟨areaIndex (4,7,8),true,(3177/31250)⟩,
   ⟨areaIndex (3,7,8),true,(58089/500000)⟩, ⟨areaIndex (3,4,7),true,(325763/1000000)⟩, ⟨areaIndex (1,4,7),true,(139413/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(77109/500000)⟩, ⟨areaIndex (2,7,9),true,(112279/1000000)⟩, ⟨areaIndex (3,8,9),true,(119633/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(129097/1000000)⟩, ⟨areaIndex (1,2,7),true,(60777/500000)⟩, ⟨areaIndex (2,5,8),false,(293577/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[15, 305, 31, 34, 18, 22],⟨areaIndex (1,3,8),false,(582701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[16, 306, 32, 35, 30, 65],⟨areaIndex (1,4,8),true,(89669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[17, 307, 33, 36, 331, 288, 286],⟨areaIndex (1,8,9),false,(361569/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[18, 308, 34, 37, 58, 29],⟨areaIndex (4,5,8),true,(6071/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[21, 40, 315, 42, 355, 67, 352],⟨areaIndex (0,1,7),true,(12069/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[21, 19, 316, 318, 320, 30, 50],⟨areaIndex (3,7,9),true,(35867/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[17, 19, 72, 317, 23, 309],⟨areaIndex (3,5,7),false,(463467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[286, 3, 310, 312, 349, 13, 8],⟨areaIndex (0,7,8),true,(27109/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[287, 4, 311, 313, 323, 73, 62],⟨areaIndex (2,8,9),true,(142597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[30, 309, 17, 314, 59, 348, 68],⟨areaIndex (0,5,8),true,(69937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[31, 310, 18, 315, 48, 323, 17],⟨areaIndex (2,7,8),true,(51583/500000)⟩⟩, .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [65, 27] ⟨areaIndex (2,4,9),true,(12241/62500)⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(12241/62500)⟩, ⟨areaIndex (2,7,8),true,(51583/500000)⟩, ⟨areaIndex (0,5,8),true,(69937/500000)⟩,
   ⟨areaIndex (2,8,9),true,(142597/1000000)⟩, ⟨areaIndex (0,7,8),true,(27109/250000)⟩, ⟨areaIndex (3,5,7),false,(463467/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(35867/250000)⟩, ⟨areaIndex (0,1,7),true,(12069/100000)⟩, ⟨areaIndex (4,5,8),true,(6071/62500)⟩,
   ⟨areaIndex (1,8,9),false,(361569/500000)⟩, ⟨areaIndex (1,4,8),true,(89669/500000)⟩, ⟨areaIndex (1,3,8),false,(582701/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 29,[332, 14],⟨areaIndex (1,3,4),true,(350757/500000)⟩⟩, .regular ⟨.polynomial 30,[8, 355, 339],⟨areaIndex (0,1,3),true,(30669/100000)⟩⟩,
   .regular ⟨.polynomial 31,[359, 20, 327],⟨areaIndex (0,2,4),true,(170109/500000)⟩⟩, .regular ⟨.polynomial 32,[357, 349, 9],⟨areaIndex (0,3,9),true,(82367/250000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 350, 49],⟨areaIndex (0,4,9),true,(6698/15625)⟩⟩, .regular ⟨.polynomial 34,[18, 351, 316],⟨areaIndex (0,5,9),true,(313421/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 23, 331],⟨areaIndex (1,2,4),true,(353967/1000000)⟩⟩, .regular ⟨.polynomial 37,[29, 339, 8],⟨areaIndex (1,2,8),true,(7943/25000)⟩⟩,
   .regular ⟨.polynomial 38,[346, 340, 23],⟨areaIndex (1,3,8),true,(151089/500000)⟩⟩, .regular ⟨.polynomial 40,[334, 332, 35],⟨areaIndex (2,4,5),true,(80831/250000)⟩⟩,
   .regular ⟨.polynomial 66,[333, 11, 35],⟨areaIndex (2,5,8),true,(64099/200000)⟩⟩, .regular ⟨.polynomial 41,[334, 30, 322],⟨areaIndex (2,5,9),true,(298279/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(298279/1000000)⟩, ⟨areaIndex (2,5,8),true,(64099/200000)⟩, ⟨areaIndex (2,4,5),true,(80831/250000)⟩,
   ⟨areaIndex (1,3,8),true,(151089/500000)⟩, ⟨areaIndex (1,2,8),true,(7943/25000)⟩, ⟨areaIndex (1,2,4),true,(353967/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(313421/1000000)⟩, ⟨areaIndex (0,4,9),true,(6698/15625)⟩, ⟨areaIndex (0,3,9),true,(82367/250000)⟩,
   ⟨areaIndex (0,2,4),true,(170109/500000)⟩, ⟨areaIndex (0,1,3),true,(30669/100000)⟩, ⟨areaIndex (1,3,4),true,(350757/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 57,[329, 327, 20],⟨areaIndex (3,4,5),true,(4424/15625)⟩⟩, .regular ⟨.polynomial 42,[330, 33, 325],⟨areaIndex (3,4,9),true,(305633/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[377, 365, 374, 11, 49],⟨areaIndex (0,2,5),true,(67353/500000)⟩⟩, .regular ⟨.polynomial 44,[13, 366, 375, 57, 50],⟨areaIndex (0,3,5),true,(26041/125000)⟩⟩,
   .regular ⟨.polynomial 2,[15, 348, 354, 26, 27],⟨areaIndex (1,4,7),true,(28117/200000)⟩⟩, .regular ⟨.polynomial 3,[47, 3, 16, 344, 44],⟨areaIndex (1,3,9),true,(157469/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 4, 0, 335, 52],⟨areaIndex (3,8,9),true,(1203/10000)⟩⟩, .regular ⟨.polynomial 46,[347, 5, 346, 6, 46],⟨areaIndex (3,5,9),true,(113847/500000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 7, 371, 19, 56],⟨areaIndex (1,4,5),true,(139227/1000000)⟩⟩, .regular ⟨.polynomial 59,[14, 338, 20, 64, 48],⟨areaIndex (1,4,8),true,(179519/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 339, 65, 9, 49],⟨areaIndex (4,5,8),true,(97249/1000000)⟩⟩, .regular ⟨.polynomial 61,[13, 9, 23, 10, 50],⟨areaIndex (4,5,9),true,(45583/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(45583/200000)⟩, ⟨areaIndex (4,5,8),true,(97249/1000000)⟩, ⟨areaIndex (1,4,8),true,(179519/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(139227/1000000)⟩, ⟨areaIndex (3,5,9),true,(113847/500000)⟩, ⟨areaIndex (3,8,9),true,(1203/10000)⟩,
   ⟨areaIndex (1,3,9),true,(157469/1000000)⟩, ⟨areaIndex (1,4,7),true,(28117/200000)⟩, ⟨areaIndex (0,3,5),true,(26041/125000)⟩,
   ⟨areaIndex (0,2,5),true,(67353/500000)⟩, ⟨areaIndex (3,4,9),true,(305633/1000000)⟩, ⟨areaIndex (3,4,5),true,(4424/15625)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 62,[11, 31, 375, 362, 8, 7, 60],⟨areaIndex (1,5,7),true,(103989/1000000)⟩⟩, .regular ⟨.polynomial 63,[11, 47, 25, 363, 352, 8, 52],⟨areaIndex (1,7,9),true,(10111/100000)⟩⟩,
   .regular ⟨.polynomial 13,[25, 45, 12, 48, 8, 351, 322],⟨areaIndex (2,3,7),true,(145991/1000000)⟩⟩, .regular ⟨.polynomial 48,[6, 381, 378, 365, 387, 43, 32],⟨areaIndex (0,1,4),true,(111967/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 382, 379, 366, 388, 44, 63],⟨areaIndex (3,5,7),true,(173503/1000000)⟩⟩, .regular ⟨.polynomial 49,[380, 10, 23, 346, 24, 344, 61],⟨areaIndex (0,3,8),true,(69693/500000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 11, 18, 347, 30, 345, 62],⟨areaIndex (2,3,8),true,(18433/125000)⟩⟩, .regular ⟨.polynomial 14,[11, 356, 19, 47, 358, 57, 60],⟨areaIndex (4,7,9),true,(2856/15625)⟩⟩,
   .regular ⟨.polynomial 51,[16, 344, 26, 349, 28, 9, 63],⟨areaIndex (0,4,8),true,(134843/1000000)⟩⟩, .regular ⟨.polynomial 52,[361, 345, 21, 350, 360, 10, 64],⟨areaIndex (2,4,8),true,(31663/250000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 1, 351],⟨areaIndex (0,3,4),true,(367229/1000000)⟩⟩, .regular ⟨.polynomial 55,[57, 18, 360],⟨areaIndex (1,2,4),true,(355139/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(355139/1000000)⟩, ⟨areaIndex (0,3,4),true,(367229/1000000)⟩, ⟨areaIndex (2,4,8),true,(31663/250000)⟩,
   ⟨areaIndex (0,4,8),true,(134843/1000000)⟩, ⟨areaIndex (4,7,9),true,(2856/15625)⟩, ⟨areaIndex (2,3,8),true,(18433/125000)⟩,
   ⟨areaIndex (0,3,8),true,(69693/500000)⟩, ⟨areaIndex (3,5,7),true,(173503/1000000)⟩, ⟨areaIndex (0,1,4),true,(111967/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(145991/1000000)⟩, ⟨areaIndex (1,7,9),true,(10111/100000)⟩, ⟨areaIndex (1,5,7),true,(103989/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 64,[368, 10, 57],⟨areaIndex (1,8,9),true,(323207/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 3, 354],⟨areaIndex (2,3,4),true,(91779/250000)⟩⟩,
   .regular ⟨.polynomial 65,[355, 353, 15],⟨areaIndex (3,4,5),true,(283249/1000000)⟩⟩, .regular ⟨.polynomial 18,[356, 20, 351],⟨areaIndex (3,4,9),true,(3063/10000)⟩⟩,
   .regular ⟨.polynomial 19,[38],⟨areaIndex (0,3,4),false,(69331/100000)⟩⟩, .regular ⟨.polynomial 20,[40],⟨areaIndex (0,1,4),false,(149243/500000)⟩⟩,
   .regular ⟨.polynomial 20,[14],⟨areaIndex (1,3,4),false,(888033/1000000)⟩⟩, .regular ⟨.polynomial 21,[19],⟨areaIndex (3,4,9),false,(326111/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(573837/1000000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (3,5,9),false,(74611/125000)⟩⟩,
   .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [38, 57] ⟨areaIndex (1,2,3),true,(68373/500000)⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,5),false,(716751/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(716751/1000000)⟩, ⟨areaIndex (1,2,3),true,(68373/500000)⟩, ⟨areaIndex (3,5,9),false,(74611/125000)⟩,
   ⟨areaIndex (4,5,9),false,(573837/1000000)⟩, ⟨areaIndex (3,4,9),false,(326111/500000)⟩, ⟨areaIndex (1,3,4),false,(888033/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(149243/500000)⟩, ⟨areaIndex (0,3,4),false,(69331/100000)⟩, ⟨areaIndex (3,4,9),true,(3063/10000)⟩,
   ⟨areaIndex (3,4,5),true,(283249/1000000)⟩, ⟨areaIndex (2,3,4),true,(91779/250000)⟩, ⟨areaIndex (1,8,9),true,(323207/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(158221/250000)⟩⟩, .regular ⟨.polynomial 25,[39],⟨areaIndex (2,3,4),false,(169169/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[359, 23, 404, 407, 401, 40, 11],⟨areaIndex (4,5,7),true,(68703/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[360, 24, 405, 408, 53, 40, 366],⟨areaIndex (5,7,8),true,(124789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[11, 369, 19, 22, 37, 4, 3],⟨areaIndex (2,5,8),false,(585677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[65, 74, 399, 57, 416, 45, 394],⟨areaIndex (1,2,7),true,(1901/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[356, 379, 37, 0, 17, 57, 366],⟨areaIndex (7,8,9),true,(6479/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[12, 372, 33, 46, 37, 15],⟨areaIndex (3,8,9),true,(60359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[355, 27, 31, 394, 397, 383, 44],⟨areaIndex (2,7,9),true,(2807/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[68, 72, 389, 395, 29, 22, 24],⟨areaIndex (0,4,7),true,(78179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[69, 73, 390, 396, 57, 36],⟨areaIndex (1,4,7),true,(70307/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[354, 370, 33, 34, 58, 20, 19],⟨areaIndex (3,4,7),true,(4081/12500)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(4081/12500)⟩, ⟨areaIndex (1,4,7),true,(70307/500000)⟩, ⟨areaIndex (0,4,7),true,(78179/500000)⟩,
   ⟨areaIndex (2,7,9),true,(2807/25000)⟩, ⟨areaIndex (3,8,9),true,(60359/500000)⟩, ⟨areaIndex (7,8,9),true,(6479/50000)⟩,
   ⟨areaIndex (1,2,7),true,(1901/15625)⟩, ⟨areaIndex (2,5,8),false,(585677/1000000)⟩, ⟨areaIndex (5,7,8),true,(124789/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(68703/500000)⟩, ⟨areaIndex (2,3,4),false,(169169/250000)⟩, ⟨areaIndex (2,4,5),false,(158221/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[355, 371, 34, 35, 51, 375, 4],⟨areaIndex (3,7,8),true,(116383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[356, 372, 35, 36, 39, 38, 373],⟨areaIndex (4,7,8),true,(101873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[71, 7, 36, 394, 422, 64, 56],⟨areaIndex (0,5,7),true,(127901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[13, 380, 29, 32, 419, 369, 368],⟨areaIndex (0,8,9),false,(364493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[14, 381, 30, 33, 17, 21],⟨areaIndex (1,3,8),false,(29049/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[15, 382, 31, 34, 29, 64],⟨areaIndex (1,4,8),true,(180109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[16, 383, 32, 35, 407, 364, 362],⟨areaIndex (1,8,9),false,(90373/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[17, 384, 33, 36, 57, 28],⟨areaIndex (4,5,8),true,(97451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[20, 39, 391, 41, 431, 66, 428],⟨areaIndex (0,1,7),true,(60363/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[20, 18, 392, 394, 396, 29, 49],⟨areaIndex (3,7,9),true,(18017/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[17, 18, 71, 393, 22, 385],⟨areaIndex (3,5,7),false,(115479/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[362, 3, 386, 388, 425, 13, 8],⟨areaIndex (0,7,8),true,(108859/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(108859/1000000)⟩, ⟨areaIndex (3,5,7),false,(115479/250000)⟩, ⟨areaIndex (3,7,9),true,(18017/125000)⟩,
   ⟨areaIndex (0,1,7),true,(60363/500000)⟩, ⟨areaIndex (4,5,8),true,(97451/1000000)⟩, ⟨areaIndex (1,8,9),false,(90373/125000)⟩,
   ⟨areaIndex (1,4,8),true,(180109/1000000)⟩, ⟨areaIndex (1,3,8),false,(29049/50000)⟩, ⟨areaIndex (0,8,9),false,(364493/500000)⟩,
   ⟨areaIndex (0,5,7),true,(127901/1000000)⟩, ⟨areaIndex (4,7,8),true,(101873/1000000)⟩, ⟨areaIndex (3,7,8),true,(116383/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[363, 4, 387, 389, 399, 72, 60],⟨areaIndex (2,8,9),true,(28547/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[29, 385, 17, 390, 57, 424, 67],⟨areaIndex (0,5,8),true,(70437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[30, 386, 18, 391, 47, 399, 17],⟨areaIndex (2,7,8),true,(20661/200000)⟩⟩, .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [63, 26] ⟨areaIndex (2,4,9),true,(39243/200000)⟩,
   .regular ⟨.polynomial 29,[408, 14],⟨areaIndex (1,3,4),true,(701723/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 431, 415],⟨areaIndex (0,1,3),true,(153363/500000)⟩⟩,
   .regular ⟨.polynomial 31,[435, 20, 403],⟨areaIndex (0,2,4),true,(171179/500000)⟩⟩, .regular ⟨.polynomial 32,[433, 425, 9],⟨areaIndex (0,3,9),true,(41267/125000)⟩⟩,
   .regular ⟨.polynomial 33,[22, 426, 48],⟨areaIndex (0,4,9),true,(216071/500000)⟩⟩, .regular ⟨.polynomial 34,[18, 427, 392],⟨areaIndex (0,5,9),true,(313901/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 23, 407],⟨areaIndex (1,2,4),true,(177639/500000)⟩⟩, .regular ⟨.polynomial 37,[29, 415, 8],⟨areaIndex (1,2,8),true,(317969/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(317969/1000000)⟩, ⟨areaIndex (1,2,4),true,(177639/500000)⟩, ⟨areaIndex (0,5,9),true,(313901/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(216071/500000)⟩, ⟨areaIndex (0,3,9),true,(41267/125000)⟩, ⟨areaIndex (0,2,4),true,(171179/500000)⟩,
   ⟨areaIndex (0,1,3),true,(153363/500000)⟩, ⟨areaIndex (1,3,4),true,(701723/1000000)⟩, ⟨areaIndex (2,4,9),true,(39243/200000)⟩,
   ⟨areaIndex (2,7,8),true,(20661/200000)⟩, ⟨areaIndex (0,5,8),true,(70437/500000)⟩, ⟨areaIndex (2,8,9),true,(28547/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 38,[422, 416, 23],⟨areaIndex (1,3,8),true,(302383/1000000)⟩⟩, .regular ⟨.polynomial 40,[410, 408, 34],⟨areaIndex (2,4,5),true,(161703/500000)⟩⟩,
   .regular ⟨.polynomial 66,[409, 11, 34],⟨areaIndex (2,5,8),true,(160547/500000)⟩⟩, .regular ⟨.polynomial 41,[410, 30, 398],⟨areaIndex (2,5,9),true,(7457/25000)⟩⟩,
   .regular ⟨.polynomial 57,[405, 403, 20],⟨areaIndex (3,4,5),true,(283451/1000000)⟩⟩, .regular ⟨.polynomial 42,[406, 33, 401],⟨areaIndex (3,4,9),true,(153359/500000)⟩⟩,
   .regular ⟨.polynomial 43,[453, 441, 450, 11, 48],⟨areaIndex (0,2,5),true,(27129/200000)⟩⟩, .regular ⟨.polynomial 44,[13, 442, 451, 56, 49],⟨areaIndex (0,3,5),true,(41997/200000)⟩⟩,
   .regular ⟨.polynomial 2,[15, 424, 430, 26, 27],⟨areaIndex (1,4,7),true,(70579/500000)⟩⟩, .regular ⟨.polynomial 3,[46, 3, 16, 420, 43],⟨areaIndex (1,3,9),true,(6337/40000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 4, 0, 411, 51],⟨areaIndex (3,8,9),true,(121031/1000000)⟩⟩, .regular ⟨.polynomial 46,[423, 5, 422, 6, 45],⟨areaIndex (3,5,9),true,(114239/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(114239/500000)⟩, ⟨areaIndex (3,8,9),true,(121031/1000000)⟩, ⟨areaIndex (1,3,9),true,(6337/40000)⟩,
   ⟨areaIndex (1,4,7),true,(70579/500000)⟩, ⟨areaIndex (0,3,5),true,(41997/200000)⟩, ⟨areaIndex (0,2,5),true,(27129/200000)⟩,
   ⟨areaIndex (3,4,9),true,(153359/500000)⟩, ⟨areaIndex (3,4,5),true,(283451/1000000)⟩, ⟨areaIndex (2,5,9),true,(7457/25000)⟩,
   ⟨areaIndex (2,5,8),true,(160547/500000)⟩, ⟨areaIndex (2,4,5),true,(161703/500000)⟩, ⟨areaIndex (1,3,8),true,(302383/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 6,[68, 7, 447, 19, 55],⟨areaIndex (1,4,5),true,(2186/15625)⟩⟩, .regular ⟨.polynomial 59,[14, 414, 20, 63, 47],⟨areaIndex (1,4,8),true,(22521/125000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 415, 64, 9, 48],⟨areaIndex (4,5,8),true,(39/400)⟩⟩, .regular ⟨.polynomial 61,[13, 9, 23, 10, 49],⟨areaIndex (4,5,9),true,(114391/500000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 31, 451, 438, 8, 7, 59],⟨areaIndex (1,5,7),true,(20917/200000)⟩⟩, .regular ⟨.polynomial 63,[11, 47, 25, 439, 428, 8, 51],⟨areaIndex (1,7,9),true,(50757/500000)⟩⟩,
   .regular ⟨.polynomial 13,[25, 45, 12, 48, 8, 427, 398],⟨areaIndex (2,3,7),true,(146303/1000000)⟩⟩, .regular ⟨.polynomial 48,[6, 457, 454, 441, 463, 43, 32],⟨areaIndex (0,1,4),true,(112623/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 458, 455, 442, 464, 44, 62],⟨areaIndex (3,5,7),true,(10893/62500)⟩⟩, .regular ⟨.polynomial 49,[456, 10, 23, 422, 24, 420, 60],⟨areaIndex (0,3,8),true,(35131/250000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 11, 18, 423, 30, 421, 61],⟨areaIndex (2,3,8),true,(2318/15625)⟩⟩, .regular ⟨.polynomial 14,[11, 432, 19, 47, 434, 56, 59],⟨areaIndex (4,7,9),true,(9167/50000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(9167/50000)⟩, ⟨areaIndex (2,3,8),true,(2318/15625)⟩, ⟨areaIndex (0,3,8),true,(35131/250000)⟩,
   ⟨areaIndex (3,5,7),true,(10893/62500)⟩, ⟨areaIndex (0,1,4),true,(112623/1000000)⟩, ⟨areaIndex (2,3,7),true,(146303/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(50757/500000)⟩, ⟨areaIndex (1,5,7),true,(20917/200000)⟩, ⟨areaIndex (4,5,9),true,(114391/500000)⟩,
   ⟨areaIndex (4,5,8),true,(39/400)⟩, ⟨areaIndex (1,4,8),true,(22521/125000)⟩, ⟨areaIndex (1,4,5),true,(2186/15625)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 51,[16, 420, 26, 425, 28, 9, 62],⟨areaIndex (0,4,8),true,(2118/15625)⟩⟩, .regular ⟨.polynomial 52,[437, 421, 21, 426, 436, 10, 63],⟨areaIndex (2,4,8),true,(31703/250000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 1, 427],⟨areaIndex (0,3,4),true,(92269/250000)⟩⟩, .regular ⟨.polynomial 55,[57, 18, 436],⟨areaIndex (1,2,4),true,(177911/500000)⟩⟩,
   .regular ⟨.polynomial 64,[444, 10, 57],⟨areaIndex (1,8,9),true,(162047/500000)⟩⟩, .regular ⟨.polynomial 17,[6, 3, 430],⟨areaIndex (2,3,4),true,(92041/250000)⟩⟩,
   .regular ⟨.polynomial 65,[431, 429, 15],⟨areaIndex (3,4,5),true,(567/2000)⟩⟩, .regular ⟨.polynomial 18,[432, 20, 427],⟨areaIndex (3,4,9),true,(307031/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[38],⟨areaIndex (0,3,4),false,(346637/500000)⟩⟩, .regular ⟨.polynomial 20,[40],⟨areaIndex (0,1,4),false,(298277/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14],⟨areaIndex (1,3,4),false,(887377/1000000)⟩⟩, .regular ⟨.polynomial 21,[19],⟨areaIndex (3,4,9),false,(130271/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(130271/200000)⟩, ⟨areaIndex (1,3,4),false,(887377/1000000)⟩, ⟨areaIndex (0,1,4),false,(298277/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(346637/500000)⟩, ⟨areaIndex (3,4,9),true,(307031/1000000)⟩, ⟨areaIndex (3,4,5),true,(567/2000)⟩,
   ⟨areaIndex (2,3,4),true,(92041/250000)⟩, ⟨areaIndex (1,8,9),true,(162047/500000)⟩, ⟨areaIndex (1,2,4),true,(177911/500000)⟩,
   ⟨areaIndex (0,3,4),true,(92269/250000)⟩, ⟨areaIndex (2,4,8),true,(31703/250000)⟩, ⟨areaIndex (0,4,8),true,(2118/15625)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(286553/500000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (3,5,9),false,(596637/1000000)⟩⟩,
   .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [38, 57] ⟨areaIndex (1,2,3),true,(34347/250000)⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,5),false,(1433/2000)⟩⟩,
   .regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(157959/250000)⟩⟩, .regular ⟨.polynomial 25,[39],⟨areaIndex (2,3,4),false,(338297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[435, 23, 480, 483, 477, 40, 11],⟨areaIndex (4,5,7),true,(68721/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[436, 24, 481, 484, 53, 40, 442],⟨areaIndex (5,7,8),true,(25007/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[11, 445, 19, 22, 37, 4, 3],⟨areaIndex (2,5,8),false,(146257/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[65, 74, 475, 57, 492, 45, 470],⟨areaIndex (1,2,7),true,(1217/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[432, 455, 37, 0, 17, 57, 442],⟨areaIndex (7,8,9),true,(32437/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[12, 448, 33, 46, 37, 15],⟨areaIndex (3,8,9),true,(121227/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(121227/1000000)⟩, ⟨areaIndex (7,8,9),true,(32437/250000)⟩, ⟨areaIndex (1,2,7),true,(1217/10000)⟩,
   ⟨areaIndex (2,5,8),false,(146257/250000)⟩, ⟨areaIndex (5,7,8),true,(25007/200000)⟩, ⟨areaIndex (4,5,7),true,(68721/500000)⟩,
   ⟨areaIndex (2,3,4),false,(338297/500000)⟩, ⟨areaIndex (2,4,5),false,(157959/250000)⟩, ⟨areaIndex (2,3,5),false,(1433/2000)⟩,
   ⟨areaIndex (1,2,3),true,(34347/250000)⟩, ⟨areaIndex (3,5,9),false,(596637/1000000)⟩, ⟨areaIndex (4,5,9),false,(286553/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[67, 71, 464, 470, 28, 21, 23],⟨areaIndex (0,4,7),true,(4917/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[68, 72, 465, 471, 56, 35],⟨areaIndex (1,4,7),true,(8823/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[429, 445, 32, 33, 57, 19, 18],⟨areaIndex (3,4,7),true,(163397/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[430, 446, 33, 34, 50, 450, 3],⟨areaIndex (3,7,8),true,(29119/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[431, 447, 34, 35, 38, 37, 448],⟨areaIndex (4,7,8),true,(25491/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[70, 6, 35, 469, 497, 63, 55],⟨areaIndex (0,5,7),true,(128137/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[12, 455, 28, 31, 494, 444, 443],⟨areaIndex (0,8,9),false,(364473/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[13, 456, 29, 32, 16, 20],⟨areaIndex (1,3,8),false,(290101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[14, 457, 30, 33, 28, 63],⟨areaIndex (1,4,8),true,(18043/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[15, 458, 31, 34, 482, 439, 437],⟨areaIndex (1,8,9),false,(361459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[16, 459, 32, 35, 56, 27],⟨areaIndex (4,5,8),true,(24397/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 38, 466, 40, 506, 65, 503],⟨areaIndex (0,1,7),true,(120741/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(120741/1000000)⟩, ⟨areaIndex (4,5,8),true,(24397/250000)⟩, ⟨areaIndex (1,8,9),false,(361459/500000)⟩,
   ⟨areaIndex (1,4,8),true,(18043/100000)⟩, ⟨areaIndex (1,3,8),false,(290101/500000)⟩, ⟨areaIndex (0,8,9),false,(364473/500000)⟩,
   ⟨areaIndex (0,5,7),true,(128137/1000000)⟩, ⟨areaIndex (4,7,8),true,(25491/250000)⟩, ⟨areaIndex (3,7,8),true,(29119/250000)⟩,
   ⟨areaIndex (3,4,7),true,(163397/500000)⟩, ⟨areaIndex (1,4,7),true,(8823/62500)⟩, ⟨areaIndex (0,4,7),true,(4917/31250)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[19, 17, 467, 469, 471, 28, 48],⟨areaIndex (3,7,9),true,(36111/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[16, 17, 70, 468, 21, 460],⟨areaIndex (3,5,7),false,(28831/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[437, 3, 461, 463, 500, 13, 8],⟨areaIndex (0,7,8),true,(109057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[438, 4, 462, 464, 474, 71, 59],⟨areaIndex (2,8,9),true,(142793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[28, 460, 16, 465, 56, 499, 66],⟨areaIndex (0,5,8),true,(141243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[29, 461, 17, 466, 46, 474, 92],⟨areaIndex (2,7,8),true,(103363/1000000)⟩⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [62, 25] ⟨areaIndex (2,4,9),true,(39277/200000)⟩, .regular ⟨.polynomial 29,[483, 14],⟨areaIndex (1,3,4),true,(350907/500000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 506, 490],⟨areaIndex (0,1,3),true,(306741/1000000)⟩⟩, .regular ⟨.polynomial 31,[510, 20, 478],⟨areaIndex (0,2,4),true,(21459/62500)⟩⟩,
   .regular ⟨.polynomial 32,[508, 500, 9],⟨areaIndex (0,3,9),true,(82611/250000)⟩⟩, .regular ⟨.polynomial 33,[22, 501, 47],⟨areaIndex (0,4,9),true,(108421/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(108421/250000)⟩, ⟨areaIndex (0,3,9),true,(82611/250000)⟩, ⟨areaIndex (0,2,4),true,(21459/62500)⟩,
   ⟨areaIndex (0,1,3),true,(306741/1000000)⟩, ⟨areaIndex (1,3,4),true,(350907/500000)⟩, ⟨areaIndex (2,4,9),true,(39277/200000)⟩,
   ⟨areaIndex (2,7,8),true,(103363/1000000)⟩, ⟨areaIndex (0,5,8),true,(141243/1000000)⟩, ⟨areaIndex (2,8,9),true,(142793/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(109057/1000000)⟩, ⟨areaIndex (3,5,7),false,(28831/62500)⟩, ⟨areaIndex (3,7,9),true,(36111/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 34,[18, 502, 467],⟨areaIndex (0,5,9),true,(314137/1000000)⟩⟩, .regular ⟨.polynomial 36,[27, 23, 482],⟨areaIndex (1,2,4),true,(88967/250000)⟩⟩,
   .regular ⟨.polynomial 37,[28, 490, 8],⟨areaIndex (1,2,8),true,(318063/1000000)⟩⟩, .regular ⟨.polynomial 38,[497, 491, 23],⟨areaIndex (1,3,8),true,(75619/250000)⟩⟩,
   .regular ⟨.polynomial 40,[485, 483, 33],⟨areaIndex (2,4,5),true,(161721/500000)⟩⟩, .regular ⟨.polynomial 66,[484, 11, 33],⟨areaIndex (2,5,8),true,(160699/500000)⟩⟩,
   .regular ⟨.polynomial 57,[479, 477, 19],⟨areaIndex (3,4,5),true,(70897/250000)⟩⟩, .regular ⟨.polynomial 42,[480, 31, 475],⟨areaIndex (3,4,9),true,(307227/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[527, 515, 524, 10, 46],⟨areaIndex (0,2,5),true,(8503/62500)⟩⟩, .regular ⟨.polynomial 44,[12, 516, 525, 54, 47],⟨areaIndex (0,3,5),true,(210713/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 498, 504, 25, 26],⟨areaIndex (1,4,7),true,(70707/500000)⟩⟩, .regular ⟨.polynomial 3,[44, 3, 15, 494, 41],⟨areaIndex (1,3,9),true,(158851/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(158851/1000000)⟩, ⟨areaIndex (1,4,7),true,(70707/500000)⟩, ⟨areaIndex (0,3,5),true,(210713/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(8503/62500)⟩, ⟨areaIndex (3,4,9),true,(307227/1000000)⟩, ⟨areaIndex (3,4,5),true,(70897/250000)⟩,
   ⟨areaIndex (2,5,8),true,(160699/500000)⟩, ⟨areaIndex (2,4,5),true,(161721/500000)⟩, ⟨areaIndex (1,3,8),true,(75619/250000)⟩,
   ⟨areaIndex (1,2,8),true,(318063/1000000)⟩, ⟨areaIndex (1,2,4),true,(88967/250000)⟩, ⟨areaIndex (0,5,9),true,(314137/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 45,[8, 4, 0, 485, 49],⟨areaIndex (3,8,9),true,(121371/1000000)⟩⟩, .regular ⟨.polynomial 46,[497, 5, 496, 6, 43],⟨areaIndex (3,5,9),true,(228839/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 7, 521, 18, 53],⟨areaIndex (1,4,5),true,(70107/500000)⟩⟩, .regular ⟨.polynomial 59,[13, 488, 19, 61, 45],⟨areaIndex (1,4,8),true,(90227/500000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 489, 62, 9, 46],⟨areaIndex (4,5,8),true,(9761/100000)⟩⟩, .regular ⟨.polynomial 61,[12, 9, 22, 10, 47],⟨areaIndex (4,5,9),true,(229181/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[11, 30, 525, 512, 8, 7, 57],⟨areaIndex (1,5,7),true,(52423/500000)⟩⟩, .regular ⟨.polynomial 63,[11, 45, 24, 513, 502, 8, 49],⟨areaIndex (1,7,9),true,(25423/250000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 119, 12, 46, 8, 501, 472],⟨areaIndex (2,3,7),true,(3661/25000)⟩⟩, .regular ⟨.polynomial 48,[6, 531, 528, 515, 537, 42, 31],⟨areaIndex (0,1,4),true,(1129/10000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 532, 529, 516, 538, 43, 60],⟨areaIndex (3,5,7),true,(34921/200000)⟩⟩, .regular ⟨.polynomial 49,[530, 10, 22, 496, 23, 494, 58],⟨areaIndex (0,3,8),true,(70523/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(70523/500000)⟩, ⟨areaIndex (3,5,7),true,(34921/200000)⟩, ⟨areaIndex (0,1,4),true,(1129/10000)⟩,
   ⟨areaIndex (2,3,7),true,(3661/25000)⟩, ⟨areaIndex (1,7,9),true,(25423/250000)⟩, ⟨areaIndex (1,5,7),true,(52423/500000)⟩,
   ⟨areaIndex (4,5,9),true,(229181/1000000)⟩, ⟨areaIndex (4,5,8),true,(9761/100000)⟩, ⟨areaIndex (1,4,8),true,(90227/500000)⟩,
   ⟨areaIndex (1,4,5),true,(70107/500000)⟩, ⟨areaIndex (3,5,9),true,(228839/1000000)⟩, ⟨areaIndex (3,8,9),true,(121371/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 50,[19, 11, 92, 497, 29, 495, 59],⟨areaIndex (2,3,8),true,(4649/31250)⟩⟩, .regular ⟨.polynomial 14,[11, 506, 93, 46, 508, 54, 57],⟨areaIndex (4,7,9),true,(183587/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 494, 25, 499, 27, 9, 60],⟨areaIndex (0,4,8),true,(135871/1000000)⟩⟩, .regular ⟨.polynomial 52,[511, 495, 95, 500, 510, 10, 61],⟨areaIndex (2,4,8),true,(63441/500000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 1, 501],⟨areaIndex (0,3,4),true,(369917/1000000)⟩⟩, .regular ⟨.polynomial 55,[55, 18, 510],⟨areaIndex (1,2,4),true,(178057/500000)⟩⟩,
   .regular ⟨.polynomial 64,[518, 10, 55],⟨areaIndex (1,8,9),true,(8111/25000)⟩⟩, .regular ⟨.polynomial 17,[6, 3, 504],⟨areaIndex (2,3,4),true,(7373/20000)⟩⟩,
   .regular ⟨.polynomial 65,[505, 503, 15],⟨areaIndex (3,4,5),true,(28361/100000)⟩⟩, .regular ⟨.polynomial 18,[506, 20, 501],⟨areaIndex (3,4,9),true,(307371/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[37],⟨areaIndex (0,3,4),false,(693259/1000000)⟩⟩, .regular ⟨.polynomial 20,[39],⟨areaIndex (0,1,4),false,(149093/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(149093/500000)⟩, ⟨areaIndex (0,3,4),false,(693259/1000000)⟩, ⟨areaIndex (3,4,9),true,(307371/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(28361/100000)⟩, ⟨areaIndex (2,3,4),true,(7373/20000)⟩, ⟨areaIndex (1,8,9),true,(8111/25000)⟩,
   ⟨areaIndex (1,2,4),true,(178057/500000)⟩, ⟨areaIndex (0,3,4),true,(369917/1000000)⟩, ⟨areaIndex (2,4,8),true,(63441/500000)⟩,
   ⟨areaIndex (0,4,8),true,(135871/1000000)⟩, ⟨areaIndex (4,7,9),true,(183587/1000000)⟩, ⟨areaIndex (2,3,8),true,(4649/31250)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 20,[14],⟨areaIndex (1,3,4),false,(8871/10000)⟩⟩, .regular ⟨.polynomial 21,[19],⟨areaIndex (3,4,9),false,(162739/250000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(286383/500000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (3,5,9),false,(596527/1000000)⟩⟩,
   .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [37, 56] ⟨areaIndex (1,2,3),true,(137671/1000000)⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,5),false,(71639/100000)⟩⟩,
   .regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(12627/20000)⟩⟩, .regular ⟨.polynomial 25,[38],⟨areaIndex (2,3,4),false,(338279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[509, 23, 554, 557, 551, 39, 11],⟨areaIndex (4,5,7),true,(137457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[510, 24, 555, 558, 52, 39, 516],⟨areaIndex (5,7,8),true,(7821/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[11, 519, 19, 22, 37, 4, 3],⟨areaIndex (2,5,8),false,(116947/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[64, 72, 549, 56, 566, 44, 544],⟨areaIndex (1,2,7),true,(121713/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(121713/1000000)⟩, ⟨areaIndex (2,5,8),false,(116947/200000)⟩, ⟨areaIndex (5,7,8),true,(7821/62500)⟩,
   ⟨areaIndex (4,5,7),true,(137457/1000000)⟩, ⟨areaIndex (2,3,4),false,(338279/500000)⟩, ⟨areaIndex (2,4,5),false,(12627/20000)⟩,
   ⟨areaIndex (2,3,5),false,(71639/100000)⟩, ⟨areaIndex (1,2,3),true,(137671/1000000)⟩, ⟨areaIndex (3,5,9),false,(596527/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(286383/500000)⟩, ⟨areaIndex (3,4,9),false,(162739/250000)⟩, ⟨areaIndex (1,3,4),false,(8871/10000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[506, 529, 37, 0, 17, 56, 516],⟨areaIndex (7,8,9),true,(16227/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[12, 522, 33, 45, 37, 15],⟨areaIndex (3,8,9),true,(60729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[66, 70, 538, 544, 28, 21, 23],⟨areaIndex (0,4,7),true,(78889/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[67, 71, 539, 545, 55, 35],⟨areaIndex (1,4,7),true,(141417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[503, 519, 32, 33, 56, 19, 18],⟨areaIndex (3,4,7),true,(163467/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[504, 520, 33, 34, 49, 524, 3],⟨areaIndex (3,7,8),true,(58259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[505, 521, 34, 35, 38, 37, 522],⟨areaIndex (4,7,8),true,(20401/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[69, 6, 35, 543, 571, 62, 54],⟨areaIndex (0,5,7),true,(64117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[12, 529, 28, 31, 568, 518, 517],⟨areaIndex (0,8,9),false,(22779/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[13, 530, 29, 32, 16, 20],⟨areaIndex (1,3,8),false,(144967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[14, 531, 30, 33, 28, 62],⟨areaIndex (1,4,8),true,(18057/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[15, 532, 31, 34, 556, 513, 511],⟨areaIndex (1,8,9),false,(722889/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(722889/1000000)⟩, ⟨areaIndex (1,4,8),true,(18057/100000)⟩, ⟨areaIndex (1,3,8),false,(144967/250000)⟩,
   ⟨areaIndex (0,8,9),false,(22779/31250)⟩, ⟨areaIndex (0,5,7),true,(64117/500000)⟩, ⟨areaIndex (4,7,8),true,(20401/200000)⟩,
   ⟨areaIndex (3,7,8),true,(58259/500000)⟩, ⟨areaIndex (3,4,7),true,(163467/500000)⟩, ⟨areaIndex (1,4,7),true,(141417/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(78889/500000)⟩, ⟨areaIndex (3,8,9),true,(60729/500000)⟩, ⟨areaIndex (7,8,9),true,(16227/125000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[16, 533, 32, 35, 55, 27],⟨areaIndex (4,5,8),true,(6103/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 38, 540, 40, 580, 64, 577],⟨areaIndex (0,1,7),true,(120747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[19, 17, 541, 543, 545, 28, 48],⟨areaIndex (3,7,9),true,(144587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[16, 17, 69, 542, 21, 534],⟨areaIndex (3,5,7),false,(14407/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[511, 3, 535, 537, 574, 13, 8],⟨areaIndex (0,7,8),true,(54571/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[512, 4, 536, 538, 548, 70, 133],⟨areaIndex (2,8,9),true,(7141/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[28, 534, 16, 539, 56, 573, 65],⟨areaIndex (0,5,8),true,(14141/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[29, 535, 17, 540, 46, 548, 166],⟨areaIndex (2,7,8),true,(103389/1000000)⟩⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [136, 25] ⟨areaIndex (2,4,9),true,(196463/1000000)⟩, .regular ⟨.polynomial 29,[557, 14],⟨areaIndex (1,3,4),true,(140371/200000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 580, 564],⟨areaIndex (0,1,3),true,(306747/1000000)⟩⟩, .regular ⟨.polynomial 31,[584, 20, 552],⟨areaIndex (0,2,4),true,(171889/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(171889/500000)⟩, ⟨areaIndex (0,1,3),true,(306747/1000000)⟩, ⟨areaIndex (1,3,4),true,(140371/200000)⟩,
   ⟨areaIndex (2,4,9),true,(196463/1000000)⟩, ⟨areaIndex (2,7,8),true,(103389/1000000)⟩, ⟨areaIndex (0,5,8),true,(14141/100000)⟩,
   ⟨areaIndex (2,8,9),true,(7141/50000)⟩, ⟨areaIndex (0,7,8),true,(54571/500000)⟩, ⟨areaIndex (3,5,7),false,(14407/31250)⟩,
   ⟨areaIndex (3,7,9),true,(144587/1000000)⟩, ⟨areaIndex (0,1,7),true,(120747/1000000)⟩, ⟨areaIndex (4,5,8),true,(6103/62500)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 32,[582, 574, 9],⟨areaIndex (0,3,9),true,(330587/1000000)⟩⟩, .regular ⟨.polynomial 33,[22, 575, 47],⟨areaIndex (0,4,9),true,(86873/200000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 576, 541],⟨areaIndex (0,5,9),true,(157117/500000)⟩⟩, .regular ⟨.polynomial 36,[27, 23, 556],⟨areaIndex (1,2,4),true,(35613/100000)⟩⟩,
   .regular ⟨.polynomial 37,[28, 564, 8],⟨areaIndex (1,2,8),true,(159051/500000)⟩⟩, .regular ⟨.polynomial 38,[571, 565, 23],⟨areaIndex (1,3,8),true,(151259/500000)⟩⟩,
   .regular ⟨.polynomial 40,[559, 557, 33],⟨areaIndex (2,4,5),true,(323457/1000000)⟩⟩, .regular ⟨.polynomial 66,[558, 11, 33],⟨areaIndex (2,5,8),true,(12861/40000)⟩⟩,
   .regular ⟨.polynomial 57,[553, 551, 19],⟨areaIndex (3,4,5),true,(4432/15625)⟩⟩, .regular ⟨.polynomial 42,[554, 31, 549],⟨areaIndex (3,4,9),true,(153729/500000)⟩⟩,
   .regular ⟨.polynomial 43,[601, 589, 598, 10, 46],⟨areaIndex (0,2,5),true,(4257/31250)⟩⟩, .regular ⟨.polynomial 44,[12, 590, 599, 54, 47],⟨areaIndex (0,3,5),true,(211041/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(211041/1000000)⟩, ⟨areaIndex (0,2,5),true,(4257/31250)⟩, ⟨areaIndex (3,4,9),true,(153729/500000)⟩,
   ⟨areaIndex (3,4,5),true,(4432/15625)⟩, ⟨areaIndex (2,5,8),true,(12861/40000)⟩, ⟨areaIndex (2,4,5),true,(323457/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(151259/500000)⟩, ⟨areaIndex (1,2,8),true,(159051/500000)⟩, ⟨areaIndex (1,2,4),true,(35613/100000)⟩,
   ⟨areaIndex (0,5,9),true,(157117/500000)⟩, ⟨areaIndex (0,4,9),true,(86873/200000)⟩, ⟨areaIndex (0,3,9),true,(330587/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 2,[14, 572, 578, 25, 26],⟨areaIndex (1,4,7),true,(35381/250000)⟩⟩, .regular ⟨.polynomial 3,[44, 3, 15, 568, 41],⟨areaIndex (1,3,9),true,(159041/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 4, 0, 559, 49],⟨areaIndex (3,8,9),true,(60761/500000)⟩⟩, .regular ⟨.polynomial 46,[571, 5, 570, 6, 43],⟨areaIndex (3,5,9),true,(114501/500000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 7, 595, 18, 53],⟨areaIndex (1,4,5),true,(70173/500000)⟩⟩, .regular ⟨.polynomial 59,[13, 562, 19, 61, 45],⟨areaIndex (1,4,8),true,(9029/50000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 563, 62, 9, 46],⟨areaIndex (4,5,8),true,(48829/500000)⟩⟩, .regular ⟨.polynomial 61,[12, 9, 22, 10, 47],⟨areaIndex (4,5,9),true,(2867/12500)⟩⟩,
   .regular ⟨.polynomial 62,[11, 30, 599, 586, 8, 7, 57],⟨areaIndex (1,5,7),true,(52481/500000)⟩⟩, .regular ⟨.polynomial 63,[11, 45, 24, 587, 576, 8, 49],⟨areaIndex (1,7,9),true,(101771/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[24, 193, 12, 46, 8, 575, 546],⟨areaIndex (2,3,7),true,(146501/1000000)⟩⟩, .regular ⟨.polynomial 48,[6, 605, 602, 589, 611, 42, 31],⟨areaIndex (0,1,4),true,(56511/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(56511/500000)⟩, ⟨areaIndex (2,3,7),true,(146501/1000000)⟩, ⟨areaIndex (1,7,9),true,(101771/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(52481/500000)⟩, ⟨areaIndex (4,5,9),true,(2867/12500)⟩, ⟨areaIndex (4,5,8),true,(48829/500000)⟩,
   ⟨areaIndex (1,4,8),true,(9029/50000)⟩, ⟨areaIndex (1,4,5),true,(70173/500000)⟩, ⟨areaIndex (3,5,9),true,(114501/500000)⟩,
   ⟨areaIndex (3,8,9),true,(60761/500000)⟩, ⟨areaIndex (1,3,9),true,(159041/1000000)⟩, ⟨areaIndex (1,4,7),true,(35381/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 48,[7, 606, 603, 590, 612, 43, 60],⟨areaIndex (3,5,7),true,(174743/1000000)⟩⟩, .regular ⟨.polynomial 49,[604, 10, 22, 570, 23, 568, 58],⟨areaIndex (0,3,8),true,(141281/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 11, 166, 571, 29, 569, 59],⟨areaIndex (2,3,8),true,(74479/500000)⟩⟩, .regular ⟨.polynomial 14,[11, 580, 167, 46, 582, 54, 57],⟨areaIndex (4,7,9),true,(11481/62500)⟩⟩,
   .regular ⟨.polynomial 51,[16, 568, 25, 573, 27, 9, 60],⟨areaIndex (0,4,8),true,(34003/250000)⟩⟩, .regular ⟨.polynomial 52,[585, 569, 169, 574, 584, 10, 61],⟨areaIndex (2,4,8),true,(126913/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 1, 575],⟨areaIndex (0,3,4),true,(370293/1000000)⟩⟩, .regular ⟨.polynomial 55,[55, 18, 584],⟨areaIndex (1,2,4),true,(356237/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[592, 10, 55],⟨areaIndex (1,8,9),true,(324587/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 3, 578],⟨areaIndex (2,3,4),true,(368871/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[579, 577, 15],⟨areaIndex (3,4,5),true,(141829/500000)⟩⟩, .regular ⟨.polynomial 18,[580, 20, 575],⟨areaIndex (3,4,9),true,(153761/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(153761/500000)⟩, ⟨areaIndex (3,4,5),true,(141829/500000)⟩, ⟨areaIndex (2,3,4),true,(368871/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(324587/1000000)⟩, ⟨areaIndex (1,2,4),true,(356237/1000000)⟩, ⟨areaIndex (0,3,4),true,(370293/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(126913/1000000)⟩, ⟨areaIndex (0,4,8),true,(34003/250000)⟩, ⟨areaIndex (4,7,9),true,(11481/62500)⟩,
   ⟨areaIndex (2,3,8),true,(74479/500000)⟩, ⟨areaIndex (0,3,8),true,(141281/1000000)⟩, ⟨areaIndex (3,5,7),true,(174743/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 19,[37],⟨areaIndex (0,3,4),false,(693253/1000000)⟩⟩, .regular ⟨.polynomial 20,[39],⟨areaIndex (0,1,4),false,(59629/200000)⟩⟩,
   .regular ⟨.polynomial 20,[14],⟨areaIndex (1,3,4),false,(443489/500000)⟩⟩, .regular ⟨.polynomial 21,[19],⟨areaIndex (3,4,9),false,(650777/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (4,5,9),false,(114523/200000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (3,5,9),false,(596479/1000000)⟩⟩,
   .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [37, 56] ⟨areaIndex (1,2,3),true,(137791/1000000)⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,5),false,(358171/500000)⟩⟩,
   .regular ⟨.polynomial 25,[10],⟨areaIndex (2,4,5),false,(631129/1000000)⟩⟩, .regular ⟨.polynomial 25,[38],⟨areaIndex (2,3,4),false,(676543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[583, 23, 628, 631, 625, 39, 11],⟨areaIndex (4,5,7),true,(17183/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[584, 24, 629, 632, 52, 39, 590],⟨areaIndex (5,7,8),true,(125181/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(125181/1000000)⟩, ⟨areaIndex (4,5,7),true,(17183/125000)⟩, ⟨areaIndex (2,3,4),false,(676543/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(631129/1000000)⟩, ⟨areaIndex (2,3,5),false,(358171/500000)⟩, ⟨areaIndex (1,2,3),true,(137791/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(596479/1000000)⟩, ⟨areaIndex (4,5,9),false,(114523/200000)⟩, ⟨areaIndex (3,4,9),false,(650777/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(443489/500000)⟩, ⟨areaIndex (0,1,4),false,(59629/200000)⟩, ⟨areaIndex (0,3,4),false,(693253/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[11, 593, 19, 22, 37, 4, 3],⟨areaIndex (2,5,8),false,(116921/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[64, 72, 623, 56, 640, 44, 618],⟨areaIndex (1,2,7),true,(121719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[580, 603, 37, 0, 17, 56, 590],⟨areaIndex (7,8,9),true,(64923/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[12, 596, 33, 45, 37, 15],⟨areaIndex (3,8,9),true,(3039/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[66, 70, 612, 618, 28, 21, 23],⟨areaIndex (0,4,7),true,(15797/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[67, 71, 613, 619, 55, 35],⟨areaIndex (1,4,7),true,(70763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[577, 593, 32, 33, 56, 19, 18],⟨areaIndex (3,4,7),true,(65399/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[578, 594, 33, 34, 49, 598, 3],⟨areaIndex (3,7,8),true,(14567/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[579, 595, 34, 35, 38, 37, 596],⟨areaIndex (4,7,8),true,(102023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[69, 6, 35, 617, 645, 62, 54],⟨areaIndex (0,5,7),true,(128277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[12, 603, 28, 31, 642, 592, 591],⟨areaIndex (0,8,9),false,(728921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[13, 604, 29, 32, 16, 20],⟨areaIndex (1,3,8),false,(289861/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(289861/500000)⟩, ⟨areaIndex (0,8,9),false,(728921/1000000)⟩, ⟨areaIndex (0,5,7),true,(128277/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(102023/1000000)⟩, ⟨areaIndex (3,7,8),true,(14567/125000)⟩, ⟨areaIndex (3,4,7),true,(65399/200000)⟩,
   ⟨areaIndex (1,4,7),true,(70763/500000)⟩, ⟨areaIndex (0,4,7),true,(15797/100000)⟩, ⟨areaIndex (3,8,9),true,(3039/25000)⟩,
   ⟨areaIndex (7,8,9),true,(64923/500000)⟩, ⟨areaIndex (1,2,7),true,(121719/1000000)⟩, ⟨areaIndex (2,5,8),false,(116921/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[14, 605, 30, 33, 28, 62],⟨areaIndex (1,4,8),true,(18063/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[15, 606, 31, 34, 630, 587, 585],⟨areaIndex (1,8,9),false,(722877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[16, 607, 32, 35, 55, 27],⟨areaIndex (4,5,8),true,(3907/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 38, 614, 40, 654, 64, 651],⟨areaIndex (0,1,7),true,(120749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[19, 17, 615, 617, 619, 28, 48],⟨areaIndex (3,7,9),true,(144651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[16, 17, 69, 616, 21, 608],⟨areaIndex (3,5,7),false,(57613/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[585, 3, 609, 611, 648, 13, 8],⟨areaIndex (0,7,8),true,(5459/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[586, 4, 610, 612, 622, 70, 207],⟨areaIndex (2,8,9),true,(142833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[28, 608, 16, 613, 56, 647, 65],⟨areaIndex (0,5,8),true,(35371/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[29, 609, 17, 614, 46, 622, 240],⟨areaIndex (2,7,8),true,(517/5000)⟩⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [210, 25] ⟨areaIndex (2,4,9),true,(196499/1000000)⟩, .regular ⟨.polynomial 29,[631, 14],⟨areaIndex (1,3,4),true,(701873/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(701873/1000000)⟩, ⟨areaIndex (2,4,9),true,(196499/1000000)⟩, ⟨areaIndex (2,7,8),true,(517/5000)⟩,
   ⟨areaIndex (0,5,8),true,(35371/250000)⟩, ⟨areaIndex (2,8,9),true,(142833/1000000)⟩, ⟨areaIndex (0,7,8),true,(5459/50000)⟩,
   ⟨areaIndex (3,5,7),false,(57613/125000)⟩, ⟨areaIndex (3,7,9),true,(144651/1000000)⟩, ⟨areaIndex (0,1,7),true,(120749/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(3907/40000)⟩, ⟨areaIndex (1,8,9),false,(722877/1000000)⟩, ⟨areaIndex (1,4,8),true,(18063/100000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 30,[8, 654, 638],⟨areaIndex (0,1,3),true,(306749/1000000)⟩⟩, .regular ⟨.polynomial 31,[658, 20, 626],⟨areaIndex (0,2,4),true,(34397/100000)⟩⟩,
   .regular ⟨.polynomial 32,[656, 648, 9],⟨areaIndex (0,3,9),true,(330651/1000000)⟩⟩, .regular ⟨.polynomial 33,[22, 649, 47],⟨areaIndex (0,4,9),true,(217333/500000)⟩⟩,
   .regular ⟨.polynomial 34,[18, 650, 615],⟨areaIndex (0,5,9),true,(314277/1000000)⟩⟩, .regular ⟨.polynomial 36,[27, 23, 630],⟨areaIndex (1,2,4),true,(71249/200000)⟩⟩,
   .regular ⟨.polynomial 37,[28, 638, 8],⟨areaIndex (1,2,8),true,(318119/1000000)⟩⟩, .regular ⟨.polynomial 38,[645, 639, 23],⟨areaIndex (1,3,8),true,(37817/125000)⟩⟩,
   .regular ⟨.polynomial 40,[633, 631, 33],⟨areaIndex (2,4,5),true,(40433/125000)⟩⟩, .regular ⟨.polynomial 66,[632, 11, 33],⟨areaIndex (2,5,8),true,(321581/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[627, 625, 19],⟨areaIndex (3,4,5),true,(11347/40000)⟩⟩, .regular ⟨.polynomial 42,[628, 31, 623],⟨areaIndex (3,4,9),true,(7689/25000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(7689/25000)⟩, ⟨areaIndex (3,4,5),true,(11347/40000)⟩, ⟨areaIndex (2,5,8),true,(321581/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(40433/125000)⟩, ⟨areaIndex (1,3,8),true,(37817/125000)⟩, ⟨areaIndex (1,2,8),true,(318119/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(71249/200000)⟩, ⟨areaIndex (0,5,9),true,(314277/1000000)⟩, ⟨areaIndex (0,4,9),true,(217333/500000)⟩,
   ⟨areaIndex (0,3,9),true,(330651/1000000)⟩, ⟨areaIndex (0,2,4),true,(34397/100000)⟩, ⟨areaIndex (0,1,3),true,(306749/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 43,[675, 663, 672, 10, 46],⟨areaIndex (0,2,5),true,(136303/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 664, 673, 54, 47],⟨areaIndex (0,3,5),true,(52797/250000)⟩⟩,
   .regular ⟨.polynomial 2,[14, 646, 652, 25, 26],⟨areaIndex (1,4,7),true,(35393/250000)⟩⟩, .regular ⟨.polynomial 3,[44, 3, 15, 642, 41],⟨areaIndex (1,3,9),true,(79561/500000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 4, 0, 633, 49],⟨areaIndex (3,8,9),true,(30397/250000)⟩⟩, .regular ⟨.polynomial 46,[645, 5, 644, 6, 43],⟨areaIndex (3,5,9),true,(114537/500000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 7, 669, 18, 53],⟨areaIndex (1,4,5),true,(35101/250000)⟩⟩, .regular ⟨.polynomial 59,[13, 636, 19, 61, 45],⟨areaIndex (1,4,8),true,(36127/200000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 637, 62, 9, 46],⟨areaIndex (4,5,8),true,(97679/1000000)⟩⟩, .regular ⟨.polynomial 61,[12, 9, 22, 10, 47],⟨areaIndex (4,5,9),true,(717/3125)⟩⟩,
   .regular ⟨.polynomial 62,[11, 30, 673, 660, 8, 7, 57],⟨areaIndex (1,5,7),true,(105013/1000000)⟩⟩, .regular ⟨.polynomial 63,[11, 45, 24, 661, 650, 8, 49],⟨areaIndex (1,7,9),true,(50903/500000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(50903/500000)⟩, ⟨areaIndex (1,5,7),true,(105013/1000000)⟩, ⟨areaIndex (4,5,9),true,(717/3125)⟩,
   ⟨areaIndex (4,5,8),true,(97679/1000000)⟩, ⟨areaIndex (1,4,8),true,(36127/200000)⟩, ⟨areaIndex (1,4,5),true,(35101/250000)⟩,
   ⟨areaIndex (3,5,9),true,(114537/500000)⟩, ⟨areaIndex (3,8,9),true,(30397/250000)⟩, ⟨areaIndex (1,3,9),true,(79561/500000)⟩,
   ⟨areaIndex (1,4,7),true,(35393/250000)⟩, ⟨areaIndex (0,3,5),true,(52797/250000)⟩, ⟨areaIndex (0,2,5),true,(136303/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 13,[24, 267, 12, 46, 8, 649, 620],⟨areaIndex (2,3,7),true,(146527/1000000)⟩⟩, .regular ⟨.polynomial 48,[6, 679, 676, 663, 685, 42, 31],⟨areaIndex (0,1,4),true,(4523/40000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 680, 677, 664, 686, 43, 60],⟨areaIndex (3,5,7),true,(43701/250000)⟩⟩, .regular ⟨.polynomial 49,[678, 10, 22, 644, 23, 642, 58],⟨areaIndex (0,3,8),true,(28277/200000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 11, 240, 645, 29, 643, 59],⟨areaIndex (2,3,8),true,(74521/500000)⟩⟩, .regular ⟨.polynomial 14,[11, 654, 241, 46, 656, 54, 57],⟨areaIndex (4,7,9),true,(2871/15625)⟩⟩,
   .regular ⟨.polynomial 51,[16, 642, 25, 647, 27, 9, 60],⟨areaIndex (0,4,8),true,(5443/40000)⟩⟩, .regular ⟨.polynomial 52,[659, 643, 243, 648, 658, 10, 61],⟨areaIndex (2,4,8),true,(126927/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[4, 1, 649],⟨areaIndex (0,3,4),true,(18523/50000)⟩⟩, .regular ⟨.polynomial 55,[55, 18, 658],⟨areaIndex (1,2,4),true,(356291/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[666, 10, 55],⟨areaIndex (1,8,9),true,(81163/250000)⟩⟩, .regular ⟨.polynomial 17,[6, 3, 652],⟨areaIndex (2,3,4),true,(368969/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(368969/1000000)⟩, ⟨areaIndex (1,8,9),true,(81163/250000)⟩, ⟨areaIndex (1,2,4),true,(356291/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(18523/50000)⟩, ⟨areaIndex (2,4,8),true,(126927/1000000)⟩, ⟨areaIndex (0,4,8),true,(5443/40000)⟩,
   ⟨areaIndex (4,7,9),true,(2871/15625)⟩, ⟨areaIndex (2,3,8),true,(74521/500000)⟩, ⟨areaIndex (0,3,8),true,(28277/200000)⟩,
   ⟨areaIndex (3,5,7),true,(43701/250000)⟩, ⟨areaIndex (0,1,4),true,(4523/40000)⟩, ⟨areaIndex (2,3,7),true,(146527/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 65,[653, 651, 15],⟨areaIndex (3,4,5),true,(283679/1000000)⟩⟩, .regular ⟨.polynomial 18,[654, 20, 649],⟨areaIndex (3,4,9),true,(76897/250000)⟩⟩,
   .regular ⟨.polynomial 19,[37],⟨areaIndex (0,3,4),false,(693251/1000000)⟩⟩, .regular ⟨.polynomial 20,[39],⟨areaIndex (0,1,4),false,(298127/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14],⟨areaIndex (1,3,4),false,(35477/40000)⟩⟩, .regular ⟨.polynomial 67,[32],⟨areaIndex (2,4,9),false,(84567/125000)⟩⟩,
   .regular ⟨.polynomial 21,[20],⟨areaIndex (3,4,9),false,(650697/1000000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (4,5,9),false,(572549/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (3,5,9),false,(298229/500000)⟩⟩, .support 56 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [38, 57] ⟨areaIndex (1,2,3),true,(34461/250000)⟩,
   .regular ⟨.polynomial 24,[9],⟨areaIndex (2,3,5),false,(716321/1000000)⟩⟩, .regular ⟨.polynomial 25,[11],⟨areaIndex (2,4,5),false,(631031/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(631031/1000000)⟩, ⟨areaIndex (2,3,5),false,(716321/1000000)⟩, ⟨areaIndex (1,2,3),true,(34461/250000)⟩,
   ⟨areaIndex (3,5,9),false,(298229/500000)⟩, ⟨areaIndex (4,5,9),false,(572549/1000000)⟩, ⟨areaIndex (3,4,9),false,(650697/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(84567/125000)⟩, ⟨areaIndex (1,3,4),false,(35477/40000)⟩, ⟨areaIndex (0,1,4),false,(298127/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(693251/1000000)⟩, ⟨areaIndex (3,4,9),true,(76897/250000)⟩, ⟨areaIndex (3,4,5),true,(283679/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 25,[39],⟨areaIndex (2,3,4),false,(84567/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[658, 24, 703, 706, 700, 40, 12],⟨areaIndex (4,5,7),true,(137467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[659, 25, 704, 707, 53, 40, 665],⟨areaIndex (5,7,8),true,(313/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[12, 668, 20, 23, 38, 4, 3],⟨areaIndex (2,5,8),false,(584547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[65, 73, 698, 57, 715, 45, 693],⟨areaIndex (1,2,7),true,(121721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[655, 678, 38, 0, 18, 57, 665],⟨areaIndex (7,8,9),true,(129859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[13, 671, 34, 46, 38, 16],⟨areaIndex (3,8,9),true,(24321/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[67, 71, 687, 693, 29, 22, 24],⟨areaIndex (0,4,7),true,(79027/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[68, 72, 688, 694, 56, 36],⟨areaIndex (1,4,7),true,(141573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[652, 668, 33, 34, 57, 20, 19],⟨areaIndex (3,4,7),true,(163511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[653, 669, 34, 35, 50, 673, 3],⟨areaIndex (3,7,8),true,(23309/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[654, 670, 35, 36, 39, 38, 671],⟨areaIndex (4,7,8),true,(10203/100000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(10203/100000)⟩, ⟨areaIndex (3,7,8),true,(23309/200000)⟩, ⟨areaIndex (3,4,7),true,(163511/500000)⟩,
   ⟨areaIndex (1,4,7),true,(141573/1000000)⟩, ⟨areaIndex (0,4,7),true,(79027/500000)⟩, ⟨areaIndex (3,8,9),true,(24321/200000)⟩,
   ⟨areaIndex (7,8,9),true,(129859/1000000)⟩, ⟨areaIndex (1,2,7),true,(121721/1000000)⟩, ⟨areaIndex (2,5,8),false,(584547/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(313/2500)⟩, ⟨areaIndex (4,5,7),true,(137467/1000000)⟩, ⟨areaIndex (2,3,4),false,(84567/125000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[70, 6, 36, 692, 720, 63, 55],⟨areaIndex (0,5,7),true,(16037/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[12, 678, 29, 32, 717, 667, 666],⟨areaIndex (0,8,9),false,(728917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[13, 679, 30, 33, 665, 664],⟨areaIndex (1,2,8),false,(81733/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[14, 680, 31, 34, 17, 22],⟨areaIndex (1,3,8),false,(579657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[15, 681, 32, 35, 30, 64],⟨areaIndex (1,4,8),true,(90329/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,9, true⟩,[16, 682, 33, 36, 706, 663, 661],⟨areaIndex (1,8,9),false,(722871/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,9, true⟩,[17, 683, 34, 37, 658, 24],⟨areaIndex (2,8,9),false,(536059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[18, 684, 35, 38, 58, 30],⟨areaIndex (4,5,8),true,(48843/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[21, 41, 691, 43, 731, 67, 728],⟨areaIndex (0,1,7),true,(120751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[21, 19, 692, 694, 696, 31, 51],⟨areaIndex (3,7,9),true,(144679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[18, 19, 72, 693, 23, 685],⟨areaIndex (3,5,7),false,(460851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[662, 3, 686, 688, 725, 15, 10],⟨areaIndex (0,7,8),true,(109197/1000000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(109197/1000000)⟩, ⟨areaIndex (3,5,7),false,(460851/1000000)⟩, ⟨areaIndex (3,7,9),true,(144679/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(120751/1000000)⟩, ⟨areaIndex (4,5,8),true,(48843/500000)⟩, ⟨areaIndex (2,8,9),false,(536059/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(722871/1000000)⟩, ⟨areaIndex (1,4,8),true,(90329/500000)⟩, ⟨areaIndex (1,3,8),false,(579657/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(81733/125000)⟩, ⟨areaIndex (0,8,9),false,(728917/1000000)⟩, ⟨areaIndex (0,5,7),true,(16037/125000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[663, 4, 687, 689, 699, 73, 284],⟨areaIndex (2,8,9),true,(142839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[30, 685, 18, 690, 59, 724, 68],⟨areaIndex (0,5,8),true,(141517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[31, 686, 19, 691, 49, 699, 317],⟨areaIndex (2,7,8),true,(20681/200000)⟩⟩, .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [287, 27] ⟨areaIndex (2,4,9),true,(39303/200000)⟩,
   .regular ⟨.polynomial 29,[708, 16],⟨areaIndex (1,3,4),true,(17547/25000)⟩⟩, .regular ⟨.polynomial 29,[36, 709],⟨areaIndex (4,7,8),false,(11483/40000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 732, 716],⟨areaIndex (0,1,3),true,(306751/1000000)⟩⟩, .regular ⟨.polynomial 31,[736, 23, 704],⟨areaIndex (0,2,4),true,(172027/500000)⟩⟩,
   .regular ⟨.polynomial 32,[734, 726, 10],⟨areaIndex (0,3,9),true,(330679/1000000)⟩⟩, .regular ⟨.polynomial 33,[25, 727, 51],⟨areaIndex (0,4,9),true,(217399/500000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 728, 693],⟨areaIndex (0,5,9),true,(39287/125000)⟩⟩, .regular ⟨.polynomial 36,[30, 26, 708],⟨areaIndex (1,2,4),true,(178147/500000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(178147/500000)⟩, ⟨areaIndex (0,5,9),true,(39287/125000)⟩, ⟨areaIndex (0,4,9),true,(217399/500000)⟩,
   ⟨areaIndex (0,3,9),true,(330679/1000000)⟩, ⟨areaIndex (0,2,4),true,(172027/500000)⟩, ⟨areaIndex (0,1,3),true,(306751/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(11483/40000)⟩, ⟨areaIndex (1,3,4),true,(17547/25000)⟩, ⟨areaIndex (2,4,9),true,(39303/200000)⟩,
   ⟨areaIndex (2,7,8),true,(20681/200000)⟩, ⟨areaIndex (0,5,8),true,(141517/1000000)⟩, ⟨areaIndex (2,8,9),true,(142839/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 37,[31, 716, 9],⟨areaIndex (1,2,8),true,(159063/500000)⟩⟩, .regular ⟨.polynomial 38,[723, 717, 26],⟨areaIndex (1,3,8),true,(60509/200000)⟩⟩,
   .regular ⟨.polynomial 40,[711, 709, 36],⟨areaIndex (2,4,5),true,(323467/1000000)⟩⟩, .regular ⟨.polynomial 66,[710, 12, 36],⟨areaIndex (2,5,8),true,(64321/200000)⟩⟩,
   .regular ⟨.polynomial 57,[705, 703, 20],⟨areaIndex (3,4,5),true,(141843/500000)⟩⟩, .regular ⟨.polynomial 42,[706, 34, 701],⟨areaIndex (3,4,9),true,(61521/200000)⟩⟩,
   .regular ⟨.polynomial 43,[753, 741, 750, 10, 50],⟨areaIndex (0,2,5),true,(136337/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 742, 751, 58, 51],⟨areaIndex (0,3,5),true,(105627/500000)⟩⟩,
   .regular ⟨.polynomial 68,[755, 73, 752, 8, 52],⟨areaIndex (1,2,5),true,(154943/1000000)⟩⟩, .regular ⟨.polynomial 2,[16, 725, 731, 28, 29],⟨areaIndex (1,4,7),true,(70797/500000)⟩⟩,
   .regular ⟨.polynomial 3,[48, 4, 17, 721, 45],⟨areaIndex (1,3,9),true,(79579/500000)⟩⟩, .regular ⟨.polynomial 45,[9, 5, 0, 712, 54],⟨areaIndex (3,8,9),true,(60809/500000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(60809/500000)⟩, ⟨areaIndex (1,3,9),true,(79579/500000)⟩, ⟨areaIndex (1,4,7),true,(70797/500000)⟩,
   ⟨areaIndex (1,2,5),true,(154943/1000000)⟩, ⟨areaIndex (0,3,5),true,(105627/500000)⟩, ⟨areaIndex (0,2,5),true,(136337/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(61521/200000)⟩, ⟨areaIndex (3,4,5),true,(141843/500000)⟩, ⟨areaIndex (2,5,8),true,(64321/200000)⟩,
   ⟨areaIndex (2,4,5),true,(323467/1000000)⟩, ⟨areaIndex (1,3,8),true,(60509/200000)⟩, ⟨areaIndex (1,2,8),true,(159063/500000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 46,[724, 6, 723, 7, 47],⟨areaIndex (3,5,9),true,(114553/500000)⟩⟩, .regular ⟨.polynomial 6,[71, 8, 748, 20, 58],⟨areaIndex (1,4,5),true,(140429/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[14, 715, 21, 66, 49],⟨areaIndex (1,4,8),true,(180659/1000000)⟩⟩, .regular ⟨.polynomial 60,[12, 716, 67, 10, 50],⟨areaIndex (4,5,8),true,(12211/125000)⟩⟩,
   .regular ⟨.polynomial 61,[13, 10, 24, 11, 51],⟨areaIndex (4,5,9),true,(9179/40000)⟩⟩, .regular ⟨.polynomial 62,[12, 32, 752, 739, 9, 7, 62],⟨areaIndex (1,5,7),true,(26259/250000)⟩⟩,
   .regular ⟨.polynomial 63,[12, 49, 26, 740, 729, 8, 53],⟨areaIndex (1,7,9),true,(101821/1000000)⟩⟩, .regular ⟨.polynomial 69,[26, 315, 13, 10, 8, 16, 56],⟨areaIndex (1,4,9),true,(430673/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[27, 347, 14, 51, 9, 729, 700],⟨areaIndex (2,3,7),true,(146539/1000000)⟩⟩, .regular ⟨.polynomial 48,[7, 759, 756, 743, 765, 47, 34],⟨areaIndex (0,1,4),true,(113099/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 760, 757, 744, 766, 48, 66],⟨areaIndex (3,5,7),true,(174831/1000000)⟩⟩, .regular ⟨.polynomial 49,[758, 11, 24, 724, 25, 722, 63],⟨areaIndex (0,3,8),true,(141431/1000000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(141431/1000000)⟩, ⟨areaIndex (3,5,7),true,(174831/1000000)⟩, ⟨areaIndex (0,1,4),true,(113099/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(146539/1000000)⟩, ⟨areaIndex (1,4,9),true,(430673/1000000)⟩, ⟨areaIndex (1,7,9),true,(101821/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(26259/250000)⟩, ⟨areaIndex (4,5,9),true,(9179/40000)⟩, ⟨areaIndex (4,5,8),true,(12211/125000)⟩,
   ⟨areaIndex (1,4,8),true,(180659/1000000)⟩, ⟨areaIndex (1,4,5),true,(140429/1000000)⟩, ⟨areaIndex (3,5,9),true,(114553/500000)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 50,[21, 12, 320, 725, 32, 723, 64],⟨areaIndex (2,3,8),true,(149079/1000000)⟩⟩, .regular ⟨.polynomial 14,[12, 734, 321, 51, 736, 59, 62],⟨areaIndex (4,7,9),true,(36753/200000)⟩⟩,
   .regular ⟨.polynomial 51,[18, 722, 27, 727, 29, 10, 65],⟨areaIndex (0,4,8),true,(68051/500000)⟩⟩, .regular ⟨.polynomial 52,[739, 723, 323, 728, 738, 11, 66],⟨areaIndex (2,4,8),true,(31733/250000)⟩⟩,
   .regular ⟨.polynomial 70,[22, 24, 36, 727, 739, 12, 63],⟨areaIndex (5,8,9),true,(46667/250000)⟩⟩, .regular ⟨.polynomial 53,[5, 2, 730],⟨areaIndex (0,3,4),true,(370533/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[58, 760, 4],⟨areaIndex (0,4,9),true,(434819/1000000)⟩⟩, .regular ⟨.polynomial 55,[62, 21, 740],⟨areaIndex (1,2,4),true,(71263/200000)⟩⟩,
   .regular ⟨.polynomial 71,[14, 13, 727],⟨areaIndex (1,5,9),true,(299857/1000000)⟩⟩, .regular ⟨.polynomial 64,[749, 14, 63],⟨areaIndex (1,8,9),true,(8117/25000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 6, 735],⟨areaIndex (2,3,4),true,(369011/1000000)⟩⟩, .regular ⟨.polynomial 65,[736, 734, 19],⟨areaIndex (3,4,5),true,(35461/125000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(35461/125000)⟩, ⟨areaIndex (2,3,4),true,(369011/1000000)⟩, ⟨areaIndex (1,8,9),true,(8117/25000)⟩,
   ⟨areaIndex (1,5,9),true,(299857/1000000)⟩, ⟨areaIndex (1,2,4),true,(71263/200000)⟩, ⟨areaIndex (0,4,9),true,(434819/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(370533/1000000)⟩, ⟨areaIndex (5,8,9),true,(46667/250000)⟩, ⟨areaIndex (2,4,8),true,(31733/250000)⟩,
   ⟨areaIndex (0,4,8),true,(68051/500000)⟩, ⟨areaIndex (4,7,9),true,(36753/200000)⟩, ⟨areaIndex (2,3,8),true,(149079/1000000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 18,[737, 24, 732],⟨areaIndex (3,4,9),true,(153809/500000)⟩⟩, .regular ⟨.polynomial 19,[7],⟨areaIndex (0,1,3),false,(629467/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[43],⟨areaIndex (0,3,4),false,(693249/1000000)⟩⟩, .regular ⟨.polynomial 20,[46],⟨areaIndex (0,1,4),false,(7453/25000)⟩⟩,
   .regular ⟨.polynomial 20,[18],⟨areaIndex (1,3,4),false,(886901/1000000)⟩⟩, .regular ⟨.polynomial 67,[38],⟨areaIndex (2,4,9),false,(676533/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[25],⟨areaIndex (2,5,9),false,(30821/40000)⟩⟩, .regular ⟨.polynomial 21,[26],⟨areaIndex (3,4,9),false,(325331/500000)⟩⟩,
   .regular ⟨.polynomial 21,[7],⟨areaIndex (4,5,9),false,(572519/1000000)⟩⟩, .regular ⟨.polynomial 22,[9],⟨areaIndex (3,5,9),false,(596449/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[10],⟨areaIndex (2,3,5),false,(89539/125000)⟩⟩, .regular ⟨.polynomial 25,[12],⟨areaIndex (2,4,5),false,(630989/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(630989/1000000)⟩, ⟨areaIndex (2,3,5),false,(89539/125000)⟩, ⟨areaIndex (3,5,9),false,(596449/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(572519/1000000)⟩, ⟨areaIndex (3,4,9),false,(325331/500000)⟩, ⟨areaIndex (2,5,9),false,(30821/40000)⟩,
   ⟨areaIndex (2,4,9),false,(676533/1000000)⟩, ⟨areaIndex (1,3,4),false,(886901/1000000)⟩, ⟨areaIndex (0,1,4),false,(7453/25000)⟩,
   ⟨areaIndex (0,3,4),false,(693249/1000000)⟩, ⟨areaIndex (0,1,3),false,(629467/1000000)⟩, ⟨areaIndex (3,4,9),true,(153809/500000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.polynomial 25,[45],⟨areaIndex (2,3,4),false,(676533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[742, 28, 787, 790, 784, 46, 13],⟨areaIndex (4,5,7),true,(34367/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[743, 29, 788, 791, 60, 46, 749],⟨areaIndex (5,7,8),true,(125209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[12, 752, 24, 27, 44, 4, 3],⟨areaIndex (2,5,8),false,(292261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[74, 82, 782, 64, 799, 51, 777],⟨areaIndex (1,2,7),true,(121723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[739, 762, 43, 0, 19, 64, 749],⟨areaIndex (7,8,9),true,(25973/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,9, true⟩,[75, 63, 770, 1, 796, 794, 76],⟨areaIndex (0,7,9),false,(482033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,9, true⟩,[76, 64, 771, 2, 740, 72],⟨areaIndex (2,7,9),false,(111439/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[15, 82, 46, 778, 16, 17],⟨areaIndex (0,4,7),false,(237431/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, false⟩,[16, 758, 42, 55, 17, 18],⟨areaIndex (0,4,8),false,(415331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[17, 759, 43, 56, 17],⟨areaIndex (1,4,8),false,(122839/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[18, 760, 44, 57, 27, 10],⟨areaIndex (2,4,8),false,(337447/1000000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(337447/1000000)⟩, ⟨areaIndex (1,4,8),false,(122839/250000)⟩, ⟨areaIndex (0,4,8),false,(415331/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(237431/500000)⟩, ⟨areaIndex (2,7,9),false,(111439/250000)⟩, ⟨areaIndex (0,7,9),false,(482033/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(25973/200000)⟩, ⟨areaIndex (1,2,7),true,(121723/1000000)⟩, ⟨areaIndex (2,5,8),false,(292261/500000)⟩,
   ⟨areaIndex (5,7,8),true,(125209/1000000)⟩, ⟨areaIndex (4,5,7),true,(34367/250000)⟩, ⟨areaIndex (2,3,4),false,(676533/1000000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[19, 761, 45, 58, 49, 23],⟨areaIndex (3,8,9),true,(973/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[20, 762, 46, 59, 742, 736],⟨areaIndex (4,5,8),false,(94701/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[82, 87, 778, 784, 40, 32, 35],⟨areaIndex (0,4,7),true,(39523/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[742, 758, 44, 45, 70, 27, 26],⟨areaIndex (3,4,7),true,(163517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[743, 759, 45, 46, 62, 763, 3],⟨areaIndex (3,7,8),true,(29137/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[744, 760, 46, 47, 50, 49, 761],⟨areaIndex (4,7,8),true,(51017/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,0,5, true⟩,[84, 12, 47, 782, 810, 76, 67],⟨areaIndex (0,5,7),true,(8019/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[18, 768, 39, 42, 760, 759],⟨areaIndex (0,2,8),false,(751613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[19, 769, 40, 43, 36, 75],⟨areaIndex (1,4,8),true,(45167/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[20, 770, 41, 44, 20],⟨areaIndex (2,3,8),false,(456601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[21, 771, 42, 45, 67, 34],⟨areaIndex (4,5,8),true,(97691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,5,9, true⟩,[22, 772, 43, 46, 367, 25, 26],⟨areaIndex (5,8,9),false,(234091/500000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(234091/500000)⟩, ⟨areaIndex (4,5,8),true,(97691/1000000)⟩, ⟨areaIndex (2,3,8),false,(456601/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(45167/250000)⟩, ⟨areaIndex (0,2,8),false,(751613/1000000)⟩, ⟨areaIndex (0,5,7),true,(8019/62500)⟩,
   ⟨areaIndex (4,7,8),true,(51017/500000)⟩, ⟨areaIndex (3,7,8),true,(29137/250000)⟩, ⟨areaIndex (3,4,7),true,(163517/500000)⟩,
   ⟨areaIndex (0,4,7),true,(39523/250000)⟩, ⟨areaIndex (4,5,8),false,(94701/250000)⟩, ⟨areaIndex (3,8,9),true,(973/8000)⟩] ++ state60

theorem steps61_checked : replay facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[24, 22, 779, 781, 23, 747],⟨areaIndex (3,4,7),false,(56203/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[25, 23, 780, 782, 25],⟨areaIndex (4,5,7),false,(444989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[22, 23, 83, 781, 27, 773],⟨areaIndex (3,5,7),false,(115207/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[750, 4, 774, 776, 813, 12, 8],⟨areaIndex (0,7,8),true,(27301/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[3, 10, 11, 777, 81, 54, 91],⟨areaIndex (0,1,8),true,(149521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[33, 773, 16, 778, 56, 786, 404],⟨areaIndex (2,7,8),true,(6463/62500)⟩⟩,
   .support 28 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [374, 30] ⟨areaIndex (2,4,9),true,(98261/500000)⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(98261/500000)⟩, ⟨areaIndex (2,7,8),true,(6463/62500)⟩, ⟨areaIndex (0,1,8),true,(149521/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(27301/250000)⟩, ⟨areaIndex (3,5,7),false,(115207/250000)⟩, ⟨areaIndex (4,5,7),false,(444989/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(56203/100000)⟩] ++ state61

theorem steps62_checked : replay facts clauses state61 steps62 = some state62 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),false,(33251586933/62500000000)⟩, ⟨areaIndex (0,1,3),true,(306751/1000000)⟩, ⟨areaIndex (0,1,3),false,(629467/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(113099/1000000)⟩, ⟨areaIndex (0,1,4),false,(7453/25000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(120751/1000000)⟩, ⟨areaIndex (0,1,8),true,(149521/1000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),false,(751613/1000000)⟩, ⟨areaIndex (0,3,4),true,(370533/1000000)⟩, ⟨areaIndex (0,3,4),false,(693249/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(39523/250000)⟩,
   ⟨areaIndex (0,4,7),false,(237431/500000)⟩, ⟨areaIndex (0,4,8),true,(68051/500000)⟩, ⟨areaIndex (0,4,8),false,(415331/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(434819/1000000)⟩, ⟨areaIndex (0,5,9),true,(39287/125000)⟩, ⟨areaIndex (0,7,8),true,(27301/250000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),false,(482033/1000000)⟩, ⟨areaIndex (1,2,7),true,(121723/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(17547/25000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(140429/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(113659/200000)⟩, ⟨areaIndex (1,4,8),true,(45167/250000)⟩, ⟨areaIndex (1,4,8),false,(122839/250000)⟩,
   ⟨areaIndex (1,4,9),true,(430673/1000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,9),true,(299857/1000000)⟩,
   ⟨areaIndex (1,5,9),false,(95521935379/100000000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(101821/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(369011/1000000)⟩, ⟨areaIndex (2,3,4),false,(676533/1000000)⟩, ⟨areaIndex (2,3,5),true,(209059794031/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(89539/125000)⟩, ⟨areaIndex (2,3,7),true,(146539/1000000)⟩, ⟨areaIndex (2,3,8),true,(149079/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(456601/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(52934176113/125000000000)⟩,
   ⟨areaIndex (2,4,5),true,(323467/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(31733/250000)⟩,
   ⟨areaIndex (2,4,8),false,(337447/1000000)⟩, ⟨areaIndex (2,4,9),true,(98261/500000)⟩, ⟨areaIndex (2,4,9),false,(676533/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(64321/200000)⟩, ⟨areaIndex (2,5,8),false,(292261/500000)⟩,
   ⟨areaIndex (2,5,9),true,(7457/25000)⟩, ⟨areaIndex (2,5,9),false,(30821/40000)⟩, ⟨areaIndex (2,7,8),true,(6463/62500)⟩,
   ⟨areaIndex (2,7,9),true,(2807/25000)⟩, ⟨areaIndex (2,7,9),false,(111439/250000)⟩, ⟨areaIndex (3,4,5),true,(35461/125000)⟩,
   ⟨areaIndex (3,4,5),false,(57618055923/100000000000)⟩, ⟨areaIndex (3,4,7),true,(163517/500000)⟩, ⟨areaIndex (3,4,7),false,(56203/100000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(153809/500000)⟩, ⟨areaIndex (3,5,7),true,(174831/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(115207/250000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(114553/500000)⟩,
   ⟨areaIndex (3,5,9),false,(596449/1000000)⟩, ⟨areaIndex (4,5,7),true,(34367/250000)⟩, ⟨areaIndex (4,5,7),false,(444989/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(97691/1000000)⟩, ⟨areaIndex (4,5,8),false,(94701/250000)⟩, ⟨areaIndex (4,5,9),true,(9179/40000)⟩,
   ⟨areaIndex (4,5,9),false,(572519/1000000)⟩, ⟨areaIndex (4,7,8),true,(51017/500000)⟩, ⟨areaIndex (4,7,8),false,(11483/40000)⟩,
   ⟨areaIndex (4,7,9),true,(36753/200000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(46667/250000)⟩, ⟨areaIndex (5,8,9),false,(234091/500000)⟩]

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
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hb62 := replay_sound hs hx hr hb61 steps61_checked
  have hb63 := replay_sound hs hx hr hb62 steps62_checked
  have hsub : exported.all (state62.contains) = true := by decide +kernel
  intro e he
  exact hb63 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmmmmpStage2
