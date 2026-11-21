module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmpmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153001/250000)), ((21139/200000),(94293/250000)), ((493243/1000000),(881577/1000000)), ((147567/200000),(907/1000)), ((21139/200000),(94293/250000)), ((757461/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((49567/100000),(879319/1000000)), ((381607/1000000),(771709/1000000)), ((39739/200000),(601333/1000000)), ((22833/62500),(779307/1000000)), ((71/100),(1)), ((119863/1000000),(23997/100000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(611834576703/1000000000000)⟩, ⟨areaIndex (4,5,9),false,(60377889107/125000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(62512052271/100000000000)⟩, ⟨areaIndex (2,5,7),false,(766716062287/1000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(99901976859/200000000000)⟩, ⟨areaIndex (2,3,5),false,(954128401/1000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,1,3),false,(45204264457/62500000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(370079584899/500000000000)⟩,
   ⟨areaIndex (2,3,4),true,(19623626527/40000000000)⟩, ⟨areaIndex (1,5,9),true,(37164149643/125000000000)⟩, ⟨areaIndex (1,4,9),true,(83207/250000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(93757327791/125000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(106168340799/250000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (611834576703/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (60377889107/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (62512052271/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (766716062287/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (99901976859/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (954128401/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (45204264457/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (370079584899/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (19623626527/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (37164149643/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (83207/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (93757327791/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (106168340799/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,3,4,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 4 7 2 3 5 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 8 2 3 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 9 1 3 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 5 9 0 1 3 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 9 1 2 4 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 9 2 4 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,2,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,5,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (4,5,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[(1,3,4),(3,4,9)]), ((-20164/15625),[(1,3,4)]), ((-20164/15625),[(1,4,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 1)
        (c := 2) (d := 9) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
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
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation35 : Relation := .fan (0,1,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,4) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,3,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,5,7) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,2,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,3,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (5,7,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 0 3 1 2 4 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 4 8 1 2 3 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 7 8 2 3 4 5

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (3,7,8,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 1 8 2 3 5 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,4,8,9)

def clause53 : Clause := [(relation53.index facts true).getD []]

def terms54 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms56 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(3,7,8)]), ((1),[(4,7,8)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (0,2,3) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,2,3,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 4 8 0 1 3 5

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,4,5,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hbox hs,
   clause30_holds S hbox hs,
   clause31_holds S hbox hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   clause54_holds S hbox hs,
   clause55_holds S hs,
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 39, 26],⟨areaIndex (1,5,7),false,(804171/1000000)⟩⟩, .regular ⟨.polynomial 1,[61, 41, 58, 45, 15],⟨areaIndex (1,2,5),true,(108403/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 38, 40, 39, 12],⟨areaIndex (1,5,8),true,(110973/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 33, 45, 35, 15],⟨areaIndex (2,5,9),true,(7107/62500)⟩⟩,
   .regular ⟨.polynomial 4,[57, 43, 55, 45, 18],⟨areaIndex (3,4,7),true,(125111/1000000)⟩⟩, .regular ⟨.polynomial 5,[57, 44, 56, 45, 19],⟨areaIndex (3,5,7),true,(132319/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 35, 42, 39, 17],⟨areaIndex (3,4,8),true,(141989/1000000)⟩⟩, .regular ⟨.polynomial 7,[64, 39, 59, 5, 16],⟨areaIndex (0,2,5),true,(50031/500000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 33, 60, 42, 17],⟨areaIndex (0,5,9),true,(37239/250000)⟩⟩, .regular ⟨.polynomial 9,[49, 26, 6, 3, 8],⟨areaIndex (3,5,8),true,(105001/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 25, 44, 0, 12],⟨areaIndex (1,5,8),true,(124029/1000000)⟩⟩, .regular ⟨.polynomial 11,[43, 28, 39, 5, 16],⟨areaIndex (3,5,8),true,(26457/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(26457/250000)⟩, ⟨areaIndex (1,5,8),true,(124029/1000000)⟩, ⟨areaIndex (3,5,8),true,(105001/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(37239/250000)⟩, ⟨areaIndex (0,2,5),true,(50031/500000)⟩, ⟨areaIndex (3,4,8),true,(141989/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(132319/1000000)⟩, ⟨areaIndex (3,4,7),true,(125111/1000000)⟩, ⟨areaIndex (2,5,9),true,(7107/62500)⟩,
   ⟨areaIndex (1,5,8),true,(110973/1000000)⟩, ⟨areaIndex (1,2,5),true,(108403/1000000)⟩, ⟨areaIndex (1,5,7),false,(804171/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 27, 8, 0, 14],⟨areaIndex (2,5,8),true,(49667/500000)⟩⟩, .regular ⟨.polynomial 13,[7, 28, 38, 30, 13],⟨areaIndex (3,5,8),true,(62801/500000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 39, 48, 44, 22],⟨areaIndex (2,5,9),true,(26193/200000)⟩⟩, .regular ⟨.polynomial 15,[47, 33, 0, 10, 45, 36, 17],⟨areaIndex (2,4,7),true,(57651/500000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 45, 1, 9, 46, 36, 23],⟨areaIndex (4,8,9),true,(96199/1000000)⟩⟩, .regular ⟨.polynomial 17,[56, 0, 41, 52, 55, 35, 20],⟨areaIndex (1,7,8),true,(94879/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[77, 34, 57, 9, 69, 52, 20],⟨areaIndex (0,1,7),true,(29319/200000)⟩⟩, .regular ⟨.polynomial 19,[62, 34, 48, 53, 55, 4, 20],⟨areaIndex (1,2,8),true,(136177/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 35, 39, 5, 49, 36, 21],⟨areaIndex (2,7,8),true,(101133/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 72, 60],⟨areaIndex (0,1,3),true,(66519/200000)⟩⟩,
   .regular ⟨.polynomial 22,[72, 70, 15],⟨areaIndex (0,3,4),true,(327989/1000000)⟩⟩, .regular ⟨.polynomial 23,[73, 69, 9],⟨areaIndex (0,3,5),true,(155801/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(155801/500000)⟩, ⟨areaIndex (0,3,4),true,(327989/1000000)⟩, ⟨areaIndex (0,1,3),true,(66519/200000)⟩,
   ⟨areaIndex (2,7,8),true,(101133/1000000)⟩, ⟨areaIndex (1,2,8),true,(136177/1000000)⟩, ⟨areaIndex (0,1,7),true,(29319/200000)⟩,
   ⟨areaIndex (1,7,8),true,(94879/1000000)⟩, ⟨areaIndex (4,8,9),true,(96199/1000000)⟩, ⟨areaIndex (2,4,7),true,(57651/500000)⟩,
   ⟨areaIndex (2,5,9),true,(26193/200000)⟩, ⟨areaIndex (3,5,8),true,(62801/500000)⟩, ⟨areaIndex (2,5,8),true,(49667/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[4, 60, 53],⟨areaIndex (1,2,4),true,(322177/1000000)⟩⟩, .regular ⟨.polynomial 25,[64, 7, 49],⟨areaIndex (1,3,8),true,(280879/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 8, 43],⟨areaIndex (1,5,7),true,(77977/250000)⟩⟩, .regular ⟨.polynomial 27,[58, 6, 51],⟨areaIndex (2,3,8),true,(287133/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[48, 11, 43],⟨areaIndex (4,5,9),true,(282199/1000000)⟩⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (0,1,3),false,(672011/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8],⟨areaIndex (0,3,4),false,(133481/200000)⟩⟩, .regular ⟨.polynomial 30,[2],⟨areaIndex (3,4,9),false,(298969/500000)⟩⟩,
   .regular ⟨.polynomial 31,[59],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 31,[58],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [9, 40] ⟨areaIndex (1,2,5),true,(2576/15625)⟩, .regular ⟨.polynomial 33,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(2576/15625)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,4,9),false,(298969/500000)⟩, ⟨areaIndex (0,3,4),false,(133481/200000)⟩,
   ⟨areaIndex (0,1,3),false,(672011/1000000)⟩, ⟨areaIndex (4,5,9),true,(282199/1000000)⟩, ⟨areaIndex (2,3,8),true,(287133/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(77977/250000)⟩, ⟨areaIndex (1,3,8),true,(280879/1000000)⟩, ⟨areaIndex (1,2,4),true,(322177/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[6, 75, 87, 17, 94, 46],⟨areaIndex (1,4,7),false,(79019/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[7, 76, 88, 18, 94, 46],⟨areaIndex (1,5,7),false,(17581/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[8, 77, 89, 19, 30, 3, 2],⟨areaIndex (2,5,7),false,(619297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[9, 78, 90, 20, 16, 80],⟨areaIndex (3,4,7),true,(141433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[10, 79, 91, 21, 16, 80],⟨areaIndex (3,5,7),true,(146923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[11, 80, 92, 22, 32, 75, 8],⟨areaIndex (5,7,9),false,(507513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[51, 1, 15, 81, 84, 72, 27],⟨areaIndex (2,7,9),true,(19313/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[52, 29, 32, 17, 85, 73, 28],⟨areaIndex (2,8,9),true,(103769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 63, 26, 80, 101, 93, 91],⟨areaIndex (0,5,8),true,(120363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 62, 27, 34, 86, 72, 5],⟨areaIndex (3,4,8),true,(181021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[52, 66, 33, 75, 3, 64, 62],⟨areaIndex (7,8,9),true,(128293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[8, 64, 26, 34, 79, 6],⟨areaIndex (3,5,8),true,(33679/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(33679/250000)⟩, ⟨areaIndex (7,8,9),true,(128293/1000000)⟩, ⟨areaIndex (3,4,8),true,(181021/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(120363/1000000)⟩, ⟨areaIndex (2,8,9),true,(103769/1000000)⟩, ⟨areaIndex (2,7,9),true,(19313/200000)⟩,
   ⟨areaIndex (5,7,9),false,(507513/1000000)⟩, ⟨areaIndex (3,5,7),true,(146923/1000000)⟩, ⟨areaIndex (3,4,7),true,(141433/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(619297/1000000)⟩, ⟨areaIndex (1,5,7),false,(17581/25000)⟩, ⟨areaIndex (1,4,7),false,(79019/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[16, 66, 71, 8, 20, 77, 4],⟨areaIndex (2,7,8),true,(125741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[16, 65, 72, 8, 27, 106, 105],⟨areaIndex (0,1,7),true,(44481/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[17, 65, 72, 2, 82, 35],⟨areaIndex (2,5,8),true,(109863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[52, 66, 34, 71, 26, 16, 93],⟨areaIndex (1,2,8),true,(151437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[10, 5, 67, 69, 11, 77],⟨areaIndex (3,5,8),true,(9631/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[11, 6, 68, 70, 54, 71],⟨areaIndex (4,8,9),false,(288957/1000000)⟩⟩,
   .support 34 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [95, 22] ⟨areaIndex (1,4,9),true,(186221/500000)⟩, .regular ⟨.polynomial 35,[5, 106, 94],⟨areaIndex (0,1,3),true,(90981/250000)⟩⟩,
   .regular ⟨.polynomial 36,[106, 104, 10],⟨areaIndex (0,3,4),true,(367021/1000000)⟩⟩, .regular ⟨.polynomial 37,[107, 12, 4],⟨areaIndex (0,3,5),true,(367459/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 103, 75],⟨areaIndex (0,5,7),true,(306363/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 95, 88],⟨areaIndex (1,2,4),true,(337437/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(337437/1000000)⟩, ⟨areaIndex (0,5,7),true,(306363/1000000)⟩, ⟨areaIndex (0,3,5),true,(367459/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(367021/1000000)⟩, ⟨areaIndex (0,1,3),true,(90981/250000)⟩, ⟨areaIndex (1,4,9),true,(186221/500000)⟩,
   ⟨areaIndex (4,8,9),false,(288957/1000000)⟩, ⟨areaIndex (3,5,8),true,(9631/62500)⟩, ⟨areaIndex (1,2,8),true,(151437/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(109863/1000000)⟩, ⟨areaIndex (0,1,7),true,(44481/250000)⟩, ⟨areaIndex (2,7,8),true,(125741/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[91, 11, 84],⟨areaIndex (2,3,8),true,(311741/1000000)⟩⟩, .regular ⟨.polynomial 41,[90, 10, 81],⟨areaIndex (2,4,5),true,(295863/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[79, 77, 15],⟨areaIndex (5,7,9),true,(314293/1000000)⟩⟩, .regular ⟨.polynomial 3,[28, 93, 105, 95, 67],⟨areaIndex (1,2,3),true,(134641/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[6, 103, 115, 104, 34],⟨areaIndex (3,5,7),true,(154653/1000000)⟩⟩, .regular ⟨.polynomial 43,[1, 90, 105, 95, 29],⟨areaIndex (1,3,9),true,(179929/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[105, 91, 0, 1, 75],⟨areaIndex (3,7,9),true,(18657/200000)⟩⟩, .regular ⟨.polynomial 45,[125, 94, 116, 108, 36],⟨areaIndex (1,4,5),true,(55717/500000)⟩⟩,
   .regular ⟨.polynomial 8,[125, 93, 10, 102, 77],⟨areaIndex (0,5,9),true,(175517/1000000)⟩⟩, .regular ⟨.polynomial 10,[109, 84, 103, 16, 36],⟨areaIndex (1,5,8),true,(146823/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[102, 85, 55, 17, 37],⟨areaIndex (2,5,8),true,(1767/15625)⟩⟩, .regular ⟨.polynomial 13,[6, 86, 96, 88, 29],⟨areaIndex (3,5,8),true,(19439/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(19439/125000)⟩, ⟨areaIndex (2,5,8),true,(1767/15625)⟩, ⟨areaIndex (1,5,8),true,(146823/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(175517/1000000)⟩, ⟨areaIndex (1,4,5),true,(55717/500000)⟩, ⟨areaIndex (3,7,9),true,(18657/200000)⟩,
   ⟨areaIndex (1,3,9),true,(179929/1000000)⟩, ⟨areaIndex (3,5,7),true,(154653/1000000)⟩, ⟨areaIndex (1,2,3),true,(134641/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(314293/1000000)⟩, ⟨areaIndex (2,4,5),true,(295863/1000000)⟩, ⟨areaIndex (2,3,8),true,(311741/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[12, 122, 101, 16, 108, 127, 41],⟨areaIndex (1,2,8),true,(39227/250000)⟩⟩, .regular ⟨.polynomial 47,[103, 109, 7, 102, 115, 27, 19],⟨areaIndex (1,2,3),true,(73051/500000)⟩⟩,
   .regular ⟨.polynomial 16,[99, 103, 59, 28, 104, 94, 38],⟨areaIndex (4,8,9),true,(106833/1000000)⟩⟩, .regular ⟨.polynomial 17,[114, 0, 99, 20, 49, 93, 43],⟨areaIndex (1,7,8),true,(11823/100000)⟩⟩,
   .regular ⟨.polynomial 18,[20, 13, 115, 7, 127, 110, 43],⟨areaIndex (0,1,7),true,(100587/500000)⟩⟩, .regular ⟨.polynomial 48,[110, 94, 104, 28, 15, 101, 41],⟨areaIndex (4,7,8),true,(23383/250000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 129, 117],⟨areaIndex (0,1,3),true,(193587/500000)⟩⟩, .regular ⟨.polynomial 23,[129, 34, 7],⟨areaIndex (0,3,5),true,(2951/8000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 116, 109],⟨areaIndex (1,2,4),true,(85727/250000)⟩⟩, .regular ⟨.polynomial 25,[120, 5, 105],⟨areaIndex (1,3,8),true,(30423/100000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 6, 99],⟨areaIndex (1,5,7),true,(358053/1000000)⟩⟩, .regular ⟨.polynomial 49,[107, 16, 36],⟨areaIndex (3,8,9),true,(157289/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(157289/500000)⟩, ⟨areaIndex (1,5,7),true,(358053/1000000)⟩, ⟨areaIndex (1,3,8),true,(30423/100000)⟩,
   ⟨areaIndex (1,2,4),true,(85727/250000)⟩, ⟨areaIndex (0,3,5),true,(2951/8000)⟩, ⟨areaIndex (0,1,3),true,(193587/500000)⟩,
   ⟨areaIndex (4,7,8),true,(23383/250000)⟩, ⟨areaIndex (0,1,7),true,(100587/500000)⟩, ⟨areaIndex (1,7,8),true,(11823/100000)⟩,
   ⟨areaIndex (4,8,9),true,(106833/1000000)⟩, ⟨areaIndex (1,2,3),true,(73051/500000)⟩, ⟨areaIndex (1,2,8),true,(39227/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 28,[104, 9, 99],⟨areaIndex (4,5,9),true,(292833/1000000)⟩⟩, .regular ⟨.polynomial 29,[28],⟨areaIndex (0,1,3),false,(632979/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7],⟨areaIndex (0,3,4),false,(306413/500000)⟩⟩, .regular ⟨.polynomial 30,[2],⟨areaIndex (3,4,9),false,(73413/125000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [7, 94] ⟨areaIndex (1,2,5),true,(175473/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[3, 128, 140, 12, 145, 102],⟨areaIndex (0,7,9),false,(271087/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[4, 129, 141, 13, 148, 100],⟨areaIndex (1,4,7),false,(307993/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[5, 130, 142, 14, 148, 100],⟨areaIndex (1,5,7),false,(685547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[6, 131, 143, 15, 35, 133],⟨areaIndex (3,4,7),true,(155889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[7, 132, 144, 16, 13, 133],⟨areaIndex (3,5,7),true,(82199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[8, 133, 145, 17, 25, 128, 61],⟨areaIndex (5,7,9),false,(15199/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[104, 1, 12, 134, 29, 120],⟨areaIndex (3,7,9),true,(5941/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(5941/62500)⟩, ⟨areaIndex (5,7,9),false,(15199/31250)⟩, ⟨areaIndex (3,5,7),true,(82199/500000)⟩,
   ⟨areaIndex (3,4,7),true,(155889/1000000)⟩, ⟨areaIndex (1,5,7),false,(685547/1000000)⟩, ⟨areaIndex (1,4,7),false,(307993/500000)⟩,
   ⟨areaIndex (0,7,9),false,(271087/500000)⟩, ⟨areaIndex (1,2,5),true,(175473/1000000)⟩, ⟨areaIndex (3,4,9),false,(73413/125000)⟩,
   ⟨areaIndex (0,3,4),false,(306413/500000)⟩, ⟨areaIndex (0,1,3),false,(632979/1000000)⟩, ⟨areaIndex (4,5,9),true,(292833/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[105, 24, 26, 14, 138, 126, 81],⟨areaIndex (2,8,9),true,(13083/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[6, 19, 21, 133, 154, 146, 38],⟨areaIndex (0,5,8),true,(125213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[6, 115, 22, 28, 139, 125, 5],⟨areaIndex (3,4,8),true,(187999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[105, 119, 28, 128, 56, 117, 36],⟨areaIndex (7,8,9),true,(8429/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[12, 118, 4, 7, 39, 129, 3],⟨areaIndex (2,7,8),true,(130733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[68, 38, 5, 7, 22, 158, 157],⟨areaIndex (0,1,7),true,(210459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[69, 117, 18, 30, 134, 87],⟨areaIndex (2,5,8),true,(113323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[104, 118, 28, 123, 22, 14, 145],⟨areaIndex (1,2,8),true,(159357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 4, 119, 121, 10, 129],⟨areaIndex (3,5,8),true,(164137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[10, 5, 120, 122, 106, 123],⟨areaIndex (4,8,9),false,(7013/25000)⟩⟩,
   .support 34 ⟨areaIndex (1,3,4), areaIndex (3,4,9), areaIndex (1,4,9), (20164/15625)⟩ [147, 18] ⟨areaIndex (1,4,9),true,(4727/12500)⟩, .regular ⟨.polynomial 35,[5, 158, 146],⟨areaIndex (0,1,3),true,(396459/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(396459/1000000)⟩, ⟨areaIndex (1,4,9),true,(4727/12500)⟩, ⟨areaIndex (4,8,9),false,(7013/25000)⟩,
   ⟨areaIndex (3,5,8),true,(164137/1000000)⟩, ⟨areaIndex (1,2,8),true,(159357/1000000)⟩, ⟨areaIndex (2,5,8),true,(113323/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(210459/1000000)⟩, ⟨areaIndex (2,7,8),true,(130733/1000000)⟩, ⟨areaIndex (7,8,9),true,(8429/62500)⟩,
   ⟨areaIndex (3,4,8),true,(187999/1000000)⟩, ⟨areaIndex (0,5,8),true,(125213/1000000)⟩, ⟨areaIndex (2,8,9),true,(13083/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[158, 156, 9],⟨areaIndex (0,3,4),true,(373999/1000000)⟩⟩, .regular ⟨.polynomial 37,[159, 11, 4],⟨areaIndex (0,3,5),true,(7647/20000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 155, 127],⟨areaIndex (0,5,7),true,(311213/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 147, 140],⟨areaIndex (1,2,4),true,(345357/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[141, 9, 132],⟨areaIndex (2,4,5),true,(299323/1000000)⟩⟩, .regular ⟨.polynomial 42,[130, 128, 13],⟨areaIndex (5,7,9),true,(10027/31250)⟩⟩,
   .regular ⟨.polynomial 50,[6, 46, 171, 155, 123],⟨areaIndex (0,1,4),true,(549/5000)⟩⟩, .regular ⟨.polynomial 5,[5, 154, 166, 155, 29],⟨areaIndex (3,5,7),true,(83189/500000)⟩⟩,
   .regular ⟨.polynomial 51,[42, 0, 155, 148, 125],⟨areaIndex (2,3,7),true,(94067/1000000)⟩⟩, .regular ⟨.polynomial 43,[43, 142, 157, 147, 81],⟨areaIndex (1,3,9),true,(188699/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[157, 143, 0, 2, 127],⟨areaIndex (3,7,9),true,(96889/1000000)⟩⟩, .regular ⟨.polynomial 45,[4, 146, 168, 160, 32],⟨areaIndex (1,4,5),true,(121981/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(121981/1000000)⟩, ⟨areaIndex (3,7,9),true,(96889/1000000)⟩, ⟨areaIndex (1,3,9),true,(188699/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(94067/1000000)⟩, ⟨areaIndex (3,5,7),true,(83189/500000)⟩, ⟨areaIndex (0,1,4),true,(549/5000)⟩,
   ⟨areaIndex (5,7,9),true,(10027/31250)⟩, ⟨areaIndex (2,4,5),true,(299323/1000000)⟩, ⟨areaIndex (1,2,4),true,(345357/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(311213/1000000)⟩, ⟨areaIndex (0,3,5),true,(7647/20000)⟩, ⟨areaIndex (0,3,4),true,(373999/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 8,[177, 145, 10, 154, 129],⟨areaIndex (0,5,9),true,(44997/250000)⟩⟩, .regular ⟨.polynomial 10,[161, 136, 155, 16, 88],⟨areaIndex (1,5,8),true,(18827/125000)⟩⟩,
   .regular ⟨.polynomial 12,[154, 137, 107, 17, 89],⟨areaIndex (2,5,8),true,(57379/500000)⟩⟩, .regular ⟨.polynomial 13,[7, 138, 148, 140, 28],⟨areaIndex (3,5,8),true,(32903/200000)⟩⟩,
   .regular ⟨.polynomial 46,[12, 174, 153, 16, 160, 179, 37],⟨areaIndex (1,2,8),true,(177021/1000000)⟩⟩, .regular ⟨.polynomial 52,[150, 0, 110, 43, 155, 3, 89],⟨areaIndex (1,8,9),true,(194821/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[156, 162, 8, 155, 168, 27, 20],⟨areaIndex (1,2,3),true,(155717/1000000)⟩⟩, .regular ⟨.polynomial 16,[152, 156, 112, 28, 157, 147, 91],⟨areaIndex (4,8,9),true,(107841/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[167, 0, 152, 21, 46, 146, 40],⟨areaIndex (1,7,8),true,(125133/1000000)⟩⟩, .regular ⟨.polynomial 18,[21, 15, 168, 8, 180, 163, 96],⟨areaIndex (0,1,7),true,(218003/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[163, 147, 157, 29, 17, 154, 94],⟨areaIndex (4,7,8),true,(94399/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 182, 170],⟨areaIndex (0,1,3),true,(404003/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(404003/1000000)⟩, ⟨areaIndex (4,7,8),true,(94399/1000000)⟩, ⟨areaIndex (0,1,7),true,(218003/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(125133/1000000)⟩, ⟨areaIndex (4,8,9),true,(107841/1000000)⟩, ⟨areaIndex (1,2,3),true,(155717/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(194821/1000000)⟩, ⟨areaIndex (1,2,8),true,(177021/1000000)⟩, ⟨areaIndex (3,5,8),true,(32903/200000)⟩,
   ⟨areaIndex (2,5,8),true,(57379/500000)⟩, ⟨areaIndex (1,5,8),true,(18827/125000)⟩, ⟨areaIndex (0,5,9),true,(44997/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 23,[182, 34, 8],⟨areaIndex (0,3,5),true,(47841/125000)⟩⟩, .regular ⟨.polynomial 24,[8, 169, 162],⟨areaIndex (1,2,4),true,(363021/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[173, 5, 158],⟨areaIndex (1,3,8),true,(311133/1000000)⟩⟩, .regular ⟨.polynomial 53,[171, 9, 7],⟨areaIndex (1,4,9),true,(197831/500000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 7, 153],⟨areaIndex (1,5,7),true,(368749/1000000)⟩⟩, .regular ⟨.polynomial 27,[20, 36, 161],⟨areaIndex (2,3,8),true,(1589/5000)⟩⟩,
   .regular ⟨.polynomial 49,[162, 19, 38],⟨areaIndex (3,8,9),true,(324753/1000000)⟩⟩, .regular ⟨.polynomial 28,[159, 11, 154],⟨areaIndex (4,5,9),true,(293841/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[31],⟨areaIndex (0,1,3),false,(626001/1000000)⟩⟩, .regular ⟨.polynomial 29,[9],⟨areaIndex (0,3,4),false,(595997/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[27],⟨areaIndex (1,3,4),false,(4451/5000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (3,4,9),false,(73287/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(73287/125000)⟩, ⟨areaIndex (1,3,4),false,(4451/5000)⟩, ⟨areaIndex (0,3,4),false,(595997/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(626001/1000000)⟩, ⟨areaIndex (4,5,9),true,(293841/1000000)⟩, ⟨areaIndex (3,8,9),true,(324753/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(1589/5000)⟩, ⟨areaIndex (1,5,7),true,(368749/1000000)⟩, ⟨areaIndex (1,4,9),true,(197831/500000)⟩,
   ⟨areaIndex (1,3,8),true,(311133/1000000)⟩, ⟨areaIndex (1,2,4),true,(363021/1000000)⟩, ⟨areaIndex (0,3,5),true,(47841/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.support 55 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [14, 54] ⟨areaIndex (0,1,9),true,(1601/15625)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[4, 184, 196, 15, 0, 158],⟨areaIndex (0,7,9),false,(269019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[5, 185, 197, 16, 31, 3],⟨areaIndex (1,4,7),false,(152347/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[6, 186, 198, 17, 204, 156],⟨areaIndex (1,5,7),false,(682151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[7, 187, 199, 18, 39, 189],⟨areaIndex (3,4,7),true,(19833/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[8, 188, 200, 19, 16, 189],⟨areaIndex (3,5,7),true,(168289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[9, 189, 201, 20, 29, 184, 117],⟨areaIndex (5,7,9),false,(482351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[160, 1, 14, 190, 33, 176],⟨areaIndex (3,7,9),true,(97253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[161, 28, 30, 17, 194, 182, 137],⟨areaIndex (2,8,9),true,(104929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[6, 22, 24, 189, 210, 202, 42],⟨areaIndex (0,5,8),true,(126301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[6, 171, 25, 32, 195, 181, 5],⟨areaIndex (3,4,8),true,(94717/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[161, 175, 32, 184, 112, 173, 41],⟨areaIndex (7,8,9),true,(17011/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(17011/125000)⟩, ⟨areaIndex (3,4,8),true,(94717/500000)⟩, ⟨areaIndex (0,5,8),true,(126301/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(104929/1000000)⟩, ⟨areaIndex (3,7,9),true,(97253/1000000)⟩, ⟨areaIndex (5,7,9),false,(482351/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(168289/1000000)⟩, ⟨areaIndex (3,4,7),true,(19833/125000)⟩, ⟨areaIndex (1,5,7),false,(682151/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(152347/250000)⟩, ⟨areaIndex (0,7,9),false,(269019/500000)⟩, ⟨areaIndex (0,1,9),true,(1601/15625)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[12, 174, 4, 7, 18, 185, 3],⟨areaIndex (2,7,8),true,(65943/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[124, 43, 5, 7, 25, 214, 12],⟨areaIndex (0,1,7),true,(110899/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[125, 173, 19, 34, 190, 143],⟨areaIndex (2,5,8),true,(114821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 3, 174, 176, 9, 184],⟨areaIndex (3,5,8),true,(83127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[9, 4, 175, 177, 161, 178],⟨areaIndex (4,8,9),false,(139417/500000)⟩⟩, .regular ⟨.polynomial 56,[185, 30],⟨areaIndex (1,3,4),true,(694249/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 213, 201],⟨areaIndex (0,1,3),true,(203899/500000)⟩⟩, .regular ⟨.polynomial 36,[213, 211, 8],⟨areaIndex (0,3,4),true,(187717/500000)⟩⟩,
   .regular ⟨.polynomial 37,[214, 10, 4],⟨areaIndex (0,3,5),true,(77111/200000)⟩⟩, .regular ⟨.polynomial 38,[11, 210, 182],⟨areaIndex (0,5,7),true,(312301/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[195, 7, 186],⟨areaIndex (2,4,5),true,(300821/1000000)⟩⟩, .regular ⟨.polynomial 42,[184, 182, 11],⟨areaIndex (5,7,9),true,(40261/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(40261/125000)⟩, ⟨areaIndex (2,4,5),true,(300821/1000000)⟩, ⟨areaIndex (0,5,7),true,(312301/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(77111/200000)⟩, ⟨areaIndex (0,3,4),true,(187717/500000)⟩, ⟨areaIndex (0,1,3),true,(203899/500000)⟩,
   ⟨areaIndex (1,3,4),true,(694249/1000000)⟩, ⟨areaIndex (4,8,9),false,(139417/500000)⟩, ⟨areaIndex (3,5,8),true,(83127/500000)⟩,
   ⟨areaIndex (2,5,8),true,(114821/1000000)⟩, ⟨areaIndex (0,1,7),true,(110899/500000)⟩, ⟨areaIndex (2,7,8),true,(65943/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 50,[5, 48, 225, 6, 177],⟨areaIndex (0,1,4),true,(115443/1000000)⟩⟩, .regular ⟨.polynomial 5,[4, 208, 220, 209, 28],⟨areaIndex (3,5,7),true,(168709/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[43, 0, 209, 202, 179],⟨areaIndex (2,3,7),true,(96049/1000000)⟩⟩, .regular ⟨.polynomial 43,[44, 196, 211, 201, 135],⟨areaIndex (1,3,9),true,(24507/125000)⟩⟩,
   .regular ⟨.polynomial 44,[211, 197, 0, 2, 181],⟨areaIndex (3,7,9),true,(98587/1000000)⟩⟩, .regular ⟨.polynomial 45,[4, 200, 222, 11, 31],⟨areaIndex (1,4,5),true,(25269/200000)⟩⟩,
   .regular ⟨.polynomial 8,[231, 199, 9, 208, 183],⟨areaIndex (0,5,9),true,(180951/1000000)⟩⟩, .regular ⟨.polynomial 10,[215, 190, 209, 15, 142],⟨areaIndex (1,5,8),true,(30283/200000)⟩⟩,
   .regular ⟨.polynomial 12,[208, 191, 161, 16, 143],⟨areaIndex (2,5,8),true,(115111/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 192, 202, 194, 26],⟨areaIndex (3,5,8),true,(33267/200000)⟩⟩,
   .regular ⟨.polynomial 46,[44, 228, 207, 15, 214, 233, 36],⟨areaIndex (1,2,8),true,(37309/200000)⟩⟩, .regular ⟨.polynomial 52,[204, 0, 164, 44, 209, 3, 143],⟨areaIndex (1,8,9),true,(203187/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(203187/1000000)⟩, ⟨areaIndex (1,2,8),true,(37309/200000)⟩, ⟨areaIndex (3,5,8),true,(33267/200000)⟩,
   ⟨areaIndex (2,5,8),true,(115111/1000000)⟩, ⟨areaIndex (1,5,8),true,(30283/200000)⟩, ⟨areaIndex (0,5,9),true,(180951/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(25269/200000)⟩, ⟨areaIndex (3,7,9),true,(98587/1000000)⟩, ⟨areaIndex (1,3,9),true,(24507/125000)⟩,
   ⟨areaIndex (2,3,7),true,(96049/1000000)⟩, ⟨areaIndex (3,5,7),true,(168709/1000000)⟩, ⟨areaIndex (0,1,4),true,(115443/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 47,[210, 216, 8, 209, 222, 25, 19],⟨areaIndex (1,2,3),true,(159591/1000000)⟩⟩, .regular ⟨.polynomial 16,[206, 210, 166, 26, 211, 201, 145],⟨areaIndex (4,8,9),true,(6753/62500)⟩⟩,
   .regular ⟨.polynomial 17,[221, 0, 206, 46, 47, 200, 38],⟨areaIndex (1,7,8),true,(32313/250000)⟩⟩, .regular ⟨.polynomial 18,[20, 15, 222, 8, 234, 217, 150],⟨areaIndex (0,1,7),true,(223373/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[217, 201, 211, 27, 17, 208, 148],⟨areaIndex (4,7,8),true,(94671/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 236, 224],⟨areaIndex (0,1,3),true,(409373/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[236, 32, 8],⟨areaIndex (0,3,5),true,(96409/250000)⟩⟩, .regular ⟨.polynomial 24,[8, 223, 216],⟨areaIndex (1,2,4),true,(74509/200000)⟩⟩,
   .regular ⟨.polynomial 25,[227, 5, 212],⟨areaIndex (1,3,8),true,(78813/250000)⟩⟩, .regular ⟨.polynomial 53,[225, 9, 7],⟨areaIndex (1,4,9),true,(80847/200000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 7, 207],⟨areaIndex (1,5,7),true,(373667/1000000)⟩⟩, .regular ⟨.polynomial 27,[20, 34, 215],⟨areaIndex (2,3,8),true,(64187/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(64187/200000)⟩, ⟨areaIndex (1,5,7),true,(373667/1000000)⟩, ⟨areaIndex (1,4,9),true,(80847/200000)⟩,
   ⟨areaIndex (1,3,8),true,(78813/250000)⟩, ⟨areaIndex (1,2,4),true,(74509/200000)⟩, ⟨areaIndex (0,3,5),true,(96409/250000)⟩,
   ⟨areaIndex (0,1,3),true,(409373/1000000)⟩, ⟨areaIndex (4,7,8),true,(94671/1000000)⟩, ⟨areaIndex (0,1,7),true,(223373/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(32313/250000)⟩, ⟨areaIndex (4,8,9),true,(6753/62500)⟩, ⟨areaIndex (1,2,3),true,(159591/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 49,[216, 19, 36],⟨areaIndex (3,8,9),true,(13107/40000)⟩⟩, .regular ⟨.polynomial 28,[213, 11, 208],⟨areaIndex (4,5,9),true,(9189/31250)⟩⟩,
   .regular ⟨.polynomial 29,[30],⟨areaIndex (0,1,3),false,(312283/500000)⟩⟩, .regular ⟨.polynomial 29,[9],⟨areaIndex (0,3,4),false,(590627/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[27],⟨areaIndex (1,3,4),false,(884557/1000000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (3,4,9),false,(586089/1000000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [10, 204] ⟨areaIndex (1,2,5),true,(95319/500000)⟩, .support 55 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [15, 53] ⟨areaIndex (0,1,9),true,(105891/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[5, 239, 251, 16, 0, 213],⟨areaIndex (0,7,9),false,(107391/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[6, 240, 252, 17, 32, 4],⟨areaIndex (1,4,7),false,(603941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[7, 241, 253, 18, 259, 211],⟨areaIndex (1,5,7),false,(681443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[8, 242, 254, 19, 39, 41],⟨areaIndex (3,4,7),true,(159279/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(159279/1000000)⟩, ⟨areaIndex (1,5,7),false,(681443/1000000)⟩, ⟨areaIndex (1,4,7),false,(603941/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(107391/200000)⟩, ⟨areaIndex (0,1,9),true,(105891/1000000)⟩, ⟨areaIndex (1,2,5),true,(95319/500000)⟩,
   ⟨areaIndex (3,4,9),false,(586089/1000000)⟩, ⟨areaIndex (1,3,4),false,(884557/1000000)⟩, ⟨areaIndex (0,3,4),false,(590627/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(312283/500000)⟩, ⟨areaIndex (4,5,9),true,(9189/31250)⟩, ⟨areaIndex (3,8,9),true,(13107/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[9, 243, 255, 20, 17, 244],⟨areaIndex (3,5,7),true,(42277/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[10, 244, 256, 21, 30, 239, 172],⟨areaIndex (5,7,9),false,(120377/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[215, 1, 15, 245, 34, 231],⟨areaIndex (3,7,9),true,(49333/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[216, 29, 31, 18, 249, 237, 192],⟨areaIndex (2,8,9),true,(105087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[6, 23, 25, 244, 265, 257, 42],⟨areaIndex (0,5,8),true,(126769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[6, 226, 26, 33, 47, 236, 5],⟨areaIndex (3,4,8),true,(94891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[216, 230, 33, 239, 167, 228, 42],⟨areaIndex (7,8,9),true,(27263/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[13, 229, 4, 7, 19, 240, 3],⟨areaIndex (2,7,8),true,(132453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[179, 44, 5, 7, 26, 269, 12],⟨areaIndex (0,1,7),true,(9009/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[180, 228, 20, 35, 245, 198],⟨areaIndex (2,5,8),true,(28781/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[8, 3, 229, 231, 9, 239],⟨areaIndex (3,5,8),true,(166703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[9, 4, 230, 232, 216, 233],⟨areaIndex (4,8,9),false,(69619/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(69619/250000)⟩, ⟨areaIndex (3,5,8),true,(166703/1000000)⟩, ⟨areaIndex (2,5,8),true,(28781/250000)⟩,
   ⟨areaIndex (0,1,7),true,(9009/40000)⟩, ⟨areaIndex (2,7,8),true,(132453/1000000)⟩, ⟨areaIndex (7,8,9),true,(27263/200000)⟩,
   ⟨areaIndex (3,4,8),true,(94891/500000)⟩, ⟨areaIndex (0,5,8),true,(126769/1000000)⟩, ⟨areaIndex (2,8,9),true,(105087/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(49333/500000)⟩, ⟨areaIndex (5,7,9),false,(120377/250000)⟩, ⟨areaIndex (3,5,7),true,(42277/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 56,[240, 31],⟨areaIndex (1,3,4),true,(694521/1000000)⟩⟩, .regular ⟨.polynomial 35,[4, 268, 256],⟨areaIndex (0,1,3),true,(16449/40000)⟩⟩,
   .regular ⟨.polynomial 36,[268, 266, 8],⟨areaIndex (0,3,4),true,(187891/500000)⟩⟩, .regular ⟨.polynomial 37,[269, 10, 4],⟨areaIndex (0,3,5),true,(48309/125000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 265, 237],⟨areaIndex (0,5,7),true,(312769/1000000)⟩⟩, .regular ⟨.polynomial 41,[250, 7, 241],⟨areaIndex (2,4,5),true,(75281/250000)⟩⟩,
   .regular ⟨.polynomial 42,[239, 237, 11],⟨areaIndex (5,7,9),true,(64463/200000)⟩⟩, .regular ⟨.polynomial 50,[5, 49, 280, 6, 232],⟨areaIndex (0,1,4),true,(117703/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[4, 263, 275, 264, 29],⟨areaIndex (3,5,7),true,(169233/1000000)⟩⟩, .regular ⟨.polynomial 51,[44, 0, 264, 257, 234],⟨areaIndex (2,3,7),true,(48397/500000)⟩⟩,
   .regular ⟨.polynomial 43,[45, 251, 266, 256, 190],⟨areaIndex (1,3,9),true,(9951/50000)⟩⟩, .regular ⟨.polynomial 44,[266, 252, 0, 2, 236],⟨areaIndex (3,7,9),true,(99197/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(99197/1000000)⟩, ⟨areaIndex (1,3,9),true,(9951/50000)⟩, ⟨areaIndex (2,3,7),true,(48397/500000)⟩,
   ⟨areaIndex (3,5,7),true,(169233/1000000)⟩, ⟨areaIndex (0,1,4),true,(117703/1000000)⟩, ⟨areaIndex (5,7,9),true,(64463/200000)⟩,
   ⟨areaIndex (2,4,5),true,(75281/250000)⟩, ⟨areaIndex (0,5,7),true,(312769/1000000)⟩, ⟨areaIndex (0,3,5),true,(48309/125000)⟩,
   ⟨areaIndex (0,3,4),true,(187891/500000)⟩, ⟨areaIndex (0,1,3),true,(16449/40000)⟩, ⟨areaIndex (1,3,4),true,(694521/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 45,[4, 255, 277, 11, 32],⟨areaIndex (1,4,5),true,(31973/250000)⟩⟩, .regular ⟨.polynomial 7,[286, 261, 9, 30, 238],⟨areaIndex (0,2,5),true,(5757/40000)⟩⟩,
   .regular ⟨.polynomial 8,[287, 255, 10, 264, 239],⟨areaIndex (0,5,9),true,(90613/500000)⟩⟩, .regular ⟨.polynomial 10,[271, 246, 265, 16, 198],⟨areaIndex (1,5,8),true,(30317/200000)⟩⟩,
   .regular ⟨.polynomial 12,[264, 247, 217, 17, 199],⟨areaIndex (2,5,8),true,(23037/200000)⟩⟩, .regular ⟨.polynomial 13,[8, 248, 258, 250, 27],⟨areaIndex (3,5,8),true,(166727/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[46, 284, 263, 16, 270, 289, 38],⟨areaIndex (1,2,8),true,(190281/1000000)⟩⟩, .regular ⟨.polynomial 52,[260, 0, 220, 46, 265, 3, 199],⟨areaIndex (1,8,9),true,(103329/500000)⟩⟩,
   .regular ⟨.polynomial 47,[266, 272, 9, 265, 278, 26, 20],⟨areaIndex (1,2,3),true,(80451/500000)⟩⟩, .regular ⟨.polynomial 16,[262, 266, 222, 27, 267, 257, 201],⟨areaIndex (4,8,9),true,(108099/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[277, 0, 262, 48, 49, 256, 40],⟨areaIndex (1,7,8),true,(3283/25000)⟩⟩, .regular ⟨.polynomial 48,[272, 256, 266, 27, 17, 263, 203],⟨areaIndex (4,7,8),true,(2369/25000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(2369/25000)⟩, ⟨areaIndex (1,7,8),true,(3283/25000)⟩, ⟨areaIndex (4,8,9),true,(108099/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(80451/500000)⟩, ⟨areaIndex (1,8,9),true,(103329/500000)⟩, ⟨areaIndex (1,2,8),true,(190281/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(166727/1000000)⟩, ⟨areaIndex (2,5,8),true,(23037/200000)⟩, ⟨areaIndex (1,5,8),true,(30317/200000)⟩,
   ⟨areaIndex (0,5,9),true,(90613/500000)⟩, ⟨areaIndex (0,2,5),true,(5757/40000)⟩, ⟨areaIndex (1,4,5),true,(31973/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 23,[290, 31, 6],⟨areaIndex (0,3,5),true,(6039/15625)⟩⟩, .regular ⟨.polynomial 24,[6, 277, 270],⟨areaIndex (1,2,4),true,(376281/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[281, 3, 266],⟨areaIndex (1,3,8),true,(7933/25000)⟩⟩, .regular ⟨.polynomial 53,[279, 7, 5],⟨areaIndex (1,4,9),true,(407757/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 5, 261],⟨areaIndex (1,5,7),true,(75181/200000)⟩⟩, .regular ⟨.polynomial 27,[19, 33, 269],⟨areaIndex (2,3,8),true,(322247/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[270, 18, 35],⟨areaIndex (3,8,9),true,(5133/15625)⟩⟩, .regular ⟨.polynomial 28,[267, 9, 262],⟨areaIndex (4,5,9),true,(294099/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[29],⟨areaIndex (0,1,3),false,(312109/500000)⟩⟩, .regular ⟨.polynomial 29,[31],⟨areaIndex (0,3,4),false,(23551/40000)⟩⟩,
   .regular ⟨.polynomial 54,[26],⟨areaIndex (1,3,4),false,(882297/1000000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (3,4,9),false,(293019/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(293019/500000)⟩, ⟨areaIndex (1,3,4),false,(882297/1000000)⟩, ⟨areaIndex (0,3,4),false,(23551/40000)⟩,
   ⟨areaIndex (0,1,3),false,(312109/500000)⟩, ⟨areaIndex (4,5,9),true,(294099/1000000)⟩, ⟨areaIndex (3,8,9),true,(5133/15625)⟩,
   ⟨areaIndex (2,3,8),true,(322247/1000000)⟩, ⟨areaIndex (1,5,7),true,(75181/200000)⟩, ⟨areaIndex (1,4,9),true,(407757/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(7933/25000)⟩, ⟨areaIndex (1,2,4),true,(376281/1000000)⟩, ⟨areaIndex (0,3,5),true,(6039/15625)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.support 32 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [10, 258] ⟨areaIndex (1,2,5),true,(3851/20000)⟩, .support 55 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [40, 52] ⟨areaIndex (0,1,9),true,(1672/15625)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[5, 293, 305, 41, 0, 267],⟨areaIndex (0,7,9),false,(536649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[6, 294, 306, 42, 31, 4],⟨areaIndex (1,4,7),false,(601861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[7, 295, 307, 43, 313, 265],⟨areaIndex (1,5,7),false,(681271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[8, 296, 308, 44, 38, 40],⟨areaIndex (3,4,7),true,(7973/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[9, 297, 309, 45, 17, 298],⟨areaIndex (3,5,7),true,(169331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[10, 298, 310, 46, 28, 293, 226],⟨areaIndex (5,7,9),false,(30081/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[269, 1, 15, 299, 23, 292],⟨areaIndex (2,3,7),true,(48517/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[270, 2, 16, 300, 34, 286],⟨areaIndex (3,7,9),true,(99217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[271, 28, 30, 19, 304, 292, 247],⟨areaIndex (2,8,9),true,(52583/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 23, 24, 299, 320, 312, 42],⟨areaIndex (0,5,8),true,(63479/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(63479/500000)⟩, ⟨areaIndex (2,8,9),true,(52583/500000)⟩, ⟨areaIndex (3,7,9),true,(99217/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(48517/500000)⟩, ⟨areaIndex (5,7,9),false,(30081/62500)⟩, ⟨areaIndex (3,5,7),true,(169331/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(7973/50000)⟩, ⟨areaIndex (1,5,7),false,(681271/1000000)⟩, ⟨areaIndex (1,4,7),false,(601861/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(536649/1000000)⟩, ⟨areaIndex (0,1,9),true,(1672/15625)⟩, ⟨areaIndex (1,2,5),true,(3851/20000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 281, 25, 32, 47, 291, 6],⟨areaIndex (3,4,8),true,(1899/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[271, 285, 32, 294, 222, 283, 42],⟨areaIndex (7,8,9),true,(68179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[14, 284, 4, 8, 20, 295, 3],⟨areaIndex (2,7,8),true,(13269/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[234, 44, 5, 8, 49, 324, 13],⟨areaIndex (0,1,7),true,(226319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[235, 45, 6, 9, 323, 38, 322],⟨areaIndex (0,2,7),true,(235231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[236, 284, 22, 35, 301, 254],⟨areaIndex (2,5,8),true,(115189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[10, 4, 285, 287, 11, 295],⟨areaIndex (3,5,8),true,(166819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[11, 5, 286, 288, 272, 289],⟨areaIndex (4,8,9),false,(139193/500000)⟩⟩,
   .regular ⟨.polynomial 56,[296, 32],⟨areaIndex (1,3,4),true,(69461/100000)⟩⟩, .regular ⟨.polynomial 35,[5, 324, 312],⟨areaIndex (0,1,3),true,(412319/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[5, 325, 13],⟨areaIndex (0,2,3),true,(85053/200000)⟩⟩, .regular ⟨.polynomial 36,[325, 323, 10],⟨areaIndex (0,3,4),true,(3759/10000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(3759/10000)⟩, ⟨areaIndex (0,2,3),true,(85053/200000)⟩, ⟨areaIndex (0,1,3),true,(412319/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(69461/100000)⟩, ⟨areaIndex (4,8,9),false,(139193/500000)⟩, ⟨areaIndex (3,5,8),true,(166819/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(115189/1000000)⟩, ⟨areaIndex (0,2,7),true,(235231/1000000)⟩, ⟨areaIndex (0,1,7),true,(226319/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(13269/100000)⟩, ⟨areaIndex (7,8,9),true,(68179/500000)⟩, ⟨areaIndex (3,4,8),true,(1899/10000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 37,[326, 12, 5],⟨areaIndex (0,3,5),true,(386777/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 322, 294],⟨areaIndex (0,5,7),true,(156479/500000)⟩⟩,
   .regular ⟨.polynomial 41,[307, 8, 298],⟨areaIndex (2,4,5),true,(301189/1000000)⟩⟩, .regular ⟨.polynomial 42,[296, 294, 13],⟨areaIndex (5,7,9),true,(161179/500000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 51, 337, 7, 289],⟨areaIndex (0,1,4),true,(23699/200000)⟩⟩, .regular ⟨.polynomial 5,[4, 320, 332, 321, 32],⟨areaIndex (3,5,7),true,(169373/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[45, 0, 321, 314, 291],⟨areaIndex (2,3,7),true,(97041/1000000)⟩⟩, .regular ⟨.polynomial 43,[46, 308, 323, 313, 247],⟨areaIndex (1,3,9),true,(200023/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[323, 309, 0, 2, 293],⟨areaIndex (3,7,9),true,(99397/1000000)⟩⟩, .regular ⟨.polynomial 45,[4, 312, 334, 12, 35],⟨areaIndex (1,4,5),true,(64217/500000)⟩⟩,
   .regular ⟨.polynomial 7,[343, 318, 9, 33, 295],⟨areaIndex (0,2,5),true,(144731/1000000)⟩⟩, .regular ⟨.polynomial 8,[344, 312, 10, 321, 296],⟨areaIndex (0,5,9),true,(90659/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(90659/500000)⟩, ⟨areaIndex (0,2,5),true,(144731/1000000)⟩, ⟨areaIndex (1,4,5),true,(64217/500000)⟩,
   ⟨areaIndex (3,7,9),true,(99397/1000000)⟩, ⟨areaIndex (1,3,9),true,(200023/1000000)⟩, ⟨areaIndex (2,3,7),true,(97041/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(169373/1000000)⟩, ⟨areaIndex (0,1,4),true,(23699/200000)⟩, ⟨areaIndex (5,7,9),true,(161179/500000)⟩,
   ⟨areaIndex (2,4,5),true,(301189/1000000)⟩, ⟨areaIndex (0,5,7),true,(156479/500000)⟩, ⟨areaIndex (0,3,5),true,(386777/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 10,[328, 303, 322, 17, 255],⟨areaIndex (1,5,8),true,(151629/1000000)⟩⟩, .regular ⟨.polynomial 12,[321, 304, 274, 18, 256],⟨areaIndex (2,5,8),true,(23041/200000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 305, 315, 307, 30],⟨areaIndex (3,5,8),true,(41707/250000)⟩⟩, .regular ⟨.polynomial 46,[49, 341, 320, 17, 327, 16, 41],⟨areaIndex (1,2,8),true,(23967/125000)⟩⟩,
   .regular ⟨.polynomial 52,[317, 0, 277, 49, 322, 3, 256],⟨areaIndex (1,8,9),true,(8323/40000)⟩⟩, .regular ⟨.polynomial 47,[323, 329, 9, 322, 335, 28, 21],⟨areaIndex (1,2,3),true,(161329/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[319, 323, 279, 29, 324, 314, 258],⟨areaIndex (4,8,9),true,(27029/250000)⟩⟩, .regular ⟨.polynomial 17,[334, 0, 319, 51, 52, 313, 43],⟨areaIndex (1,7,8),true,(132221/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[329, 313, 323, 29, 17, 320, 260],⟨areaIndex (4,7,8),true,(94791/1000000)⟩⟩, .regular ⟨.polynomial 58,[28, 348, 14],⟨areaIndex (0,2,3),true,(53159/125000)⟩⟩,
   .regular ⟨.polynomial 23,[348, 34, 7],⟨areaIndex (0,3,5),true,(193393/500000)⟩⟩, .regular ⟨.polynomial 24,[7, 335, 328],⟨areaIndex (1,2,4),true,(47217/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(47217/125000)⟩, ⟨areaIndex (0,3,5),true,(193393/500000)⟩, ⟨areaIndex (0,2,3),true,(53159/125000)⟩,
   ⟨areaIndex (4,7,8),true,(94791/1000000)⟩, ⟨areaIndex (1,7,8),true,(132221/1000000)⟩, ⟨areaIndex (4,8,9),true,(27029/250000)⟩,
   ⟨areaIndex (1,2,3),true,(161329/1000000)⟩, ⟨areaIndex (1,8,9),true,(8323/40000)⟩, ⟨areaIndex (1,2,8),true,(23967/125000)⟩,
   ⟨areaIndex (3,5,8),true,(41707/250000)⟩, ⟨areaIndex (2,5,8),true,(23041/200000)⟩, ⟨areaIndex (1,5,8),true,(151629/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 25,[339, 4, 324],⟨areaIndex (1,3,8),true,(318221/1000000)⟩⟩, .regular ⟨.polynomial 53,[337, 8, 6],⟨areaIndex (1,4,9),true,(409191/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 6, 319],⟨areaIndex (1,5,7),true,(7537/20000)⟩⟩, .regular ⟨.polynomial 27,[20, 36, 327],⟨areaIndex (2,3,8),true,(322731/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[328, 19, 38],⟨areaIndex (3,8,9),true,(65751/200000)⟩⟩, .regular ⟨.polynomial 28,[325, 10, 320],⟨areaIndex (4,5,9),true,(73529/250000)⟩⟩,
   .regular ⟨.polynomial 29,[30],⟨areaIndex (0,1,3),false,(6241/10000)⟩⟩, .regular ⟨.polynomial 29,[33],⟨areaIndex (0,3,4),false,(587681/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[27],⟨areaIndex (1,3,4),false,(176301/200000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (3,4,9),false,(586021/1000000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [10, 316] ⟨areaIndex (1,2,5),true,(38659/200000)⟩, .support 55 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [43, 56] ⟨areaIndex (0,1,9),true,(21519/200000)⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(21519/200000)⟩, ⟨areaIndex (1,2,5),true,(38659/200000)⟩, ⟨areaIndex (3,4,9),false,(586021/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(176301/200000)⟩, ⟨areaIndex (0,3,4),false,(587681/1000000)⟩, ⟨areaIndex (0,1,3),false,(6241/10000)⟩,
   ⟨areaIndex (4,5,9),true,(73529/250000)⟩, ⟨areaIndex (3,8,9),true,(65751/200000)⟩, ⟨areaIndex (2,3,8),true,(322731/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(7537/20000)⟩, ⟨areaIndex (1,4,9),true,(409191/1000000)⟩, ⟨areaIndex (1,3,8),true,(318221/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[5, 351, 363, 44, 0, 325],⟨areaIndex (0,7,9),false,(268257/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[6, 352, 364, 45, 32, 4],⟨areaIndex (1,4,7),false,(300567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[7, 353, 365, 46, 371, 323],⟨areaIndex (1,5,7),false,(681213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[8, 354, 366, 47, 39, 42],⟨areaIndex (3,4,7),true,(159521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[9, 355, 367, 48, 17, 356],⟨areaIndex (3,5,7),true,(84703/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[10, 356, 368, 49, 29, 351, 284],⟨areaIndex (5,7,9),false,(19249/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[327, 1, 15, 357, 24, 350],⟨areaIndex (2,3,7),true,(97119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[328, 2, 16, 358, 35, 344],⟨areaIndex (3,7,9),true,(24851/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[329, 29, 31, 19, 362, 350, 305],⟨areaIndex (2,8,9),true,(105201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 24, 25, 357, 378, 370, 43],⟨areaIndex (0,5,8),true,(127029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 339, 26, 33, 49, 349, 6],⟨areaIndex (3,4,8),true,(189939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[329, 343, 33, 352, 280, 341, 43],⟨areaIndex (7,8,9),true,(68183/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(68183/500000)⟩, ⟨areaIndex (3,4,8),true,(189939/1000000)⟩, ⟨areaIndex (0,5,8),true,(127029/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(105201/1000000)⟩, ⟨areaIndex (3,7,9),true,(24851/250000)⟩, ⟨areaIndex (2,3,7),true,(97119/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(19249/40000)⟩, ⟨areaIndex (3,5,7),true,(84703/500000)⟩, ⟨areaIndex (3,4,7),true,(159521/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(681213/1000000)⟩, ⟨areaIndex (1,4,7),false,(300567/500000)⟩, ⟨areaIndex (0,7,9),false,(268257/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[14, 342, 4, 8, 20, 353, 3],⟨areaIndex (2,7,8),true,(66389/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[292, 45, 5, 8, 51, 382, 13],⟨areaIndex (0,1,7),true,(7091/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[293, 46, 6, 9, 28, 39, 380],⟨areaIndex (0,2,7),true,(29451/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[294, 342, 22, 36, 359, 312],⟨areaIndex (2,5,8),true,(57603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[10, 4, 343, 345, 11, 353],⟨areaIndex (3,5,8),true,(166859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[11, 5, 344, 346, 330, 347],⟨areaIndex (4,8,9),false,(69589/250000)⟩⟩,
   .regular ⟨.polynomial 56,[354, 33],⟨areaIndex (1,3,4),true,(694641/1000000)⟩⟩, .regular ⟨.polynomial 35,[5, 382, 370],⟨areaIndex (0,1,3),true,(25807/62500)⟩⟩,
   .regular ⟨.polynomial 57,[5, 383, 13],⟨areaIndex (0,2,3),true,(425727/1000000)⟩⟩, .regular ⟨.polynomial 36,[383, 381, 10],⟨areaIndex (0,3,4),true,(375939/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[384, 12, 5],⟨areaIndex (0,3,5),true,(48361/125000)⟩⟩, .regular ⟨.polynomial 38,[13, 380, 352],⟨areaIndex (0,5,7),true,(313029/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(313029/1000000)⟩, ⟨areaIndex (0,3,5),true,(48361/125000)⟩, ⟨areaIndex (0,3,4),true,(375939/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(425727/1000000)⟩, ⟨areaIndex (0,1,3),true,(25807/62500)⟩, ⟨areaIndex (1,3,4),true,(694641/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(69589/250000)⟩, ⟨areaIndex (3,5,8),true,(166859/1000000)⟩, ⟨areaIndex (2,5,8),true,(57603/500000)⟩,
   ⟨areaIndex (0,2,7),true,(29451/125000)⟩, ⟨areaIndex (0,1,7),true,(7091/31250)⟩, ⟨areaIndex (2,7,8),true,(66389/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 41,[365, 8, 356],⟨areaIndex (2,4,5),true,(150603/500000)⟩⟩, .regular ⟨.polynomial 42,[354, 352, 13],⟨areaIndex (5,7,9),true,(161183/500000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 52, 395, 7, 347],⟨areaIndex (0,1,4),true,(118801/1000000)⟩⟩, .regular ⟨.polynomial 5,[4, 378, 390, 379, 32],⟨areaIndex (3,5,7),true,(169421/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[46, 0, 379, 372, 349],⟨areaIndex (2,3,7),true,(97121/1000000)⟩⟩, .regular ⟨.polynomial 43,[47, 366, 381, 371, 305],⟨areaIndex (1,3,9),true,(4007/20000)⟩⟩,
   .regular ⟨.polynomial 44,[381, 367, 0, 2, 351],⟨areaIndex (3,7,9),true,(99463/1000000)⟩⟩, .regular ⟨.polynomial 45,[4, 370, 392, 12, 35],⟨areaIndex (1,4,5),true,(64363/500000)⟩⟩,
   .regular ⟨.polynomial 7,[401, 376, 9, 33, 353],⟨areaIndex (0,2,5),true,(36261/250000)⟩⟩, .regular ⟨.polynomial 8,[402, 370, 10, 379, 354],⟨areaIndex (0,5,9),true,(181351/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[386, 361, 380, 17, 313],⟨areaIndex (1,5,8),true,(37911/250000)⟩⟩, .regular ⟨.polynomial 12,[379, 362, 332, 18, 314],⟨areaIndex (2,5,8),true,(115211/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(115211/1000000)⟩, ⟨areaIndex (1,5,8),true,(37911/250000)⟩, ⟨areaIndex (0,5,9),true,(181351/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(36261/250000)⟩, ⟨areaIndex (1,4,5),true,(64363/500000)⟩, ⟨areaIndex (3,7,9),true,(99463/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(4007/20000)⟩, ⟨areaIndex (2,3,7),true,(97121/1000000)⟩, ⟨areaIndex (3,5,7),true,(169421/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(118801/1000000)⟩, ⟨areaIndex (5,7,9),true,(161183/500000)⟩, ⟨areaIndex (2,4,5),true,(150603/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 13,[8, 363, 373, 365, 30],⟨areaIndex (3,5,8),true,(166861/1000000)⟩⟩, .regular ⟨.polynomial 46,[49, 399, 378, 17, 385, 16, 41],⟨areaIndex (1,2,8),true,(19249/100000)⟩⟩,
   .regular ⟨.polynomial 52,[375, 0, 335, 49, 380, 3, 314],⟨areaIndex (1,8,9),true,(208783/1000000)⟩⟩, .regular ⟨.polynomial 47,[381, 387, 9, 380, 393, 28, 21],⟨areaIndex (1,2,3),true,(161469/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[377, 381, 337, 29, 382, 372, 316],⟨areaIndex (4,8,9),true,(108121/1000000)⟩⟩, .regular ⟨.polynomial 17,[392, 0, 377, 51, 52, 371, 43],⟨areaIndex (1,7,8),true,(33149/250000)⟩⟩,
   .regular ⟨.polynomial 48,[387, 371, 381, 29, 17, 378, 318],⟨areaIndex (4,7,8),true,(47401/500000)⟩⟩, .regular ⟨.polynomial 58,[28, 406, 14],⟨areaIndex (0,2,3),true,(425729/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[406, 34, 7],⟨areaIndex (0,3,5),true,(38689/100000)⟩⟩, .regular ⟨.polynomial 24,[7, 393, 386],⟨areaIndex (1,2,4),true,(37849/100000)⟩⟩,
   .regular ⟨.polynomial 25,[397, 4, 382],⟨areaIndex (1,3,8),true,(79649/250000)⟩⟩, .regular ⟨.polynomial 53,[395, 8, 6],⟨areaIndex (1,4,9),true,(25619/62500)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(25619/62500)⟩, ⟨areaIndex (1,3,8),true,(79649/250000)⟩, ⟨areaIndex (1,2,4),true,(37849/100000)⟩,
   ⟨areaIndex (0,3,5),true,(38689/100000)⟩, ⟨areaIndex (0,2,3),true,(425729/1000000)⟩, ⟨areaIndex (4,7,8),true,(47401/500000)⟩,
   ⟨areaIndex (1,7,8),true,(33149/250000)⟩, ⟨areaIndex (4,8,9),true,(108121/1000000)⟩, ⟨areaIndex (1,2,3),true,(161469/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(208783/1000000)⟩, ⟨areaIndex (1,2,8),true,(19249/100000)⟩, ⟨areaIndex (3,5,8),true,(166861/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 26,[13, 6, 377],⟨areaIndex (1,5,7),true,(9431/25000)⟩⟩, .regular ⟨.polynomial 27,[20, 36, 385],⟨areaIndex (2,3,8),true,(322899/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[386, 19, 38],⟨areaIndex (3,8,9),true,(328829/1000000)⟩⟩, .regular ⟨.polynomial 28,[383, 10, 378],⟨areaIndex (4,5,9),true,(294121/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[30],⟨areaIndex (0,1,3),false,(624061/1000000)⟩⟩, .regular ⟨.polynomial 29,[33],⟨areaIndex (0,3,4),false,(36693/62500)⟩⟩,
   .regular ⟨.polynomial 54,[27],⟨areaIndex (1,3,4),false,(881199/1000000)⟩⟩, .regular ⟨.polynomial 30,[3],⟨areaIndex (3,4,9),false,(18313/31250)⟩⟩,
   .support 32 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [10, 374] ⟨areaIndex (1,2,5),true,(193681/1000000)⟩, .support 55 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [43, 56] ⟨areaIndex (0,1,9),true,(107907/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[5, 409, 421, 44, 0, 383],⟨areaIndex (0,7,9),false,(134113/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[6, 410, 422, 45, 32, 4],⟨areaIndex (1,4,7),false,(75107/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(75107/125000)⟩, ⟨areaIndex (0,7,9),false,(134113/250000)⟩, ⟨areaIndex (0,1,9),true,(107907/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(193681/1000000)⟩, ⟨areaIndex (3,4,9),false,(18313/31250)⟩, ⟨areaIndex (1,3,4),false,(881199/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(36693/62500)⟩, ⟨areaIndex (0,1,3),false,(624061/1000000)⟩, ⟨areaIndex (4,5,9),true,(294121/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(328829/1000000)⟩, ⟨areaIndex (2,3,8),true,(322899/1000000)⟩, ⟨areaIndex (1,5,7),true,(9431/25000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[7, 411, 423, 46, 429, 381],⟨areaIndex (1,5,7),false,(340597/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[8, 412, 424, 47, 39, 42],⟨areaIndex (3,4,7),true,(159541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[9, 413, 425, 48, 17, 414],⟨areaIndex (3,5,7),true,(21179/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[10, 414, 426, 49, 29, 409, 342],⟨areaIndex (5,7,9),false,(481201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[385, 1, 15, 415, 24, 408],⟨areaIndex (2,3,7),true,(97147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[386, 2, 16, 416, 35, 402],⟨areaIndex (3,7,9),true,(19893/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[387, 29, 31, 19, 420, 408, 363],⟨areaIndex (2,8,9),true,(21043/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 24, 25, 415, 436, 428, 43],⟨areaIndex (0,5,8),true,(25411/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 397, 26, 33, 49, 407, 6],⟨areaIndex (3,4,8),true,(2968/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[387, 401, 33, 410, 338, 399, 43],⟨areaIndex (7,8,9),true,(136367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[14, 400, 4, 8, 20, 411, 3],⟨areaIndex (2,7,8),true,(13281/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[350, 45, 5, 8, 51, 440, 13],⟨areaIndex (0,1,7),true,(113613/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(113613/500000)⟩, ⟨areaIndex (2,7,8),true,(13281/100000)⟩, ⟨areaIndex (7,8,9),true,(136367/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(2968/15625)⟩, ⟨areaIndex (0,5,8),true,(25411/200000)⟩, ⟨areaIndex (2,8,9),true,(21043/200000)⟩,
   ⟨areaIndex (3,7,9),true,(19893/200000)⟩, ⟨areaIndex (2,3,7),true,(97147/1000000)⟩, ⟨areaIndex (5,7,9),false,(481201/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(21179/125000)⟩, ⟨areaIndex (3,4,7),true,(159541/1000000)⟩, ⟨areaIndex (1,5,7),false,(340597/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[351, 46, 6, 9, 28, 39, 438],⟨areaIndex (0,2,7),true,(235843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[352, 400, 22, 36, 417, 370],⟨areaIndex (2,5,8),true,(28803/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[10, 4, 401, 403, 11, 411],⟨areaIndex (3,5,8),true,(20859/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[11, 5, 402, 404, 388, 405],⟨areaIndex (4,8,9),false,(139173/500000)⟩⟩,
   .regular ⟨.polynomial 56,[412, 33],⟨areaIndex (1,3,4),true,(173663/250000)⟩⟩, .regular ⟨.polynomial 35,[5, 440, 428],⟨areaIndex (0,1,3),true,(206613/500000)⟩⟩,
   .regular ⟨.polynomial 57,[5, 441, 13],⟨areaIndex (0,2,3),true,(42599/100000)⟩⟩, .regular ⟨.polynomial 36,[441, 439, 10],⟨areaIndex (0,3,4),true,(23497/62500)⟩⟩,
   .regular ⟨.polynomial 37,[442, 12, 5],⟨areaIndex (0,3,5),true,(386927/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 438, 410],⟨areaIndex (0,5,7),true,(62611/200000)⟩⟩,
   .regular ⟨.polynomial 41,[423, 8, 414],⟨areaIndex (2,4,5),true,(75303/250000)⟩⟩, .regular ⟨.polynomial 42,[412, 410, 13],⟨areaIndex (5,7,9),true,(322367/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(322367/1000000)⟩, ⟨areaIndex (2,4,5),true,(75303/250000)⟩, ⟨areaIndex (0,5,7),true,(62611/200000)⟩,
   ⟨areaIndex (0,3,5),true,(386927/1000000)⟩, ⟨areaIndex (0,3,4),true,(23497/62500)⟩, ⟨areaIndex (0,2,3),true,(42599/100000)⟩,
   ⟨areaIndex (0,1,3),true,(206613/500000)⟩, ⟨areaIndex (1,3,4),true,(173663/250000)⟩, ⟨areaIndex (4,8,9),false,(139173/500000)⟩,
   ⟨areaIndex (3,5,8),true,(20859/125000)⟩, ⟨areaIndex (2,5,8),true,(28803/250000)⟩, ⟨areaIndex (0,2,7),true,(235843/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 50,[6, 52, 453, 7, 405],⟨areaIndex (0,1,4),true,(29741/250000)⟩⟩, .regular ⟨.polynomial 5,[4, 436, 448, 437, 32],⟨areaIndex (3,5,7),true,(84719/500000)⟩⟩,
   .regular ⟨.polynomial 51,[46, 0, 437, 430, 407],⟨areaIndex (2,3,7),true,(24287/250000)⟩⟩, .regular ⟨.polynomial 43,[47, 424, 439, 429, 363],⟨areaIndex (1,3,9),true,(200457/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[439, 425, 0, 2, 409],⟨areaIndex (3,7,9),true,(24871/250000)⟩⟩, .regular ⟨.polynomial 45,[4, 428, 450, 12, 35],⟨areaIndex (1,4,5),true,(32221/250000)⟩⟩,
   .regular ⟨.polynomial 7,[459, 434, 9, 33, 411],⟨areaIndex (0,2,5),true,(72601/500000)⟩⟩, .regular ⟨.polynomial 8,[460, 428, 10, 437, 412],⟨areaIndex (0,5,9),true,(181363/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[444, 419, 438, 17, 371],⟨areaIndex (1,5,8),true,(151649/1000000)⟩⟩, .regular ⟨.polynomial 13,[7, 420, 430, 422, 29],⟨areaIndex (3,5,8),true,(166873/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[48, 456, 435, 16, 442, 15, 40],⟨areaIndex (1,2,8),true,(38579/200000)⟩⟩, .regular ⟨.polynomial 52,[432, 0, 392, 48, 437, 2, 371],⟨areaIndex (1,8,9),true,(52287/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(52287/250000)⟩, ⟨areaIndex (1,2,8),true,(38579/200000)⟩, ⟨areaIndex (3,5,8),true,(166873/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(151649/1000000)⟩, ⟨areaIndex (0,5,9),true,(181363/1000000)⟩, ⟨areaIndex (0,2,5),true,(72601/500000)⟩,
   ⟨areaIndex (1,4,5),true,(32221/250000)⟩, ⟨areaIndex (3,7,9),true,(24871/250000)⟩, ⟨areaIndex (1,3,9),true,(200457/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(24287/250000)⟩, ⟨areaIndex (3,5,7),true,(84719/500000)⟩, ⟨areaIndex (0,1,4),true,(29741/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 47,[438, 444, 8, 437, 450, 27, 20],⟨areaIndex (1,2,3),true,(80757/500000)⟩⟩, .regular ⟨.polynomial 16,[434, 438, 394, 28, 439, 429, 373],⟨areaIndex (4,8,9),true,(108123/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[449, 0, 434, 50, 51, 428, 42],⟨areaIndex (1,7,8),true,(132771/1000000)⟩⟩, .regular ⟨.polynomial 48,[444, 428, 438, 28, 16, 435, 375],⟨areaIndex (4,7,8),true,(18961/200000)⟩⟩,
   .regular ⟨.polynomial 58,[27, 463, 13],⟨areaIndex (0,2,3),true,(425991/1000000)⟩⟩, .regular ⟨.polynomial 23,[463, 33, 7],⟨areaIndex (0,3,5),true,(24183/62500)⟩⟩,
   .regular ⟨.polynomial 24,[7, 450, 443],⟨areaIndex (1,2,4),true,(75779/200000)⟩⟩, .regular ⟨.polynomial 25,[454, 4, 439],⟨areaIndex (1,3,8),true,(318771/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[452, 8, 6],⟨areaIndex (1,4,9),true,(410271/1000000)⟩⟩, .regular ⟨.polynomial 26,[12, 6, 434],⟨areaIndex (1,5,7),true,(18871/50000)⟩⟩,
   .regular ⟨.polynomial 27,[19, 35, 442],⟨areaIndex (2,3,8),true,(161479/500000)⟩⟩, .regular ⟨.polynomial 49,[443, 18, 37],⟨areaIndex (3,8,9),true,(328851/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(328851/1000000)⟩, ⟨areaIndex (2,3,8),true,(161479/500000)⟩, ⟨areaIndex (1,5,7),true,(18871/50000)⟩,
   ⟨areaIndex (1,4,9),true,(410271/1000000)⟩, ⟨areaIndex (1,3,8),true,(318771/1000000)⟩, ⟨areaIndex (1,2,4),true,(75779/200000)⟩,
   ⟨areaIndex (0,3,5),true,(24183/62500)⟩, ⟨areaIndex (0,2,3),true,(425991/1000000)⟩, ⟨areaIndex (4,7,8),true,(18961/200000)⟩,
   ⟨areaIndex (1,7,8),true,(132771/1000000)⟩, ⟨areaIndex (4,8,9),true,(108123/1000000)⟩, ⟨areaIndex (1,2,3),true,(80757/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 28,[440, 10, 435],⟨areaIndex (4,5,9),true,(294123/1000000)⟩⟩, .regular ⟨.polynomial 29,[29],⟨areaIndex (0,1,3),false,(39003/62500)⟩⟩,
   .regular ⟨.polynomial 29,[32],⟨areaIndex (0,3,4),false,(293387/500000)⟩⟩, .regular ⟨.polynomial 54,[26],⟨areaIndex (1,3,4),false,(220259/250000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (3,4,9),false,(293007/500000)⟩⟩, .support 55 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [41, 54] ⟨areaIndex (0,1,9),true,(10807/100000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[4, 465, 477, 42, 0, 439],⟨areaIndex (0,7,9),false,(536423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[5, 466, 478, 43, 30, 3],⟨areaIndex (1,4,7),false,(600711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[6, 467, 479, 44, 485, 437],⟨areaIndex (1,5,7),false,(681187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[7, 468, 480, 45, 37, 40],⟨areaIndex (3,4,7),true,(39887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[8, 469, 481, 46, 16, 470],⟨areaIndex (3,5,7),true,(169441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[9, 470, 482, 47, 27, 465, 398],⟨areaIndex (5,7,9),false,(60149/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(60149/125000)⟩, ⟨areaIndex (3,5,7),true,(169441/1000000)⟩, ⟨areaIndex (3,4,7),true,(39887/250000)⟩,
   ⟨areaIndex (1,5,7),false,(681187/1000000)⟩, ⟨areaIndex (1,4,7),false,(600711/1000000)⟩, ⟨areaIndex (0,7,9),false,(536423/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(10807/100000)⟩, ⟨areaIndex (3,4,9),false,(293007/500000)⟩, ⟨areaIndex (1,3,4),false,(220259/250000)⟩,
   ⟨areaIndex (0,3,4),false,(293387/500000)⟩, ⟨areaIndex (0,1,3),false,(39003/62500)⟩, ⟨areaIndex (4,5,9),true,(294123/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[441, 1, 14, 471, 23, 464],⟨areaIndex (2,3,7),true,(24289/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[442, 2, 15, 472, 33, 458],⟨areaIndex (3,7,9),true,(19897/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[443, 28, 29, 18, 476, 464, 419],⟨areaIndex (2,8,9),true,(52611/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 23, 24, 471, 492, 484, 41],⟨areaIndex (0,5,8),true,(31767/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[7, 453, 25, 31, 47, 463, 6],⟨areaIndex (3,4,8),true,(47489/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[12, 455, 3, 7, 18, 466, 2],⟨areaIndex (2,7,8),true,(132821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[405, 42, 4, 7, 48, 495, 12],⟨areaIndex (0,1,7),true,(22739/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[406, 43, 5, 8, 26, 36, 493],⟨areaIndex (0,2,7),true,(58993/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[407, 455, 20, 34, 472, 425],⟨areaIndex (2,5,8),true,(57607/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[9, 59, 456, 458, 10, 466],⟨areaIndex (3,5,8),true,(166877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[10, 60, 457, 459, 443, 460],⟨areaIndex (4,8,9),false,(139171/500000)⟩⟩, .regular ⟨.polynomial 56,[467, 31],⟨areaIndex (1,3,4),true,(138931/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(138931/200000)⟩, ⟨areaIndex (4,8,9),false,(139171/500000)⟩, ⟨areaIndex (3,5,8),true,(166877/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(57607/500000)⟩, ⟨areaIndex (0,2,7),true,(58993/250000)⟩, ⟨areaIndex (0,1,7),true,(22739/100000)⟩,
   ⟨areaIndex (2,7,8),true,(132821/1000000)⟩, ⟨areaIndex (3,4,8),true,(47489/250000)⟩, ⟨areaIndex (0,5,8),true,(31767/250000)⟩,
   ⟨areaIndex (2,8,9),true,(52611/500000)⟩, ⟨areaIndex (3,7,9),true,(19897/200000)⟩, ⟨areaIndex (2,3,7),true,(24289/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 35,[5, 495, 483],⟨areaIndex (0,1,3),true,(41339/100000)⟩⟩, .regular ⟨.polynomial 57,[5, 496, 12],⟨areaIndex (0,2,3),true,(26633/62500)⟩⟩,
   .regular ⟨.polynomial 37,[496, 10, 4],⟨areaIndex (0,3,5),true,(77389/200000)⟩⟩, .regular ⟨.polynomial 38,[11, 492, 464],⟨areaIndex (0,5,7),true,(78267/250000)⟩⟩,
   .regular ⟨.polynomial 41,[477, 7, 468],⟨areaIndex (2,4,5),true,(150607/500000)⟩⟩, .regular ⟨.polynomial 50,[4, 47, 506, 5, 458],⟨areaIndex (0,1,4),true,(29763/250000)⟩⟩,
   .regular ⟨.polynomial 43,[41, 475, 490, 480, 414],⟨areaIndex (1,3,9),true,(200491/1000000)⟩⟩, .regular ⟨.polynomial 8,[508, 476, 4, 485, 460],⟨areaIndex (0,5,9),true,(22671/125000)⟩⟩,
   .regular ⟨.polynomial 10,[492, 467, 486, 10, 419],⟨areaIndex (1,5,8),true,(151651/1000000)⟩⟩, .regular ⟨.polynomial 46,[38, 503, 482, 8, 489, 7, 30],⟨areaIndex (1,2,8),true,(19311/100000)⟩⟩,
   .regular ⟨.polynomial 52,[479, 0, 439, 38, 484, 1, 418],⟨areaIndex (1,8,9),true,(104669/500000)⟩⟩, .regular ⟨.polynomial 59,[10, 475, 8, 491, 512, 18, 464],⟨areaIndex (0,4,8),true,(93011/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(93011/1000000)⟩, ⟨areaIndex (1,8,9),true,(104669/500000)⟩, ⟨areaIndex (1,2,8),true,(19311/100000)⟩,
   ⟨areaIndex (1,5,8),true,(151651/1000000)⟩, ⟨areaIndex (0,5,9),true,(22671/125000)⟩, ⟨areaIndex (1,3,9),true,(200491/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(29763/250000)⟩, ⟨areaIndex (2,4,5),true,(150607/500000)⟩, ⟨areaIndex (0,5,7),true,(78267/250000)⟩,
   ⟨areaIndex (0,3,5),true,(77389/200000)⟩, ⟨areaIndex (0,2,3),true,(26633/62500)⟩, ⟨areaIndex (0,1,3),true,(41339/100000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 47,[486, 492, 5, 485, 498, 19, 13],⟨areaIndex (1,2,3),true,(161529/1000000)⟩⟩, .regular ⟨.polynomial 16,[482, 486, 442, 20, 487, 477, 421],⟨areaIndex (4,8,9),true,(27031/250000)⟩⟩,
   .regular ⟨.polynomial 17,[497, 0, 482, 41, 42, 476, 33],⟨areaIndex (1,7,8),true,(132857/1000000)⟩⟩, .regular ⟨.polynomial 48,[492, 476, 486, 21, 10, 483, 423],⟨areaIndex (4,7,8),true,(94807/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[510, 4, 23],⟨areaIndex (0,3,4),true,(375967/1000000)⟩⟩, .regular ⟨.polynomial 25,[500, 2, 485],⟨areaIndex (1,3,8),true,(318857/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[498, 7, 4],⟨areaIndex (1,4,9),true,(205231/500000)⟩⟩, .regular ⟨.polynomial 26,[10, 4, 480],⟨areaIndex (1,5,7),true,(94377/250000)⟩⟩,
   .regular ⟨.polynomial 28,[484, 6, 479],⟨areaIndex (4,5,9),true,(73531/250000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (0,1,3),false,(624033/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[16],⟨areaIndex (1,3,4),false,(220237/250000)⟩⟩, .regular ⟨.polynomial 30,[2],⟨areaIndex (3,4,9),false,(586013/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(586013/1000000)⟩, ⟨areaIndex (1,3,4),false,(220237/250000)⟩, ⟨areaIndex (0,1,3),false,(624033/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(73531/250000)⟩, ⟨areaIndex (1,5,7),true,(94377/250000)⟩, ⟨areaIndex (1,4,9),true,(205231/500000)⟩,
   ⟨areaIndex (1,3,8),true,(318857/1000000)⟩, ⟨areaIndex (0,3,4),true,(375967/1000000)⟩, ⟨areaIndex (4,7,8),true,(94807/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(132857/1000000)⟩, ⟨areaIndex (4,8,9),true,(27031/250000)⟩, ⟨areaIndex (1,2,3),true,(161529/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.support 55 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [29, 41] ⟨areaIndex (0,1,9),true,(21631/200000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[3, 508, 520, 30, 19, 2],⟨areaIndex (1,4,7),false,(60063/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[4, 509, 521, 31, 527, 479],⟨areaIndex (1,5,7),false,(34059/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[5, 510, 522, 32, 10, 27],⟨areaIndex (3,4,7),true,(31911/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[6, 511, 523, 33, 25, 512],⟨areaIndex (3,5,7),true,(21181/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[7, 512, 524, 34, 21, 507, 440],⟨areaIndex (5,7,9),false,(15037/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[483, 1, 10, 513, 23, 499],⟨areaIndex (3,7,9),true,(24873/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 15, 16, 511, 532, 524, 27],⟨areaIndex (0,5,8),true,(63537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[5, 493, 17, 23, 32, 503, 4],⟨areaIndex (3,4,8),true,(189959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[444, 81, 2, 4, 32, 534, 8],⟨areaIndex (0,1,7),true,(56869/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[4, 96, 493, 495, 5, 503],⟨areaIndex (3,5,8),true,(166881/1000000)⟩⟩, .regular ⟨.polynomial 56,[503, 19],⟨areaIndex (1,3,4),true,(694657/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(694657/1000000)⟩, ⟨areaIndex (3,5,8),true,(166881/1000000)⟩, ⟨areaIndex (0,1,7),true,(56869/250000)⟩,
   ⟨areaIndex (3,4,8),true,(189959/1000000)⟩, ⟨areaIndex (0,5,8),true,(63537/500000)⟩, ⟨areaIndex (3,7,9),true,(24873/250000)⟩,
   ⟨areaIndex (5,7,9),false,(15037/31250)⟩, ⟨areaIndex (3,5,7),true,(21181/125000)⟩, ⟨areaIndex (3,4,7),true,(31911/200000)⟩,
   ⟨areaIndex (1,5,7),false,(34059/50000)⟩, ⟨areaIndex (1,4,7),false,(60063/100000)⟩, ⟨areaIndex (0,1,9),true,(21631/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 35,[2, 531, 519],⟨areaIndex (0,1,3),true,(103369/250000)⟩⟩, .regular ⟨.polynomial 37,[531, 5, 2],⟨areaIndex (0,3,5),true,(77391/200000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 521, 533, 522, 16],⟨areaIndex (3,5,7),true,(169449/1000000)⟩⟩, .regular ⟨.polynomial 43,[26, 508, 523, 513, 447],⟨areaIndex (1,3,9),true,(200503/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[523, 509, 0, 1, 493],⟨areaIndex (3,7,9),true,(19899/200000)⟩⟩, .regular ⟨.polynomial 10,[525, 500, 519, 6, 452],⟨areaIndex (1,5,8),true,(37913/250000)⟩⟩,
   .regular ⟨.polynomial 12,[518, 501, 471, 7, 453],⟨areaIndex (2,5,8),true,(23043/200000)⟩⟩, .regular ⟨.polynomial 59,[6, 507, 5, 523, 544, 10, 496],⟨areaIndex (0,4,8),true,(4651/50000)⟩⟩,
   .regular ⟨.polynomial 17,[527, 30, 512, 25, 26, 506, 20],⟨areaIndex (1,7,8),true,(132901/1000000)⟩⟩, .regular ⟨.polynomial 22,[539, 1, 12],⟨areaIndex (0,3,4),true,(375979/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[519, 3, 510],⟨areaIndex (2,4,5),true,(60243/200000)⟩⟩, .regular ⟨.polynomial 49,[515, 6, 109],⟨areaIndex (3,8,9),true,(164431/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(164431/500000)⟩, ⟨areaIndex (2,4,5),true,(60243/200000)⟩, ⟨areaIndex (0,3,4),true,(375979/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(132901/1000000)⟩, ⟨areaIndex (0,4,8),true,(4651/50000)⟩, ⟨areaIndex (2,5,8),true,(23043/200000)⟩,
   ⟨areaIndex (1,5,8),true,(37913/250000)⟩, ⟨areaIndex (3,7,9),true,(19899/200000)⟩, ⟨areaIndex (1,3,9),true,(200503/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(169449/1000000)⟩, ⟨areaIndex (0,3,5),true,(77391/200000)⟩, ⟨areaIndex (0,1,3),true,(103369/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 29,[2],⟨areaIndex (0,1,3),false,(624021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[0, 532, 544, 15, 550, 502],⟨areaIndex (1,5,7),false,(340587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[1, 533, 545, 16, 4, 14],⟨areaIndex (3,4,7),true,(3989/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,4, false⟩,[1, 512, 6, 9, 15, 522, 0],⟨areaIndex (3,4,8),true,(94981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,5, true⟩,[463, 511, 4, 17, 463],⟨areaIndex (3,5,8),false,(14611/40000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(14611/40000)⟩, ⟨areaIndex (3,4,8),true,(94981/500000)⟩, ⟨areaIndex (3,4,7),true,(3989/25000)⟩,
   ⟨areaIndex (1,5,7),false,(340587/500000)⟩, ⟨areaIndex (0,1,3),false,(624021/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(624021/1000000)⟩, ⟨areaIndex (0,3,4),true,(375979/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(694657/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,5,7),false,(340587/500000)⟩,
   ⟨areaIndex (2,4,5),true,(60243/200000)⟩, ⟨areaIndex (2,7,9),true,(19313/200000)⟩, ⟨areaIndex (3,4,5),false,(186137/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(94981/500000)⟩, ⟨areaIndex (3,5,8),false,(14611/40000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(19899/200000)⟩, ⟨areaIndex (3,8,9),true,(164431/500000)⟩, ⟨areaIndex (5,7,9),true,(322367/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmpmpmmmStage1
