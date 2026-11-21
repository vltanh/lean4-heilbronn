module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmpmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(653729/1000000)), ((21139/200000),(61499/125000)), ((6191/12500),(881577/1000000)), ((701/1600),(907/1000)), ((21139/200000),(68063/125000)), ((561121/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((142953/500000),(716827/1000000)), ((212863/1000000),(617543/1000000)), ((300433/1000000),(907/1000)), ((29649/62500),(109883/125000)), ((71/100),(1)), ((119863/1000000),(519063/1000000))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(11924237/12500000)⟩,
   ⟨areaIndex (2,3,4),false,(171614719/200000000)⟩, ⟨areaIndex (1,5,9),false,(189833472757/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,8),false,(70083174427/100000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,8),false,(42628120903/62500000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(841174419001/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(97292038229/125000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (11924237/12500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (171614719/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (189833472757/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (70083174427/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (42628120903/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (841174419001/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (97292038229/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (1,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 4 2 3 5 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 7 2 3 5 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 7 1 3 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 9 1 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 5 0 4 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 5 1 4 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 4 8 2 3 5 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 8 9 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (0,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,2,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,4,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (3,5,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,1,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,3,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (0,5,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (0,8,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,2,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,2,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,8,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,4,5) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,5,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (3,4,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (3,4,9) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (3,5,9) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 1 7 2 3 5 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 4 1 3 5 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 2 4 1 3 7 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 3 5 1 2 4 8

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 4 7 2 3 5 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 8 0 3 5 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,3,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (1,7,8,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (3,5,7,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def terms53 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation54 : Relation := .fan (0,4,9) 7

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (2,3,4) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def terms61 : SignedPoly := [((1),[(1,2,4),(2,4,5)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,5)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation62 : Relation := .plucker ⟨7,1,3,8,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   clause61_holds S hs,
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 41, 25],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 1,[8, 42, 23],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 31, 24],⟨areaIndex (2,3,8),false,(581939/1000000)⟩⟩, .regular ⟨.polynomial 3,[69, 46, 66, 52, 19],⟨areaIndex (1,2,5),true,(18807/200000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 44, 49, 48, 9],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 5,[49, 42, 47, 43, 11],⟨areaIndex (1,4,7),true,(52217/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 30, 50, 39, 9],⟨areaIndex (1,3,9),true,(27029/250000)⟩⟩, .regular ⟨.polynomial 7,[2, 29, 48, 41, 14],⟨areaIndex (2,3,8),true,(205051/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 30, 51, 37, 10],⟨areaIndex (1,5,8),true,(106071/500000)⟩⟩, .regular ⟨.polynomial 9,[50, 27, 44, 34, 8],⟨areaIndex (3,8,9),true,(19871/200000)⟩⟩,
   .regular ⟨.polynomial 10,[31, 58, 38, 54, 43, 49, 12],⟨areaIndex (1,4,9),true,(294879/1000000)⟩⟩, .regular ⟨.polynomial 11,[45, 48, 33, 58, 40, 53, 8],⟨areaIndex (1,5,7),true,(85179/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(85179/500000)⟩, ⟨areaIndex (1,4,9),true,(294879/1000000)⟩, ⟨areaIndex (3,8,9),true,(19871/200000)⟩,
   ⟨areaIndex (1,5,8),true,(106071/500000)⟩, ⟨areaIndex (2,3,8),true,(205051/1000000)⟩, ⟨areaIndex (1,3,9),true,(27029/250000)⟩,
   ⟨areaIndex (1,4,7),true,(52217/500000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,2,5),true,(18807/200000)⟩,
   ⟨areaIndex (2,3,8),false,(581939/1000000)⟩, ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (1,4,8),false,(104461/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[55, 39, 34, 59, 53, 42, 10],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩, .regular ⟨.polynomial 13,[35, 58, 4, 46, 54, 41, 20],⟨areaIndex (2,8,9),true,(107273/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[32, 74, 64, 40, 69, 36, 14],⟨areaIndex (0,4,8),true,(19123/200000)⟩⟩, .regular ⟨.polynomial 15,[33, 58, 50, 41, 4, 37, 15],⟨areaIndex (1,4,8),true,(36209/250000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 34, 44, 41, 49, 35, 16],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 17,[43, 3, 49, 7, 51, 35, 20],⟨areaIndex (5,8,9),true,(29787/250000)⟩⟩,
   .regular ⟨.polynomial 18,[76, 3, 43],⟨areaIndex (0,3,4),true,(56323/200000)⟩⟩, .regular ⟨.polynomial 19,[66, 13, 50],⟨areaIndex (1,2,4),true,(145217/500000)⟩⟩,
   .regular ⟨.polynomial 20,[28, 4, 45],⟨areaIndex (1,3,8),false,(656469/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 4, 46],⟨areaIndex (2,3,4),true,(209913/500000)⟩⟩,
   .regular ⟨.polynomial 22,[47, 12, 40],⟨areaIndex (3,4,9),true,(57071/200000)⟩⟩, .regular ⟨.polynomial 23,[45, 13, 5],⟨areaIndex (3,5,9),true,(311503/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(311503/1000000)⟩, ⟨areaIndex (3,4,9),true,(57071/200000)⟩, ⟨areaIndex (2,3,4),true,(209913/500000)⟩,
   ⟨areaIndex (1,3,8),false,(656469/1000000)⟩, ⟨areaIndex (1,2,4),true,(145217/500000)⟩, ⟨areaIndex (0,3,4),true,(56323/200000)⟩,
   ⟨areaIndex (5,8,9),true,(29787/250000)⟩, ⟨areaIndex (2,4,8),true,(4871/40000)⟩, ⟨areaIndex (1,4,8),true,(36209/250000)⟩,
   ⟨areaIndex (0,4,8),true,(19123/200000)⟩, ⟨areaIndex (2,8,9),true,(107273/1000000)⟩, ⟨areaIndex (2,3,7),true,(160373/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[89],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 25,[51],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,5),false,(290087/500000)⟩⟩,
   .regular ⟨.polynomial 27,[60],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[44, 60, 85, 91, 79, 15, 47],⟨areaIndex (7,8,9),true,(57571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, true⟩,[5, 55, 15, 88, 43, 42],⟨areaIndex (0,8,9),false,(377139/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[45, 53, 85, 89, 92, 64, 59],⟨areaIndex (2,8,9),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[1, 2, 83, 84, 98, 78, 77],⟨areaIndex (1,2,7),true,(115933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[43, 64, 27, 0, 68, 1, 51],⟨areaIndex (7,8,9),true,(117939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[43, 61, 71, 1, 73, 66, 53],⟨areaIndex (4,5,7),true,(30023/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[43, 60, 19, 76, 98, 95, 92],⟨areaIndex (0,5,8),true,(123123/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(123123/1000000)⟩, ⟨areaIndex (4,5,7),true,(30023/250000)⟩, ⟨areaIndex (7,8,9),true,(117939/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(115933/1000000)⟩, ⟨areaIndex (2,8,9),true,(112653/1000000)⟩, ⟨areaIndex (0,8,9),false,(377139/500000)⟩,
   ⟨areaIndex (7,8,9),true,(57571/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(290087/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[44, 61, 20, 77, 29, 13],⟨areaIndex (3,8,9),true,(50133/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[44, 60, 25, 79, 82, 70, 65],⟨areaIndex (2,7,9),true,(110469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[45, 60, 29, 79, 83, 71, 66],⟨areaIndex (2,8,9),true,(145409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[18, 59, 76, 81, 103, 20, 24],⟨areaIndex (0,4,7),true,(123393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[19, 60, 77, 82, 103, 100, 4],⟨areaIndex (0,5,7),true,(123617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[20, 61, 78, 83, 85, 25],⟨areaIndex (1,4,7),true,(23767/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[46, 59, 78, 30, 26, 61, 60],⟨areaIndex (4,7,8),true,(49039/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[14, 68, 26, 35, 104, 56, 55],⟨areaIndex (0,8,9),false,(184727/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[15, 69, 27, 36, 55, 54],⟨areaIndex (1,2,8),false,(330987/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[16, 70, 28, 37, 25, 89],⟨areaIndex (1,4,8),true,(154677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 69, 76, 33, 112, 111, 109],⟨areaIndex (0,1,7),true,(112071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[20, 69, 76, 39, 42, 54],⟨areaIndex (1,3,8),false,(143421/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(143421/250000)⟩, ⟨areaIndex (0,1,7),true,(112071/1000000)⟩, ⟨areaIndex (1,4,8),true,(154677/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(330987/500000)⟩, ⟨areaIndex (0,8,9),false,(184727/250000)⟩, ⟨areaIndex (4,7,8),true,(49039/500000)⟩,
   ⟨areaIndex (1,4,7),true,(23767/200000)⟩, ⟨areaIndex (0,5,7),true,(123617/1000000)⟩, ⟨areaIndex (0,4,7),true,(123393/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(145409/1000000)⟩, ⟨areaIndex (2,7,9),true,(110469/1000000)⟩, ⟨areaIndex (3,8,9),true,(50133/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[20, 13, 78, 79, 26, 82],⟨areaIndex (2,3,7),true,(89271/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[21, 14, 79, 80, 82, 26, 25],⟨areaIndex (3,7,9),true,(158859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[51, 68, 13, 75, 110, 107, 103],⟨areaIndex (0,5,8),true,(2857/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[52, 69, 14, 76, 85, 83, 79],⟨areaIndex (2,5,8),true,(83653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[53, 70, 15, 77, 3, 83, 14],⟨areaIndex (2,7,8),true,(26701/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[54, 71, 16, 78, 76, 18, 70],⟨areaIndex (5,7,8),true,(121839/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[91, 11],⟨areaIndex (1,3,4),true,(87241/125000)⟩⟩, .regular ⟨.polynomial 29,[92, 1],⟨areaIndex (1,3,5),true,(721689/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 76],⟨areaIndex (2,3,5),true,(353327/500000)⟩⟩, .regular ⟨.polynomial 31,[10, 116, 99],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[116, 7, 80],⟨areaIndex (0,3,5),true,(6577/20000)⟩⟩, .regular ⟨.polynomial 33,[118, 110, 9],⟨areaIndex (0,3,9),true,(344859/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(344859/1000000)⟩, ⟨areaIndex (0,3,5),true,(6577/20000)⟩, ⟨areaIndex (0,1,3),true,(298071/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(353327/500000)⟩, ⟨areaIndex (1,3,5),true,(721689/1000000)⟩, ⟨areaIndex (1,3,4),true,(87241/125000)⟩,
   ⟨areaIndex (5,7,8),true,(121839/1000000)⟩, ⟨areaIndex (2,7,8),true,(26701/250000)⟩, ⟨areaIndex (2,5,8),true,(83653/250000)⟩,
   ⟨areaIndex (0,5,8),true,(2857/20000)⟩, ⟨areaIndex (3,7,9),true,(158859/1000000)⟩, ⟨areaIndex (2,3,7),true,(89271/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[19, 111, 77],⟨areaIndex (0,5,9),true,(309617/1000000)⟩⟩, .regular ⟨.polynomial 35,[113, 112, 27],⟨areaIndex (0,8,9),true,(303939/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 20, 93],⟨areaIndex (1,2,4),true,(40971/125000)⟩⟩, .regular ⟨.polynomial 37,[30, 100, 10],⟨areaIndex (1,2,8),true,(315737/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[101, 100, 30],⟨areaIndex (1,8,9),true,(303939/1000000)⟩⟩, .regular ⟨.polynomial 2,[38, 13, 87],⟨areaIndex (2,3,8),false,(119847/250000)⟩⟩,
   .regular ⟨.polynomial 39,[97, 96, 31],⟨areaIndex (2,4,5),true,(76523/250000)⟩⟩, .regular ⟨.polynomial 40,[97, 29, 84],⟨areaIndex (2,5,9),true,(296469/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[93, 88, 25],⟨areaIndex (3,4,7),true,(142039/500000)⟩⟩, .regular ⟨.polynomial 42,[94, 32, 87],⟨areaIndex (3,4,9),true,(143133/500000)⟩⟩,
   .regular ⟨.polynomial 43,[92, 33, 52],⟨areaIndex (3,5,9),true,(156207/500000)⟩⟩, .regular ⟨.polynomial 4,[8, 64, 116, 16, 76],⟨areaIndex (1,2,3),true,(112203/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(112203/1000000)⟩, ⟨areaIndex (3,5,9),true,(156207/500000)⟩, ⟨areaIndex (3,4,9),true,(143133/500000)⟩,
   ⟨areaIndex (3,4,7),true,(142039/500000)⟩, ⟨areaIndex (2,5,9),true,(296469/1000000)⟩, ⟨areaIndex (2,4,5),true,(76523/250000)⟩,
   ⟨areaIndex (2,3,8),false,(119847/250000)⟩, ⟨areaIndex (1,8,9),true,(303939/1000000)⟩, ⟨areaIndex (1,2,8),true,(315737/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(40971/125000)⟩, ⟨areaIndex (0,8,9),true,(303939/1000000)⟩, ⟨areaIndex (0,5,9),true,(309617/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 5,[17, 109, 114, 26, 24],⟨areaIndex (1,4,7),true,(27643/200000)⟩⟩, .regular ⟨.polynomial 6,[1, 3, 18, 106, 44],⟨areaIndex (1,3,9),true,(134573/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 96, 115, 17, 81],⟨areaIndex (2,3,8),true,(52413/250000)⟩⟩, .regular ⟨.polynomial 9,[116, 93, 10, 100, 74],⟨areaIndex (3,8,9),true,(25949/250000)⟩⟩,
   .regular ⟨.polynomial 11,[19, 113, 98, 43, 24, 118, 10],⟨areaIndex (1,5,7),true,(224493/1000000)⟩⟩, .regular ⟨.polynomial 44,[6, 44, 9, 119, 110, 0, 50],⟨areaIndex (1,7,9),true,(1867/20000)⟩⟩,
   .regular ⟨.polynomial 45,[22, 61, 100, 15, 119, 11, 49],⟨areaIndex (1,5,8),true,(56523/200000)⟩⟩, .regular ⟨.polynomial 46,[121, 62, 116, 57, 120, 110, 89],⟨areaIndex (3,7,8),true,(2459/25000)⟩⟩,
   .regular ⟨.polynomial 12,[24, 27, 102, 47, 121, 110, 78],⟨areaIndex (2,3,7),true,(23013/125000)⟩⟩, .regular ⟨.polynomial 47,[18, 103, 64, 25, 17, 107, 54],⟨areaIndex (1,4,8),true,(162877/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 113, 14, 13, 115, 47, 55],⟨areaIndex (4,7,9),true,(137203/1000000)⟩⟩, .regular ⟨.polynomial 49,[24, 101, 22, 108, 23, 102, 57],⟨areaIndex (0,4,8),true,(116179/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(116179/1000000)⟩, ⟨areaIndex (4,7,9),true,(137203/1000000)⟩, ⟨areaIndex (1,4,8),true,(162877/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(23013/125000)⟩, ⟨areaIndex (3,7,8),true,(2459/25000)⟩, ⟨areaIndex (1,5,8),true,(56523/200000)⟩,
   ⟨areaIndex (1,7,9),true,(1867/20000)⟩, ⟨areaIndex (1,5,7),true,(224493/1000000)⟩, ⟨areaIndex (3,8,9),true,(25949/250000)⟩,
   ⟨areaIndex (2,3,8),true,(52413/250000)⟩, ⟨areaIndex (1,3,9),true,(134573/1000000)⟩, ⟨areaIndex (1,4,7),true,(27643/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[27, 102, 16, 109, 117, 103, 58],⟨areaIndex (2,4,8),true,(64753/500000)⟩⟩, .regular ⟨.polynomial 17,[111, 46, 18, 9, 28, 103, 56],⟨areaIndex (5,8,9),true,(15397/100000)⟩⟩,
   .regular ⟨.polynomial 18,[144, 2, 111],⟨areaIndex (0,3,4),true,(302179/1000000)⟩⟩, .regular ⟨.polynomial 19,[54, 14, 118],⟨areaIndex (1,2,4),true,(86787/250000)⟩⟩,
   .regular ⟨.polynomial 50,[130, 125, 8],⟨areaIndex (1,3,8),true,(7109/25000)⟩⟩, .regular ⟨.polynomial 51,[126, 11, 55],⟨areaIndex (1,8,9),true,(304289/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 5, 115],⟨areaIndex (2,3,4),true,(216079/500000)⟩⟩, .regular ⟨.polynomial 52,[113, 11, 37],⟨areaIndex (3,5,7),true,(313199/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[114, 16, 6],⟨areaIndex (3,5,9),true,(175383/500000)⟩⟩, .regular ⟨.polynomial 24,[35],⟨areaIndex (0,3,4),false,(701929/1000000)⟩⟩,
   .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [30, 46] ⟨areaIndex (1,2,3),true,(34669/250000)⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(283921/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(283921/500000)⟩, ⟨areaIndex (1,2,3),true,(34669/250000)⟩, ⟨areaIndex (0,3,4),false,(701929/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(175383/500000)⟩, ⟨areaIndex (3,5,7),true,(313199/1000000)⟩, ⟨areaIndex (2,3,4),true,(216079/500000)⟩,
   ⟨areaIndex (1,8,9),true,(304289/1000000)⟩, ⟨areaIndex (1,3,8),true,(7109/25000)⟩, ⟨areaIndex (1,2,4),true,(86787/250000)⟩,
   ⟨areaIndex (0,3,4),true,(302179/1000000)⟩, ⟨areaIndex (5,8,9),true,(15397/100000)⟩, ⟨areaIndex (2,4,8),true,(64753/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[29],⟨areaIndex (2,3,4),false,(173477/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[112, 128, 57, 159, 35, 58, 115],⟨areaIndex (7,8,9),true,(124009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[54, 0, 149, 150, 164, 34, 143],⟨areaIndex (1,2,7),true,(121033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[109, 130, 26, 0, 9, 60, 117],⟨areaIndex (7,8,9),true,(127661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[55, 47, 137, 1, 139, 33, 119],⟨areaIndex (4,5,7),true,(24997/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[108, 9, 24, 143, 146, 134, 33],⟨areaIndex (2,7,9),true,(11211/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[109, 124, 23, 13, 109],⟨areaIndex (1,5,8),false,(612811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[110, 125, 24, 14, 8, 46],⟨areaIndex (2,3,8),true,(215963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[111, 126, 25, 15, 149, 137, 36],⟨areaIndex (2,8,9),true,(18929/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[112, 127, 26, 16, 31, 12],⟨areaIndex (3,8,9),true,(113373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[58, 26, 143, 148, 170, 19, 22],⟨areaIndex (0,4,7),true,(69623/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[59, 27, 144, 149, 170, 48, 56],⟨areaIndex (0,5,7),true,(69657/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(69657/500000)⟩, ⟨areaIndex (0,4,7),true,(69623/500000)⟩, ⟨areaIndex (3,8,9),true,(113373/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(18929/125000)⟩, ⟨areaIndex (2,3,8),true,(215963/1000000)⟩, ⟨areaIndex (1,5,8),false,(612811/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(11211/100000)⟩, ⟨areaIndex (4,5,7),true,(24997/200000)⟩, ⟨areaIndex (7,8,9),true,(127661/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(121033/1000000)⟩, ⟨areaIndex (7,8,9),true,(124009/1000000)⟩, ⟨areaIndex (2,3,4),false,(173477/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[60, 28, 145, 150, 53, 26],⟨areaIndex (1,4,7),true,(27909/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[113, 126, 31, 32, 27, 128, 127],⟨areaIndex (4,7,8),true,(49923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[13, 135, 25, 6, 121, 120],⟨areaIndex (1,2,8),false,(328307/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[14, 136, 26, 7, 23, 56],⟨areaIndex (1,4,8),true,(88391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[85, 20, 142, 31, 178, 54, 175],⟨areaIndex (0,1,7),true,(114027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[86, 135, 61, 9, 18, 120],⟨areaIndex (1,3,8),false,(63641/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[18, 13, 144, 145, 23, 57],⟨areaIndex (2,3,7),true,(11657/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[116, 133, 9, 140, 56, 172, 54],⟨areaIndex (0,5,8),true,(153633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[117, 134, 10, 141, 59, 49, 48],⟨areaIndex (2,5,8),true,(22063/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[118, 135, 11, 142, 2, 148, 15],⟨areaIndex (2,7,8),true,(108091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[119, 136, 12, 143, 26, 17, 135],⟨areaIndex (5,7,8),true,(127733/1000000)⟩⟩, .regular ⟨.polynomial 28,[156, 9],⟨areaIndex (1,3,4),true,(43731/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(43731/62500)⟩, ⟨areaIndex (5,7,8),true,(127733/1000000)⟩, ⟨areaIndex (2,7,8),true,(108091/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(22063/62500)⟩, ⟨areaIndex (0,5,8),true,(153633/1000000)⟩, ⟨areaIndex (2,3,7),true,(11657/62500)⟩,
   ⟨areaIndex (1,3,8),false,(63641/125000)⟩, ⟨areaIndex (0,1,7),true,(114027/1000000)⟩, ⟨areaIndex (1,4,8),true,(88391/500000)⟩,
   ⟨areaIndex (1,2,8),false,(328307/500000)⟩, ⟨areaIndex (4,7,8),true,(49923/500000)⟩, ⟨areaIndex (1,4,7),true,(27909/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 29,[157, 1],⟨areaIndex (1,3,5),true,(727583/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 41],⟨areaIndex (2,3,5),true,(713301/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 181, 164],⟨areaIndex (0,1,3),true,(300027/1000000)⟩⟩, .regular ⟨.polynomial 32,[181, 7, 145],⟨areaIndex (0,3,5),true,(339633/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[17, 175, 41],⟨areaIndex (0,4,9),true,(369449/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 176, 142],⟨areaIndex (0,5,9),true,(162657/500000)⟩⟩,
   .regular ⟨.polynomial 35,[178, 177, 26],⟨areaIndex (0,8,9),true,(313661/1000000)⟩⟩, .regular ⟨.polynomial 36,[28, 18, 158],⟨areaIndex (1,2,4),true,(176789/500000)⟩⟩,
   .regular ⟨.polynomial 37,[29, 165, 10],⟨areaIndex (1,2,8),true,(80531/250000)⟩⟩, .regular ⟨.polynomial 38,[166, 51, 29],⟨areaIndex (1,8,9),true,(314011/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[26, 45, 155],⟨areaIndex (2,3,4),true,(438469/1000000)⟩⟩, .regular ⟨.polynomial 2,[104, 14, 153],⟨areaIndex (2,3,8),false,(7203/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(7203/15625)⟩, ⟨areaIndex (2,3,4),true,(438469/1000000)⟩, ⟨areaIndex (1,8,9),true,(314011/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(80531/250000)⟩, ⟨areaIndex (1,2,4),true,(176789/500000)⟩, ⟨areaIndex (0,8,9),true,(313661/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(162657/500000)⟩, ⟨areaIndex (0,4,9),true,(369449/1000000)⟩, ⟨areaIndex (0,3,5),true,(339633/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(300027/1000000)⟩, ⟨areaIndex (2,3,5),true,(713301/1000000)⟩, ⟨areaIndex (1,3,5),true,(727583/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 39,[163, 162, 31],⟨areaIndex (2,4,5),true,(62197/200000)⟩⟩, .regular ⟨.polynomial 40,[163, 31, 150],⟨areaIndex (2,5,9),true,(29811/100000)⟩⟩,
   .regular ⟨.polynomial 41,[159, 54, 24],⟨areaIndex (3,4,7),true,(145603/500000)⟩⟩, .regular ⟨.polynomial 42,[160, 29, 153],⟨areaIndex (3,4,9),true,(299373/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[158, 30, 50],⟨areaIndex (3,5,9),true,(360343/1000000)⟩⟩, .regular ⟨.polynomial 5,[17, 174, 179, 25, 23],⟨areaIndex (1,4,7),true,(80051/500000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 2, 18, 171, 41],⟨areaIndex (1,3,9),true,(38401/250000)⟩⟩, .regular ⟨.polynomial 7,[44, 161, 50, 17, 146],⟨areaIndex (2,3,8),true,(13617/62500)⟩⟩,
   .regular ⟨.polynomial 56,[204, 166, 197, 20, 46],⟨areaIndex (1,4,5),true,(106707/1000000)⟩⟩, .regular ⟨.polynomial 57,[13, 166, 21, 56, 44],⟨areaIndex (1,4,8),true,(88987/500000)⟩⟩,
   .regular ⟨.polynomial 58,[53, 56, 12, 164, 39],⟨areaIndex (3,8,9),true,(1191/10000)⟩⟩, .regular ⟨.polynomial 11,[21, 180, 165, 44, 26, 185, 11],⟨areaIndex (1,5,7),true,(239533/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(239533/1000000)⟩, ⟨areaIndex (3,8,9),true,(1191/10000)⟩, ⟨areaIndex (1,4,8),true,(88987/500000)⟩,
   ⟨areaIndex (1,4,5),true,(106707/1000000)⟩, ⟨areaIndex (2,3,8),true,(13617/62500)⟩, ⟨areaIndex (1,3,9),true,(38401/250000)⟩,
   ⟨areaIndex (1,4,7),true,(80051/500000)⟩, ⟨areaIndex (3,5,9),true,(360343/1000000)⟩, ⟨areaIndex (3,4,9),true,(299373/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(145603/500000)⟩, ⟨areaIndex (2,5,9),true,(29811/100000)⟩, ⟨areaIndex (2,4,5),true,(62197/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 44,[7, 45, 10, 186, 177, 0, 117],⟨areaIndex (1,7,9),true,(103213/1000000)⟩⟩, .regular ⟨.polynomial 45,[24, 60, 167, 17, 56, 12, 48],⟨areaIndex (1,5,8),true,(155309/500000)⟩⟩,
   .regular ⟨.polynomial 46,[188, 61, 183, 15, 57, 177, 156],⟨areaIndex (3,7,8),true,(102163/1000000)⟩⟩, .regular ⟨.polynomial 12,[26, 29, 169, 48, 58, 177, 44],⟨areaIndex (2,3,7),true,(189857/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[166, 24, 21, 174, 23, 170, 122],⟨areaIndex (0,4,8),true,(30209/250000)⟩⟩, .regular ⟨.polynomial 48,[12, 180, 15, 14, 182, 48, 122],⟨areaIndex (4,7,9),true,(36369/250000)⟩⟩,
   .regular ⟨.polynomial 16,[28, 168, 16, 175, 183, 169, 124],⟨areaIndex (2,4,8),true,(26097/200000)⟩⟩, .regular ⟨.polynomial 17,[177, 46, 18, 8, 29, 169, 54],⟨areaIndex (5,8,9),true,(16927/100000)⟩⟩,
   .regular ⟨.polynomial 18,[210, 3, 177],⟨areaIndex (0,3,4),true,(76709/250000)⟩⟩, .regular ⟨.polynomial 19,[54, 15, 184],⟨areaIndex (1,2,4),true,(74827/200000)⟩⟩,
   .regular ⟨.polynomial 50,[196, 191, 7],⟨areaIndex (1,3,8),true,(288163/1000000)⟩⟩, .regular ⟨.polynomial 51,[192, 10, 55],⟨areaIndex (1,8,9),true,(161937/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(161937/500000)⟩, ⟨areaIndex (1,3,8),true,(288163/1000000)⟩, ⟨areaIndex (1,2,4),true,(74827/200000)⟩,
   ⟨areaIndex (0,3,4),true,(76709/250000)⟩, ⟨areaIndex (5,8,9),true,(16927/100000)⟩, ⟨areaIndex (2,4,8),true,(26097/200000)⟩,
   ⟨areaIndex (4,7,9),true,(36369/250000)⟩, ⟨areaIndex (0,4,8),true,(30209/250000)⟩, ⟨areaIndex (2,3,7),true,(189857/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(102163/1000000)⟩, ⟨areaIndex (1,5,8),true,(155309/500000)⟩, ⟨areaIndex (1,7,9),true,(103213/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 21,[16, 5, 181],⟨areaIndex (2,3,4),true,(441357/1000000)⟩⟩, .regular ⟨.polynomial 52,[179, 10, 38],⟨areaIndex (3,5,7),true,(20181/62500)⟩⟩,
   .regular ⟨.polynomial 23,[180, 15, 6],⟨areaIndex (3,5,9),true,(38137/100000)⟩⟩, .regular ⟨.polynomial 24,[36],⟨areaIndex (0,3,4),false,(699973/1000000)⟩⟩,
   .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [31, 46] ⟨areaIndex (1,2,3),true,(10113/62500)⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(558643/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[29],⟨areaIndex (2,3,4),false,(137803/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[175, 13, 214, 56, 229, 9, 208],⟨areaIndex (1,2,7),true,(61353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[174, 195, 26, 0, 8, 59, 182],⟨areaIndex (7,8,9),true,(13273/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[54, 47, 202, 1, 24, 32, 184],⟨areaIndex (4,5,7),true,(12613/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[173, 8, 22, 208, 211, 199, 32],⟨areaIndex (2,7,9),true,(14033/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[174, 189, 21, 12, 174],⟨areaIndex (1,5,8),false,(38063/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(38063/62500)⟩, ⟨areaIndex (2,7,9),true,(14033/125000)⟩, ⟨areaIndex (4,5,7),true,(12613/100000)⟩,
   ⟨areaIndex (7,8,9),true,(13273/100000)⟩, ⟨areaIndex (1,2,7),true,(61353/500000)⟩, ⟨areaIndex (2,3,4),false,(137803/200000)⟩,
   ⟨areaIndex (2,4,5),false,(558643/1000000)⟩, ⟨areaIndex (1,2,3),true,(10113/62500)⟩, ⟨areaIndex (0,3,4),false,(699973/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(38137/100000)⟩, ⟨areaIndex (3,5,7),true,(20181/62500)⟩, ⟨areaIndex (2,3,4),true,(441357/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[175, 190, 22, 13, 7, 46],⟨areaIndex (2,3,8),true,(3481/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[176, 191, 23, 14, 214, 202, 35],⟨areaIndex (2,8,9),true,(152691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[177, 192, 24, 15, 31, 11],⟨areaIndex (3,8,9),true,(62707/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[57, 24, 208, 213, 235, 18, 22],⟨areaIndex (0,4,7),true,(72601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[58, 25, 209, 214, 235, 48, 56],⟨areaIndex (0,5,7),true,(74563/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[59, 26, 210, 215, 53, 31],⟨areaIndex (1,4,7),true,(160319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[178, 191, 29, 30, 32, 193, 192],⟨areaIndex (4,7,8),true,(4053/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[12, 200, 24, 6, 186, 185],⟨areaIndex (1,2,8),false,(655651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[13, 201, 25, 7, 22, 56],⟨areaIndex (1,4,8),true,(91503/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[150, 19, 207, 29, 243, 54, 240],⟨areaIndex (0,1,7),true,(114227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[151, 200, 61, 9, 17, 185],⟨areaIndex (1,3,8),false,(243337/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[17, 13, 209, 210, 22, 57],⟨areaIndex (2,3,7),true,(192221/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(192221/1000000)⟩, ⟨areaIndex (1,3,8),false,(243337/500000)⟩, ⟨areaIndex (0,1,7),true,(114227/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(91503/500000)⟩, ⟨areaIndex (1,2,8),false,(655651/1000000)⟩, ⟨areaIndex (4,7,8),true,(4053/40000)⟩,
   ⟨areaIndex (1,4,7),true,(160319/1000000)⟩, ⟨areaIndex (0,5,7),true,(74563/500000)⟩, ⟨areaIndex (0,4,7),true,(72601/500000)⟩,
   ⟨areaIndex (3,8,9),true,(62707/500000)⟩, ⟨areaIndex (2,8,9),true,(152691/1000000)⟩, ⟨areaIndex (2,3,8),true,(3481/15625)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[181, 198, 9, 205, 56, 237, 54],⟨areaIndex (0,5,8),true,(157181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[182, 199, 10, 206, 59, 48, 47],⟨areaIndex (2,5,8),true,(178037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[183, 200, 11, 207, 2, 213, 15],⟨areaIndex (2,7,8),true,(108877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[184, 201, 12, 208, 25, 17, 200],⟨areaIndex (5,7,8),true,(64897/500000)⟩⟩,
   .regular ⟨.polynomial 28,[221, 9],⟨areaIndex (1,3,4),true,(28047/40000)⟩⟩, .regular ⟨.polynomial 29,[222, 1],⟨areaIndex (1,3,5),true,(182411/250000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 39],⟨areaIndex (2,3,5),true,(71789/100000)⟩⟩, .regular ⟨.polynomial 31,[9, 246, 229],⟨areaIndex (0,1,3),true,(300227/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[246, 7, 210],⟨areaIndex (0,3,5),true,(343181/1000000)⟩⟩, .regular ⟨.polynomial 54,[17, 240, 39],⟨areaIndex (0,4,9),true,(191839/500000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 241, 207],⟨areaIndex (0,5,9),true,(167563/500000)⟩⟩, .regular ⟨.polynomial 35,[243, 242, 26],⟨areaIndex (0,8,9),true,(31873/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(31873/100000)⟩, ⟨areaIndex (0,5,9),true,(167563/500000)⟩, ⟨areaIndex (0,4,9),true,(191839/500000)⟩,
   ⟨areaIndex (0,3,5),true,(343181/1000000)⟩, ⟨areaIndex (0,1,3),true,(300227/1000000)⟩, ⟨areaIndex (2,3,5),true,(71789/100000)⟩,
   ⟨areaIndex (1,3,5),true,(182411/250000)⟩, ⟨areaIndex (1,3,4),true,(28047/40000)⟩, ⟨areaIndex (5,7,8),true,(64897/500000)⟩,
   ⟨areaIndex (2,7,8),true,(108877/1000000)⟩, ⟨areaIndex (2,5,8),true,(178037/500000)⟩, ⟨areaIndex (0,5,8),true,(157181/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 36,[28, 18, 223],⟨areaIndex (1,2,4),true,(15041/40000)⟩⟩, .regular ⟨.polynomial 37,[29, 230, 10],⟨areaIndex (1,2,8),true,(324583/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[231, 49, 29],⟨areaIndex (1,8,9),true,(328943/1000000)⟩⟩, .regular ⟨.polynomial 55,[26, 44, 220],⟨areaIndex (2,3,4),true,(446269/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[169, 14, 218],⟨areaIndex (2,3,8),false,(228963/500000)⟩⟩, .regular ⟨.polynomial 39,[228, 227, 31],⟨areaIndex (2,4,5),true,(31213/100000)⟩⟩,
   .regular ⟨.polynomial 40,[228, 31, 215],⟨areaIndex (2,5,9),true,(37283/125000)⟩⟩, .regular ⟨.polynomial 41,[224, 52, 24],⟨areaIndex (3,4,7),true,(37061/125000)⟩⟩,
   .regular ⟨.polynomial 42,[225, 29, 218],⟨areaIndex (3,4,9),true,(155707/500000)⟩⟩, .regular ⟨.polynomial 43,[223, 30, 49],⟨areaIndex (3,5,9),true,(96921/250000)⟩⟩,
   .regular ⟨.polynomial 5,[17, 239, 244, 25, 23],⟨areaIndex (1,4,7),true,(528/3125)⟩⟩, .regular ⟨.polynomial 59,[7, 233, 16, 234, 41],⟨areaIndex (2,3,7),true,(193803/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(193803/1000000)⟩, ⟨areaIndex (1,4,7),true,(528/3125)⟩, ⟨areaIndex (3,5,9),true,(96921/250000)⟩,
   ⟨areaIndex (3,4,9),true,(155707/500000)⟩, ⟨areaIndex (3,4,7),true,(37061/125000)⟩, ⟨areaIndex (2,5,9),true,(37283/125000)⟩,
   ⟨areaIndex (2,4,5),true,(31213/100000)⟩, ⟨areaIndex (2,3,8),false,(228963/500000)⟩, ⟨areaIndex (2,3,4),true,(446269/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(328943/1000000)⟩, ⟨areaIndex (1,2,8),true,(324583/1000000)⟩, ⟨areaIndex (1,2,4),true,(15041/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 6,[43, 3, 19, 237, 41],⟨areaIndex (1,3,9),true,(167773/1000000)⟩⟩, .regular ⟨.polynomial 7,[44, 227, 50, 18, 212],⟨areaIndex (2,3,8),true,(5603/25000)⟩⟩,
   .regular ⟨.polynomial 56,[270, 232, 263, 21, 46],⟨areaIndex (1,4,5),true,(53601/500000)⟩⟩, .regular ⟨.polynomial 57,[14, 232, 22, 56, 44],⟨areaIndex (1,4,8),true,(183541/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[53, 56, 13, 230, 40],⟨areaIndex (3,8,9),true,(5213/40000)⟩⟩, .regular ⟨.polynomial 11,[22, 246, 231, 45, 27, 251, 12],⟨areaIndex (1,5,7),true,(243031/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 46, 11, 252, 243, 0, 183],⟨areaIndex (1,7,9),true,(107951/1000000)⟩⟩, .regular ⟨.polynomial 45,[25, 60, 233, 18, 56, 13, 48],⟨areaIndex (1,5,8),true,(319473/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[254, 61, 249, 16, 57, 243, 222],⟨areaIndex (3,7,8),true,(12959/125000)⟩⟩, .regular ⟨.polynomial 14,[231, 24, 21, 239, 23, 235, 187],⟨areaIndex (0,4,8),true,(7721/62500)⟩⟩,
   .regular ⟨.polynomial 48,[12, 245, 15, 14, 247, 48, 187],⟨areaIndex (4,7,9),true,(150183/1000000)⟩⟩, .regular ⟨.polynomial 16,[28, 233, 16, 240, 248, 234, 189],⟨areaIndex (2,4,8),true,(65523/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(65523/500000)⟩, ⟨areaIndex (4,7,9),true,(150183/1000000)⟩, ⟨areaIndex (0,4,8),true,(7721/62500)⟩,
   ⟨areaIndex (3,7,8),true,(12959/125000)⟩, ⟨areaIndex (1,5,8),true,(319473/1000000)⟩, ⟨areaIndex (1,7,9),true,(107951/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(243031/1000000)⟩, ⟨areaIndex (3,8,9),true,(5213/40000)⟩, ⟨areaIndex (1,4,8),true,(183541/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(53601/500000)⟩, ⟨areaIndex (2,3,8),true,(5603/25000)⟩, ⟨areaIndex (1,3,9),true,(167773/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 17,[242, 46, 18, 7, 29, 234, 53],⟨areaIndex (5,8,9),true,(35309/200000)⟩⟩, .regular ⟨.polynomial 18,[275, 3, 242],⟨areaIndex (0,3,4),true,(9673/31250)⟩⟩,
   .regular ⟨.polynomial 19,[54, 15, 249],⟨areaIndex (1,2,4),true,(192333/500000)⟩⟩, .regular ⟨.polynomial 50,[261, 256, 6],⟨areaIndex (1,3,8),true,(36209/125000)⟩⟩,
   .regular ⟨.polynomial 51,[257, 9, 55],⟨areaIndex (1,8,9),true,(333681/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 5, 246],⟨areaIndex (2,3,4),true,(224083/500000)⟩⟩,
   .regular ⟨.polynomial 52,[244, 9, 38],⟨areaIndex (3,5,7),true,(163233/500000)⟩⟩, .regular ⟨.polynomial 23,[245, 14, 6],⟨areaIndex (3,5,9),true,(39987/100000)⟩⟩,
   .regular ⟨.polynomial 24,[36],⟨areaIndex (0,3,4),false,(699773/1000000)⟩⟩, .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [31, 46] ⟨areaIndex (1,2,3),true,(21271/125000)⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(275917/500000)⟩⟩, .regular ⟨.polynomial 27,[29],⟨areaIndex (2,3,4),false,(68787/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(68787/100000)⟩, ⟨areaIndex (2,4,5),false,(275917/500000)⟩, ⟨areaIndex (1,2,3),true,(21271/125000)⟩,
   ⟨areaIndex (0,3,4),false,(699773/1000000)⟩, ⟨areaIndex (3,5,9),true,(39987/100000)⟩, ⟨areaIndex (3,5,7),true,(163233/500000)⟩,
   ⟨areaIndex (2,3,4),true,(224083/500000)⟩, ⟨areaIndex (1,8,9),true,(333681/1000000)⟩, ⟨areaIndex (1,3,8),true,(36209/125000)⟩,
   ⟨areaIndex (1,2,4),true,(192333/500000)⟩, ⟨areaIndex (0,3,4),true,(9673/31250)⟩, ⟨areaIndex (5,8,9),true,(35309/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[240, 13, 279, 56, 294, 9, 273],⟨areaIndex (1,2,7),true,(61909/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[239, 260, 26, 0, 8, 59, 247],⟨areaIndex (7,8,9),true,(134847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[54, 47, 267, 1, 23, 32, 249],⟨areaIndex (4,5,7),true,(3161/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[238, 8, 21, 273, 276, 264, 32],⟨areaIndex (2,7,9),true,(112279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[239, 254, 20, 12, 239],⟨areaIndex (1,5,8),false,(607499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[240, 255, 21, 13, 7, 46],⟨areaIndex (2,3,8),true,(225999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[241, 256, 22, 14, 279, 267, 35],⟨areaIndex (2,8,9),true,(153049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[242, 257, 23, 15, 50, 261],⟨areaIndex (3,4,8),true,(93063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[243, 258, 24, 16, 31, 12],⟨areaIndex (3,8,9),true,(66369/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[58, 24, 274, 279, 301, 19, 23],⟨areaIndex (0,4,7),true,(18507/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[59, 25, 275, 280, 301, 49, 57],⟨areaIndex (0,5,7),true,(9567/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[60, 26, 276, 281, 54, 31],⟨areaIndex (1,4,7),true,(169063/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(169063/1000000)⟩, ⟨areaIndex (0,5,7),true,(9567/62500)⟩, ⟨areaIndex (0,4,7),true,(18507/125000)⟩,
   ⟨areaIndex (3,8,9),true,(66369/500000)⟩, ⟨areaIndex (3,4,8),true,(93063/1000000)⟩, ⟨areaIndex (2,8,9),true,(153049/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(225999/1000000)⟩, ⟨areaIndex (1,5,8),false,(607499/1000000)⟩, ⟨areaIndex (2,7,9),true,(112279/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(3161/25000)⟩, ⟨areaIndex (7,8,9),true,(134847/1000000)⟩, ⟨areaIndex (1,2,7),true,(61909/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[244, 257, 29, 30, 32, 259, 258],⟨areaIndex (4,7,8),true,(101871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[13, 5, 25, 7, 252, 251],⟨areaIndex (1,2,8),false,(655313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[14, 6, 26, 8, 23, 57],⟨areaIndex (1,4,8),true,(92811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[216, 20, 273, 39, 309, 55, 306],⟨areaIndex (0,1,7),true,(14281/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[217, 266, 62, 10, 18, 251],⟨areaIndex (1,3,8),false,(482469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[18, 14, 275, 276, 23, 58],⟨areaIndex (2,3,7),true,(98257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[247, 264, 9, 10, 57, 303, 55],⟨areaIndex (0,5,8),true,(158993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[248, 265, 10, 11, 60, 49, 48],⟨areaIndex (2,5,8),true,(89287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[249, 266, 11, 12, 2, 279, 16],⟨areaIndex (2,7,8),true,(6841/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[250, 267, 12, 13, 26, 18, 266],⟨areaIndex (5,7,8),true,(130681/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[287, 9],⟨areaIndex (1,3,4),true,(701721/1000000)⟩⟩, .regular ⟨.polynomial 29,[288, 1],⟨areaIndex (1,3,5),true,(730531/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(730531/1000000)⟩, ⟨areaIndex (1,3,4),true,(701721/1000000)⟩, ⟨areaIndex (5,7,8),true,(130681/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(6841/62500)⟩, ⟨areaIndex (2,5,8),true,(89287/250000)⟩, ⟨areaIndex (0,5,8),true,(158993/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(98257/500000)⟩, ⟨areaIndex (1,3,8),false,(482469/1000000)⟩, ⟨areaIndex (0,1,7),true,(14281/125000)⟩,
   ⟨areaIndex (1,4,8),true,(92811/500000)⟩, ⟨areaIndex (1,2,8),false,(655313/1000000)⟩, ⟨areaIndex (4,7,8),true,(101871/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[3, 39],⟨areaIndex (2,3,5),true,(359989/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 312, 295],⟨areaIndex (0,1,3),true,(37531/125000)⟩⟩,
   .regular ⟨.polynomial 32,[312, 7, 276],⟨areaIndex (0,3,5),true,(344993/1000000)⟩⟩, .regular ⟨.polynomial 54,[17, 306, 40],⟨areaIndex (0,4,9),true,(391239/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 307, 273],⟨areaIndex (0,5,9),true,(5298/15625)⟩⟩, .regular ⟨.polynomial 35,[309, 308, 27],⟨areaIndex (0,8,9),true,(320847/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 18, 289],⟨areaIndex (1,2,4),true,(385881/1000000)⟩⟩, .regular ⟨.polynomial 37,[30, 296, 10],⟨areaIndex (1,2,8),true,(163137/500000)⟩⟩,
   .regular ⟨.polynomial 38,[297, 49, 30],⟨areaIndex (1,8,9),true,(167899/500000)⟩⟩, .regular ⟨.polynomial 55,[27, 45, 25],⟨areaIndex (2,3,4),true,(112527/250000)⟩⟩,
   .regular ⟨.polynomial 2,[235, 14, 284],⟨areaIndex (2,3,8),false,(114213/250000)⟩⟩, .regular ⟨.polynomial 39,[294, 293, 32],⟨areaIndex (2,4,5),true,(7811/25000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(7811/25000)⟩, ⟨areaIndex (2,3,8),false,(114213/250000)⟩, ⟨areaIndex (2,3,4),true,(112527/250000)⟩,
   ⟨areaIndex (1,8,9),true,(167899/500000)⟩, ⟨areaIndex (1,2,8),true,(163137/500000)⟩, ⟨areaIndex (1,2,4),true,(385881/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(320847/1000000)⟩, ⟨areaIndex (0,5,9),true,(5298/15625)⟩, ⟨areaIndex (0,4,9),true,(391239/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(344993/1000000)⟩, ⟨areaIndex (0,1,3),true,(37531/125000)⟩, ⟨areaIndex (2,3,5),true,(359989/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 40,[294, 32, 281],⟨areaIndex (2,5,9),true,(298279/1000000)⟩⟩, .regular ⟨.polynomial 41,[29, 52, 24],⟨areaIndex (3,4,7),true,(149303/500000)⟩⟩,
   .regular ⟨.polynomial 42,[30, 29, 284],⟨areaIndex (3,4,9),true,(318801/1000000)⟩⟩, .regular ⟨.polynomial 43,[289, 30, 50],⟨areaIndex (3,5,9),true,(402283/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[17, 305, 310, 25, 23],⟨areaIndex (1,4,7),true,(85521/500000)⟩⟩, .regular ⟨.polynomial 59,[7, 299, 16, 300, 42],⟨areaIndex (2,3,7),true,(197193/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 3, 19, 303, 42],⟨areaIndex (1,3,9),true,(86869/500000)⟩⟩, .regular ⟨.polynomial 7,[45, 293, 51, 18, 278],⟨areaIndex (2,3,8),true,(22661/100000)⟩⟩,
   .regular ⟨.polynomial 60,[21, 294, 52, 298, 279],⟨areaIndex (3,4,8),true,(46557/500000)⟩⟩, .regular ⟨.polynomial 56,[337, 299, 330, 22, 48],⟨areaIndex (1,4,5),true,(21461/200000)⟩⟩,
   .regular ⟨.polynomial 57,[15, 1, 23, 58, 46],⟨areaIndex (1,4,8),true,(185919/1000000)⟩⟩, .regular ⟨.polynomial 58,[55, 58, 14, 297, 42],⟨areaIndex (3,8,9),true,(135587/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(135587/1000000)⟩, ⟨areaIndex (1,4,8),true,(185919/1000000)⟩, ⟨areaIndex (1,4,5),true,(21461/200000)⟩,
   ⟨areaIndex (3,4,8),true,(46557/500000)⟩, ⟨areaIndex (2,3,8),true,(22661/100000)⟩, ⟨areaIndex (1,3,9),true,(86869/500000)⟩,
   ⟨areaIndex (2,3,7),true,(197193/1000000)⟩, ⟨areaIndex (1,4,7),true,(85521/500000)⟩, ⟨areaIndex (3,5,9),true,(402283/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(318801/1000000)⟩, ⟨areaIndex (3,4,7),true,(149303/500000)⟩, ⟨areaIndex (2,5,9),true,(298279/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 11,[23, 313, 298, 47, 28, 318, 13],⟨areaIndex (1,5,7),true,(30559/125000)⟩⟩, .regular ⟨.polynomial 44,[9, 48, 12, 319, 310, 0, 250],⟨areaIndex (1,7,9),true,(13821/125000)⟩⟩,
   .regular ⟨.polynomial 45,[26, 62, 300, 19, 58, 14, 50],⟨areaIndex (1,5,8),true,(322917/1000000)⟩⟩, .regular ⟨.polynomial 46,[321, 63, 316, 17, 59, 310, 289],⟨areaIndex (3,7,8),true,(5219/50000)⟩⟩,
   .regular ⟨.polynomial 14,[298, 25, 22, 306, 24, 302, 254],⟨areaIndex (0,4,8),true,(124893/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 312, 16, 15, 314, 50, 254],⟨areaIndex (4,7,9),true,(152413/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[29, 300, 17, 9, 315, 301, 256],⟨areaIndex (2,4,8),true,(131337/1000000)⟩⟩, .regular ⟨.polynomial 17,[309, 48, 19, 7, 30, 301, 55],⟨areaIndex (5,8,9),true,(89809/500000)⟩⟩,
   .regular ⟨.polynomial 18,[342, 3, 11],⟨areaIndex (0,3,4),true,(311007/1000000)⟩⟩, .regular ⟨.polynomial 19,[56, 16, 316],⟨areaIndex (1,2,4),true,(19393/50000)⟩⟩,
   .regular ⟨.polynomial 50,[328, 323, 6],⟨areaIndex (1,3,8),true,(14519/50000)⟩⟩, .regular ⟨.polynomial 51,[324, 9, 57],⟨areaIndex (1,8,9),true,(67683/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(67683/200000)⟩, ⟨areaIndex (1,3,8),true,(14519/50000)⟩, ⟨areaIndex (1,2,4),true,(19393/50000)⟩,
   ⟨areaIndex (0,3,4),true,(311007/1000000)⟩, ⟨areaIndex (5,8,9),true,(89809/500000)⟩, ⟨areaIndex (2,4,8),true,(131337/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(152413/1000000)⟩, ⟨areaIndex (0,4,8),true,(124893/1000000)⟩, ⟨areaIndex (3,7,8),true,(5219/50000)⟩,
   ⟨areaIndex (1,5,8),true,(322917/1000000)⟩, ⟨areaIndex (1,7,9),true,(13821/125000)⟩, ⟨areaIndex (1,5,7),true,(30559/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 21,[16, 5, 15],⟨areaIndex (2,3,4),true,(451061/1000000)⟩⟩, .regular ⟨.polynomial 22,[16, 13, 307],⟨areaIndex (3,4,9),true,(321701/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[312, 10, 40],⟨areaIndex (3,5,7),true,(328061/1000000)⟩⟩, .regular ⟨.polynomial 23,[313, 15, 7],⟨areaIndex (3,5,9),true,(81641/200000)⟩⟩,
   .regular ⟨.polynomial 24,[38],⟨areaIndex (0,3,4),false,(87469/125000)⟩⟩, .support 61 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [7, 66] ⟨areaIndex (1,2,5),true,(178637/1000000)⟩,
   .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [34, 49] ⟨areaIndex (1,2,3),true,(43099/250000)⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (2,4,5),false,(548939/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[32],⟨areaIndex (2,3,4),false,(17189/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[309, 15, 348, 59, 363, 11, 342],⟨areaIndex (1,2,7),true,(31039/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[308, 329, 29, 0, 10, 63, 316],⟨areaIndex (7,8,9),true,(67827/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[57, 50, 336, 1, 25, 35, 318],⟨areaIndex (4,5,7),true,(126531/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(126531/1000000)⟩, ⟨areaIndex (7,8,9),true,(67827/500000)⟩, ⟨areaIndex (1,2,7),true,(31039/250000)⟩,
   ⟨areaIndex (2,3,4),false,(17189/25000)⟩, ⟨areaIndex (2,4,5),false,(548939/1000000)⟩, ⟨areaIndex (1,2,3),true,(43099/250000)⟩,
   ⟨areaIndex (1,2,5),true,(178637/1000000)⟩, ⟨areaIndex (0,3,4),false,(87469/125000)⟩, ⟨areaIndex (3,5,9),true,(81641/200000)⟩,
   ⟨areaIndex (3,5,7),true,(328061/1000000)⟩, ⟨areaIndex (3,4,9),true,(321701/1000000)⟩, ⟨areaIndex (2,3,4),true,(451061/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[307, 9, 23, 342, 345, 333, 35],⟨areaIndex (2,7,9),true,(2807/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[308, 323, 22, 14, 308],⟨areaIndex (1,5,8),false,(606791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[309, 324, 23, 15, 7, 49],⟨areaIndex (2,3,8),true,(113667/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[310, 325, 24, 16, 9, 276],⟨areaIndex (2,5,8),false,(107809/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[311, 326, 25, 17, 349, 337, 39],⟨areaIndex (2,8,9),true,(383/2500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[312, 327, 26, 18, 54, 331],⟨areaIndex (3,4,8),true,(93181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[313, 328, 27, 19, 35, 14],⟨areaIndex (3,8,9),true,(136029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[62, 27, 344, 349, 371, 22, 26],⟨areaIndex (0,4,7),true,(148971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[63, 28, 345, 350, 371, 53, 61],⟨areaIndex (0,5,7),true,(77147/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[64, 29, 346, 351, 58, 34],⟨areaIndex (1,4,7),true,(1711/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[314, 327, 32, 33, 35, 329, 328],⟨areaIndex (4,7,8),true,(12763/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[14, 5, 28, 8, 322, 321],⟨areaIndex (1,2,8),false,(655091/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(655091/1000000)⟩, ⟨areaIndex (4,7,8),true,(12763/125000)⟩, ⟨areaIndex (1,4,7),true,(1711/10000)⟩,
   ⟨areaIndex (0,5,7),true,(77147/500000)⟩, ⟨areaIndex (0,4,7),true,(148971/1000000)⟩, ⟨areaIndex (3,8,9),true,(136029/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93181/1000000)⟩, ⟨areaIndex (2,8,9),true,(383/2500)⟩, ⟨areaIndex (2,5,8),false,(107809/200000)⟩,
   ⟨areaIndex (2,3,8),true,(113667/500000)⟩, ⟨areaIndex (1,5,8),false,(606791/1000000)⟩, ⟨areaIndex (2,7,9),true,(2807/25000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[15, 6, 29, 9, 26, 61],⟨areaIndex (1,4,8),true,(93303/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[286, 22, 343, 43, 379, 59, 376],⟨areaIndex (0,1,7),true,(457/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[287, 336, 66, 11, 19, 321],⟨areaIndex (1,3,8),false,(120267/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[19, 15, 345, 346, 26, 62],⟨areaIndex (2,3,7),true,(99197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[20, 16, 346, 347, 349, 26, 24],⟨areaIndex (3,7,9),true,(185147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[13, 67, 68, 347, 54, 339],⟨areaIndex (3,7,8),false,(266383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[319, 336, 11, 12, 63, 375, 61],⟨areaIndex (0,5,8),true,(159807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[320, 337, 12, 13, 66, 55, 54],⟨areaIndex (2,5,8),true,(89391/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[321, 338, 13, 14, 4, 351, 19],⟨areaIndex (2,7,8),true,(6857/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[322, 339, 14, 15, 30, 21, 338],⟨areaIndex (5,7,8),true,(131071/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[359, 11],⟨areaIndex (1,3,4),true,(350977/500000)⟩⟩, .regular ⟨.polynomial 29,[360, 1],⟨areaIndex (1,3,5),true,(730921/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(730921/1000000)⟩, ⟨areaIndex (1,3,4),true,(350977/500000)⟩, ⟨areaIndex (5,7,8),true,(131071/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(6857/62500)⟩, ⟨areaIndex (2,5,8),true,(89391/250000)⟩, ⟨areaIndex (0,5,8),true,(159807/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(266383/1000000)⟩, ⟨areaIndex (3,7,9),true,(185147/1000000)⟩, ⟨areaIndex (2,3,7),true,(99197/500000)⟩,
   ⟨areaIndex (1,3,8),false,(120267/250000)⟩, ⟨areaIndex (0,1,7),true,(457/4000)⟩, ⟨areaIndex (1,4,8),true,(93303/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 30,[3, 44],⟨areaIndex (2,3,5),true,(360471/500000)⟩⟩, .regular ⟨.polynomial 31,[11, 384, 367],⟨areaIndex (0,1,3),true,(1201/4000)⟩⟩,
   .regular ⟨.polynomial 32,[384, 7, 348],⟨areaIndex (0,3,5),true,(345807/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 378, 45],⟨areaIndex (0,4,9),true,(24649/62500)⟩⟩,
   .regular ⟨.polynomial 34,[19, 379, 345],⟨areaIndex (0,5,9),true,(170147/500000)⟩⟩, .regular ⟨.polynomial 35,[381, 380, 30],⟨areaIndex (0,8,9),true,(160827/500000)⟩⟩,
   .regular ⟨.polynomial 36,[32, 20, 361],⟨areaIndex (1,2,4),true,(12133/31250)⟩⟩, .regular ⟨.polynomial 37,[33, 368, 10],⟨areaIndex (1,2,8),true,(81717/250000)⟩⟩,
   .regular ⟨.polynomial 38,[369, 54, 33],⟨areaIndex (1,8,9),true,(169611/500000)⟩⟩, .regular ⟨.polynomial 55,[30, 50, 27],⟨areaIndex (2,3,4),true,(112963/250000)⟩⟩,
   .regular ⟨.polynomial 2,[307, 14, 356],⟨areaIndex (2,3,8),false,(114109/250000)⟩⟩, .regular ⟨.polynomial 39,[366, 365, 35],⟨areaIndex (2,4,5),true,(312531/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(312531/1000000)⟩, ⟨areaIndex (2,3,8),false,(114109/250000)⟩, ⟨areaIndex (2,3,4),true,(112963/250000)⟩,
   ⟨areaIndex (1,8,9),true,(169611/500000)⟩, ⟨areaIndex (1,2,8),true,(81717/250000)⟩, ⟨areaIndex (1,2,4),true,(12133/31250)⟩,
   ⟨areaIndex (0,8,9),true,(160827/500000)⟩, ⟨areaIndex (0,5,9),true,(170147/500000)⟩, ⟨areaIndex (0,4,9),true,(24649/62500)⟩,
   ⟨areaIndex (0,3,5),true,(345807/1000000)⟩, ⟨areaIndex (0,1,3),true,(1201/4000)⟩, ⟨areaIndex (2,3,5),true,(360471/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 40,[366, 35, 353],⟨areaIndex (2,5,9),true,(7457/25000)⟩⟩, .regular ⟨.polynomial 41,[31, 57, 26],⟨areaIndex (3,4,7),true,(59933/200000)⟩⟩,
   .regular ⟨.polynomial 43,[360, 31, 54],⟨areaIndex (3,5,9),true,(408647/1000000)⟩⟩, .regular ⟨.polynomial 5,[16, 376, 381, 26, 24],⟨areaIndex (1,4,7),true,(2684/15625)⟩⟩,
   .regular ⟨.polynomial 7,[45, 362, 53, 15, 347],⟨areaIndex (2,3,8),true,(227617/1000000)⟩⟩, .regular ⟨.polynomial 60,[18, 363, 54, 367, 348],⟨areaIndex (3,4,8),true,(93203/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[406, 368, 399, 19, 49],⟨areaIndex (1,4,5),true,(107339/1000000)⟩⟩, .regular ⟨.polynomial 57,[12, 1, 20, 60, 46],⟨areaIndex (1,4,8),true,(186717/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[386, 45, 381, 27, 26],⟨areaIndex (1,7,9),true,(55999/500000)⟩⟩, .regular ⟨.polynomial 58,[58, 61, 12, 367, 43],⟨areaIndex (3,8,9),true,(137947/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[21, 383, 368, 48, 26, 388, 11],⟨areaIndex (1,5,7),true,(49009/200000)⟩⟩, .regular ⟨.polynomial 45,[23, 64, 369, 16, 60, 11, 50],⟨areaIndex (1,5,8),true,(10129/31250)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(10129/31250)⟩, ⟨areaIndex (1,5,7),true,(49009/200000)⟩, ⟨areaIndex (3,8,9),true,(137947/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(55999/500000)⟩, ⟨areaIndex (1,4,8),true,(186717/1000000)⟩, ⟨areaIndex (1,4,5),true,(107339/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93203/1000000)⟩, ⟨areaIndex (2,3,8),true,(227617/1000000)⟩, ⟨areaIndex (1,4,7),true,(2684/15625)⟩,
   ⟨areaIndex (3,5,9),true,(408647/1000000)⟩, ⟨areaIndex (3,4,7),true,(59933/200000)⟩, ⟨areaIndex (2,5,9),true,(7457/25000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 46,[390, 65, 385, 14, 61, 379, 358],⟨areaIndex (3,7,8),true,(104709/1000000)⟩⟩, .regular ⟨.polynomial 14,[367, 22, 19, 375, 21, 371, 323],⟨areaIndex (0,4,8),true,(7841/62500)⟩⟩,
   .regular ⟨.polynomial 48,[11, 381, 13, 12, 383, 50, 323],⟨areaIndex (4,7,9),true,(9589/62500)⟩⟩, .regular ⟨.polynomial 16,[26, 369, 14, 9, 384, 370, 325],⟨areaIndex (2,4,8),true,(26297/200000)⟩⟩,
   .regular ⟨.polynomial 17,[378, 47, 16, 6, 27, 370, 55],⟨areaIndex (5,8,9),true,(180941/1000000)⟩⟩, .regular ⟨.polynomial 18,[411, 3, 11],⟨areaIndex (0,3,4),true,(311659/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[56, 14, 385],⟨areaIndex (1,2,4),true,(97233/250000)⟩⟩, .regular ⟨.polynomial 50,[397, 392, 6],⟨areaIndex (1,3,8),true,(290709/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[393, 11, 57],⟨areaIndex (1,8,9),true,(85163/250000)⟩⟩, .regular ⟨.polynomial 21,[16, 5, 15],⟨areaIndex (2,3,4),true,(90461/200000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 12, 376],⟨areaIndex (3,4,9),true,(6483/20000)⟩⟩, .regular ⟨.polynomial 52,[381, 10, 37],⟨areaIndex (3,5,7),true,(16439/50000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(16439/50000)⟩, ⟨areaIndex (3,4,9),true,(6483/20000)⟩, ⟨areaIndex (2,3,4),true,(90461/200000)⟩,
   ⟨areaIndex (1,8,9),true,(85163/250000)⟩, ⟨areaIndex (1,3,8),true,(290709/1000000)⟩, ⟨areaIndex (1,2,4),true,(97233/250000)⟩,
   ⟨areaIndex (0,3,4),true,(311659/1000000)⟩, ⟨areaIndex (5,8,9),true,(180941/1000000)⟩, ⟨areaIndex (2,4,8),true,(26297/200000)⟩,
   ⟨areaIndex (4,7,9),true,(9589/62500)⟩, ⟨areaIndex (0,4,8),true,(7841/62500)⟩, ⟨areaIndex (3,7,8),true,(104709/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 23,[382, 14, 7],⟨areaIndex (3,5,9),true,(25743/62500)⟩⟩, .regular ⟨.polynomial 24,[35],⟨areaIndex (0,3,4),false,(2799/4000)⟩⟩,
   .support 61 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [7, 66] ⟨areaIndex (1,2,5),true,(22529/125000)⟩, .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [31, 48] ⟨areaIndex (1,2,3),true,(173157/1000000)⟩,
   .regular ⟨.polynomial 27,[6],⟨areaIndex (2,4,5),false,(109539/200000)⟩⟩, .regular ⟨.polynomial 27,[29],⟨areaIndex (2,3,4),false,(687469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[378, 15, 417, 58, 432, 11, 411],⟨areaIndex (1,2,7),true,(124269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[377, 398, 27, 0, 10, 62, 385],⟨areaIndex (7,8,9),true,(34003/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[56, 47, 405, 1, 25, 32, 387],⟨areaIndex (4,5,7),true,(126567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[376, 391, 21, 13, 376],⟨areaIndex (1,5,8),false,(303231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[377, 392, 22, 14, 6, 45],⟨areaIndex (2,3,8),true,(28491/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[378, 393, 23, 15, 8, 344],⟨areaIndex (2,5,8),false,(269297/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(269297/500000)⟩, ⟨areaIndex (2,3,8),true,(28491/125000)⟩, ⟨areaIndex (1,5,8),false,(303231/500000)⟩,
   ⟨areaIndex (4,5,7),true,(126567/1000000)⟩, ⟨areaIndex (7,8,9),true,(34003/250000)⟩, ⟨areaIndex (1,2,7),true,(124269/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(687469/1000000)⟩, ⟨areaIndex (2,4,5),false,(109539/200000)⟩, ⟨areaIndex (1,2,3),true,(173157/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(22529/125000)⟩, ⟨areaIndex (0,3,4),false,(2799/4000)⟩, ⟨areaIndex (3,5,9),true,(25743/62500)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[379, 394, 24, 16, 417, 405, 35],⟨areaIndex (2,8,9),true,(153269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[380, 395, 25, 17, 50, 399],⟨areaIndex (3,4,8),true,(46617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[59, 25, 411, 416, 438, 20, 24],⟨areaIndex (0,4,7),true,(37333/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[60, 26, 412, 417, 52, 31],⟨areaIndex (1,4,7),true,(171797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[380, 393, 31, 29, 32, 395, 394],⟨areaIndex (4,7,8),true,(51091/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 3, 25, 6, 388, 387],⟨areaIndex (1,2,8),false,(654997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[12, 4, 26, 7, 23, 55],⟨areaIndex (1,4,8),true,(93501/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[352, 401, 59, 8, 15, 386],⟨areaIndex (1,3,8),false,(60067/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[15, 11, 410, 411, 22, 55],⟨areaIndex (2,3,7),true,(9961/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 12, 411, 412, 414, 22, 20],⟨areaIndex (3,7,9),true,(186397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[10, 60, 61, 412, 47, 404],⟨areaIndex (3,7,8),false,(132851/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[384, 401, 37, 9, 56, 440, 54],⟨areaIndex (0,5,8),true,(160099/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(160099/1000000)⟩, ⟨areaIndex (3,7,8),false,(132851/500000)⟩, ⟨areaIndex (3,7,9),true,(186397/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(9961/50000)⟩, ⟨areaIndex (1,3,8),false,(60067/125000)⟩, ⟨areaIndex (1,4,8),true,(93501/500000)⟩,
   ⟨areaIndex (1,2,8),false,(654997/1000000)⟩, ⟨areaIndex (4,7,8),true,(51091/500000)⟩, ⟨areaIndex (1,4,7),true,(171797/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(37333/250000)⟩, ⟨areaIndex (3,4,8),true,(46617/500000)⟩, ⟨areaIndex (2,8,9),true,(153269/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[385, 402, 38, 10, 59, 48, 47],⟨areaIndex (2,5,8),true,(357751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[386, 403, 39, 11, 4, 416, 84],⟨areaIndex (2,7,8),true,(1716/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[387, 404, 40, 12, 26, 17, 403],⟨areaIndex (5,7,8),true,(32817/250000)⟩⟩, .regular ⟨.polynomial 28,[424, 10],⟨areaIndex (1,3,4),true,(43877/62500)⟩⟩,
   .regular ⟨.polynomial 29,[425, 1],⟨areaIndex (1,3,5),true,(365559/500000)⟩⟩, .regular ⟨.polynomial 30,[3, 40],⟨areaIndex (2,3,5),true,(721383/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[448, 6, 412],⟨areaIndex (0,3,5),true,(346099/1000000)⟩⟩, .regular ⟨.polynomial 54,[16, 442, 40],⟨areaIndex (0,4,9),true,(98939/250000)⟩⟩,
   .regular ⟨.polynomial 35,[444, 443, 24],⟨areaIndex (0,8,9),true,(80503/250000)⟩⟩, .regular ⟨.polynomial 36,[26, 17, 424],⟨areaIndex (1,2,4),true,(194533/500000)⟩⟩,
   .regular ⟨.polynomial 37,[27, 431, 8],⟨areaIndex (1,2,8),true,(327093/1000000)⟩⟩, .regular ⟨.polynomial 38,[432, 50, 27],⟨areaIndex (1,8,9),true,(34101/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(34101/100000)⟩, ⟨areaIndex (1,2,8),true,(327093/1000000)⟩, ⟨areaIndex (1,2,4),true,(194533/500000)⟩,
   ⟨areaIndex (0,8,9),true,(80503/250000)⟩, ⟨areaIndex (0,4,9),true,(98939/250000)⟩, ⟨areaIndex (0,3,5),true,(346099/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(721383/1000000)⟩, ⟨areaIndex (1,3,5),true,(365559/500000)⟩, ⟨areaIndex (1,3,4),true,(43877/62500)⟩,
   ⟨areaIndex (5,7,8),true,(32817/250000)⟩, ⟨areaIndex (2,7,8),true,(1716/15625)⟩, ⟨areaIndex (2,5,8),true,(357751/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 55,[25, 44, 22],⟨areaIndex (2,3,4),true,(452647/1000000)⟩⟩, .regular ⟨.polynomial 2,[370, 12, 419],⟨areaIndex (2,3,8),false,(456249/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[429, 428, 29],⟨areaIndex (2,4,5),true,(312567/1000000)⟩⟩, .regular ⟨.polynomial 41,[25, 50, 22],⟨areaIndex (3,4,7),true,(2401/8000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 437, 442, 21, 20],⟨areaIndex (1,4,7),true,(86029/500000)⟩⟩, .regular ⟨.polynomial 7,[37, 423, 45, 11, 408],⟨areaIndex (2,3,8),true,(228057/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 424, 46, 428, 409],⟨areaIndex (3,4,8),true,(93241/1000000)⟩⟩, .regular ⟨.polynomial 56,[467, 429, 460, 15, 41],⟨areaIndex (1,4,5),true,(2147/20000)⟩⟩,
   .regular ⟨.polynomial 57,[10, 1, 16, 52, 38],⟨areaIndex (1,4,8),true,(187039/1000000)⟩⟩, .regular ⟨.polynomial 62,[447, 37, 442, 23, 22],⟨areaIndex (1,7,9),true,(7053/62500)⟩⟩,
   .regular ⟨.polynomial 58,[50, 53, 10, 428, 36],⟨areaIndex (3,8,9),true,(139027/1000000)⟩⟩, .regular ⟨.polynomial 11,[17, 444, 429, 40, 22, 449, 9],⟨areaIndex (1,5,7),true,(15331/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(15331/62500)⟩, ⟨areaIndex (3,8,9),true,(139027/1000000)⟩, ⟨areaIndex (1,7,9),true,(7053/62500)⟩,
   ⟨areaIndex (1,4,8),true,(187039/1000000)⟩, ⟨areaIndex (1,4,5),true,(2147/20000)⟩, ⟨areaIndex (3,4,8),true,(93241/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(228057/1000000)⟩, ⟨areaIndex (1,4,7),true,(86029/500000)⟩, ⟨areaIndex (3,4,7),true,(2401/8000)⟩,
   ⟨areaIndex (2,4,5),true,(312567/1000000)⟩, ⟨areaIndex (2,3,8),false,(456249/1000000)⟩, ⟨areaIndex (2,3,4),true,(452647/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 45,[19, 56, 430, 14, 52, 9, 42],⟨areaIndex (1,5,8),true,(2029/6250)⟩⟩, .regular ⟨.polynomial 46,[451, 57, 446, 12, 53, 440, 419],⟨areaIndex (3,7,8),true,(104861/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[428, 19, 17, 436, 18, 432, 384],⟨areaIndex (0,4,8),true,(25139/200000)⟩⟩, .regular ⟨.polynomial 48,[50, 442, 74, 11, 444, 42, 384],⟨areaIndex (4,7,9),true,(153911/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[22, 430, 75, 9, 445, 431, 386],⟨areaIndex (2,4,8),true,(4111/31250)⟩⟩, .regular ⟨.polynomial 17,[439, 40, 14, 6, 23, 431, 47],⟨areaIndex (5,8,9),true,(45383/250000)⟩⟩,
   .regular ⟨.polynomial 18,[472, 3, 11],⟨areaIndex (0,3,4),true,(4874/15625)⟩⟩, .regular ⟨.polynomial 19,[48, 14, 446],⟨areaIndex (1,2,4),true,(389327/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[458, 453, 6],⟨areaIndex (1,3,8),true,(290861/1000000)⟩⟩, .regular ⟨.polynomial 51,[454, 11, 49],⟨areaIndex (1,8,9),true,(17093/50000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 5, 15],⟨areaIndex (2,3,4),true,(9057/20000)⟩⟩, .regular ⟨.polynomial 22,[16, 12, 437],⟨areaIndex (3,4,9),true,(81317/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(81317/250000)⟩, ⟨areaIndex (2,3,4),true,(9057/20000)⟩, ⟨areaIndex (1,8,9),true,(17093/50000)⟩,
   ⟨areaIndex (1,3,8),true,(290861/1000000)⟩, ⟨areaIndex (1,2,4),true,(389327/1000000)⟩, ⟨areaIndex (0,3,4),true,(4874/15625)⟩,
   ⟨areaIndex (5,8,9),true,(45383/250000)⟩, ⟨areaIndex (2,4,8),true,(4111/31250)⟩, ⟨areaIndex (4,7,9),true,(153911/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(25139/200000)⟩, ⟨areaIndex (3,7,8),true,(104861/1000000)⟩, ⟨areaIndex (1,5,8),true,(2029/6250)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 52,[442, 10, 33],⟨areaIndex (3,5,7),true,(329129/1000000)⟩⟩, .regular ⟨.polynomial 23,[443, 14, 7],⟨areaIndex (3,5,9),true,(413559/1000000)⟩⟩,
   .support 61 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [6, 57] ⟨areaIndex (1,2,5),true,(22611/125000)⟩, .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [28, 43] ⟨areaIndex (1,2,3),true,(86723/500000)⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,5),false,(10943/20000)⟩⟩, .regular ⟨.polynomial 27,[26],⟨areaIndex (2,3,4),false,(687433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[438, 14, 477, 51, 492, 10, 471],⟨areaIndex (1,2,7),true,(124311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[437, 458, 26, 0, 9, 54, 445],⟨areaIndex (7,8,9),true,(68097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[50, 42, 465, 1, 24, 29, 447],⟨areaIndex (4,5,7),true,(126581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[436, 451, 20, 12, 436],⟨areaIndex (1,5,8),false,(60631/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[437, 452, 21, 13, 6, 40],⟨areaIndex (2,3,8),true,(45639/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[438, 453, 22, 14, 8, 404],⟨areaIndex (2,5,8),false,(538393/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(538393/1000000)⟩, ⟨areaIndex (2,3,8),true,(45639/200000)⟩, ⟨areaIndex (1,5,8),false,(60631/100000)⟩,
   ⟨areaIndex (4,5,7),true,(126581/1000000)⟩, ⟨areaIndex (7,8,9),true,(68097/500000)⟩, ⟨areaIndex (1,2,7),true,(124311/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(687433/1000000)⟩, ⟨areaIndex (2,4,5),false,(10943/20000)⟩, ⟨areaIndex (1,2,3),true,(86723/500000)⟩,
   ⟨areaIndex (1,2,5),true,(22611/125000)⟩, ⟨areaIndex (3,5,9),true,(413559/1000000)⟩, ⟨areaIndex (3,5,7),true,(329129/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[439, 454, 23, 15, 477, 465, 95],⟨areaIndex (2,8,9),true,(1533/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[440, 455, 24, 16, 45, 459],⟨areaIndex (3,4,8),true,(18651/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[54, 24, 471, 476, 498, 19, 23],⟨areaIndex (0,4,7),true,(3737/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[55, 25, 472, 477, 47, 30],⟨areaIndex (1,4,7),true,(34413/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[440, 453, 30, 28, 31, 455, 454],⟨areaIndex (4,7,8),true,(102213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 3, 24, 6, 448, 447],⟨areaIndex (1,2,8),false,(654959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[12, 4, 25, 7, 22, 50],⟨areaIndex (1,4,8),true,(4679/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[412, 461, 54, 8, 15, 446],⟨areaIndex (1,3,8),false,(240151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[15, 11, 470, 471, 21, 50],⟨areaIndex (2,3,7),true,(99793/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 12, 471, 472, 474, 21, 19],⟨areaIndex (3,7,9),true,(46741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[10, 55, 56, 472, 44, 464],⟨areaIndex (3,7,8),false,(1327/5000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[444, 461, 36, 9, 53, 44, 106],⟨areaIndex (2,5,8),true,(4473/12500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(4473/12500)⟩, ⟨areaIndex (3,7,8),false,(1327/5000)⟩, ⟨areaIndex (3,7,9),true,(46741/250000)⟩,
   ⟨areaIndex (2,3,7),true,(99793/500000)⟩, ⟨areaIndex (1,3,8),false,(240151/500000)⟩, ⟨areaIndex (1,4,8),true,(4679/25000)⟩,
   ⟨areaIndex (1,2,8),false,(654959/1000000)⟩, ⟨areaIndex (4,7,8),true,(102213/1000000)⟩, ⟨areaIndex (1,4,7),true,(34413/200000)⟩,
   ⟨areaIndex (0,4,7),true,(3737/25000)⟩, ⟨areaIndex (3,4,8),true,(18651/200000)⟩, ⟨areaIndex (2,8,9),true,(1533/10000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[445, 462, 37, 10, 3, 475, 143],⟨areaIndex (2,7,8),true,(109873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[446, 463, 38, 11, 24, 16, 462],⟨areaIndex (5,7,8),true,(131369/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[483, 9],⟨areaIndex (1,3,4),true,(702063/1000000)⟩⟩, .regular ⟨.polynomial 29,[484, 1],⟨areaIndex (1,3,5),true,(731219/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 38],⟨areaIndex (2,3,5),true,(45099/62500)⟩⟩, .regular ⟨.polynomial 36,[22, 13, 480],⟨areaIndex (1,2,4),true,(6084/15625)⟩⟩,
   .regular ⟨.polynomial 38,[487, 44, 22],⟨areaIndex (1,8,9),true,(171021/500000)⟩⟩, .regular ⟨.polynomial 55,[20, 38, 17],⟨areaIndex (2,3,4),true,(226501/500000)⟩⟩,
   .regular ⟨.polynomial 2,[425, 8, 474],⟨areaIndex (2,3,8),false,(2851/6250)⟩⟩, .regular ⟨.polynomial 39,[484, 483, 24],⟨areaIndex (2,4,5),true,(312581/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[20, 44, 17],⟨areaIndex (3,4,7),true,(300329/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 492, 497, 16, 15],⟨areaIndex (1,4,7),true,(86089/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(86089/500000)⟩, ⟨areaIndex (3,4,7),true,(300329/1000000)⟩, ⟨areaIndex (2,4,5),true,(312581/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(2851/6250)⟩, ⟨areaIndex (2,3,4),true,(226501/500000)⟩, ⟨areaIndex (1,8,9),true,(171021/500000)⟩,
   ⟨areaIndex (1,2,4),true,(6084/15625)⟩, ⟨areaIndex (2,3,5),true,(45099/62500)⟩, ⟨areaIndex (1,3,5),true,(731219/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(702063/1000000)⟩, ⟨areaIndex (5,7,8),true,(131369/1000000)⟩, ⟨areaIndex (2,7,8),true,(109873/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 7,[32, 478, 39, 7, 463],⟨areaIndex (2,3,8),true,(114127/500000)⟩⟩, .regular ⟨.polynomial 60,[10, 479, 40, 483, 464],⟨areaIndex (3,4,8),true,(46629/500000)⟩⟩,
   .regular ⟨.polynomial 56,[522, 484, 515, 11, 96],⟨areaIndex (1,4,5),true,(53677/500000)⟩⟩, .regular ⟨.polynomial 57,[9, 1, 12, 46, 33],⟨areaIndex (1,4,8),true,(93587/500000)⟩⟩,
   .regular ⟨.polynomial 62,[502, 32, 497, 18, 17],⟨areaIndex (1,7,9),true,(113239/1000000)⟩⟩, .regular ⟨.polynomial 58,[44, 47, 10, 483, 31],⟨areaIndex (3,8,9),true,(139549/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 499, 484, 35, 18, 504, 9],⟨areaIndex (1,5,7),true,(61353/250000)⟩⟩, .regular ⟨.polynomial 45,[15, 50, 485, 13, 46, 9, 37],⟨areaIndex (1,5,8),true,(5076/15625)⟩⟩,
   .regular ⟨.polynomial 46,[506, 51, 501, 12, 47, 495, 474],⟨areaIndex (3,7,8),true,(10493/100000)⟩⟩, .regular ⟨.polynomial 48,[43, 496, 128, 10, 498, 36, 438],⟨areaIndex (4,7,9),true,(154151/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 484, 129, 8, 499, 485, 440],⟨areaIndex (2,4,8),true,(65791/500000)⟩⟩, .regular ⟨.polynomial 17,[493, 34, 13, 5, 18, 485, 41],⟨areaIndex (5,8,9),true,(181813/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(181813/1000000)⟩, ⟨areaIndex (2,4,8),true,(65791/500000)⟩, ⟨areaIndex (4,7,9),true,(154151/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(10493/100000)⟩, ⟨areaIndex (1,5,8),true,(5076/15625)⟩, ⟨areaIndex (1,5,7),true,(61353/250000)⟩,
   ⟨areaIndex (3,8,9),true,(139549/1000000)⟩, ⟨areaIndex (1,7,9),true,(113239/1000000)⟩, ⟨areaIndex (1,4,8),true,(93587/500000)⟩,
   ⟨areaIndex (1,4,5),true,(53677/500000)⟩, ⟨areaIndex (3,4,8),true,(46629/500000)⟩, ⟨areaIndex (2,3,8),true,(114127/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 19,[41, 12, 499],⟨areaIndex (1,2,4),true,(389489/1000000)⟩⟩, .regular ⟨.polynomial 50,[511, 506, 4],⟨areaIndex (1,3,8),true,(29093/100000)⟩⟩,
   .regular ⟨.polynomial 51,[507, 9, 42],⟨areaIndex (1,8,9),true,(342433/1000000)⟩⟩, .regular ⟨.polynomial 21,[14, 4, 13],⟨areaIndex (2,3,4),true,(226547/500000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 10, 490],⟨areaIndex (3,4,9),true,(325807/1000000)⟩⟩, .regular ⟨.polynomial 23,[495, 11, 5],⟨areaIndex (3,5,9),true,(207181/500000)⟩⟩,
   .support 61 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [5, 49] ⟨areaIndex (1,2,5),true,(181171/1000000)⟩, .regular ⟨.polynomial 27,[3],⟨areaIndex (2,4,5),false,(273453/500000)⟩⟩,
   .regular ⟨.polynomial 27,[22],⟨areaIndex (2,3,4),false,(687419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[489, 11, 528, 42, 543, 8, 522],⟨areaIndex (1,2,7),true,(15541/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[488, 509, 22, 0, 7, 45, 496],⟨areaIndex (7,8,9),true,(136279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[41, 34, 516, 1, 20, 25, 498],⟨areaIndex (4,5,7),true,(126587/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(126587/1000000)⟩, ⟨areaIndex (7,8,9),true,(136279/1000000)⟩, ⟨areaIndex (1,2,7),true,(15541/125000)⟩,
   ⟨areaIndex (2,3,4),false,(687419/1000000)⟩, ⟨areaIndex (2,4,5),false,(273453/500000)⟩, ⟨areaIndex (1,2,5),true,(181171/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(207181/500000)⟩, ⟨areaIndex (3,4,9),true,(325807/1000000)⟩, ⟨areaIndex (2,3,4),true,(226547/500000)⟩,
   ⟨areaIndex (1,8,9),true,(342433/1000000)⟩, ⟨areaIndex (1,3,8),true,(29093/100000)⟩, ⟨areaIndex (1,2,4),true,(389489/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[487, 502, 16, 10, 5, 453],⟨areaIndex (2,5,8),false,(538303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[488, 503, 17, 11, 34, 507],⟨areaIndex (3,4,8),true,(18653/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[42, 17, 519, 524, 35, 22],⟨areaIndex (1,4,7),true,(172181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[487, 500, 22, 20, 23, 502, 501],⟨areaIndex (4,7,8),true,(102227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 4, 514, 515, 12, 35],⟨areaIndex (2,3,7),true,(199751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 5, 515, 516, 518, 12, 11],⟨areaIndex (3,7,9),true,(37447/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[5, 40, 41, 516, 33, 508],⟨areaIndex (3,7,8),false,(265263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[488, 505, 25, 5, 38, 33, 150],⟨areaIndex (2,5,8),true,(8947/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[489, 506, 26, 6, 3, 519, 187],⟨areaIndex (2,7,8),true,(13737/125000)⟩⟩, .regular ⟨.polynomial 28,[526, 5],⟨areaIndex (1,3,4),true,(702077/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 25],⟨areaIndex (2,3,5),true,(180419/250000)⟩⟩, .regular ⟨.polynomial 36,[13, 8, 522],⟨areaIndex (1,2,4),true,(389509/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(389509/1000000)⟩, ⟨areaIndex (2,3,5),true,(180419/250000)⟩, ⟨areaIndex (1,3,4),true,(702077/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(13737/125000)⟩, ⟨areaIndex (2,5,8),true,(8947/25000)⟩, ⟨areaIndex (3,7,8),false,(265263/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(37447/200000)⟩, ⟨areaIndex (2,3,7),true,(199751/1000000)⟩, ⟨areaIndex (4,7,8),true,(102227/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(172181/1000000)⟩, ⟨areaIndex (3,4,8),true,(18653/200000)⟩, ⟨areaIndex (2,5,8),false,(538303/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 2,[465, 4, 514],⟨areaIndex (2,3,8),false,(11403/25000)⟩⟩, .regular ⟨.polynomial 60,[3, 515, 23, 519, 500],⟨areaIndex (3,4,8),true,(46633/500000)⟩⟩,
   .regular ⟨.polynomial 57,[2, 0, 4, 27, 17],⟨areaIndex (1,4,8),true,(93617/500000)⟩⟩, .regular ⟨.polynomial 62,[537, 16, 532, 9, 8],⟨areaIndex (1,7,9),true,(56711/500000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 533, 518, 18, 8, 538, 3],⟨areaIndex (1,5,7),true,(30683/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[501, 514, 1, 0, 2, 516, 515],⟨areaIndex (4,7,8),true,(102233/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[535, 0],⟨areaIndex (1,3,4),true,(702083/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(702083/1000000)⟩, ⟨areaIndex (4,7,8),true,(102233/1000000)⟩, ⟨areaIndex (1,5,7),true,(30683/125000)⟩,
   ⟨areaIndex (1,7,9),true,(56711/500000)⟩, ⟨areaIndex (1,4,8),true,(93617/500000)⟩, ⟨areaIndex (3,4,8),true,(46633/500000)⟩,
   ⟨areaIndex (2,3,8),false,(11403/25000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(702083/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmmpStage1
