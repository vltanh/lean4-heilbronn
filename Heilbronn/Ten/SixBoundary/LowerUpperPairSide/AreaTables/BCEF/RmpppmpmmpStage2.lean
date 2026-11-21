module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpppmpmmp-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmmpStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(653729/1000000)), ((21139/200000),(61499/125000)), ((6191/12500),(881577/1000000)), ((701/1600),(907/1000)), ((21139/200000),(544433/1000000)), ((561121/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((142953/500000),(179203/250000)), ((212863/1000000),(617543/1000000)), ((300433/1000000),(907/1000)), ((29649/62500),(109883/125000)), ((71/100),(1)), ((119863/1000000),(519063/1000000))]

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
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,7,9),false,(210182299761/500000000000)⟩,
   ⟨areaIndex (2,5,9),false,(9522519033/12500000000)⟩, ⟨areaIndex (2,3,5),false,(11924237/12500000)⟩, ⟨areaIndex (2,3,4),false,(171614719/200000000)⟩,
   ⟨areaIndex (1,5,9),false,(189833472757/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,8),false,(70083174427/100000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,8),false,(42628120903/62500000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(105145738591/125000000000)⟩, ⟨areaIndex (0,2,3),false,(877006888367/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(97292038229/125000000000)⟩,
   ⟨areaIndex (0,1,2),false,(253608281989/500000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,7,9) false false
      [((-1),[8, 13]), ((1),[2, 13]), ((1),[9, 12]), ((-1),[2, 9])] (210182299761/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (9522519033/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (105145738591/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (877006888367/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (253608281989/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def terms63 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation64 : Relation := .fan (0,2,4) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,2,3,7)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (1,4,7,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (1,5,7,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def terms71 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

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
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   clause63_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   clause71_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 46, 30],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 1,[10, 47, 28],⟨areaIndex (1,5,8),false,(618171/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 36, 29],⟨areaIndex (2,3,8),false,(581939/1000000)⟩⟩, .regular ⟨.polynomial 3,[74, 51, 71, 57, 23],⟨areaIndex (1,2,5),true,(18807/200000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 49, 54, 53, 11],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 5,[54, 47, 52, 48, 13],⟨areaIndex (1,4,7),true,(52217/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 35, 55, 44, 11],⟨areaIndex (1,3,9),true,(27029/250000)⟩⟩, .regular ⟨.polynomial 7,[2, 34, 53, 46, 16],⟨areaIndex (2,3,8),true,(205051/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 35, 56, 42, 12],⟨areaIndex (1,5,8),true,(106071/500000)⟩⟩, .regular ⟨.polynomial 9,[55, 32, 49, 39, 8],⟨areaIndex (3,8,9),true,(19871/200000)⟩⟩,
   .regular ⟨.polynomial 10,[36, 63, 43, 59, 48, 54, 14],⟨areaIndex (1,4,9),true,(294879/1000000)⟩⟩, .regular ⟨.polynomial 11,[50, 53, 38, 63, 45, 58, 8],⟨areaIndex (1,5,7),true,(85179/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(85179/500000)⟩, ⟨areaIndex (1,4,9),true,(294879/1000000)⟩, ⟨areaIndex (3,8,9),true,(19871/200000)⟩,
   ⟨areaIndex (1,5,8),true,(106071/500000)⟩, ⟨areaIndex (2,3,8),true,(205051/1000000)⟩, ⟨areaIndex (1,3,9),true,(27029/250000)⟩,
   ⟨areaIndex (1,4,7),true,(52217/500000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (1,2,5),true,(18807/200000)⟩,
   ⟨areaIndex (2,3,8),false,(581939/1000000)⟩, ⟨areaIndex (1,5,8),false,(618171/1000000)⟩, ⟨areaIndex (1,4,8),false,(104461/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[60, 44, 39, 64, 58, 47, 10],⟨areaIndex (2,3,7),true,(160373/1000000)⟩⟩, .regular ⟨.polynomial 13,[40, 63, 4, 51, 59, 46, 22],⟨areaIndex (2,8,9),true,(107273/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[37, 79, 69, 45, 74, 41, 14],⟨areaIndex (0,4,8),true,(19123/200000)⟩⟩, .regular ⟨.polynomial 15,[38, 63, 55, 46, 4, 42, 15],⟨areaIndex (1,4,8),true,(36209/250000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 39, 49, 46, 54, 40, 16],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 17,[48, 3, 54, 7, 56, 40, 22],⟨areaIndex (5,8,9),true,(29787/250000)⟩⟩,
   .regular ⟨.polynomial 18,[81, 3, 48],⟨areaIndex (0,3,4),true,(56323/200000)⟩⟩, .regular ⟨.polynomial 19,[71, 13, 55],⟨areaIndex (1,2,4),true,(145217/500000)⟩⟩,
   .regular ⟨.polynomial 20,[30, 4, 50],⟨areaIndex (1,3,8),false,(656469/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 4, 51],⟨areaIndex (2,3,4),true,(209913/500000)⟩⟩,
   .regular ⟨.polynomial 22,[52, 12, 45],⟨areaIndex (3,4,9),true,(57071/200000)⟩⟩, .regular ⟨.polynomial 23,[50, 13, 5],⟨areaIndex (3,5,9),true,(311503/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(311503/1000000)⟩, ⟨areaIndex (3,4,9),true,(57071/200000)⟩, ⟨areaIndex (2,3,4),true,(209913/500000)⟩,
   ⟨areaIndex (1,3,8),false,(656469/1000000)⟩, ⟨areaIndex (1,2,4),true,(145217/500000)⟩, ⟨areaIndex (0,3,4),true,(56323/200000)⟩,
   ⟨areaIndex (5,8,9),true,(29787/250000)⟩, ⟨areaIndex (2,4,8),true,(4871/40000)⟩, ⟨areaIndex (1,4,8),true,(36209/250000)⟩,
   ⟨areaIndex (0,4,8),true,(19123/200000)⟩, ⟨areaIndex (2,8,9),true,(107273/1000000)⟩, ⟨areaIndex (2,3,7),true,(160373/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[94],⟨areaIndex (0,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 25,[56],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,5),false,(290087/500000)⟩⟩,
   .regular ⟨.polynomial 27,[65],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[47, 65, 90, 96, 84, 15, 52],⟨areaIndex (7,8,9),true,(57571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,9, true⟩,[5, 60, 15, 93, 45, 44],⟨areaIndex (0,8,9),false,(377139/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[47, 58, 90, 94, 97, 69, 64],⟨areaIndex (2,8,9),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[1, 2, 88, 89, 103, 83, 82],⟨areaIndex (1,2,7),true,(115933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[45, 69, 27, 0, 73, 1, 56],⟨areaIndex (7,8,9),true,(117939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[45, 66, 76, 1, 78, 71, 58],⟨areaIndex (4,5,7),true,(30023/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[45, 65, 19, 81, 103, 100, 97],⟨areaIndex (0,5,8),true,(123123/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(123123/1000000)⟩, ⟨areaIndex (4,5,7),true,(30023/250000)⟩, ⟨areaIndex (7,8,9),true,(117939/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(115933/1000000)⟩, ⟨areaIndex (2,8,9),true,(112653/1000000)⟩, ⟨areaIndex (0,8,9),false,(377139/500000)⟩,
   ⟨areaIndex (7,8,9),true,(57571/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(290087/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(721/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[46, 66, 20, 82, 29, 13],⟨areaIndex (3,8,9),true,(50133/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[46, 65, 25, 84, 87, 75, 70],⟨areaIndex (2,7,9),true,(110469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[47, 65, 29, 84, 88, 76, 71],⟨areaIndex (2,8,9),true,(145409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[18, 64, 81, 86, 108, 20, 24],⟨areaIndex (0,4,7),true,(123393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[19, 65, 82, 87, 108, 105, 4],⟨areaIndex (0,5,7),true,(123617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[20, 66, 83, 88, 90, 25],⟨areaIndex (1,4,7),true,(23767/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[48, 64, 83, 30, 26, 66, 65],⟨areaIndex (4,7,8),true,(49039/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[14, 73, 26, 35, 109, 58, 57],⟨areaIndex (0,8,9),false,(184727/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[15, 74, 27, 36, 57, 56],⟨areaIndex (1,2,8),false,(330987/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[16, 75, 28, 37, 25, 94],⟨areaIndex (1,4,8),true,(154677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[19, 74, 81, 33, 117, 116, 114],⟨areaIndex (0,1,7),true,(112071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[20, 74, 81, 39, 42, 56],⟨areaIndex (1,3,8),false,(143421/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(143421/250000)⟩, ⟨areaIndex (0,1,7),true,(112071/1000000)⟩, ⟨areaIndex (1,4,8),true,(154677/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(330987/500000)⟩, ⟨areaIndex (0,8,9),false,(184727/250000)⟩, ⟨areaIndex (4,7,8),true,(49039/500000)⟩,
   ⟨areaIndex (1,4,7),true,(23767/200000)⟩, ⟨areaIndex (0,5,7),true,(123617/1000000)⟩, ⟨areaIndex (0,4,7),true,(123393/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(145409/1000000)⟩, ⟨areaIndex (2,7,9),true,(110469/1000000)⟩, ⟨areaIndex (3,8,9),true,(50133/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[20, 13, 83, 84, 26, 87],⟨areaIndex (2,3,7),true,(89271/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[21, 14, 84, 85, 87, 26, 25],⟨areaIndex (3,7,9),true,(158859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[51, 73, 13, 80, 115, 112, 108],⟨areaIndex (0,5,8),true,(2857/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[52, 74, 14, 81, 90, 88, 84],⟨areaIndex (2,5,8),true,(83653/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[53, 75, 15, 82, 3, 88, 14],⟨areaIndex (2,7,8),true,(26701/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[54, 76, 16, 83, 81, 18, 75],⟨areaIndex (5,7,8),true,(121839/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[96, 11],⟨areaIndex (1,3,4),true,(87241/125000)⟩⟩, .regular ⟨.polynomial 29,[97, 1],⟨areaIndex (1,3,5),true,(721689/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 81],⟨areaIndex (2,3,5),true,(353327/500000)⟩⟩, .regular ⟨.polynomial 31,[10, 121, 104],⟨areaIndex (0,1,3),true,(298071/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[121, 7, 85],⟨areaIndex (0,3,5),true,(6577/20000)⟩⟩, .regular ⟨.polynomial 33,[123, 115, 9],⟨areaIndex (0,3,9),true,(344859/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(344859/1000000)⟩, ⟨areaIndex (0,3,5),true,(6577/20000)⟩, ⟨areaIndex (0,1,3),true,(298071/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(353327/500000)⟩, ⟨areaIndex (1,3,5),true,(721689/1000000)⟩, ⟨areaIndex (1,3,4),true,(87241/125000)⟩,
   ⟨areaIndex (5,7,8),true,(121839/1000000)⟩, ⟨areaIndex (2,7,8),true,(26701/250000)⟩, ⟨areaIndex (2,5,8),true,(83653/250000)⟩,
   ⟨areaIndex (0,5,8),true,(2857/20000)⟩, ⟨areaIndex (3,7,9),true,(158859/1000000)⟩, ⟨areaIndex (2,3,7),true,(89271/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[19, 116, 82],⟨areaIndex (0,5,9),true,(309617/1000000)⟩⟩, .regular ⟨.polynomial 35,[118, 117, 27],⟨areaIndex (0,8,9),true,(303939/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 20, 98],⟨areaIndex (1,2,4),true,(40971/125000)⟩⟩, .regular ⟨.polynomial 37,[30, 105, 10],⟨areaIndex (1,2,8),true,(315737/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[106, 105, 30],⟨areaIndex (1,8,9),true,(303939/1000000)⟩⟩, .regular ⟨.polynomial 2,[38, 13, 92],⟨areaIndex (2,3,8),false,(119847/250000)⟩⟩,
   .regular ⟨.polynomial 39,[102, 101, 31],⟨areaIndex (2,4,5),true,(76523/250000)⟩⟩, .regular ⟨.polynomial 40,[102, 29, 89],⟨areaIndex (2,5,9),true,(296469/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[98, 93, 25],⟨areaIndex (3,4,7),true,(142039/500000)⟩⟩, .regular ⟨.polynomial 42,[99, 32, 92],⟨areaIndex (3,4,9),true,(143133/500000)⟩⟩,
   .regular ⟨.polynomial 43,[97, 33, 52],⟨areaIndex (3,5,9),true,(156207/500000)⟩⟩, .regular ⟨.polynomial 4,[8, 64, 121, 16, 78],⟨areaIndex (1,2,3),true,(112203/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(112203/1000000)⟩, ⟨areaIndex (3,5,9),true,(156207/500000)⟩, ⟨areaIndex (3,4,9),true,(143133/500000)⟩,
   ⟨areaIndex (3,4,7),true,(142039/500000)⟩, ⟨areaIndex (2,5,9),true,(296469/1000000)⟩, ⟨areaIndex (2,4,5),true,(76523/250000)⟩,
   ⟨areaIndex (2,3,8),false,(119847/250000)⟩, ⟨areaIndex (1,8,9),true,(303939/1000000)⟩, ⟨areaIndex (1,2,8),true,(315737/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(40971/125000)⟩, ⟨areaIndex (0,8,9),true,(303939/1000000)⟩, ⟨areaIndex (0,5,9),true,(309617/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 5,[17, 114, 119, 26, 24],⟨areaIndex (1,4,7),true,(27643/200000)⟩⟩, .regular ⟨.polynomial 6,[1, 3, 18, 111, 44],⟨areaIndex (1,3,9),true,(134573/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 101, 120, 17, 83],⟨areaIndex (2,3,8),true,(52413/250000)⟩⟩, .regular ⟨.polynomial 9,[121, 98, 10, 105, 74],⟨areaIndex (3,8,9),true,(25949/250000)⟩⟩,
   .regular ⟨.polynomial 11,[19, 118, 103, 43, 24, 123, 10],⟨areaIndex (1,5,7),true,(224493/1000000)⟩⟩, .regular ⟨.polynomial 44,[6, 44, 9, 124, 115, 0, 50],⟨areaIndex (1,7,9),true,(1867/20000)⟩⟩,
   .regular ⟨.polynomial 45,[22, 61, 105, 15, 124, 11, 49],⟨areaIndex (1,5,8),true,(56523/200000)⟩⟩, .regular ⟨.polynomial 46,[126, 62, 121, 57, 125, 115, 91],⟨areaIndex (3,7,8),true,(2459/25000)⟩⟩,
   .regular ⟨.polynomial 12,[24, 27, 107, 47, 126, 115, 78],⟨areaIndex (2,3,7),true,(23013/125000)⟩⟩, .regular ⟨.polynomial 47,[18, 108, 64, 25, 17, 112, 54],⟨areaIndex (1,4,8),true,(162877/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 118, 14, 13, 120, 47, 55],⟨areaIndex (4,7,9),true,(137203/1000000)⟩⟩, .regular ⟨.polynomial 49,[24, 106, 22, 113, 23, 107, 57],⟨areaIndex (0,4,8),true,(116179/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(116179/1000000)⟩, ⟨areaIndex (4,7,9),true,(137203/1000000)⟩, ⟨areaIndex (1,4,8),true,(162877/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(23013/125000)⟩, ⟨areaIndex (3,7,8),true,(2459/25000)⟩, ⟨areaIndex (1,5,8),true,(56523/200000)⟩,
   ⟨areaIndex (1,7,9),true,(1867/20000)⟩, ⟨areaIndex (1,5,7),true,(224493/1000000)⟩, ⟨areaIndex (3,8,9),true,(25949/250000)⟩,
   ⟨areaIndex (2,3,8),true,(52413/250000)⟩, ⟨areaIndex (1,3,9),true,(134573/1000000)⟩, ⟨areaIndex (1,4,7),true,(27643/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[27, 107, 16, 114, 122, 108, 58],⟨areaIndex (2,4,8),true,(64753/500000)⟩⟩, .regular ⟨.polynomial 17,[116, 46, 18, 9, 28, 108, 56],⟨areaIndex (5,8,9),true,(15397/100000)⟩⟩,
   .regular ⟨.polynomial 18,[149, 2, 116],⟨areaIndex (0,3,4),true,(302179/1000000)⟩⟩, .regular ⟨.polynomial 19,[54, 14, 123],⟨areaIndex (1,2,4),true,(86787/250000)⟩⟩,
   .regular ⟨.polynomial 50,[135, 130, 8],⟨areaIndex (1,3,8),true,(7109/25000)⟩⟩, .regular ⟨.polynomial 51,[131, 11, 55],⟨areaIndex (1,8,9),true,(304289/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 5, 120],⟨areaIndex (2,3,4),true,(216079/500000)⟩⟩, .regular ⟨.polynomial 52,[118, 11, 37],⟨areaIndex (3,5,7),true,(313199/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[119, 16, 6],⟨areaIndex (3,5,9),true,(175383/500000)⟩⟩, .regular ⟨.polynomial 24,[35],⟨areaIndex (0,3,4),false,(701929/1000000)⟩⟩,
   .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [30, 46] ⟨areaIndex (1,2,3),true,(34669/250000)⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(283921/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(283921/500000)⟩, ⟨areaIndex (1,2,3),true,(34669/250000)⟩, ⟨areaIndex (0,3,4),false,(701929/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(175383/500000)⟩, ⟨areaIndex (3,5,7),true,(313199/1000000)⟩, ⟨areaIndex (2,3,4),true,(216079/500000)⟩,
   ⟨areaIndex (1,8,9),true,(304289/1000000)⟩, ⟨areaIndex (1,3,8),true,(7109/25000)⟩, ⟨areaIndex (1,2,4),true,(86787/250000)⟩,
   ⟨areaIndex (0,3,4),true,(302179/1000000)⟩, ⟨areaIndex (5,8,9),true,(15397/100000)⟩, ⟨areaIndex (2,4,8),true,(64753/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[29],⟨areaIndex (2,3,4),false,(173477/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[115, 133, 57, 164, 35, 58, 120],⟨areaIndex (7,8,9),true,(124009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[54, 0, 154, 155, 169, 34, 148],⟨areaIndex (1,2,7),true,(121033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[111, 135, 26, 0, 9, 60, 122],⟨areaIndex (7,8,9),true,(127661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[55, 47, 142, 1, 144, 33, 124],⟨areaIndex (4,5,7),true,(24997/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[110, 9, 24, 148, 151, 139, 33],⟨areaIndex (2,7,9),true,(11211/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[111, 129, 23, 13, 111],⟨areaIndex (1,5,8),false,(612811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[112, 130, 24, 14, 8, 46],⟨areaIndex (2,3,8),true,(215963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[113, 131, 25, 15, 154, 142, 36],⟨areaIndex (2,8,9),true,(18929/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[114, 132, 26, 16, 31, 12],⟨areaIndex (3,8,9),true,(113373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[58, 26, 148, 153, 175, 19, 22],⟨areaIndex (0,4,7),true,(69623/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[59, 27, 149, 154, 175, 48, 56],⟨areaIndex (0,5,7),true,(69657/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(69657/500000)⟩, ⟨areaIndex (0,4,7),true,(69623/500000)⟩, ⟨areaIndex (3,8,9),true,(113373/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(18929/125000)⟩, ⟨areaIndex (2,3,8),true,(215963/1000000)⟩, ⟨areaIndex (1,5,8),false,(612811/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(11211/100000)⟩, ⟨areaIndex (4,5,7),true,(24997/200000)⟩, ⟨areaIndex (7,8,9),true,(127661/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(121033/1000000)⟩, ⟨areaIndex (7,8,9),true,(124009/1000000)⟩, ⟨areaIndex (2,3,4),false,(173477/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[60, 28, 150, 155, 53, 26],⟨areaIndex (1,4,7),true,(27909/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[115, 131, 31, 32, 27, 133, 132],⟨areaIndex (4,7,8),true,(49923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[13, 140, 25, 6, 123, 122],⟨areaIndex (1,2,8),false,(328307/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[14, 141, 26, 7, 23, 56],⟨areaIndex (1,4,8),true,(88391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[85, 20, 147, 31, 183, 54, 180],⟨areaIndex (0,1,7),true,(114027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[86, 140, 61, 9, 18, 122],⟨areaIndex (1,3,8),false,(63641/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[18, 13, 149, 150, 23, 57],⟨areaIndex (2,3,7),true,(11657/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[116, 138, 9, 145, 56, 177, 54],⟨areaIndex (0,5,8),true,(153633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[117, 139, 10, 146, 59, 49, 48],⟨areaIndex (2,5,8),true,(22063/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[118, 140, 11, 147, 2, 153, 15],⟨areaIndex (2,7,8),true,(108091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[119, 141, 12, 148, 26, 17, 140],⟨areaIndex (5,7,8),true,(127733/1000000)⟩⟩, .regular ⟨.polynomial 28,[161, 9],⟨areaIndex (1,3,4),true,(43731/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(43731/62500)⟩, ⟨areaIndex (5,7,8),true,(127733/1000000)⟩, ⟨areaIndex (2,7,8),true,(108091/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(22063/62500)⟩, ⟨areaIndex (0,5,8),true,(153633/1000000)⟩, ⟨areaIndex (2,3,7),true,(11657/62500)⟩,
   ⟨areaIndex (1,3,8),false,(63641/125000)⟩, ⟨areaIndex (0,1,7),true,(114027/1000000)⟩, ⟨areaIndex (1,4,8),true,(88391/500000)⟩,
   ⟨areaIndex (1,2,8),false,(328307/500000)⟩, ⟨areaIndex (4,7,8),true,(49923/500000)⟩, ⟨areaIndex (1,4,7),true,(27909/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 29,[162, 1],⟨areaIndex (1,3,5),true,(727583/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 41],⟨areaIndex (2,3,5),true,(713301/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 186, 169],⟨areaIndex (0,1,3),true,(300027/1000000)⟩⟩, .regular ⟨.polynomial 32,[186, 7, 150],⟨areaIndex (0,3,5),true,(339633/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[17, 180, 41],⟨areaIndex (0,4,9),true,(369449/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 181, 147],⟨areaIndex (0,5,9),true,(162657/500000)⟩⟩,
   .regular ⟨.polynomial 35,[183, 182, 26],⟨areaIndex (0,8,9),true,(313661/1000000)⟩⟩, .regular ⟨.polynomial 36,[28, 18, 163],⟨areaIndex (1,2,4),true,(176789/500000)⟩⟩,
   .regular ⟨.polynomial 37,[29, 170, 10],⟨areaIndex (1,2,8),true,(80531/250000)⟩⟩, .regular ⟨.polynomial 38,[171, 51, 29],⟨areaIndex (1,8,9),true,(314011/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[26, 45, 160],⟨areaIndex (2,3,4),true,(438469/1000000)⟩⟩, .regular ⟨.polynomial 2,[104, 14, 158],⟨areaIndex (2,3,8),false,(7203/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(7203/15625)⟩, ⟨areaIndex (2,3,4),true,(438469/1000000)⟩, ⟨areaIndex (1,8,9),true,(314011/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(80531/250000)⟩, ⟨areaIndex (1,2,4),true,(176789/500000)⟩, ⟨areaIndex (0,8,9),true,(313661/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(162657/500000)⟩, ⟨areaIndex (0,4,9),true,(369449/1000000)⟩, ⟨areaIndex (0,3,5),true,(339633/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(300027/1000000)⟩, ⟨areaIndex (2,3,5),true,(713301/1000000)⟩, ⟨areaIndex (1,3,5),true,(727583/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 39,[168, 167, 31],⟨areaIndex (2,4,5),true,(62197/200000)⟩⟩, .regular ⟨.polynomial 40,[168, 31, 155],⟨areaIndex (2,5,9),true,(29811/100000)⟩⟩,
   .regular ⟨.polynomial 41,[164, 54, 24],⟨areaIndex (3,4,7),true,(145603/500000)⟩⟩, .regular ⟨.polynomial 42,[165, 29, 158],⟨areaIndex (3,4,9),true,(299373/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[163, 30, 50],⟨areaIndex (3,5,9),true,(360343/1000000)⟩⟩, .regular ⟨.polynomial 5,[17, 179, 184, 25, 23],⟨areaIndex (1,4,7),true,(80051/500000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 2, 18, 176, 41],⟨areaIndex (1,3,9),true,(38401/250000)⟩⟩, .regular ⟨.polynomial 7,[44, 166, 50, 17, 148],⟨areaIndex (2,3,8),true,(13617/62500)⟩⟩,
   .regular ⟨.polynomial 56,[209, 171, 202, 20, 46],⟨areaIndex (1,4,5),true,(106707/1000000)⟩⟩, .regular ⟨.polynomial 57,[13, 171, 21, 56, 44],⟨areaIndex (1,4,8),true,(88987/500000)⟩⟩,
   .regular ⟨.polynomial 58,[53, 56, 12, 169, 39],⟨areaIndex (3,8,9),true,(1191/10000)⟩⟩, .regular ⟨.polynomial 11,[21, 185, 170, 44, 26, 190, 11],⟨areaIndex (1,5,7),true,(239533/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(239533/1000000)⟩, ⟨areaIndex (3,8,9),true,(1191/10000)⟩, ⟨areaIndex (1,4,8),true,(88987/500000)⟩,
   ⟨areaIndex (1,4,5),true,(106707/1000000)⟩, ⟨areaIndex (2,3,8),true,(13617/62500)⟩, ⟨areaIndex (1,3,9),true,(38401/250000)⟩,
   ⟨areaIndex (1,4,7),true,(80051/500000)⟩, ⟨areaIndex (3,5,9),true,(360343/1000000)⟩, ⟨areaIndex (3,4,9),true,(299373/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(145603/500000)⟩, ⟨areaIndex (2,5,9),true,(29811/100000)⟩, ⟨areaIndex (2,4,5),true,(62197/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 44,[7, 45, 10, 191, 182, 0, 117],⟨areaIndex (1,7,9),true,(103213/1000000)⟩⟩, .regular ⟨.polynomial 45,[24, 60, 172, 17, 56, 12, 48],⟨areaIndex (1,5,8),true,(155309/500000)⟩⟩,
   .regular ⟨.polynomial 46,[193, 61, 188, 15, 57, 182, 158],⟨areaIndex (3,7,8),true,(102163/1000000)⟩⟩, .regular ⟨.polynomial 12,[26, 29, 174, 48, 58, 182, 44],⟨areaIndex (2,3,7),true,(189857/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[171, 24, 21, 179, 23, 175, 122],⟨areaIndex (0,4,8),true,(30209/250000)⟩⟩, .regular ⟨.polynomial 48,[12, 185, 15, 14, 187, 48, 122],⟨areaIndex (4,7,9),true,(36369/250000)⟩⟩,
   .regular ⟨.polynomial 16,[28, 173, 16, 180, 188, 174, 124],⟨areaIndex (2,4,8),true,(26097/200000)⟩⟩, .regular ⟨.polynomial 17,[182, 46, 18, 8, 29, 174, 54],⟨areaIndex (5,8,9),true,(16927/100000)⟩⟩,
   .regular ⟨.polynomial 18,[215, 3, 182],⟨areaIndex (0,3,4),true,(76709/250000)⟩⟩, .regular ⟨.polynomial 19,[54, 15, 189],⟨areaIndex (1,2,4),true,(74827/200000)⟩⟩,
   .regular ⟨.polynomial 50,[201, 196, 7],⟨areaIndex (1,3,8),true,(288163/1000000)⟩⟩, .regular ⟨.polynomial 51,[197, 10, 55],⟨areaIndex (1,8,9),true,(161937/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(161937/500000)⟩, ⟨areaIndex (1,3,8),true,(288163/1000000)⟩, ⟨areaIndex (1,2,4),true,(74827/200000)⟩,
   ⟨areaIndex (0,3,4),true,(76709/250000)⟩, ⟨areaIndex (5,8,9),true,(16927/100000)⟩, ⟨areaIndex (2,4,8),true,(26097/200000)⟩,
   ⟨areaIndex (4,7,9),true,(36369/250000)⟩, ⟨areaIndex (0,4,8),true,(30209/250000)⟩, ⟨areaIndex (2,3,7),true,(189857/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(102163/1000000)⟩, ⟨areaIndex (1,5,8),true,(155309/500000)⟩, ⟨areaIndex (1,7,9),true,(103213/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 21,[16, 5, 186],⟨areaIndex (2,3,4),true,(441357/1000000)⟩⟩, .regular ⟨.polynomial 52,[184, 10, 38],⟨areaIndex (3,5,7),true,(20181/62500)⟩⟩,
   .regular ⟨.polynomial 23,[185, 15, 6],⟨areaIndex (3,5,9),true,(38137/100000)⟩⟩, .regular ⟨.polynomial 24,[36],⟨areaIndex (0,3,4),false,(699973/1000000)⟩⟩,
   .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [31, 46] ⟨areaIndex (1,2,3),true,(10113/62500)⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(558643/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[29],⟨areaIndex (2,3,4),false,(137803/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[177, 13, 219, 56, 234, 9, 213],⟨areaIndex (1,2,7),true,(61353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[176, 200, 26, 0, 8, 59, 187],⟨areaIndex (7,8,9),true,(13273/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[54, 47, 207, 1, 24, 32, 189],⟨areaIndex (4,5,7),true,(12613/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[175, 8, 22, 213, 216, 204, 32],⟨areaIndex (2,7,9),true,(14033/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[176, 194, 21, 12, 176],⟨areaIndex (1,5,8),false,(38063/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(38063/62500)⟩, ⟨areaIndex (2,7,9),true,(14033/125000)⟩, ⟨areaIndex (4,5,7),true,(12613/100000)⟩,
   ⟨areaIndex (7,8,9),true,(13273/100000)⟩, ⟨areaIndex (1,2,7),true,(61353/500000)⟩, ⟨areaIndex (2,3,4),false,(137803/200000)⟩,
   ⟨areaIndex (2,4,5),false,(558643/1000000)⟩, ⟨areaIndex (1,2,3),true,(10113/62500)⟩, ⟨areaIndex (0,3,4),false,(699973/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(38137/100000)⟩, ⟨areaIndex (3,5,7),true,(20181/62500)⟩, ⟨areaIndex (2,3,4),true,(441357/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[177, 195, 22, 13, 7, 46],⟨areaIndex (2,3,8),true,(3481/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[178, 196, 23, 14, 219, 207, 35],⟨areaIndex (2,8,9),true,(152691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[179, 197, 24, 15, 31, 11],⟨areaIndex (3,8,9),true,(62707/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[57, 24, 213, 218, 240, 18, 22],⟨areaIndex (0,4,7),true,(72601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[58, 25, 214, 219, 240, 48, 56],⟨areaIndex (0,5,7),true,(74563/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[59, 26, 215, 220, 53, 31],⟨areaIndex (1,4,7),true,(160319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[180, 196, 29, 30, 32, 198, 197],⟨areaIndex (4,7,8),true,(4053/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[12, 205, 24, 6, 188, 187],⟨areaIndex (1,2,8),false,(655651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[13, 206, 25, 7, 22, 56],⟨areaIndex (1,4,8),true,(91503/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[150, 19, 212, 29, 248, 54, 245],⟨areaIndex (0,1,7),true,(114227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[151, 205, 61, 9, 17, 187],⟨areaIndex (1,3,8),false,(243337/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[17, 13, 214, 215, 22, 57],⟨areaIndex (2,3,7),true,(192221/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(192221/1000000)⟩, ⟨areaIndex (1,3,8),false,(243337/500000)⟩, ⟨areaIndex (0,1,7),true,(114227/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(91503/500000)⟩, ⟨areaIndex (1,2,8),false,(655651/1000000)⟩, ⟨areaIndex (4,7,8),true,(4053/40000)⟩,
   ⟨areaIndex (1,4,7),true,(160319/1000000)⟩, ⟨areaIndex (0,5,7),true,(74563/500000)⟩, ⟨areaIndex (0,4,7),true,(72601/500000)⟩,
   ⟨areaIndex (3,8,9),true,(62707/500000)⟩, ⟨areaIndex (2,8,9),true,(152691/1000000)⟩, ⟨areaIndex (2,3,8),true,(3481/15625)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[181, 203, 9, 210, 56, 242, 54],⟨areaIndex (0,5,8),true,(157181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[182, 204, 10, 211, 59, 48, 47],⟨areaIndex (2,5,8),true,(178037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[183, 205, 11, 212, 2, 218, 15],⟨areaIndex (2,7,8),true,(108877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[184, 206, 12, 213, 25, 17, 205],⟨areaIndex (5,7,8),true,(64897/500000)⟩⟩,
   .regular ⟨.polynomial 28,[226, 9],⟨areaIndex (1,3,4),true,(28047/40000)⟩⟩, .regular ⟨.polynomial 29,[227, 1],⟨areaIndex (1,3,5),true,(182411/250000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 39],⟨areaIndex (2,3,5),true,(71789/100000)⟩⟩, .regular ⟨.polynomial 31,[9, 251, 234],⟨areaIndex (0,1,3),true,(300227/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[251, 7, 215],⟨areaIndex (0,3,5),true,(343181/1000000)⟩⟩, .regular ⟨.polynomial 54,[17, 245, 39],⟨areaIndex (0,4,9),true,(191839/500000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 246, 212],⟨areaIndex (0,5,9),true,(167563/500000)⟩⟩, .regular ⟨.polynomial 35,[248, 247, 26],⟨areaIndex (0,8,9),true,(31873/100000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(31873/100000)⟩, ⟨areaIndex (0,5,9),true,(167563/500000)⟩, ⟨areaIndex (0,4,9),true,(191839/500000)⟩,
   ⟨areaIndex (0,3,5),true,(343181/1000000)⟩, ⟨areaIndex (0,1,3),true,(300227/1000000)⟩, ⟨areaIndex (2,3,5),true,(71789/100000)⟩,
   ⟨areaIndex (1,3,5),true,(182411/250000)⟩, ⟨areaIndex (1,3,4),true,(28047/40000)⟩, ⟨areaIndex (5,7,8),true,(64897/500000)⟩,
   ⟨areaIndex (2,7,8),true,(108877/1000000)⟩, ⟨areaIndex (2,5,8),true,(178037/500000)⟩, ⟨areaIndex (0,5,8),true,(157181/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 36,[28, 18, 228],⟨areaIndex (1,2,4),true,(15041/40000)⟩⟩, .regular ⟨.polynomial 37,[29, 235, 10],⟨areaIndex (1,2,8),true,(324583/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[236, 49, 29],⟨areaIndex (1,8,9),true,(328943/1000000)⟩⟩, .regular ⟨.polynomial 55,[26, 44, 225],⟨areaIndex (2,3,4),true,(446269/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[169, 14, 223],⟨areaIndex (2,3,8),false,(228963/500000)⟩⟩, .regular ⟨.polynomial 39,[233, 232, 31],⟨areaIndex (2,4,5),true,(31213/100000)⟩⟩,
   .regular ⟨.polynomial 40,[233, 31, 220],⟨areaIndex (2,5,9),true,(37283/125000)⟩⟩, .regular ⟨.polynomial 41,[229, 52, 24],⟨areaIndex (3,4,7),true,(37061/125000)⟩⟩,
   .regular ⟨.polynomial 42,[230, 29, 223],⟨areaIndex (3,4,9),true,(155707/500000)⟩⟩, .regular ⟨.polynomial 43,[228, 30, 49],⟨areaIndex (3,5,9),true,(96921/250000)⟩⟩,
   .regular ⟨.polynomial 5,[17, 244, 249, 25, 23],⟨areaIndex (1,4,7),true,(528/3125)⟩⟩, .regular ⟨.polynomial 59,[7, 238, 16, 239, 41],⟨areaIndex (2,3,7),true,(193803/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(193803/1000000)⟩, ⟨areaIndex (1,4,7),true,(528/3125)⟩, ⟨areaIndex (3,5,9),true,(96921/250000)⟩,
   ⟨areaIndex (3,4,9),true,(155707/500000)⟩, ⟨areaIndex (3,4,7),true,(37061/125000)⟩, ⟨areaIndex (2,5,9),true,(37283/125000)⟩,
   ⟨areaIndex (2,4,5),true,(31213/100000)⟩, ⟨areaIndex (2,3,8),false,(228963/500000)⟩, ⟨areaIndex (2,3,4),true,(446269/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(328943/1000000)⟩, ⟨areaIndex (1,2,8),true,(324583/1000000)⟩, ⟨areaIndex (1,2,4),true,(15041/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 6,[43, 3, 19, 242, 41],⟨areaIndex (1,3,9),true,(167773/1000000)⟩⟩, .regular ⟨.polynomial 7,[44, 232, 50, 18, 214],⟨areaIndex (2,3,8),true,(5603/25000)⟩⟩,
   .regular ⟨.polynomial 56,[275, 237, 268, 21, 46],⟨areaIndex (1,4,5),true,(53601/500000)⟩⟩, .regular ⟨.polynomial 57,[14, 237, 22, 56, 44],⟨areaIndex (1,4,8),true,(183541/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[53, 56, 13, 235, 40],⟨areaIndex (3,8,9),true,(5213/40000)⟩⟩, .regular ⟨.polynomial 11,[22, 251, 236, 45, 27, 256, 12],⟨areaIndex (1,5,7),true,(243031/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 46, 11, 257, 248, 0, 183],⟨areaIndex (1,7,9),true,(107951/1000000)⟩⟩, .regular ⟨.polynomial 45,[25, 60, 238, 18, 56, 13, 48],⟨areaIndex (1,5,8),true,(319473/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[259, 61, 254, 16, 57, 248, 224],⟨areaIndex (3,7,8),true,(12959/125000)⟩⟩, .regular ⟨.polynomial 14,[236, 24, 21, 244, 23, 240, 187],⟨areaIndex (0,4,8),true,(7721/62500)⟩⟩,
   .regular ⟨.polynomial 48,[12, 250, 15, 14, 252, 48, 187],⟨areaIndex (4,7,9),true,(150183/1000000)⟩⟩, .regular ⟨.polynomial 16,[28, 238, 16, 245, 253, 239, 189],⟨areaIndex (2,4,8),true,(65523/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(65523/500000)⟩, ⟨areaIndex (4,7,9),true,(150183/1000000)⟩, ⟨areaIndex (0,4,8),true,(7721/62500)⟩,
   ⟨areaIndex (3,7,8),true,(12959/125000)⟩, ⟨areaIndex (1,5,8),true,(319473/1000000)⟩, ⟨areaIndex (1,7,9),true,(107951/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(243031/1000000)⟩, ⟨areaIndex (3,8,9),true,(5213/40000)⟩, ⟨areaIndex (1,4,8),true,(183541/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(53601/500000)⟩, ⟨areaIndex (2,3,8),true,(5603/25000)⟩, ⟨areaIndex (1,3,9),true,(167773/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 17,[247, 46, 18, 7, 29, 239, 53],⟨areaIndex (5,8,9),true,(35309/200000)⟩⟩, .regular ⟨.polynomial 18,[280, 3, 247],⟨areaIndex (0,3,4),true,(9673/31250)⟩⟩,
   .regular ⟨.polynomial 19,[54, 15, 254],⟨areaIndex (1,2,4),true,(192333/500000)⟩⟩, .regular ⟨.polynomial 50,[266, 261, 6],⟨areaIndex (1,3,8),true,(36209/125000)⟩⟩,
   .regular ⟨.polynomial 51,[262, 9, 55],⟨areaIndex (1,8,9),true,(333681/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 5, 251],⟨areaIndex (2,3,4),true,(224083/500000)⟩⟩,
   .regular ⟨.polynomial 52,[249, 9, 38],⟨areaIndex (3,5,7),true,(163233/500000)⟩⟩, .regular ⟨.polynomial 23,[250, 14, 6],⟨areaIndex (3,5,9),true,(39987/100000)⟩⟩,
   .regular ⟨.polynomial 24,[36],⟨areaIndex (0,3,4),false,(699773/1000000)⟩⟩, .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [31, 46] ⟨areaIndex (1,2,3),true,(21271/125000)⟩,
   .regular ⟨.polynomial 27,[4],⟨areaIndex (2,4,5),false,(275917/500000)⟩⟩, .regular ⟨.polynomial 27,[29],⟨areaIndex (2,3,4),false,(68787/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(68787/100000)⟩, ⟨areaIndex (2,4,5),false,(275917/500000)⟩, ⟨areaIndex (1,2,3),true,(21271/125000)⟩,
   ⟨areaIndex (0,3,4),false,(699773/1000000)⟩, ⟨areaIndex (3,5,9),true,(39987/100000)⟩, ⟨areaIndex (3,5,7),true,(163233/500000)⟩,
   ⟨areaIndex (2,3,4),true,(224083/500000)⟩, ⟨areaIndex (1,8,9),true,(333681/1000000)⟩, ⟨areaIndex (1,3,8),true,(36209/125000)⟩,
   ⟨areaIndex (1,2,4),true,(192333/500000)⟩, ⟨areaIndex (0,3,4),true,(9673/31250)⟩, ⟨areaIndex (5,8,9),true,(35309/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[242, 13, 284, 56, 299, 9, 278],⟨areaIndex (1,2,7),true,(61909/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[241, 265, 26, 0, 8, 59, 252],⟨areaIndex (7,8,9),true,(134847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[54, 47, 272, 1, 23, 32, 254],⟨areaIndex (4,5,7),true,(3161/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[240, 8, 21, 278, 281, 269, 32],⟨areaIndex (2,7,9),true,(112279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[241, 259, 20, 12, 241],⟨areaIndex (1,5,8),false,(607499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[242, 260, 21, 13, 7, 46],⟨areaIndex (2,3,8),true,(225999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[243, 261, 22, 14, 284, 272, 35],⟨areaIndex (2,8,9),true,(153049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[244, 262, 23, 15, 50, 266],⟨areaIndex (3,4,8),true,(93063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[245, 263, 24, 16, 31, 12],⟨areaIndex (3,8,9),true,(66369/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[58, 24, 279, 284, 306, 19, 23],⟨areaIndex (0,4,7),true,(18507/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[59, 25, 280, 285, 306, 49, 57],⟨areaIndex (0,5,7),true,(9567/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[60, 26, 281, 286, 54, 31],⟨areaIndex (1,4,7),true,(169063/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(169063/1000000)⟩, ⟨areaIndex (0,5,7),true,(9567/62500)⟩, ⟨areaIndex (0,4,7),true,(18507/125000)⟩,
   ⟨areaIndex (3,8,9),true,(66369/500000)⟩, ⟨areaIndex (3,4,8),true,(93063/1000000)⟩, ⟨areaIndex (2,8,9),true,(153049/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(225999/1000000)⟩, ⟨areaIndex (1,5,8),false,(607499/1000000)⟩, ⟨areaIndex (2,7,9),true,(112279/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(3161/25000)⟩, ⟨areaIndex (7,8,9),true,(134847/1000000)⟩, ⟨areaIndex (1,2,7),true,(61909/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[246, 262, 29, 30, 32, 264, 263],⟨areaIndex (4,7,8),true,(101871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[13, 5, 25, 7, 254, 253],⟨areaIndex (1,2,8),false,(655313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[14, 6, 26, 8, 23, 57],⟨areaIndex (1,4,8),true,(92811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[216, 20, 278, 39, 314, 55, 311],⟨areaIndex (0,1,7),true,(14281/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[217, 271, 62, 10, 18, 253],⟨areaIndex (1,3,8),false,(482469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[18, 14, 280, 281, 23, 58],⟨areaIndex (2,3,7),true,(98257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[247, 269, 9, 10, 57, 308, 55],⟨areaIndex (0,5,8),true,(158993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[248, 270, 10, 11, 60, 49, 48],⟨areaIndex (2,5,8),true,(89287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[249, 271, 11, 12, 2, 284, 16],⟨areaIndex (2,7,8),true,(6841/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[250, 272, 12, 13, 26, 18, 271],⟨areaIndex (5,7,8),true,(130681/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[292, 9],⟨areaIndex (1,3,4),true,(701721/1000000)⟩⟩, .regular ⟨.polynomial 29,[293, 1],⟨areaIndex (1,3,5),true,(730531/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(730531/1000000)⟩, ⟨areaIndex (1,3,4),true,(701721/1000000)⟩, ⟨areaIndex (5,7,8),true,(130681/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(6841/62500)⟩, ⟨areaIndex (2,5,8),true,(89287/250000)⟩, ⟨areaIndex (0,5,8),true,(158993/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(98257/500000)⟩, ⟨areaIndex (1,3,8),false,(482469/1000000)⟩, ⟨areaIndex (0,1,7),true,(14281/125000)⟩,
   ⟨areaIndex (1,4,8),true,(92811/500000)⟩, ⟨areaIndex (1,2,8),false,(655313/1000000)⟩, ⟨areaIndex (4,7,8),true,(101871/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[3, 39],⟨areaIndex (2,3,5),true,(359989/500000)⟩⟩, .regular ⟨.polynomial 31,[9, 317, 300],⟨areaIndex (0,1,3),true,(37531/125000)⟩⟩,
   .regular ⟨.polynomial 32,[317, 7, 281],⟨areaIndex (0,3,5),true,(344993/1000000)⟩⟩, .regular ⟨.polynomial 54,[17, 311, 40],⟨areaIndex (0,4,9),true,(391239/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 312, 278],⟨areaIndex (0,5,9),true,(5298/15625)⟩⟩, .regular ⟨.polynomial 35,[314, 313, 27],⟨areaIndex (0,8,9),true,(320847/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 18, 294],⟨areaIndex (1,2,4),true,(385881/1000000)⟩⟩, .regular ⟨.polynomial 37,[30, 301, 10],⟨areaIndex (1,2,8),true,(163137/500000)⟩⟩,
   .regular ⟨.polynomial 38,[302, 49, 30],⟨areaIndex (1,8,9),true,(167899/500000)⟩⟩, .regular ⟨.polynomial 55,[27, 45, 25],⟨areaIndex (2,3,4),true,(112527/250000)⟩⟩,
   .regular ⟨.polynomial 2,[235, 14, 289],⟨areaIndex (2,3,8),false,(114213/250000)⟩⟩, .regular ⟨.polynomial 39,[299, 298, 32],⟨areaIndex (2,4,5),true,(7811/25000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(7811/25000)⟩, ⟨areaIndex (2,3,8),false,(114213/250000)⟩, ⟨areaIndex (2,3,4),true,(112527/250000)⟩,
   ⟨areaIndex (1,8,9),true,(167899/500000)⟩, ⟨areaIndex (1,2,8),true,(163137/500000)⟩, ⟨areaIndex (1,2,4),true,(385881/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(320847/1000000)⟩, ⟨areaIndex (0,5,9),true,(5298/15625)⟩, ⟨areaIndex (0,4,9),true,(391239/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(344993/1000000)⟩, ⟨areaIndex (0,1,3),true,(37531/125000)⟩, ⟨areaIndex (2,3,5),true,(359989/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 40,[299, 32, 286],⟨areaIndex (2,5,9),true,(298279/1000000)⟩⟩, .regular ⟨.polynomial 41,[29, 52, 24],⟨areaIndex (3,4,7),true,(149303/500000)⟩⟩,
   .regular ⟨.polynomial 42,[30, 29, 289],⟨areaIndex (3,4,9),true,(318801/1000000)⟩⟩, .regular ⟨.polynomial 43,[294, 30, 50],⟨areaIndex (3,5,9),true,(402283/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[17, 310, 315, 25, 23],⟨areaIndex (1,4,7),true,(85521/500000)⟩⟩, .regular ⟨.polynomial 59,[7, 304, 16, 305, 42],⟨areaIndex (2,3,7),true,(197193/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 3, 19, 308, 42],⟨areaIndex (1,3,9),true,(86869/500000)⟩⟩, .regular ⟨.polynomial 7,[45, 298, 51, 18, 280],⟨areaIndex (2,3,8),true,(22661/100000)⟩⟩,
   .regular ⟨.polynomial 60,[21, 299, 52, 303, 281],⟨areaIndex (3,4,8),true,(46557/500000)⟩⟩, .regular ⟨.polynomial 56,[342, 304, 335, 22, 48],⟨areaIndex (1,4,5),true,(21461/200000)⟩⟩,
   .regular ⟨.polynomial 57,[15, 1, 23, 58, 46],⟨areaIndex (1,4,8),true,(185919/1000000)⟩⟩, .regular ⟨.polynomial 58,[55, 58, 14, 302, 42],⟨areaIndex (3,8,9),true,(135587/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(135587/1000000)⟩, ⟨areaIndex (1,4,8),true,(185919/1000000)⟩, ⟨areaIndex (1,4,5),true,(21461/200000)⟩,
   ⟨areaIndex (3,4,8),true,(46557/500000)⟩, ⟨areaIndex (2,3,8),true,(22661/100000)⟩, ⟨areaIndex (1,3,9),true,(86869/500000)⟩,
   ⟨areaIndex (2,3,7),true,(197193/1000000)⟩, ⟨areaIndex (1,4,7),true,(85521/500000)⟩, ⟨areaIndex (3,5,9),true,(402283/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(318801/1000000)⟩, ⟨areaIndex (3,4,7),true,(149303/500000)⟩, ⟨areaIndex (2,5,9),true,(298279/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 11,[23, 318, 303, 47, 28, 323, 13],⟨areaIndex (1,5,7),true,(30559/125000)⟩⟩, .regular ⟨.polynomial 44,[9, 48, 12, 324, 315, 0, 250],⟨areaIndex (1,7,9),true,(13821/125000)⟩⟩,
   .regular ⟨.polynomial 45,[26, 62, 305, 19, 58, 14, 50],⟨areaIndex (1,5,8),true,(322917/1000000)⟩⟩, .regular ⟨.polynomial 46,[326, 63, 321, 17, 59, 315, 291],⟨areaIndex (3,7,8),true,(5219/50000)⟩⟩,
   .regular ⟨.polynomial 14,[303, 25, 22, 311, 24, 307, 254],⟨areaIndex (0,4,8),true,(124893/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 317, 16, 15, 319, 50, 254],⟨areaIndex (4,7,9),true,(152413/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[29, 305, 17, 9, 320, 306, 256],⟨areaIndex (2,4,8),true,(131337/1000000)⟩⟩, .regular ⟨.polynomial 17,[314, 48, 19, 7, 30, 306, 55],⟨areaIndex (5,8,9),true,(89809/500000)⟩⟩,
   .regular ⟨.polynomial 18,[347, 3, 11],⟨areaIndex (0,3,4),true,(311007/1000000)⟩⟩, .regular ⟨.polynomial 19,[56, 16, 321],⟨areaIndex (1,2,4),true,(19393/50000)⟩⟩,
   .regular ⟨.polynomial 50,[333, 328, 6],⟨areaIndex (1,3,8),true,(14519/50000)⟩⟩, .regular ⟨.polynomial 51,[329, 9, 57],⟨areaIndex (1,8,9),true,(67683/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(67683/200000)⟩, ⟨areaIndex (1,3,8),true,(14519/50000)⟩, ⟨areaIndex (1,2,4),true,(19393/50000)⟩,
   ⟨areaIndex (0,3,4),true,(311007/1000000)⟩, ⟨areaIndex (5,8,9),true,(89809/500000)⟩, ⟨areaIndex (2,4,8),true,(131337/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(152413/1000000)⟩, ⟨areaIndex (0,4,8),true,(124893/1000000)⟩, ⟨areaIndex (3,7,8),true,(5219/50000)⟩,
   ⟨areaIndex (1,5,8),true,(322917/1000000)⟩, ⟨areaIndex (1,7,9),true,(13821/125000)⟩, ⟨areaIndex (1,5,7),true,(30559/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 21,[16, 5, 15],⟨areaIndex (2,3,4),true,(451061/1000000)⟩⟩, .regular ⟨.polynomial 22,[16, 13, 312],⟨areaIndex (3,4,9),true,(321701/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[317, 10, 40],⟨areaIndex (3,5,7),true,(328061/1000000)⟩⟩, .regular ⟨.polynomial 23,[318, 15, 7],⟨areaIndex (3,5,9),true,(81641/200000)⟩⟩,
   .regular ⟨.polynomial 24,[38],⟨areaIndex (0,3,4),false,(87469/125000)⟩⟩, .support 61 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [7, 66] ⟨areaIndex (1,2,5),true,(178637/1000000)⟩,
   .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [34, 49] ⟨areaIndex (1,2,3),true,(43099/250000)⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (2,4,5),false,(548939/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[32],⟨areaIndex (2,3,4),false,(17189/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[311, 15, 353, 59, 368, 11, 347],⟨areaIndex (1,2,7),true,(31039/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[310, 334, 29, 0, 10, 63, 321],⟨areaIndex (7,8,9),true,(67827/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[57, 50, 341, 1, 25, 35, 323],⟨areaIndex (4,5,7),true,(126531/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(126531/1000000)⟩, ⟨areaIndex (7,8,9),true,(67827/500000)⟩, ⟨areaIndex (1,2,7),true,(31039/250000)⟩,
   ⟨areaIndex (2,3,4),false,(17189/25000)⟩, ⟨areaIndex (2,4,5),false,(548939/1000000)⟩, ⟨areaIndex (1,2,3),true,(43099/250000)⟩,
   ⟨areaIndex (1,2,5),true,(178637/1000000)⟩, ⟨areaIndex (0,3,4),false,(87469/125000)⟩, ⟨areaIndex (3,5,9),true,(81641/200000)⟩,
   ⟨areaIndex (3,5,7),true,(328061/1000000)⟩, ⟨areaIndex (3,4,9),true,(321701/1000000)⟩, ⟨areaIndex (2,3,4),true,(451061/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[309, 9, 23, 347, 350, 338, 35],⟨areaIndex (2,7,9),true,(2807/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[310, 328, 22, 14, 310],⟨areaIndex (1,5,8),false,(606791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[311, 329, 23, 15, 7, 49],⟨areaIndex (2,3,8),true,(113667/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[312, 330, 24, 16, 9, 276],⟨areaIndex (2,5,8),false,(107809/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[313, 331, 25, 17, 354, 342, 39],⟨areaIndex (2,8,9),true,(383/2500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[314, 332, 26, 18, 54, 336],⟨areaIndex (3,4,8),true,(93181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,9, true⟩,[315, 333, 27, 19, 35, 14],⟨areaIndex (3,8,9),true,(136029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[62, 27, 349, 354, 376, 22, 26],⟨areaIndex (0,4,7),true,(148971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[63, 28, 350, 355, 376, 53, 61],⟨areaIndex (0,5,7),true,(77147/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[64, 29, 351, 356, 58, 34],⟨areaIndex (1,4,7),true,(1711/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[316, 332, 32, 33, 35, 334, 333],⟨areaIndex (4,7,8),true,(12763/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[14, 5, 28, 8, 324, 323],⟨areaIndex (1,2,8),false,(655091/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(655091/1000000)⟩, ⟨areaIndex (4,7,8),true,(12763/125000)⟩, ⟨areaIndex (1,4,7),true,(1711/10000)⟩,
   ⟨areaIndex (0,5,7),true,(77147/500000)⟩, ⟨areaIndex (0,4,7),true,(148971/1000000)⟩, ⟨areaIndex (3,8,9),true,(136029/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93181/1000000)⟩, ⟨areaIndex (2,8,9),true,(383/2500)⟩, ⟨areaIndex (2,5,8),false,(107809/200000)⟩,
   ⟨areaIndex (2,3,8),true,(113667/500000)⟩, ⟨areaIndex (1,5,8),false,(606791/1000000)⟩, ⟨areaIndex (2,7,9),true,(2807/25000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[15, 6, 29, 9, 26, 61],⟨areaIndex (1,4,8),true,(93303/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[286, 22, 348, 43, 384, 59, 381],⟨areaIndex (0,1,7),true,(457/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[287, 341, 66, 11, 19, 323],⟨areaIndex (1,3,8),false,(120267/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[19, 15, 350, 351, 26, 62],⟨areaIndex (2,3,7),true,(99197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[20, 16, 351, 352, 354, 26, 24],⟨areaIndex (3,7,9),true,(185147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[13, 67, 68, 352, 54, 344],⟨areaIndex (3,7,8),false,(266383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[319, 341, 11, 12, 63, 380, 61],⟨areaIndex (0,5,8),true,(159807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[320, 342, 12, 13, 66, 55, 54],⟨areaIndex (2,5,8),true,(89391/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[321, 343, 13, 14, 4, 356, 19],⟨areaIndex (2,7,8),true,(6857/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[322, 344, 14, 15, 30, 21, 343],⟨areaIndex (5,7,8),true,(131071/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[364, 11],⟨areaIndex (1,3,4),true,(350977/500000)⟩⟩, .regular ⟨.polynomial 29,[365, 1],⟨areaIndex (1,3,5),true,(730921/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(730921/1000000)⟩, ⟨areaIndex (1,3,4),true,(350977/500000)⟩, ⟨areaIndex (5,7,8),true,(131071/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(6857/62500)⟩, ⟨areaIndex (2,5,8),true,(89391/250000)⟩, ⟨areaIndex (0,5,8),true,(159807/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(266383/1000000)⟩, ⟨areaIndex (3,7,9),true,(185147/1000000)⟩, ⟨areaIndex (2,3,7),true,(99197/500000)⟩,
   ⟨areaIndex (1,3,8),false,(120267/250000)⟩, ⟨areaIndex (0,1,7),true,(457/4000)⟩, ⟨areaIndex (1,4,8),true,(93303/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 30,[3, 44],⟨areaIndex (2,3,5),true,(360471/500000)⟩⟩, .regular ⟨.polynomial 31,[11, 389, 372],⟨areaIndex (0,1,3),true,(1201/4000)⟩⟩,
   .regular ⟨.polynomial 32,[389, 7, 353],⟨areaIndex (0,3,5),true,(345807/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 383, 45],⟨areaIndex (0,4,9),true,(24649/62500)⟩⟩,
   .regular ⟨.polynomial 34,[19, 384, 350],⟨areaIndex (0,5,9),true,(170147/500000)⟩⟩, .regular ⟨.polynomial 35,[386, 385, 30],⟨areaIndex (0,8,9),true,(160827/500000)⟩⟩,
   .regular ⟨.polynomial 36,[32, 20, 366],⟨areaIndex (1,2,4),true,(12133/31250)⟩⟩, .regular ⟨.polynomial 37,[33, 373, 10],⟨areaIndex (1,2,8),true,(81717/250000)⟩⟩,
   .regular ⟨.polynomial 38,[374, 54, 33],⟨areaIndex (1,8,9),true,(169611/500000)⟩⟩, .regular ⟨.polynomial 55,[30, 50, 27],⟨areaIndex (2,3,4),true,(112963/250000)⟩⟩,
   .regular ⟨.polynomial 2,[307, 14, 361],⟨areaIndex (2,3,8),false,(114109/250000)⟩⟩, .regular ⟨.polynomial 39,[371, 370, 35],⟨areaIndex (2,4,5),true,(312531/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(312531/1000000)⟩, ⟨areaIndex (2,3,8),false,(114109/250000)⟩, ⟨areaIndex (2,3,4),true,(112963/250000)⟩,
   ⟨areaIndex (1,8,9),true,(169611/500000)⟩, ⟨areaIndex (1,2,8),true,(81717/250000)⟩, ⟨areaIndex (1,2,4),true,(12133/31250)⟩,
   ⟨areaIndex (0,8,9),true,(160827/500000)⟩, ⟨areaIndex (0,5,9),true,(170147/500000)⟩, ⟨areaIndex (0,4,9),true,(24649/62500)⟩,
   ⟨areaIndex (0,3,5),true,(345807/1000000)⟩, ⟨areaIndex (0,1,3),true,(1201/4000)⟩, ⟨areaIndex (2,3,5),true,(360471/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 40,[371, 35, 358],⟨areaIndex (2,5,9),true,(7457/25000)⟩⟩, .regular ⟨.polynomial 41,[31, 57, 26],⟨areaIndex (3,4,7),true,(59933/200000)⟩⟩,
   .regular ⟨.polynomial 43,[365, 31, 54],⟨areaIndex (3,5,9),true,(408647/1000000)⟩⟩, .regular ⟨.polynomial 5,[16, 381, 386, 26, 24],⟨areaIndex (1,4,7),true,(2684/15625)⟩⟩,
   .regular ⟨.polynomial 7,[45, 367, 53, 15, 349],⟨areaIndex (2,3,8),true,(227617/1000000)⟩⟩, .regular ⟨.polynomial 60,[18, 368, 54, 372, 350],⟨areaIndex (3,4,8),true,(93203/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[411, 373, 404, 19, 49],⟨areaIndex (1,4,5),true,(107339/1000000)⟩⟩, .regular ⟨.polynomial 57,[12, 1, 20, 60, 46],⟨areaIndex (1,4,8),true,(186717/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[391, 45, 386, 27, 26],⟨areaIndex (1,7,9),true,(55999/500000)⟩⟩, .regular ⟨.polynomial 58,[58, 61, 12, 372, 43],⟨areaIndex (3,8,9),true,(137947/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[21, 388, 373, 48, 26, 393, 11],⟨areaIndex (1,5,7),true,(49009/200000)⟩⟩, .regular ⟨.polynomial 45,[23, 64, 374, 16, 60, 11, 50],⟨areaIndex (1,5,8),true,(10129/31250)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(10129/31250)⟩, ⟨areaIndex (1,5,7),true,(49009/200000)⟩, ⟨areaIndex (3,8,9),true,(137947/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(55999/500000)⟩, ⟨areaIndex (1,4,8),true,(186717/1000000)⟩, ⟨areaIndex (1,4,5),true,(107339/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93203/1000000)⟩, ⟨areaIndex (2,3,8),true,(227617/1000000)⟩, ⟨areaIndex (1,4,7),true,(2684/15625)⟩,
   ⟨areaIndex (3,5,9),true,(408647/1000000)⟩, ⟨areaIndex (3,4,7),true,(59933/200000)⟩, ⟨areaIndex (2,5,9),true,(7457/25000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 46,[395, 65, 390, 14, 61, 384, 360],⟨areaIndex (3,7,8),true,(104709/1000000)⟩⟩, .regular ⟨.polynomial 14,[372, 22, 19, 380, 21, 376, 323],⟨areaIndex (0,4,8),true,(7841/62500)⟩⟩,
   .regular ⟨.polynomial 48,[11, 386, 13, 12, 388, 50, 323],⟨areaIndex (4,7,9),true,(9589/62500)⟩⟩, .regular ⟨.polynomial 16,[26, 374, 14, 9, 389, 375, 325],⟨areaIndex (2,4,8),true,(26297/200000)⟩⟩,
   .regular ⟨.polynomial 17,[383, 47, 16, 6, 27, 375, 55],⟨areaIndex (5,8,9),true,(180941/1000000)⟩⟩, .regular ⟨.polynomial 18,[416, 3, 11],⟨areaIndex (0,3,4),true,(311659/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[56, 14, 390],⟨areaIndex (1,2,4),true,(97233/250000)⟩⟩, .regular ⟨.polynomial 50,[402, 397, 6],⟨areaIndex (1,3,8),true,(290709/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[398, 11, 57],⟨areaIndex (1,8,9),true,(85163/250000)⟩⟩, .regular ⟨.polynomial 21,[16, 5, 15],⟨areaIndex (2,3,4),true,(90461/200000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 12, 381],⟨areaIndex (3,4,9),true,(6483/20000)⟩⟩, .regular ⟨.polynomial 52,[386, 10, 37],⟨areaIndex (3,5,7),true,(16439/50000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(16439/50000)⟩, ⟨areaIndex (3,4,9),true,(6483/20000)⟩, ⟨areaIndex (2,3,4),true,(90461/200000)⟩,
   ⟨areaIndex (1,8,9),true,(85163/250000)⟩, ⟨areaIndex (1,3,8),true,(290709/1000000)⟩, ⟨areaIndex (1,2,4),true,(97233/250000)⟩,
   ⟨areaIndex (0,3,4),true,(311659/1000000)⟩, ⟨areaIndex (5,8,9),true,(180941/1000000)⟩, ⟨areaIndex (2,4,8),true,(26297/200000)⟩,
   ⟨areaIndex (4,7,9),true,(9589/62500)⟩, ⟨areaIndex (0,4,8),true,(7841/62500)⟩, ⟨areaIndex (3,7,8),true,(104709/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 23,[387, 14, 7],⟨areaIndex (3,5,9),true,(25743/62500)⟩⟩, .regular ⟨.polynomial 24,[35],⟨areaIndex (0,3,4),false,(2799/4000)⟩⟩,
   .support 61 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [7, 66] ⟨areaIndex (1,2,5),true,(22529/125000)⟩, .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [31, 48] ⟨areaIndex (1,2,3),true,(173157/1000000)⟩,
   .regular ⟨.polynomial 27,[6],⟨areaIndex (2,4,5),false,(109539/200000)⟩⟩, .regular ⟨.polynomial 27,[29],⟨areaIndex (2,3,4),false,(687469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[380, 15, 422, 58, 437, 11, 416],⟨areaIndex (1,2,7),true,(124269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[379, 403, 27, 0, 10, 62, 390],⟨areaIndex (7,8,9),true,(34003/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[56, 47, 410, 1, 25, 32, 392],⟨areaIndex (4,5,7),true,(126567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[378, 396, 21, 13, 378],⟨areaIndex (1,5,8),false,(303231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[379, 397, 22, 14, 6, 45],⟨areaIndex (2,3,8),true,(28491/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[380, 398, 23, 15, 8, 344],⟨areaIndex (2,5,8),false,(269297/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(269297/500000)⟩, ⟨areaIndex (2,3,8),true,(28491/125000)⟩, ⟨areaIndex (1,5,8),false,(303231/500000)⟩,
   ⟨areaIndex (4,5,7),true,(126567/1000000)⟩, ⟨areaIndex (7,8,9),true,(34003/250000)⟩, ⟨areaIndex (1,2,7),true,(124269/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(687469/1000000)⟩, ⟨areaIndex (2,4,5),false,(109539/200000)⟩, ⟨areaIndex (1,2,3),true,(173157/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(22529/125000)⟩, ⟨areaIndex (0,3,4),false,(2799/4000)⟩, ⟨areaIndex (3,5,9),true,(25743/62500)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[381, 399, 24, 16, 422, 410, 35],⟨areaIndex (2,8,9),true,(153269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[382, 400, 25, 17, 50, 404],⟨areaIndex (3,4,8),true,(46617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[59, 25, 416, 421, 443, 20, 24],⟨areaIndex (0,4,7),true,(37333/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[60, 26, 417, 422, 443, 48, 56],⟨areaIndex (0,5,7),true,(154787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[61, 27, 418, 423, 53, 32],⟨areaIndex (1,4,7),true,(171797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[383, 399, 32, 30, 33, 401, 400],⟨areaIndex (4,7,8),true,(51091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[12, 4, 26, 7, 391, 390],⟨areaIndex (1,2,8),false,(654997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[13, 5, 27, 8, 24, 56],⟨areaIndex (1,4,8),true,(93501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[353, 407, 60, 9, 16, 389],⟨areaIndex (1,3,8),false,(60067/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[16, 12, 416, 417, 23, 56],⟨areaIndex (2,3,7),true,(9961/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 13, 417, 418, 420, 23, 21],⟨areaIndex (3,7,9),true,(186397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[11, 61, 62, 418, 48, 410],⟨areaIndex (3,7,8),false,(132851/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(132851/500000)⟩, ⟨areaIndex (3,7,9),true,(186397/1000000)⟩, ⟨areaIndex (2,3,7),true,(9961/50000)⟩,
   ⟨areaIndex (1,3,8),false,(60067/125000)⟩, ⟨areaIndex (1,4,8),true,(93501/500000)⟩, ⟨areaIndex (1,2,8),false,(654997/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(51091/500000)⟩, ⟨areaIndex (1,4,7),true,(171797/1000000)⟩, ⟨areaIndex (0,5,7),true,(154787/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(37333/250000)⟩, ⟨areaIndex (3,4,8),true,(46617/500000)⟩, ⟨areaIndex (2,8,9),true,(153269/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[385, 407, 38, 10, 57, 446, 55],⟨areaIndex (0,5,8),true,(160099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[386, 408, 39, 11, 60, 49, 48],⟨areaIndex (2,5,8),true,(357751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[387, 409, 40, 12, 4, 422, 85],⟨areaIndex (2,7,8),true,(1716/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[388, 410, 41, 13, 27, 18, 409],⟨areaIndex (5,7,8),true,(32817/250000)⟩⟩,
   .regular ⟨.polynomial 28,[430, 10],⟨areaIndex (1,3,4),true,(43877/62500)⟩⟩, .regular ⟨.polynomial 29,[431, 1],⟨areaIndex (1,3,5),true,(365559/500000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 41],⟨areaIndex (2,3,5),true,(721383/1000000)⟩⟩, .regular ⟨.polynomial 32,[454, 6, 418],⟨areaIndex (0,3,5),true,(346099/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[17, 448, 41],⟨areaIndex (0,4,9),true,(98939/250000)⟩⟩, .regular ⟨.polynomial 34,[17, 449, 415],⟨areaIndex (0,5,9),true,(340787/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[451, 450, 26],⟨areaIndex (0,8,9),true,(80503/250000)⟩⟩, .regular ⟨.polynomial 36,[28, 18, 431],⟨areaIndex (1,2,4),true,(194533/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(194533/500000)⟩, ⟨areaIndex (0,8,9),true,(80503/250000)⟩, ⟨areaIndex (0,5,9),true,(340787/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(98939/250000)⟩, ⟨areaIndex (0,3,5),true,(346099/1000000)⟩, ⟨areaIndex (2,3,5),true,(721383/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(365559/500000)⟩, ⟨areaIndex (1,3,4),true,(43877/62500)⟩, ⟨areaIndex (5,7,8),true,(32817/250000)⟩,
   ⟨areaIndex (2,7,8),true,(1716/15625)⟩, ⟨areaIndex (2,5,8),true,(357751/1000000)⟩, ⟨areaIndex (0,5,8),true,(160099/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 37,[29, 438, 9],⟨areaIndex (1,2,8),true,(327093/1000000)⟩⟩, .regular ⟨.polynomial 38,[439, 52, 29],⟨areaIndex (1,8,9),true,(34101/100000)⟩⟩,
   .regular ⟨.polynomial 55,[27, 46, 24],⟨areaIndex (2,3,4),true,(452647/1000000)⟩⟩, .regular ⟨.polynomial 2,[372, 13, 426],⟨areaIndex (2,3,8),false,(456249/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[436, 435, 31],⟨areaIndex (2,4,5),true,(312567/1000000)⟩⟩, .regular ⟨.polynomial 41,[27, 52, 23],⟨areaIndex (3,4,7),true,(2401/8000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 444, 449, 22, 21],⟨areaIndex (1,4,7),true,(86029/500000)⟩⟩, .regular ⟨.polynomial 7,[39, 430, 47, 12, 412],⟨areaIndex (2,3,8),true,(228057/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[15, 431, 48, 435, 413],⟨areaIndex (3,4,8),true,(93241/1000000)⟩⟩, .regular ⟨.polynomial 56,[474, 436, 467, 16, 43],⟨areaIndex (1,4,5),true,(2147/20000)⟩⟩,
   .regular ⟨.polynomial 57,[10, 1, 17, 54, 40],⟨areaIndex (1,4,8),true,(187039/1000000)⟩⟩, .regular ⟨.polynomial 62,[454, 39, 449, 24, 23],⟨areaIndex (1,7,9),true,(7053/62500)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(7053/62500)⟩, ⟨areaIndex (1,4,8),true,(187039/1000000)⟩, ⟨areaIndex (1,4,5),true,(2147/20000)⟩,
   ⟨areaIndex (3,4,8),true,(93241/1000000)⟩, ⟨areaIndex (2,3,8),true,(228057/1000000)⟩, ⟨areaIndex (1,4,7),true,(86029/500000)⟩,
   ⟨areaIndex (3,4,7),true,(2401/8000)⟩, ⟨areaIndex (2,4,5),true,(312567/1000000)⟩, ⟨areaIndex (2,3,8),false,(456249/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(452647/1000000)⟩, ⟨areaIndex (1,8,9),true,(34101/100000)⟩, ⟨areaIndex (1,2,8),true,(327093/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 58,[52, 55, 10, 435, 38],⟨areaIndex (3,8,9),true,(139027/1000000)⟩⟩, .regular ⟨.polynomial 11,[18, 451, 436, 42, 23, 456, 9],⟨areaIndex (1,5,7),true,(15331/62500)⟩⟩,
   .regular ⟨.polynomial 45,[20, 58, 437, 14, 54, 9, 44],⟨areaIndex (1,5,8),true,(2029/6250)⟩⟩, .regular ⟨.polynomial 46,[458, 59, 453, 12, 55, 447, 423],⟨areaIndex (3,7,8),true,(104861/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[435, 20, 17, 443, 19, 439, 386],⟨areaIndex (0,4,8),true,(25139/200000)⟩⟩, .regular ⟨.polynomial 48,[52, 449, 76, 11, 451, 44, 386],⟨areaIndex (4,7,9),true,(153911/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[23, 437, 77, 9, 452, 438, 388],⟨areaIndex (2,4,8),true,(4111/31250)⟩⟩, .regular ⟨.polynomial 17,[446, 42, 14, 6, 24, 438, 49],⟨areaIndex (5,8,9),true,(45383/250000)⟩⟩,
   .regular ⟨.polynomial 18,[479, 3, 11],⟨areaIndex (0,3,4),true,(4874/15625)⟩⟩, .regular ⟨.polynomial 19,[50, 14, 453],⟨areaIndex (1,2,4),true,(389327/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[465, 460, 6],⟨areaIndex (1,3,8),true,(290861/1000000)⟩⟩, .regular ⟨.polynomial 51,[461, 11, 51],⟨areaIndex (1,8,9),true,(17093/50000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(17093/50000)⟩, ⟨areaIndex (1,3,8),true,(290861/1000000)⟩, ⟨areaIndex (1,2,4),true,(389327/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(4874/15625)⟩, ⟨areaIndex (5,8,9),true,(45383/250000)⟩, ⟨areaIndex (2,4,8),true,(4111/31250)⟩,
   ⟨areaIndex (4,7,9),true,(153911/1000000)⟩, ⟨areaIndex (0,4,8),true,(25139/200000)⟩, ⟨areaIndex (3,7,8),true,(104861/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(2029/6250)⟩, ⟨areaIndex (1,5,7),true,(15331/62500)⟩, ⟨areaIndex (3,8,9),true,(139027/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 21,[16, 5, 15],⟨areaIndex (2,3,4),true,(9057/20000)⟩⟩, .regular ⟨.polynomial 22,[16, 12, 444],⟨areaIndex (3,4,9),true,(81317/250000)⟩⟩,
   .regular ⟨.polynomial 52,[449, 10, 34],⟨areaIndex (3,5,7),true,(329129/1000000)⟩⟩, .regular ⟨.polynomial 23,[450, 14, 7],⟨areaIndex (3,5,9),true,(413559/1000000)⟩⟩,
   .support 61 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [6, 59] ⟨areaIndex (1,2,5),true,(22611/125000)⟩, .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [28, 44] ⟨areaIndex (1,2,3),true,(86723/500000)⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,5),false,(10943/20000)⟩⟩, .regular ⟨.polynomial 27,[26],⟨areaIndex (2,3,4),false,(687433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[442, 14, 484, 53, 499, 10, 478],⟨areaIndex (1,2,7),true,(124311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[441, 465, 26, 0, 9, 56, 452],⟨areaIndex (7,8,9),true,(68097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[51, 43, 472, 1, 24, 29, 454],⟨areaIndex (4,5,7),true,(126581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[440, 458, 20, 12, 440],⟨areaIndex (1,5,8),false,(60631/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(60631/100000)⟩, ⟨areaIndex (4,5,7),true,(126581/1000000)⟩, ⟨areaIndex (7,8,9),true,(68097/500000)⟩,
   ⟨areaIndex (1,2,7),true,(124311/1000000)⟩, ⟨areaIndex (2,3,4),false,(687433/1000000)⟩, ⟨areaIndex (2,4,5),false,(10943/20000)⟩,
   ⟨areaIndex (1,2,3),true,(86723/500000)⟩, ⟨areaIndex (1,2,5),true,(22611/125000)⟩, ⟨areaIndex (3,5,9),true,(413559/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(329129/1000000)⟩, ⟨areaIndex (3,4,9),true,(81317/250000)⟩, ⟨areaIndex (2,3,4),true,(9057/20000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[441, 459, 21, 13, 6, 41],⟨areaIndex (2,3,8),true,(45639/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[442, 460, 22, 14, 8, 406],⟨areaIndex (2,5,8),false,(538393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[443, 461, 23, 15, 484, 472, 97],⟨areaIndex (2,8,9),true,(1533/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[444, 462, 24, 16, 46, 466],⟨areaIndex (3,4,8),true,(18651/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[55, 24, 478, 483, 505, 19, 23],⟨areaIndex (0,4,7),true,(3737/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[56, 25, 479, 484, 505, 45, 52],⟨areaIndex (0,5,7),true,(154969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[57, 26, 480, 485, 49, 31],⟨areaIndex (1,4,7),true,(34413/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[445, 461, 31, 29, 32, 463, 462],⟨areaIndex (4,7,8),true,(102213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[12, 4, 25, 7, 453, 452],⟨areaIndex (1,2,8),false,(654959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[13, 5, 26, 8, 23, 52],⟨areaIndex (1,4,8),true,(4679/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[415, 469, 56, 9, 16, 451],⟨areaIndex (1,3,8),false,(240151/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[16, 12, 478, 479, 22, 52],⟨areaIndex (2,3,7),true,(99793/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(99793/500000)⟩, ⟨areaIndex (1,3,8),false,(240151/500000)⟩, ⟨areaIndex (1,4,8),true,(4679/25000)⟩,
   ⟨areaIndex (1,2,8),false,(654959/1000000)⟩, ⟨areaIndex (4,7,8),true,(102213/1000000)⟩, ⟨areaIndex (1,4,7),true,(34413/200000)⟩,
   ⟨areaIndex (0,5,7),true,(154969/1000000)⟩, ⟨areaIndex (0,4,7),true,(3737/25000)⟩, ⟨areaIndex (3,4,8),true,(18651/200000)⟩,
   ⟨areaIndex (2,8,9),true,(1533/10000)⟩, ⟨areaIndex (2,5,8),false,(538393/1000000)⟩, ⟨areaIndex (2,3,8),true,(45639/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 13, 479, 480, 482, 22, 20],⟨areaIndex (3,7,9),true,(46741/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[11, 57, 58, 480, 45, 472],⟨areaIndex (3,7,8),false,(1327/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[447, 469, 37, 10, 54, 508, 52],⟨areaIndex (0,5,8),true,(40053/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[448, 470, 38, 11, 56, 46, 110],⟨areaIndex (2,5,8),true,(4473/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[449, 471, 39, 12, 4, 484, 147],⟨areaIndex (2,7,8),true,(109873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[450, 472, 40, 13, 26, 18, 471],⟨areaIndex (5,7,8),true,(131369/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[492, 10],⟨areaIndex (1,3,4),true,(702063/1000000)⟩⟩, .regular ⟨.polynomial 29,[493, 1],⟨areaIndex (1,3,5),true,(731219/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 40],⟨areaIndex (2,3,5),true,(45099/62500)⟩⟩, .regular ⟨.polynomial 32,[516, 6, 480],⟨areaIndex (0,3,5),true,(86553/250000)⟩⟩,
   .regular ⟨.polynomial 54,[17, 510, 40],⟨areaIndex (0,4,9),true,(396391/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 511, 477],⟨areaIndex (0,5,9),true,(340969/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(340969/1000000)⟩, ⟨areaIndex (0,4,9),true,(396391/1000000)⟩, ⟨areaIndex (0,3,5),true,(86553/250000)⟩,
   ⟨areaIndex (2,3,5),true,(45099/62500)⟩, ⟨areaIndex (1,3,5),true,(731219/1000000)⟩, ⟨areaIndex (1,3,4),true,(702063/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(131369/1000000)⟩, ⟨areaIndex (2,7,8),true,(109873/1000000)⟩, ⟨areaIndex (2,5,8),true,(4473/12500)⟩,
   ⟨areaIndex (0,5,8),true,(40053/250000)⟩, ⟨areaIndex (3,7,8),false,(1327/5000)⟩, ⟨areaIndex (3,7,9),true,(46741/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 35,[513, 512, 26],⟨areaIndex (0,8,9),true,(161097/500000)⟩⟩, .regular ⟨.polynomial 36,[28, 18, 493],⟨areaIndex (1,2,4),true,(6084/15625)⟩⟩,
   .regular ⟨.polynomial 37,[29, 500, 9],⟨areaIndex (1,2,8),true,(20449/62500)⟩⟩, .regular ⟨.polynomial 38,[501, 51, 29],⟨areaIndex (1,8,9),true,(171021/500000)⟩⟩,
   .regular ⟨.polynomial 55,[27, 45, 24],⟨areaIndex (2,3,4),true,(226501/500000)⟩⟩, .regular ⟨.polynomial 2,[434, 13, 488],⟨areaIndex (2,3,8),false,(2851/6250)⟩⟩,
   .regular ⟨.polynomial 39,[498, 497, 31],⟨areaIndex (2,4,5),true,(312581/1000000)⟩⟩, .regular ⟨.polynomial 41,[27, 51, 23],⟨areaIndex (3,4,7),true,(300329/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 506, 511, 22, 21],⟨areaIndex (1,4,7),true,(86089/500000)⟩⟩, .regular ⟨.polynomial 7,[39, 492, 46, 12, 474],⟨areaIndex (2,3,8),true,(114127/500000)⟩⟩,
   .regular ⟨.polynomial 60,[15, 493, 47, 497, 475],⟨areaIndex (3,4,8),true,(46629/500000)⟩⟩, .regular ⟨.polynomial 56,[536, 498, 529, 16, 105],⟨areaIndex (1,4,5),true,(53677/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(53677/500000)⟩, ⟨areaIndex (3,4,8),true,(46629/500000)⟩, ⟨areaIndex (2,3,8),true,(114127/500000)⟩,
   ⟨areaIndex (1,4,7),true,(86089/500000)⟩, ⟨areaIndex (3,4,7),true,(300329/1000000)⟩, ⟨areaIndex (2,4,5),true,(312581/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(2851/6250)⟩, ⟨areaIndex (2,3,4),true,(226501/500000)⟩, ⟨areaIndex (1,8,9),true,(171021/500000)⟩,
   ⟨areaIndex (1,2,8),true,(20449/62500)⟩, ⟨areaIndex (1,2,4),true,(6084/15625)⟩, ⟨areaIndex (0,8,9),true,(161097/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 57,[10, 1, 17, 53, 40],⟨areaIndex (1,4,8),true,(93587/500000)⟩⟩, .regular ⟨.polynomial 62,[516, 39, 511, 24, 23],⟨areaIndex (1,7,9),true,(113239/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[51, 54, 10, 497, 38],⟨areaIndex (3,8,9),true,(139549/1000000)⟩⟩, .regular ⟨.polynomial 11,[18, 513, 498, 42, 23, 518, 9],⟨areaIndex (1,5,7),true,(61353/250000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 57, 499, 14, 53, 9, 44],⟨areaIndex (1,5,8),true,(5076/15625)⟩⟩, .regular ⟨.polynomial 46,[520, 58, 515, 12, 54, 509, 485],⟨areaIndex (3,7,8),true,(10493/100000)⟩⟩,
   .regular ⟨.polynomial 14,[497, 20, 17, 505, 19, 501, 448],⟨areaIndex (0,4,8),true,(25161/200000)⟩⟩, .regular ⟨.polynomial 48,[51, 511, 138, 11, 513, 44, 448],⟨areaIndex (4,7,9),true,(154151/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[23, 499, 139, 9, 514, 500, 450],⟨areaIndex (2,4,8),true,(65791/500000)⟩⟩, .regular ⟨.polynomial 17,[508, 42, 14, 6, 24, 500, 49],⟨areaIndex (5,8,9),true,(181813/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[541, 3, 11],⟨areaIndex (0,3,4),true,(312063/1000000)⟩⟩, .regular ⟨.polynomial 19,[50, 14, 515],⟨areaIndex (1,2,4),true,(389489/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(389489/1000000)⟩, ⟨areaIndex (0,3,4),true,(312063/1000000)⟩, ⟨areaIndex (5,8,9),true,(181813/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(65791/500000)⟩, ⟨areaIndex (4,7,9),true,(154151/1000000)⟩, ⟨areaIndex (0,4,8),true,(25161/200000)⟩,
   ⟨areaIndex (3,7,8),true,(10493/100000)⟩, ⟨areaIndex (1,5,8),true,(5076/15625)⟩, ⟨areaIndex (1,5,7),true,(61353/250000)⟩,
   ⟨areaIndex (3,8,9),true,(139549/1000000)⟩, ⟨areaIndex (1,7,9),true,(113239/1000000)⟩, ⟨areaIndex (1,4,8),true,(93587/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 50,[527, 522, 6],⟨areaIndex (1,3,8),true,(29093/100000)⟩⟩, .regular ⟨.polynomial 51,[523, 11, 51],⟨areaIndex (1,8,9),true,(342433/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 5, 15],⟨areaIndex (2,3,4),true,(226547/500000)⟩⟩, .regular ⟨.polynomial 22,[16, 12, 506],⟨areaIndex (3,4,9),true,(325807/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[511, 10, 34],⟨areaIndex (3,5,7),true,(329299/1000000)⟩⟩, .regular ⟨.polynomial 23,[512, 14, 7],⟨areaIndex (3,5,9),true,(207181/500000)⟩⟩,
   .support 61 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [6, 59] ⟨areaIndex (1,2,5),true,(181171/1000000)⟩, .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [28, 44] ⟨areaIndex (1,2,3),true,(173569/1000000)⟩,
   .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,5),false,(273453/500000)⟩⟩, .regular ⟨.polynomial 27,[26],⟨areaIndex (2,3,4),false,(687419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[504, 14, 546, 53, 561, 10, 540],⟨areaIndex (1,2,7),true,(15541/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[503, 527, 26, 0, 9, 56, 514],⟨areaIndex (7,8,9),true,(136279/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(136279/1000000)⟩, ⟨areaIndex (1,2,7),true,(15541/125000)⟩, ⟨areaIndex (2,3,4),false,(687419/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(273453/500000)⟩, ⟨areaIndex (1,2,3),true,(173569/1000000)⟩, ⟨areaIndex (1,2,5),true,(181171/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(207181/500000)⟩, ⟨areaIndex (3,5,7),true,(329299/1000000)⟩, ⟨areaIndex (3,4,9),true,(325807/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(226547/500000)⟩, ⟨areaIndex (1,8,9),true,(342433/1000000)⟩, ⟨areaIndex (1,3,8),true,(29093/100000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[51, 43, 534, 1, 24, 29, 516],⟨areaIndex (4,5,7),true,(126587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[502, 520, 20, 12, 502],⟨areaIndex (1,5,8),false,(606241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[503, 521, 21, 13, 6, 41],⟨areaIndex (2,3,8),true,(57079/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[504, 522, 22, 14, 8, 468],⟨areaIndex (2,5,8),false,(538303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[505, 523, 23, 15, 546, 534, 159],⟨areaIndex (2,8,9),true,(76657/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[506, 524, 24, 16, 46, 528],⟨areaIndex (3,4,8),true,(18653/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[55, 24, 540, 545, 567, 19, 23],⟨areaIndex (0,4,7),true,(149547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[56, 25, 541, 546, 567, 45, 52],⟨areaIndex (0,5,7),true,(155043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[57, 26, 542, 547, 49, 31],⟨areaIndex (1,4,7),true,(172181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[507, 523, 31, 29, 32, 525, 524],⟨areaIndex (4,7,8),true,(102227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[12, 4, 25, 7, 515, 514],⟨areaIndex (1,2,8),false,(327471/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[13, 5, 26, 8, 23, 52],⟨areaIndex (1,4,8),true,(46807/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(46807/250000)⟩, ⟨areaIndex (1,2,8),false,(327471/500000)⟩, ⟨areaIndex (4,7,8),true,(102227/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(172181/1000000)⟩, ⟨areaIndex (0,5,7),true,(155043/1000000)⟩, ⟨areaIndex (0,4,7),true,(149547/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(18653/200000)⟩, ⟨areaIndex (2,8,9),true,(76657/500000)⟩, ⟨areaIndex (2,5,8),false,(538303/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(57079/250000)⟩, ⟨areaIndex (1,5,8),false,(606241/1000000)⟩, ⟨areaIndex (4,5,7),true,(126587/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[477, 531, 56, 9, 16, 513],⟨areaIndex (1,3,8),false,(480193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[16, 12, 540, 541, 22, 52],⟨areaIndex (2,3,7),true,(199751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 13, 541, 542, 544, 22, 20],⟨areaIndex (3,7,9),true,(37447/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[11, 57, 58, 542, 45, 534],⟨areaIndex (3,7,8),false,(265263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[509, 531, 37, 10, 54, 570, 52],⟨areaIndex (0,5,8),true,(32051/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[510, 532, 38, 11, 56, 46, 172],⟨areaIndex (2,5,8),true,(8947/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[511, 533, 39, 12, 4, 546, 209],⟨areaIndex (2,7,8),true,(13737/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[512, 534, 40, 13, 26, 18, 533],⟨areaIndex (5,7,8),true,(131419/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[554, 10],⟨areaIndex (1,3,4),true,(702077/1000000)⟩⟩, .regular ⟨.polynomial 29,[555, 1],⟨areaIndex (1,3,5),true,(731269/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 40],⟨areaIndex (2,3,5),true,(180419/250000)⟩⟩, .regular ⟨.polynomial 32,[578, 6, 542],⟨areaIndex (0,3,5),true,(69251/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(69251/200000)⟩, ⟨areaIndex (2,3,5),true,(180419/250000)⟩, ⟨areaIndex (1,3,5),true,(731269/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(702077/1000000)⟩, ⟨areaIndex (5,7,8),true,(131419/1000000)⟩, ⟨areaIndex (2,7,8),true,(13737/125000)⟩,
   ⟨areaIndex (2,5,8),true,(8947/25000)⟩, ⟨areaIndex (0,5,8),true,(32051/200000)⟩, ⟨areaIndex (3,7,8),false,(265263/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(37447/200000)⟩, ⟨areaIndex (2,3,7),true,(199751/1000000)⟩, ⟨areaIndex (1,3,8),false,(480193/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 54,[17, 572, 40],⟨areaIndex (0,4,9),true,(198349/500000)⟩⟩, .regular ⟨.polynomial 34,[17, 573, 539],⟨areaIndex (0,5,9),true,(341043/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[575, 574, 26],⟨areaIndex (0,8,9),true,(322279/1000000)⟩⟩, .regular ⟨.polynomial 36,[28, 18, 555],⟨areaIndex (1,2,4),true,(389509/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[29, 562, 9],⟨areaIndex (1,2,8),true,(40903/125000)⟩⟩, .regular ⟨.polynomial 38,[563, 51, 29],⟨areaIndex (1,8,9),true,(171259/500000)⟩⟩,
   .regular ⟨.polynomial 55,[27, 45, 24],⟨areaIndex (2,3,4),true,(453163/1000000)⟩⟩, .regular ⟨.polynomial 2,[496, 13, 550],⟨areaIndex (2,3,8),false,(11403/25000)⟩⟩,
   .regular ⟨.polynomial 39,[560, 559, 31],⟨areaIndex (2,4,5),true,(312587/1000000)⟩⟩, .regular ⟨.polynomial 41,[27, 51, 23],⟨areaIndex (3,4,7),true,(150211/500000)⟩⟩,
   .regular ⟨.polynomial 5,[13, 568, 573, 22, 21],⟨areaIndex (1,4,7),true,(172233/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 554, 46, 12, 536],⟨areaIndex (2,3,8),true,(228343/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(228343/1000000)⟩, ⟨areaIndex (1,4,7),true,(172233/1000000)⟩, ⟨areaIndex (3,4,7),true,(150211/500000)⟩,
   ⟨areaIndex (2,4,5),true,(312587/1000000)⟩, ⟨areaIndex (2,3,8),false,(11403/25000)⟩, ⟨areaIndex (2,3,4),true,(453163/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(171259/500000)⟩, ⟨areaIndex (1,2,8),true,(40903/125000)⟩, ⟨areaIndex (1,2,4),true,(389509/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(322279/1000000)⟩, ⟨areaIndex (0,5,9),true,(341043/1000000)⟩, ⟨areaIndex (0,4,9),true,(198349/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 60,[15, 555, 47, 559, 537],⟨areaIndex (3,4,8),true,(46633/500000)⟩⟩, .regular ⟨.polynomial 56,[598, 560, 591, 16, 167],⟨areaIndex (1,4,5),true,(26839/250000)⟩⟩,
   .regular ⟨.polynomial 57,[10, 1, 17, 53, 40],⟨areaIndex (1,4,8),true,(93617/500000)⟩⟩, .regular ⟨.polynomial 62,[578, 39, 573, 24, 23],⟨areaIndex (1,7,9),true,(56711/500000)⟩⟩,
   .regular ⟨.polynomial 58,[51, 54, 10, 559, 38],⟨areaIndex (3,8,9),true,(69897/500000)⟩⟩, .regular ⟨.polynomial 11,[18, 575, 560, 42, 23, 580, 9],⟨areaIndex (1,5,7),true,(30683/125000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 57, 561, 14, 53, 9, 44],⟨areaIndex (1,5,8),true,(81241/250000)⟩⟩, .regular ⟨.polynomial 46,[582, 58, 577, 12, 54, 571, 547],⟨areaIndex (3,7,8),true,(104961/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[559, 20, 17, 567, 19, 563, 510],⟨areaIndex (0,4,8),true,(3933/31250)⟩⟩, .regular ⟨.polynomial 48,[51, 573, 200, 11, 575, 44, 510],⟨areaIndex (4,7,9),true,(19283/125000)⟩⟩,
   .regular ⟨.polynomial 16,[23, 561, 201, 9, 576, 562, 512],⟨areaIndex (2,4,8),true,(32899/250000)⟩⟩, .regular ⟨.polynomial 17,[570, 42, 14, 6, 24, 562, 49],⟨areaIndex (5,8,9),true,(22743/125000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(22743/125000)⟩, ⟨areaIndex (2,4,8),true,(32899/250000)⟩, ⟨areaIndex (4,7,9),true,(19283/125000)⟩,
   ⟨areaIndex (0,4,8),true,(3933/31250)⟩, ⟨areaIndex (3,7,8),true,(104961/1000000)⟩, ⟨areaIndex (1,5,8),true,(81241/250000)⟩,
   ⟨areaIndex (1,5,7),true,(30683/125000)⟩, ⟨areaIndex (3,8,9),true,(69897/500000)⟩, ⟨areaIndex (1,7,9),true,(56711/500000)⟩,
   ⟨areaIndex (1,4,8),true,(93617/500000)⟩, ⟨areaIndex (1,4,5),true,(26839/250000)⟩, ⟨areaIndex (3,4,8),true,(46633/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 18,[603, 3, 11],⟨areaIndex (0,3,4),true,(156061/500000)⟩⟩, .regular ⟨.polynomial 19,[50, 14, 577],⟨areaIndex (1,2,4),true,(389561/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[589, 584, 6],⟨areaIndex (1,3,8),true,(290961/1000000)⟩⟩, .regular ⟨.polynomial 51,[585, 11, 51],⟨areaIndex (1,8,9),true,(342701/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 5, 15],⟨areaIndex (2,3,4),true,(90641/200000)⟩⟩, .regular ⟨.polynomial 22,[16, 12, 568],⟨areaIndex (3,4,9),true,(16303/50000)⟩⟩,
   .regular ⟨.polynomial 52,[573, 10, 34],⟨areaIndex (3,5,7),true,(16469/50000)⟩⟩, .regular ⟨.polynomial 23,[574, 14, 7],⟨areaIndex (3,5,9),true,(207369/500000)⟩⟩,
   .regular ⟨.polynomial 63,[35],⟨areaIndex (0,1,4),false,(297923/1000000)⟩⟩, .support 61 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [7, 60] ⟨areaIndex (1,2,5),true,(181297/1000000)⟩,
   .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [29, 45] ⟨areaIndex (1,2,3),true,(86813/500000)⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (2,4,5),false,(109359/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(109359/200000)⟩, ⟨areaIndex (1,2,3),true,(86813/500000)⟩, ⟨areaIndex (1,2,5),true,(181297/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(297923/1000000)⟩, ⟨areaIndex (3,5,9),true,(207369/500000)⟩, ⟨areaIndex (3,5,7),true,(16469/50000)⟩,
   ⟨areaIndex (3,4,9),true,(16303/50000)⟩, ⟨areaIndex (2,3,4),true,(90641/200000)⟩, ⟨areaIndex (1,8,9),true,(342701/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(290961/1000000)⟩, ⟨areaIndex (1,2,4),true,(389561/1000000)⟩, ⟨areaIndex (0,3,4),true,(156061/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 27,[27],⟨areaIndex (2,3,4),false,(687413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[567, 15, 609, 54, 624, 11, 603],⟨areaIndex (1,2,7),true,(7771/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[566, 590, 27, 0, 10, 57, 577],⟨areaIndex (7,8,9),true,(68159/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[52, 44, 597, 1, 25, 30, 579],⟨areaIndex (4,5,7),true,(126589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[565, 583, 21, 13, 565],⟨areaIndex (1,5,8),false,(60621/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[566, 584, 22, 14, 6, 42],⟨areaIndex (2,3,8),true,(228371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[567, 585, 23, 15, 8, 531],⟨areaIndex (2,5,8),false,(538263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[568, 586, 24, 16, 46, 590],⟨areaIndex (3,4,8),true,(93269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[55, 24, 602, 607, 629, 19, 23],⟨areaIndex (0,4,7),true,(74789/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,1,4, true⟩,[56, 25, 603, 608, 48, 30],⟨areaIndex (1,4,7),true,(86117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[568, 584, 30, 28, 31, 586, 585],⟨areaIndex (4,7,8),true,(102233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[10, 3, 24, 5, 576, 575],⟨areaIndex (1,2,8),false,(130987/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(130987/200000)⟩, ⟨areaIndex (4,7,8),true,(102233/1000000)⟩, ⟨areaIndex (1,4,7),true,(86117/500000)⟩,
   ⟨areaIndex (0,4,7),true,(74789/500000)⟩, ⟨areaIndex (3,4,8),true,(93269/1000000)⟩, ⟨areaIndex (2,5,8),false,(538263/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(228371/1000000)⟩, ⟨areaIndex (1,5,8),false,(60621/100000)⟩, ⟨areaIndex (4,5,7),true,(126589/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(68159/500000)⟩, ⟨areaIndex (1,2,7),true,(7771/62500)⟩, ⟨areaIndex (2,3,4),false,(687413/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[11, 4, 25, 6, 22, 51],⟨areaIndex (1,4,8),true,(187259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[538, 592, 55, 7, 14, 574],⟨areaIndex (1,3,8),false,(480143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[14, 10, 601, 602, 21, 51],⟨areaIndex (2,3,7),true,(99913/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 11, 602, 603, 605, 21, 19],⟨areaIndex (3,7,9),true,(187361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[9, 56, 57, 603, 44, 595],⟨areaIndex (3,7,8),false,(663/2500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[570, 592, 36, 9, 53, 631, 51],⟨areaIndex (0,5,8),true,(10017/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[571, 593, 37, 10, 55, 45, 233],⟨areaIndex (2,5,8),true,(357899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[572, 594, 38, 11, 4, 607, 270],⟨areaIndex (2,7,8),true,(54953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[573, 595, 39, 12, 25, 16, 594],⟨areaIndex (5,7,8),true,(65721/500000)⟩⟩, .regular ⟨.polynomial 28,[615, 10],⟨areaIndex (1,3,4),true,(702083/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[616, 1],⟨areaIndex (1,3,5),true,(182823/250000)⟩⟩, .regular ⟨.polynomial 30,[3, 39],⟨areaIndex (2,3,5),true,(721717/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(721717/1000000)⟩, ⟨areaIndex (1,3,5),true,(182823/250000)⟩, ⟨areaIndex (1,3,4),true,(702083/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(65721/500000)⟩, ⟨areaIndex (2,7,8),true,(54953/500000)⟩, ⟨areaIndex (2,5,8),true,(357899/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(10017/62500)⟩, ⟨areaIndex (3,7,8),false,(663/2500)⟩, ⟨areaIndex (3,7,9),true,(187361/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(99913/500000)⟩, ⟨areaIndex (1,3,8),false,(480143/1000000)⟩, ⟨areaIndex (1,4,8),true,(187259/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 64,[643, 15, 612],⟨areaIndex (0,2,4),true,(167789/500000)⟩⟩, .regular ⟨.polynomial 32,[640, 7, 604],⟨areaIndex (0,3,5),true,(10821/31250)⟩⟩,
   .regular ⟨.polynomial 54,[17, 634, 40],⟨areaIndex (0,4,9),true,(198421/500000)⟩⟩, .regular ⟨.polynomial 35,[636, 635, 24],⟨areaIndex (0,8,9),true,(161159/500000)⟩⟩,
   .regular ⟨.polynomial 36,[26, 18, 616],⟨areaIndex (1,2,4),true,(38957/100000)⟩⟩, .regular ⟨.polynomial 37,[27, 623, 9],⟨areaIndex (1,2,8),true,(163621/500000)⟩⟩,
   .regular ⟨.polynomial 38,[624, 50, 27],⟨areaIndex (1,8,9),true,(17137/50000)⟩⟩, .regular ⟨.polynomial 55,[25, 44, 23],⟨areaIndex (2,3,4),true,(113309/250000)⟩⟩,
   .regular ⟨.polynomial 2,[557, 13, 611],⟨areaIndex (2,3,8),false,(456101/1000000)⟩⟩, .regular ⟨.polynomial 39,[621, 620, 29],⟨areaIndex (2,4,5),true,(312589/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[26, 50, 23],⟨areaIndex (3,4,7),true,(300463/1000000)⟩⟩, .regular ⟨.polynomial 42,[27, 54, 610],⟨areaIndex (3,4,9),true,(326063/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(326063/1000000)⟩, ⟨areaIndex (3,4,7),true,(300463/1000000)⟩, ⟨areaIndex (2,4,5),true,(312589/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(456101/1000000)⟩, ⟨areaIndex (2,3,4),true,(113309/250000)⟩, ⟨areaIndex (1,8,9),true,(17137/50000)⟩,
   ⟨areaIndex (1,2,8),true,(163621/500000)⟩, ⟨areaIndex (1,2,4),true,(38957/100000)⟩, ⟨areaIndex (0,8,9),true,(161159/500000)⟩,
   ⟨areaIndex (0,4,9),true,(198421/500000)⟩, ⟨areaIndex (0,3,5),true,(10821/31250)⟩, ⟨areaIndex (0,2,4),true,(167789/500000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 65,[659, 650, 656, 11, 39],⟨areaIndex (0,2,5),true,(26757/200000)⟩⟩, .regular ⟨.polynomial 5,[15, 631, 636, 24, 23],⟨areaIndex (1,4,7),true,(86129/500000)⟩⟩,
   .regular ⟨.polynomial 59,[6, 625, 14, 626, 38],⟨areaIndex (2,3,7),true,(99919/500000)⟩⟩, .regular ⟨.polynomial 66,[7, 254, 629, 5, 564],⟨areaIndex (2,4,9),true,(11319/62500)⟩⟩,
   .regular ⟨.polynomial 6,[41, 4, 18, 630, 39],⟨areaIndex (1,3,9),true,(177341/1000000)⟩⟩, .regular ⟨.polynomial 7,[42, 620, 50, 17, 602],⟨areaIndex (2,3,8),true,(228383/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[663, 625, 656, 20, 232],⟨areaIndex (1,4,5),true,(107357/1000000)⟩⟩, .regular ⟨.polynomial 57,[14, 35, 21, 56, 42],⟨areaIndex (1,4,8),true,(187261/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[10, 48, 259, 627, 569],⟨areaIndex (4,5,9),true,(173519/1000000)⟩⟩, .regular ⟨.polynomial 62,[644, 42, 639, 29, 28],⟨areaIndex (1,7,9),true,(113507/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[55, 58, 15, 625, 41],⟨areaIndex (3,8,9),true,(139907/1000000)⟩⟩, .regular ⟨.polynomial 11,[23, 641, 626, 45, 28, 646, 14],⟨areaIndex (1,5,7),true,(15343/62500)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(15343/62500)⟩, ⟨areaIndex (3,8,9),true,(139907/1000000)⟩, ⟨areaIndex (1,7,9),true,(113507/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(173519/1000000)⟩, ⟨areaIndex (1,4,8),true,(187261/1000000)⟩, ⟨areaIndex (1,4,5),true,(107357/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(228383/1000000)⟩, ⟨areaIndex (1,3,9),true,(177341/1000000)⟩, ⟨areaIndex (2,4,9),true,(11319/62500)⟩,
   ⟨areaIndex (2,3,7),true,(99919/500000)⟩, ⟨areaIndex (1,4,7),true,(86129/500000)⟩, ⟨areaIndex (0,2,5),true,(26757/200000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 45,[25, 61, 627, 19, 57, 14, 47],⟨areaIndex (1,5,8),true,(32501/100000)⟩⟩, .regular ⟨.polynomial 46,[648, 62, 643, 17, 58, 637, 613],⟨areaIndex (3,7,8),true,(4199/40000)⟩⟩,
   .regular ⟨.polynomial 14,[625, 24, 22, 633, 23, 629, 576],⟨areaIndex (0,4,8),true,(3147/25000)⟩⟩, .regular ⟨.polynomial 48,[55, 639, 266, 16, 641, 47, 576],⟨areaIndex (4,7,9),true,(38579/250000)⟩⟩,
   .regular ⟨.polynomial 16,[28, 627, 267, 44, 642, 628, 578],⟨areaIndex (2,4,8),true,(65801/500000)⟩⟩, .regular ⟨.polynomial 68,[672, 669, 14],⟨areaIndex (0,2,3),true,(192919/500000)⟩⟩,
   .regular ⟨.polynomial 18,[669, 3, 46],⟨areaIndex (0,3,4),true,(312149/1000000)⟩⟩, .regular ⟨.polynomial 19,[53, 17, 643],⟨areaIndex (1,2,4),true,(194797/500000)⟩⟩,
   .regular ⟨.polynomial 50,[655, 650, 6],⟨areaIndex (1,3,8),true,(11639/40000)⟩⟩, .regular ⟨.polynomial 69,[19, 11, 5],⟨areaIndex (1,4,9),true,(440081/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[10, 12, 632],⟨areaIndex (1,5,9),true,(90399/200000)⟩⟩, .regular ⟨.polynomial 51,[653, 13, 56],⟨areaIndex (1,8,9),true,(13713/40000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(13713/40000)⟩, ⟨areaIndex (1,5,9),true,(90399/200000)⟩, ⟨areaIndex (1,4,9),true,(440081/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(11639/40000)⟩, ⟨areaIndex (1,2,4),true,(194797/500000)⟩, ⟨areaIndex (0,3,4),true,(312149/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(192919/500000)⟩, ⟨areaIndex (2,4,8),true,(65801/500000)⟩, ⟨areaIndex (4,7,9),true,(38579/250000)⟩,
   ⟨areaIndex (0,4,8),true,(3147/25000)⟩, ⟨areaIndex (3,7,8),true,(4199/40000)⟩, ⟨areaIndex (1,5,8),true,(32501/100000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 21,[18, 7, 52],⟨areaIndex (2,3,4),true,(226627/500000)⟩⟩, .regular ⟨.polynomial 22,[53, 14, 636],⟨areaIndex (3,4,9),true,(10193/31250)⟩⟩,
   .regular ⟨.polynomial 63,[40],⟨areaIndex (0,1,4),false,(297917/1000000)⟩⟩, .regular ⟨.polynomial 71,[1],⟨areaIndex (4,5,9),false,(553961/1000000)⟩⟩,
   .support 61 ⟨areaIndex (1,2,4), areaIndex (2,4,5), areaIndex (1,2,5), (1023/1000)⟩ [8, 64] ⟨areaIndex (1,2,5),true,(36271/200000)⟩, .support 53 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [35, 51] ⟨areaIndex (1,2,3),true,(173651/1000000)⟩,
   .regular ⟨.polynomial 26,[42],⟨areaIndex (3,4,5),false,(278283/1000000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (2,4,5),false,(273373/500000)⟩⟩,
   .regular ⟨.polynomial 27,[34],⟨areaIndex (2,3,4),false,(687411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[635, 17, 677, 60, 692, 13, 671],⟨areaIndex (1,2,7),true,(124339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,1, true⟩,[634, 658, 32, 0, 643, 7],⟨areaIndex (0,1,7),false,(412879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[59, 51, 665, 1, 28, 37, 647],⟨areaIndex (4,5,7),true,(12659/100000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(12659/100000)⟩, ⟨areaIndex (0,1,7),false,(412879/1000000)⟩, ⟨areaIndex (1,2,7),true,(124339/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(687411/1000000)⟩, ⟨areaIndex (2,4,5),false,(273373/500000)⟩, ⟨areaIndex (3,4,5),false,(278283/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(173651/1000000)⟩, ⟨areaIndex (1,2,5),true,(36271/200000)⟩, ⟨areaIndex (4,5,9),false,(553961/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(297917/1000000)⟩, ⟨areaIndex (3,4,9),true,(10193/31250)⟩, ⟨areaIndex (2,3,4),true,(226627/500000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[634, 64, 28, 15, 634],⟨areaIndex (1,4,8),false,(510061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,1,5, false⟩,[634, 652, 24, 16, 634],⟨areaIndex (1,5,8),false,(151549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,3, false⟩,[635, 653, 25, 17, 8, 50],⟨areaIndex (2,3,8),true,(57099/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,4, false⟩,[636, 654, 26, 18, 19, 6, 41],⟨areaIndex (2,4,8),false,(36549/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[637, 655, 27, 19, 11, 601],⟨areaIndex (2,5,8),false,(134561/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[638, 656, 28, 20, 679, 667, 292],⟨areaIndex (2,8,9),true,(38331/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, false⟩,[639, 657, 29, 21, 56, 661],⟨areaIndex (3,4,8),true,(93271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,5,9, true⟩,[640, 658, 30, 22, 20, 605],⟨areaIndex (5,8,9),false,(439443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,9, false⟩,[66, 30, 674, 679, 639, 18, 655],⟨areaIndex (4,7,9),false,(233337/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[12, 2, 28, 6, 25, 59],⟨areaIndex (1,4,8),true,(23409/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[5, 61, 62, 669, 49, 661],⟨areaIndex (3,7,8),false,(66293/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[636, 658, 36, 4, 59, 49, 298],⟨areaIndex (2,5,8),true,(357907/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(357907/1000000)⟩, ⟨areaIndex (3,7,8),false,(66293/250000)⟩, ⟨areaIndex (1,4,8),true,(23409/125000)⟩,
   ⟨areaIndex (4,7,9),false,(233337/500000)⟩, ⟨areaIndex (5,8,9),false,(439443/1000000)⟩, ⟨areaIndex (3,4,8),true,(93271/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(38331/250000)⟩, ⟨areaIndex (2,5,8),false,(134561/250000)⟩, ⟨areaIndex (2,4,8),false,(36549/125000)⟩,
   ⟨areaIndex (2,3,8),true,(57099/250000)⟩, ⟨areaIndex (1,5,8),false,(151549/250000)⟩, ⟨areaIndex (1,4,8),false,(510061/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(1201/4000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(457/4000)⟩,
   ⟨areaIndex (0,1,7),false,(412879/1000000)⟩, ⟨areaIndex (0,2,3),true,(192919/500000)⟩, ⟨areaIndex (0,2,3),false,(877006888367/1000000000000)⟩,
   ⟨areaIndex (0,2,5),true,(26757/200000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,4),true,(312149/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(10821/31250)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(173651/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,5),true,(36271/200000)⟩, ⟨areaIndex (1,3,4),true,(702083/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),true,(182823/250000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(11639/40000)⟩, ⟨areaIndex (1,3,9),true,(177341/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(23409/125000)⟩, ⟨areaIndex (1,4,8),false,(510061/1000000)⟩, ⟨areaIndex (1,4,9),true,(440081/1000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,5,8),true,(32501/100000)⟩, ⟨areaIndex (1,5,8),false,(151549/250000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(13713/40000)⟩, ⟨areaIndex (2,3,5),true,(721717/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(312589/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(273373/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(65801/500000)⟩,
   ⟨areaIndex (2,4,8),false,(36549/125000)⟩, ⟨areaIndex (2,4,9),true,(11319/62500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(357907/1000000)⟩, ⟨areaIndex (2,5,8),false,(134561/250000)⟩, ⟨areaIndex (2,5,9),true,(7457/25000)⟩,
   ⟨areaIndex (2,5,9),false,(9522519033/12500000000)⟩, ⟨areaIndex (2,7,9),true,(2807/25000)⟩, ⟨areaIndex (2,7,9),false,(210182299761/500000000000)⟩,
   ⟨areaIndex (2,8,9),true,(38331/250000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(278283/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93271/1000000)⟩, ⟨areaIndex (3,4,9),true,(10193/31250)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,7,8),true,(4199/40000)⟩, ⟨areaIndex (3,7,8),false,(66293/250000)⟩,
   ⟨areaIndex (4,5,7),true,(12659/100000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(173519/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(553961/1000000)⟩, ⟨areaIndex (4,7,9),true,(38579/250000)⟩, ⟨areaIndex (4,7,9),false,(233337/500000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),false,(439443/1000000)⟩]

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
  have hsub : exported.all (state52.contains) = true := by decide +kernel
  intro e he
  exact hb53 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpppmpmmpStage2
