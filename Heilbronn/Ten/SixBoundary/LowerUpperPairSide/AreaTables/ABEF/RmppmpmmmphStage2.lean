module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmmmpH-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmphStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(627547/1000000)), ((21139/200000),(112303/200000)), ((136203/250000),(881577/1000000)), ((46949/100000),(907/1000)), ((21139/200000),(112303/200000)), ((123079/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((924619/2000000),(11257/15625)), ((212863/1000000),(628479/1000000)), ((243811/500000),(907/1000)), ((25769/62500),(215413/250000)), ((71/100),(1)), ((119863/1000000),(282579/500000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,7),false,(134155081257/200000000000)⟩,
   ⟨areaIndex (2,3,8),false,(114839149949/250000000000)⟩, ⟨areaIndex (2,3,7),false,(454701991117/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(237333121/250000000)⟩,
   ⟨areaIndex (2,3,4),false,(853467119/1000000000)⟩, ⟨areaIndex (1,5,9),false,(95403937481/100000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,4,5),false,(112303/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,7),false,(243812771739/500000000000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(168636634847/200000000000)⟩, ⟨areaIndex (0,2,8),false,(155113342517/200000000000)⟩,
   ⟨areaIndex (0,1,4),false,(112303/200000)⟩, ⟨areaIndex (0,1,3),false,(156892810259/200000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(242600366323/2000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(77585996281/250000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (134155081257/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (114839149949/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true false
      [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3])] (454701991117/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237333121/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (853467119/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95403937481/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (112303/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (243812771739/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (168636634847/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (155113342517/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (112303/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (156892810259/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (242600366323/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (77585996281/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 8 2 3 5 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 3 5 0 1 4 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 4 7 2 3 5 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 8 2 3 5 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 8 9 2 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,4,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,5,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,5,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,1,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,3,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (1,4,8) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (2,3,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,5) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,5,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (3,4,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,5,7) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 5 1 3 7 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,3,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,3,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 1 7 2 3 5 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,3,5,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,1,3) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 4 8 0 1 3 5

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (0,3,4,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 48, 30],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[11, 49, 28],⟨areaIndex (1,5,8),false,(804171/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[72, 51, 70, 56, 21],⟨areaIndex (1,2,5),true,(933/10000)⟩⟩, .regular ⟨.polynomial 3,[56, 50, 54, 53, 11],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 47, 52, 49, 3],⟨areaIndex (1,3,7),true,(25833/250000)⟩⟩, .regular ⟨.polynomial 5,[71, 32, 65, 46, 20],⟨areaIndex (2,3,8),true,(26531/250000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 35, 56, 46, 12],⟨areaIndex (1,3,9),true,(1087/10000)⟩⟩, .regular ⟨.polynomial 7,[57, 32, 2, 37, 9],⟨areaIndex (1,3,8),true,(55273/500000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 36, 57, 45, 13],⟨areaIndex (1,5,7),true,(47703/500000)⟩⟩, .regular ⟨.polynomial 9,[47, 37, 46, 40, 13],⟨areaIndex (4,5,7),true,(114127/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[73, 37, 70, 46, 13],⟨areaIndex (0,5,8),true,(112971/1000000)⟩⟩, .regular ⟨.polynomial 11,[52, 54, 39, 63, 48, 3, 9],⟨areaIndex (2,3,7),true,(31327/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(31327/250000)⟩, ⟨areaIndex (0,5,8),true,(112971/1000000)⟩, ⟨areaIndex (4,5,7),true,(114127/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(47703/500000)⟩, ⟨areaIndex (1,3,8),true,(55273/500000)⟩, ⟨areaIndex (1,3,9),true,(1087/10000)⟩,
   ⟨areaIndex (2,3,8),true,(26531/250000)⟩, ⟨areaIndex (1,3,7),true,(25833/250000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(933/10000)⟩, ⟨areaIndex (1,5,8),false,(804171/1000000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[81, 39, 56, 74, 79, 44, 22],⟨areaIndex (0,4,8),true,(22949/200000)⟩⟩, .regular ⟨.polynomial 13,[39, 51, 48, 44, 53, 3, 18],⟨areaIndex (4,7,9),true,(120507/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[55, 36, 49, 44, 54, 37, 14],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 15,[47, 48, 54, 39, 56, 37, 21],⟨areaIndex (5,8,9),true,(116159/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[80, 77, 4],⟨areaIndex (0,2,3),true,(77827/250000)⟩⟩, .regular ⟨.polynomial 17,[77, 6, 44],⟨areaIndex (0,3,5),true,(298971/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 61, 39],⟨areaIndex (1,5,8),true,(140703/500000)⟩⟩, .regular ⟨.polynomial 19,[13, 4, 49],⟨areaIndex (2,3,4),true,(320899/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[58, 57, 10],⟨areaIndex (2,4,5),true,(300127/1000000)⟩⟩, .regular ⟨.polynomial 21,[48, 45, 5],⟨areaIndex (3,5,9),true,(302159/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[18],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 23,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (3,5,9),true,(302159/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(300127/1000000)⟩, ⟨areaIndex (2,3,4),true,(320899/1000000)⟩, ⟨areaIndex (1,5,8),true,(140703/500000)⟩,
   ⟨areaIndex (0,3,5),true,(298971/1000000)⟩, ⟨areaIndex (0,2,3),true,(77827/250000)⟩, ⟨areaIndex (5,8,9),true,(116159/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(4871/40000)⟩, ⟨areaIndex (4,7,9),true,(120507/1000000)⟩, ⟨areaIndex (0,4,8),true,(22949/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[65],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (2,4,5),false,(679101/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (2,3,4),false,(699873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[44, 61, 83, 91, 86, 6, 50],⟨areaIndex (4,5,7),true,(117837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,4, false⟩,[43, 55, 17, 88, 44, 87],⟨areaIndex (0,4,8),false,(327583/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[44, 56, 18, 89, 98, 40, 75],⟨areaIndex (1,4,8),false,(27319/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[45, 57, 19, 90, 98, 40],⟨areaIndex (1,5,8),false,(771091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[46, 58, 20, 91, 14, 72],⟨areaIndex (2,3,8),true,(53113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[47, 59, 21, 92, 97, 8],⟨areaIndex (2,5,8),false,(705497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[47, 19, 88, 91, 103, 86, 84],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[47, 54, 89, 91, 21, 57, 56],⟨areaIndex (4,7,8),true,(95297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[46, 65, 79, 27, 103, 17, 94],⟨areaIndex (0,5,8),true,(157257/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(157257/1000000)⟩, ⟨areaIndex (4,7,8),true,(95297/1000000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(705497/1000000)⟩, ⟨areaIndex (2,3,8),true,(53113/500000)⟩, ⟨areaIndex (1,5,8),false,(771091/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(27319/40000)⟩, ⟨areaIndex (0,4,8),false,(327583/500000)⟩, ⟨areaIndex (4,5,7),true,(117837/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(699873/1000000)⟩, ⟨areaIndex (2,4,5),false,(679101/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[46, 63, 17, 28, 87, 76, 71],⟨areaIndex (2,8,9),true,(22753/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[7, 2, 80, 82, 55, 8],⟨areaIndex (0,4,7),false,(276443/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[8, 3, 81, 83, 88, 30],⟨areaIndex (1,3,7),true,(54777/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[8, 60, 82, 30, 35, 80, 7],⟨areaIndex (2,3,7),true,(34661/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[9, 61, 83, 31, 91, 75, 3],⟨areaIndex (2,7,9),true,(59001/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[48, 61, 83, 32, 85, 64, 63],⟨areaIndex (4,7,8),true,(111131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[18, 70, 79, 2, 18],⟨areaIndex (3,5,7),false,(128139/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 15, 80, 81, 16, 18],⟨areaIndex (3,4,7),false,(55009/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[11, 65, 78, 81, 114, 112, 111],⟨areaIndex (0,1,7),true,(58759/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 3, 70, 75, 61, 7],⟨areaIndex (0,4,8),false,(325777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 4, 71, 76, 96, 7],⟨areaIndex (1,3,8),true,(135851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[48, 69, 71, 77, 7, 85, 6],⟨areaIndex (2,7,8),true,(107111/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(107111/1000000)⟩, ⟨areaIndex (1,3,8),true,(135851/1000000)⟩, ⟨areaIndex (0,4,8),false,(325777/500000)⟩,
   ⟨areaIndex (0,1,7),true,(58759/500000)⟩, ⟨areaIndex (3,4,7),false,(55009/100000)⟩, ⟨areaIndex (3,5,7),false,(128139/200000)⟩,
   ⟨areaIndex (4,7,8),true,(111131/1000000)⟩, ⟨areaIndex (2,7,9),true,(59001/500000)⟩, ⟨areaIndex (2,3,7),true,(34661/200000)⟩,
   ⟨areaIndex (1,3,7),true,(54777/500000)⟩, ⟨areaIndex (0,4,7),false,(276443/500000)⟩, ⟨areaIndex (2,8,9),true,(22753/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[49, 70, 72, 78, 76, 20, 68],⟨areaIndex (5,7,8),true,(121253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 0, 74, 76, 90, 9],⟨areaIndex (2,3,8),true,(125893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 1, 75, 77, 90, 85, 9],⟨areaIndex (2,8,9),true,(123627/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 76],⟨areaIndex (2,3,5),true,(706961/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 108, 95],⟨areaIndex (0,1,8),true,(151759/500000)⟩⟩, .regular ⟨.polynomial 27,[113, 17, 80],⟨areaIndex (0,3,5),true,(343257/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[20, 99, 92],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 0,[66, 8, 85],⟨areaIndex (1,4,8),false,(332727/500000)⟩⟩,
   .regular ⟨.polynomial 29,[101, 99, 14],⟨areaIndex (1,4,8),true,(297131/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 7, 84],⟨areaIndex (2,5,8),false,(688107/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[96, 95, 30],⟨areaIndex (2,4,5),true,(303837/1000000)⟩⟩, .regular ⟨.polynomial 32,[96, 18, 79],⟨areaIndex (2,5,9),true,(152001/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(152001/500000)⟩, ⟨areaIndex (2,4,5),true,(303837/1000000)⟩, ⟨areaIndex (2,5,8),false,(688107/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(297131/1000000)⟩, ⟨areaIndex (1,4,8),false,(332727/500000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(343257/1000000)⟩, ⟨areaIndex (0,1,8),true,(151759/500000)⟩, ⟨areaIndex (2,3,5),true,(706961/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(123627/1000000)⟩, ⟨areaIndex (2,3,8),true,(125893/1000000)⟩, ⟨areaIndex (5,7,8),true,(121253/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[90, 85, 18],⟨areaIndex (3,4,7),true,(297131/1000000)⟩⟩, .regular ⟨.polynomial 34,[88, 86, 12],⟨areaIndex (3,5,7),true,(307253/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 55, 113, 112, 70],⟨areaIndex (1,2,3),true,(10847/100000)⟩⟩, .regular ⟨.polynomial 4,[113, 106, 16, 108, 7],⟨areaIndex (1,3,7),true,(4639/40000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 93, 114, 104, 37],⟨areaIndex (1,3,9),true,(6773/50000)⟩⟩, .regular ⟨.polynomial 7,[115, 90, 1, 95, 21],⟨areaIndex (1,3,8),true,(136937/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 91, 26, 93, 23],⟨areaIndex (2,3,8),true,(63887/500000)⟩⟩, .regular ⟨.polynomial 8,[44, 5, 116, 104, 43],⟨areaIndex (1,5,7),true,(26359/250000)⟩⟩,
   .regular ⟨.polynomial 9,[106, 6, 105, 7, 72],⟨areaIndex (4,5,7),true,(61807/500000)⟩⟩, .regular ⟨.polynomial 36,[94, 46, 112, 17, 3, 106, 11],⟨areaIndex (1,3,7),true,(12773/100000)⟩⟩,
   .regular ⟨.polynomial 13,[48, 108, 10, 9, 110, 1, 46],⟨areaIndex (4,7,9),true,(143247/1000000)⟩⟩, .regular ⟨.polynomial 14,[19, 93, 11, 101, 111, 94, 71],⟨areaIndex (2,4,8),true,(126111/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(126111/1000000)⟩, ⟨areaIndex (4,7,9),true,(143247/1000000)⟩, ⟨areaIndex (1,3,7),true,(12773/100000)⟩,
   ⟨areaIndex (4,5,7),true,(61807/500000)⟩, ⟨areaIndex (1,5,7),true,(26359/250000)⟩, ⟨areaIndex (2,3,8),true,(63887/500000)⟩,
   ⟨areaIndex (1,3,8),true,(136937/1000000)⟩, ⟨areaIndex (1,3,9),true,(6773/50000)⟩, ⟨areaIndex (1,3,7),true,(4639/40000)⟩,
   ⟨areaIndex (1,2,3),true,(10847/100000)⟩, ⟨areaIndex (3,5,7),true,(307253/1000000)⟩, ⟨areaIndex (3,4,7),true,(297131/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[104, 21, 13, 96, 20, 94, 45],⟨areaIndex (5,8,9),true,(150743/1000000)⟩⟩, .regular ⟨.polynomial 37,[84, 7, 103],⟨areaIndex (1,4,8),false,(41523/62500)⟩⟩,
   .regular ⟨.polynomial 38,[84, 8, 101],⟨areaIndex (1,5,8),false,(380117/500000)⟩⟩, .regular ⟨.polynomial 18,[7, 118, 26],⟨areaIndex (1,5,8),true,(319689/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 4, 106],⟨areaIndex (2,3,4),true,(69377/200000)⟩⟩, .regular ⟨.polynomial 20,[115, 114, 8],⟨areaIndex (2,4,5),true,(154807/500000)⟩⟩,
   .regular ⟨.polynomial 21,[105, 102, 5],⟨areaIndex (3,5,9),true,(336743/1000000)⟩⟩, .regular ⟨.polynomial 22,[16],⟨areaIndex (1,2,5),true,(10847/100000)⟩⟩,
   .regular ⟨.polynomial 23,[28],⟨areaIndex (3,4,5),false,(293039/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(130623/200000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,3,4),false,(345193/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[97, 12, 138, 141, 153, 28, 134],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (2,3,4),false,(345193/500000)⟩, ⟨areaIndex (2,4,5),false,(130623/200000)⟩,
   ⟨areaIndex (3,4,5),false,(293039/1000000)⟩, ⟨areaIndex (1,2,5),true,(10847/100000)⟩, ⟨areaIndex (3,5,9),true,(336743/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(154807/500000)⟩, ⟨areaIndex (2,3,4),true,(69377/200000)⟩, ⟨areaIndex (1,5,8),true,(319689/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(380117/500000)⟩, ⟨areaIndex (1,4,8),false,(41523/62500)⟩, ⟨areaIndex (5,8,9),true,(150743/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[95, 114, 27, 18, 152, 30, 143],⟨areaIndex (0,5,8),true,(176147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[95, 112, 9, 19, 5, 61],⟨areaIndex (2,5,8),false,(686189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[12, 44, 129, 131, 104, 40],⟨areaIndex (0,4,7),false,(545287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[12, 38, 130, 19, 24, 35, 20],⟨areaIndex (2,3,7),true,(184361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[13, 39, 131, 20, 139, 28, 37],⟨areaIndex (2,7,9),true,(123059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[96, 109, 131, 21, 32, 112, 111],⟨areaIndex (4,7,8),true,(56449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[66, 28, 127, 2, 66],⟨areaIndex (3,5,7),false,(629639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 22, 128, 129, 8, 10],⟨areaIndex (3,4,7),false,(535499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 43, 44, 129, 162, 160, 39],⟨areaIndex (0,1,7),true,(121531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 3, 118, 123, 109, 6],⟨areaIndex (0,4,8),false,(645013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 4, 119, 124, 144, 24],⟨areaIndex (1,3,8),true,(142709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[96, 117, 119, 125, 7, 133, 6],⟨areaIndex (2,7,8),true,(10927/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(10927/100000)⟩, ⟨areaIndex (1,3,8),true,(142709/1000000)⟩, ⟨areaIndex (0,4,8),false,(645013/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(121531/1000000)⟩, ⟨areaIndex (3,4,7),false,(535499/1000000)⟩, ⟨areaIndex (3,5,7),false,(629639/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(56449/500000)⟩, ⟨areaIndex (2,7,9),true,(123059/1000000)⟩, ⟨areaIndex (2,3,7),true,(184361/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(545287/1000000)⟩, ⟨areaIndex (2,5,8),false,(686189/1000000)⟩, ⟨areaIndex (0,5,8),true,(176147/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[97, 118, 120, 126, 34, 27, 116],⟨areaIndex (5,7,8),true,(125813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 0, 122, 124, 45, 9],⟨areaIndex (2,3,8),true,(131651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 1, 123, 125, 138, 38, 9],⟨areaIndex (2,8,9),true,(25721/200000)⟩⟩, .regular ⟨.polynomial 25,[3, 124],⟨areaIndex (2,3,5),true,(2216/3125)⟩⟩,
   .regular ⟨.polynomial 26,[7, 156, 143],⟨areaIndex (0,1,8),true,(307531/1000000)⟩⟩, .regular ⟨.polynomial 27,[161, 16, 128],⟨areaIndex (0,3,5),true,(362147/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[18, 147, 140],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 0,[114, 8, 133],⟨areaIndex (1,4,8),false,(164649/250000)⟩⟩,
   .regular ⟨.polynomial 1,[114, 9, 131],⟨areaIndex (1,5,8),false,(377231/500000)⟩⟩, .regular ⟨.polynomial 29,[150, 148, 15],⟨areaIndex (1,4,8),true,(149449/500000)⟩⟩,
   .regular ⟨.polynomial 30,[82, 8, 133],⟨areaIndex (2,5,8),false,(682349/1000000)⟩⟩, .regular ⟨.polynomial 32,[144, 18, 127],⟨areaIndex (2,5,9),true,(309059/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(309059/1000000)⟩, ⟨areaIndex (2,5,8),false,(682349/1000000)⟩, ⟨areaIndex (1,4,8),true,(149449/500000)⟩,
   ⟨areaIndex (1,5,8),false,(377231/500000)⟩, ⟨areaIndex (1,4,8),false,(164649/250000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩,
   ⟨areaIndex (0,3,5),true,(362147/1000000)⟩, ⟨areaIndex (0,1,8),true,(307531/1000000)⟩, ⟨areaIndex (2,3,5),true,(2216/3125)⟩,
   ⟨areaIndex (2,8,9),true,(25721/200000)⟩, ⟨areaIndex (2,3,8),true,(131651/1000000)⟩, ⟨areaIndex (5,7,8),true,(125813/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[138, 133, 18],⟨areaIndex (3,4,7),true,(149449/500000)⟩⟩, .regular ⟨.polynomial 34,[136, 134, 12],⟨areaIndex (3,5,7),true,(311813/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 45, 161, 160, 118],⟨areaIndex (1,2,3),true,(117721/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 140, 161, 151, 28],⟨areaIndex (1,3,9),true,(7053/50000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 137, 24, 139, 21],⟨areaIndex (2,3,8),true,(13197/100000)⟩⟩, .regular ⟨.polynomial 8,[33, 3, 162, 150, 89],⟨areaIndex (1,5,7),true,(2169/20000)⟩⟩,
   .regular ⟨.polynomial 9,[152, 4, 151, 5, 118],⟨areaIndex (4,5,7),true,(31227/250000)⟩⟩, .regular ⟨.polynomial 39,[36, 31, 7, 45, 155, 1, 91],⟨areaIndex (1,7,9),true,(97239/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[141, 36, 159, 16, 21, 153, 9],⟨areaIndex (1,3,7),true,(65441/500000)⟩⟩, .regular ⟨.polynomial 13,[38, 155, 9, 8, 157, 2, 93],⟨areaIndex (4,7,9),true,(2331/15625)⟩⟩,
   .regular ⟨.polynomial 14,[18, 140, 10, 148, 158, 141, 118],⟨areaIndex (2,4,8),true,(15867/125000)⟩⟩, .regular ⟨.polynomial 15,[151, 20, 41, 143, 19, 141, 36],⟨areaIndex (5,8,9),true,(77277/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(77277/500000)⟩, ⟨areaIndex (2,4,8),true,(15867/125000)⟩, ⟨areaIndex (4,7,9),true,(2331/15625)⟩,
   ⟨areaIndex (1,3,7),true,(65441/500000)⟩, ⟨areaIndex (1,7,9),true,(97239/1000000)⟩, ⟨areaIndex (4,5,7),true,(31227/250000)⟩,
   ⟨areaIndex (1,5,7),true,(2169/20000)⟩, ⟨areaIndex (2,3,8),true,(13197/100000)⟩, ⟨areaIndex (1,3,9),true,(7053/50000)⟩,
   ⟨areaIndex (1,2,3),true,(117721/1000000)⟩, ⟨areaIndex (3,5,7),true,(311813/1000000)⟩, ⟨areaIndex (3,4,7),true,(149449/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 18,[6, 163, 23],⟨areaIndex (1,5,8),true,(327263/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 2, 151],⟨areaIndex (2,3,4),true,(175953/500000)⟩⟩,
   .regular ⟨.polynomial 20,[160, 159, 7],⟨areaIndex (2,4,5),true,(77727/250000)⟩⟩, .regular ⟨.polynomial 21,[150, 147, 3],⟨areaIndex (3,5,9),true,(170277/500000)⟩⟩,
   .regular ⟨.polynomial 22,[13],⟨areaIndex (1,2,5),true,(117721/1000000)⟩⟩, .regular ⟨.polynomial 23,[25],⟨areaIndex (3,4,5),false,(909/3125)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(324047/500000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,3,4),false,(172273/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[142, 10, 183, 186, 198, 25, 179],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[140, 159, 23, 34, 197, 27, 188],⟨areaIndex (0,5,8),true,(36591/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[140, 157, 9, 35, 5, 106],⟨areaIndex (2,5,8),false,(680033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[27, 41, 174, 176, 149, 37],⟨areaIndex (0,4,7),false,(269809/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(269809/500000)⟩, ⟨areaIndex (2,5,8),false,(680033/1000000)⟩, ⟨areaIndex (0,5,8),true,(36591/200000)⟩,
   ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (2,3,4),false,(172273/250000)⟩, ⟨areaIndex (2,4,5),false,(324047/500000)⟩,
   ⟨areaIndex (3,4,5),false,(909/3125)⟩, ⟨areaIndex (1,2,5),true,(117721/1000000)⟩, ⟨areaIndex (3,5,9),true,(170277/500000)⟩,
   ⟨areaIndex (2,4,5),true,(77727/250000)⟩, ⟨areaIndex (2,3,4),true,(175953/500000)⟩, ⟨areaIndex (1,5,8),true,(327263/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[27, 35, 175, 18, 21, 32, 19],⟨areaIndex (2,3,7),true,(48167/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[28, 36, 176, 19, 184, 25, 34],⟨areaIndex (2,7,9),true,(499/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[141, 154, 18, 20, 28, 157, 156],⟨areaIndex (4,7,8),true,(11307/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[111, 25, 172, 2, 111],⟨areaIndex (3,5,7),false,(155333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 21, 173, 174, 8, 10],⟨areaIndex (3,4,7),false,(533067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 40, 41, 174, 207, 205, 36],⟨areaIndex (0,1,7),true,(61169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 3, 163, 168, 154, 6],⟨areaIndex (0,4,8),false,(8039/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 4, 164, 169, 189, 22],⟨areaIndex (1,3,8),true,(14391/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[141, 162, 164, 170, 7, 178, 6],⟨areaIndex (2,7,8),true,(11061/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[142, 163, 165, 171, 31, 26, 161],⟨areaIndex (5,7,8),true,(63299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 0, 167, 169, 42, 9],⟨areaIndex (2,3,8),true,(67489/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 1, 168, 170, 183, 35, 9],⟨areaIndex (2,8,9),true,(130091/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(130091/1000000)⟩, ⟨areaIndex (2,3,8),true,(67489/500000)⟩, ⟨areaIndex (5,7,8),true,(63299/500000)⟩,
   ⟨areaIndex (2,7,8),true,(11061/100000)⟩, ⟨areaIndex (1,3,8),true,(14391/100000)⟩, ⟨areaIndex (0,4,8),false,(8039/12500)⟩,
   ⟨areaIndex (0,1,7),true,(61169/500000)⟩, ⟨areaIndex (3,4,7),false,(533067/1000000)⟩, ⟨areaIndex (3,5,7),false,(155333/250000)⟩,
   ⟨areaIndex (4,7,8),true,(11307/100000)⟩, ⟨areaIndex (2,7,9),true,(499/4000)⟩, ⟨areaIndex (2,3,7),true,(48167/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 25,[3, 169],⟨areaIndex (2,3,5),true,(35523/50000)⟩⟩, .regular ⟨.polynomial 26,[7, 201, 188],⟨areaIndex (0,1,8),true,(154169/500000)⟩⟩,
   .regular ⟨.polynomial 27,[206, 16, 173],⟨areaIndex (0,3,5),true,(73791/200000)⟩⟩, .regular ⟨.polynomial 28,[18, 192, 185],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[159, 8, 178],⟨areaIndex (1,4,8),false,(131479/200000)⟩⟩, .regular ⟨.polynomial 1,[159, 9, 176],⟨areaIndex (1,5,8),false,(753261/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[195, 193, 15],⟨areaIndex (1,4,8),true,(29907/100000)⟩⟩, .regular ⟨.polynomial 30,[127, 8, 178],⟨areaIndex (2,5,8),false,(339511/500000)⟩⟩,
   .regular ⟨.polynomial 32,[189, 18, 172],⟨areaIndex (2,5,9),true,(1243/4000)⟩⟩, .regular ⟨.polynomial 33,[183, 178, 18],⟨areaIndex (3,4,7),true,(29907/100000)⟩⟩,
   .regular ⟨.polynomial 34,[181, 179, 12],⟨areaIndex (3,5,7),true,(156299/500000)⟩⟩, .regular ⟨.polynomial 3,[7, 43, 206, 205, 163],⟨areaIndex (1,2,3),true,(119639/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(119639/1000000)⟩, ⟨areaIndex (3,5,7),true,(156299/500000)⟩, ⟨areaIndex (3,4,7),true,(29907/100000)⟩,
   ⟨areaIndex (2,5,9),true,(1243/4000)⟩, ⟨areaIndex (2,5,8),false,(339511/500000)⟩, ⟨areaIndex (1,4,8),true,(29907/100000)⟩,
   ⟨areaIndex (1,5,8),false,(753261/1000000)⟩, ⟨areaIndex (1,4,8),false,(131479/200000)⟩, ⟨areaIndex (1,2,4),true,(300949/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(73791/200000)⟩, ⟨areaIndex (0,1,8),true,(154169/500000)⟩, ⟨areaIndex (2,3,5),true,(35523/50000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 6,[0, 185, 206, 196, 28],⟨areaIndex (1,3,9),true,(142101/1000000)⟩⟩, .regular ⟨.polynomial 35,[12, 182, 24, 184, 21],⟨areaIndex (2,3,8),true,(67589/500000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 3, 207, 195, 134],⟨areaIndex (1,5,7),true,(27933/250000)⟩⟩, .regular ⟨.polynomial 9,[197, 4, 196, 5, 163],⟨areaIndex (4,5,7),true,(7819/62500)⟩⟩,
   .regular ⟨.polynomial 39,[36, 31, 7, 43, 200, 1, 136],⟨areaIndex (1,7,9),true,(49729/500000)⟩⟩, .regular ⟨.polynomial 36,[186, 36, 204, 16, 21, 198, 9],⟨areaIndex (1,3,7),true,(133139/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[38, 200, 9, 8, 202, 2, 138],⟨areaIndex (4,7,9),true,(150211/1000000)⟩⟩, .regular ⟨.polynomial 14,[18, 185, 10, 193, 203, 186, 163],⟨areaIndex (2,4,8),true,(63641/500000)⟩⟩,
   .regular ⟨.polynomial 15,[196, 20, 41, 188, 19, 186, 36],⟨areaIndex (5,8,9),true,(155401/1000000)⟩⟩, .regular ⟨.polynomial 18,[6, 208, 23],⟨areaIndex (1,5,8),true,(33133/100000)⟩⟩,
   .regular ⟨.polynomial 19,[8, 2, 196],⟨areaIndex (2,3,4),true,(17773/50000)⟩⟩, .regular ⟨.polynomial 20,[205, 204, 7],⟨areaIndex (2,4,5),true,(4861/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(4861/15625)⟩, ⟨areaIndex (2,3,4),true,(17773/50000)⟩, ⟨areaIndex (1,5,8),true,(33133/100000)⟩,
   ⟨areaIndex (5,8,9),true,(155401/1000000)⟩, ⟨areaIndex (2,4,8),true,(63641/500000)⟩, ⟨areaIndex (4,7,9),true,(150211/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(133139/1000000)⟩, ⟨areaIndex (1,7,9),true,(49729/500000)⟩, ⟨areaIndex (4,5,7),true,(7819/62500)⟩,
   ⟨areaIndex (1,5,7),true,(27933/250000)⟩, ⟨areaIndex (2,3,8),true,(67589/500000)⟩, ⟨areaIndex (1,3,9),true,(142101/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 21,[195, 192, 3],⟨areaIndex (3,5,9),true,(341401/1000000)⟩⟩, .regular ⟨.polynomial 22,[13],⟨areaIndex (1,2,5),true,(119639/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[25],⟨areaIndex (3,4,5),false,(14477/50000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(32227/50000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,3,4),false,(10764/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[187, 10, 228, 231, 243, 25, 224],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[185, 204, 23, 34, 242, 27, 233],⟨areaIndex (0,5,8),true,(185283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[185, 202, 9, 35, 5, 151],⟨areaIndex (2,5,8),false,(678753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[27, 41, 219, 221, 194, 37],⟨areaIndex (0,4,7),false,(67263/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[27, 35, 220, 18, 21, 32, 19],⟨areaIndex (2,3,7),true,(24361/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[28, 36, 221, 19, 229, 25, 34],⟨areaIndex (2,7,9),true,(25077/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[186, 199, 18, 20, 28, 202, 201],⟨areaIndex (4,7,8),true,(113087/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(113087/1000000)⟩, ⟨areaIndex (2,7,9),true,(25077/200000)⟩, ⟨areaIndex (2,3,7),true,(24361/125000)⟩,
   ⟨areaIndex (0,4,7),false,(67263/125000)⟩, ⟨areaIndex (2,5,8),false,(678753/1000000)⟩, ⟨areaIndex (0,5,8),true,(185283/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (2,3,4),false,(10764/15625)⟩, ⟨areaIndex (2,4,5),false,(32227/50000)⟩,
   ⟨areaIndex (3,4,5),false,(14477/50000)⟩, ⟨areaIndex (1,2,5),true,(119639/1000000)⟩, ⟨areaIndex (3,5,9),true,(341401/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[156, 25, 217, 2, 156],⟨areaIndex (3,5,7),false,(77389/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 21, 218, 219, 8, 10],⟨areaIndex (3,4,7),false,(265937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 40, 41, 219, 252, 250, 36],⟨areaIndex (0,1,7),true,(15313/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 3, 208, 213, 199, 6],⟨areaIndex (0,4,8),false,(321203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 4, 209, 214, 234, 22],⟨areaIndex (1,3,8),true,(36157/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[186, 207, 209, 215, 7, 223, 6],⟨areaIndex (2,7,8),true,(110993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[187, 208, 210, 216, 31, 26, 206],⟨areaIndex (5,7,8),true,(126729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 0, 212, 214, 42, 9],⟨areaIndex (2,3,8),true,(33999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 1, 213, 215, 228, 35, 9],⟨areaIndex (2,8,9),true,(65287/500000)⟩⟩, .regular ⟨.polynomial 25,[3, 214],⟨areaIndex (2,3,5),true,(710843/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 246, 233],⟨areaIndex (0,1,8),true,(38563/125000)⟩⟩, .regular ⟨.polynomial 27,[251, 16, 218],⟨areaIndex (0,3,5),true,(371283/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(371283/1000000)⟩, ⟨areaIndex (0,1,8),true,(38563/125000)⟩, ⟨areaIndex (2,3,5),true,(710843/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(65287/500000)⟩, ⟨areaIndex (2,3,8),true,(33999/250000)⟩, ⟨areaIndex (5,7,8),true,(126729/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(110993/1000000)⟩, ⟨areaIndex (1,3,8),true,(36157/250000)⟩, ⟨areaIndex (0,4,8),false,(321203/500000)⟩,
   ⟨areaIndex (0,1,7),true,(15313/125000)⟩, ⟨areaIndex (3,4,7),false,(265937/500000)⟩, ⟨areaIndex (3,5,7),false,(77389/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[18, 237, 230],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩, .regular ⟨.polynomial 0,[204, 8, 223],⟨areaIndex (1,4,8),false,(656677/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[204, 9, 221],⟨areaIndex (1,5,8),false,(752543/1000000)⟩⟩, .regular ⟨.polynomial 29,[240, 238, 15],⟨areaIndex (1,4,8),true,(299087/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[172, 8, 223],⟨areaIndex (2,5,8),false,(169501/250000)⟩⟩, .regular ⟨.polynomial 32,[234, 18, 217],⟨areaIndex (2,5,9),true,(62277/200000)⟩⟩,
   .regular ⟨.polynomial 33,[228, 223, 18],⟨areaIndex (3,4,7),true,(299087/1000000)⟩⟩, .regular ⟨.polynomial 34,[226, 224, 12],⟨areaIndex (3,5,7),true,(312729/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 43, 251, 250, 208],⟨areaIndex (1,2,3),true,(119993/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 230, 251, 241, 28],⟨areaIndex (1,3,9),true,(28457/200000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 227, 24, 229, 21],⟨areaIndex (2,3,8),true,(68027/500000)⟩⟩, .regular ⟨.polynomial 8,[33, 3, 252, 240, 179],⟨areaIndex (1,5,7),true,(11241/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(11241/100000)⟩, ⟨areaIndex (2,3,8),true,(68027/500000)⟩, ⟨areaIndex (1,3,9),true,(28457/200000)⟩,
   ⟨areaIndex (1,2,3),true,(119993/1000000)⟩, ⟨areaIndex (3,5,7),true,(312729/1000000)⟩, ⟨areaIndex (3,4,7),true,(299087/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(62277/200000)⟩, ⟨areaIndex (2,5,8),false,(169501/250000)⟩, ⟨areaIndex (1,4,8),true,(299087/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(752543/1000000)⟩, ⟨areaIndex (1,4,8),false,(656677/1000000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 9,[242, 4, 241, 5, 208],⟨areaIndex (4,5,7),true,(62567/500000)⟩⟩, .regular ⟨.polynomial 39,[36, 31, 7, 43, 245, 1, 181],⟨areaIndex (1,7,9),true,(100511/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[231, 36, 249, 16, 21, 243, 9],⟨areaIndex (1,3,7),true,(133753/1000000)⟩⟩, .regular ⟨.polynomial 13,[38, 245, 9, 8, 247, 2, 183],⟨areaIndex (4,7,9),true,(150517/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 230, 10, 238, 248, 231, 208],⟨areaIndex (2,4,8),true,(63699/500000)⟩⟩, .regular ⟨.polynomial 19,[6, 0, 239],⟨areaIndex (2,3,4),true,(89113/250000)⟩⟩,
   .regular ⟨.polynomial 40,[186, 7, 237],⟨areaIndex (2,5,8),false,(338973/500000)⟩⟩, .regular ⟨.polynomial 20,[249, 248, 6],⟨areaIndex (2,4,5),true,(155567/500000)⟩⟩,
   .regular ⟨.polynomial 22,[11],⟨areaIndex (1,2,5),true,(119993/1000000)⟩⟩, .regular ⟨.polynomial 23,[23],⟨areaIndex (3,4,5),false,(289157/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(160887/250000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(344433/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(344433/500000)⟩, ⟨areaIndex (2,4,5),false,(160887/250000)⟩, ⟨areaIndex (3,4,5),false,(289157/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(119993/1000000)⟩, ⟨areaIndex (2,4,5),true,(155567/500000)⟩, ⟨areaIndex (2,5,8),false,(338973/500000)⟩,
   ⟨areaIndex (2,3,4),true,(89113/250000)⟩, ⟨areaIndex (2,4,8),true,(63699/500000)⟩, ⟨areaIndex (4,7,9),true,(150517/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(133753/1000000)⟩, ⟨areaIndex (1,7,9),true,(100511/1000000)⟩, ⟨areaIndex (4,5,7),true,(62567/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[230, 8, 271, 274, 286, 23, 267],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[228, 247, 21, 32, 285, 25, 276],⟨areaIndex (0,5,8),true,(186067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[24, 38, 261, 263, 236, 34],⟨areaIndex (0,4,7),false,(537497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[24, 32, 262, 15, 18, 29, 16],⟨areaIndex (2,3,7),true,(195409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[25, 33, 263, 16, 271, 22, 31],⟨areaIndex (2,7,9),true,(157/1250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[228, 241, 15, 17, 25, 244, 243],⟨areaIndex (4,7,8),true,(113089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[198, 22, 259, 2, 198],⟨areaIndex (3,5,7),false,(618591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 18, 260, 261, 7, 9],⟨areaIndex (3,4,7),false,(106311/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[13, 37, 38, 261, 294, 292, 33],⟨areaIndex (0,1,7),true,(61281/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 3, 250, 255, 241, 6],⟨areaIndex (0,4,8),false,(642179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 4, 251, 256, 276, 19],⟨areaIndex (1,3,8),true,(72411/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[228, 249, 251, 257, 7, 265, 6],⟨areaIndex (2,7,8),true,(111091/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(111091/1000000)⟩, ⟨areaIndex (1,3,8),true,(72411/500000)⟩, ⟨areaIndex (0,4,8),false,(642179/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(61281/500000)⟩, ⟨areaIndex (3,4,7),false,(106311/200000)⟩, ⟨areaIndex (3,5,7),false,(618591/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(113089/1000000)⟩, ⟨areaIndex (2,7,9),true,(157/1250)⟩, ⟨areaIndex (2,3,7),true,(195409/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(537497/1000000)⟩, ⟨areaIndex (0,5,8),true,(186067/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[229, 250, 252, 258, 28, 23, 248],⟨areaIndex (5,7,8),true,(126751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 0, 254, 256, 39, 9],⟨areaIndex (2,3,8),true,(136247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 1, 255, 257, 270, 32, 9],⟨areaIndex (2,8,9),true,(130733/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 256],⟨areaIndex (2,3,5),true,(710941/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 288, 275],⟨areaIndex (0,1,8),true,(154281/500000)⟩⟩, .regular ⟨.polynomial 27,[293, 15, 260],⟨areaIndex (0,3,5),true,(372067/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 279, 272],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 0,[246, 8, 265],⟨areaIndex (1,4,8),false,(656483/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[246, 9, 263],⟨areaIndex (1,5,8),false,(752349/1000000)⟩⟩, .regular ⟨.polynomial 29,[282, 280, 15],⟨areaIndex (1,4,8),true,(299089/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[214, 8, 265],⟨areaIndex (2,5,8),false,(677753/1000000)⟩⟩, .regular ⟨.polynomial 32,[276, 18, 259],⟨areaIndex (2,5,9),true,(779/2500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(779/2500)⟩, ⟨areaIndex (2,5,8),false,(677753/1000000)⟩, ⟨areaIndex (1,4,8),true,(299089/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(752349/1000000)⟩, ⟨areaIndex (1,4,8),false,(656483/1000000)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩,
   ⟨areaIndex (0,3,5),true,(372067/1000000)⟩, ⟨areaIndex (0,1,8),true,(154281/500000)⟩, ⟨areaIndex (2,3,5),true,(710941/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(130733/1000000)⟩, ⟨areaIndex (2,3,8),true,(136247/1000000)⟩, ⟨areaIndex (5,7,8),true,(126751/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 33,[270, 265, 18],⟨areaIndex (3,4,7),true,(299089/1000000)⟩⟩, .regular ⟨.polynomial 34,[268, 266, 12],⟨areaIndex (3,5,7),true,(312751/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[7, 40, 293, 292, 250],⟨areaIndex (1,2,3),true,(24011/200000)⟩⟩, .regular ⟨.polynomial 6,[0, 272, 293, 283, 27],⟨areaIndex (1,3,9),true,(142317/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 269, 24, 271, 21],⟨areaIndex (2,3,8),true,(68131/500000)⟩⟩, .regular ⟨.polynomial 8,[32, 3, 294, 282, 221],⟨areaIndex (1,5,7),true,(22507/200000)⟩⟩,
   .regular ⟨.polynomial 9,[284, 4, 283, 5, 250],⟨areaIndex (4,5,7),true,(125139/1000000)⟩⟩, .regular ⟨.polynomial 36,[272, 34, 290, 15, 20, 284, 8],⟨areaIndex (1,3,7),true,(133891/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[16, 270, 8, 278, 288, 271, 248],⟨areaIndex (2,4,8),true,(63717/500000)⟩⟩, .regular ⟨.polynomial 19,[4, 0, 279],⟨areaIndex (2,3,4),true,(44587/125000)⟩⟩,
   .regular ⟨.polynomial 40,[226, 5, 277],⟨areaIndex (2,5,8),false,(338869/500000)⟩⟩, .regular ⟨.polynomial 20,[289, 288, 4],⟨areaIndex (2,4,5),true,(311139/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(311139/1000000)⟩, ⟨areaIndex (2,5,8),false,(338869/500000)⟩, ⟨areaIndex (2,3,4),true,(44587/125000)⟩,
   ⟨areaIndex (2,4,8),true,(63717/500000)⟩, ⟨areaIndex (1,3,7),true,(133891/1000000)⟩, ⟨areaIndex (4,5,7),true,(125139/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(22507/200000)⟩, ⟨areaIndex (2,3,8),true,(68131/500000)⟩, ⟨areaIndex (1,3,9),true,(142317/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(24011/200000)⟩, ⟨areaIndex (3,5,7),true,(312751/1000000)⟩, ⟨areaIndex (3,4,7),true,(299089/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 22,[9],⟨areaIndex (1,2,5),true,(24011/200000)⟩⟩, .regular ⟨.polynomial 23,[21],⟨areaIndex (3,4,5),false,(289059/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[4],⟨areaIndex (2,4,5),false,(80413/125000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(688861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[267, 286, 18, 29, 324, 22, 315],⟨areaIndex (0,5,8),true,(18633/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[21, 35, 300, 302, 275, 31],⟨areaIndex (0,4,7),false,(53731/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[21, 29, 301, 12, 15, 26, 13],⟨areaIndex (2,3,7),true,(611/3125)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[22, 30, 302, 13, 310, 19, 28],⟨areaIndex (2,7,9),true,(25133/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[236, 18, 297, 1, 7, 309],⟨areaIndex (1,5,7),true,(112557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[237, 19, 298, 2, 237],⟨areaIndex (3,5,7),false,(7731/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 15, 299, 300, 6, 8],⟨areaIndex (3,4,7),false,(265739/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[12, 34, 35, 300, 333, 331, 30],⟨areaIndex (0,1,7),true,(122579/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(122579/1000000)⟩, ⟨areaIndex (3,4,7),false,(265739/500000)⟩, ⟨areaIndex (3,5,7),false,(7731/12500)⟩,
   ⟨areaIndex (1,5,7),true,(112557/1000000)⟩, ⟨areaIndex (2,7,9),true,(25133/200000)⟩, ⟨areaIndex (2,3,7),true,(611/3125)⟩,
   ⟨areaIndex (0,4,7),false,(53731/100000)⟩, ⟨areaIndex (0,5,8),true,(18633/100000)⟩, ⟨areaIndex (2,3,4),false,(688861/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(80413/125000)⟩, ⟨areaIndex (3,4,5),false,(289059/1000000)⟩, ⟨areaIndex (1,2,5),true,(24011/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 42, 289, 294, 280, 6],⟨areaIndex (0,4,8),false,(321059/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 43, 290, 295, 315, 17],⟨areaIndex (1,3,8),true,(144867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[267, 288, 290, 296, 7, 304, 6],⟨areaIndex (2,7,8),true,(22223/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[268, 289, 291, 297, 25, 20, 287],⟨areaIndex (5,7,8),true,(63377/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 0, 293, 295, 36, 9],⟨areaIndex (2,3,8),true,(136303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 1, 294, 296, 309, 29, 9],⟨areaIndex (2,8,9),true,(65391/500000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 295],⟨areaIndex (2,3,5),true,(142193/200000)⟩⟩, .regular ⟨.polynomial 26,[7, 327, 314],⟨areaIndex (0,1,8),true,(308579/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[332, 15, 299],⟨areaIndex (0,3,5),true,(37233/100000)⟩⟩, .regular ⟨.polynomial 0,[284, 7, 303],⟨areaIndex (1,4,8),false,(328219/500000)⟩⟩,
   .regular ⟨.polynomial 1,[284, 8, 301],⟨areaIndex (1,5,8),false,(47019/62500)⟩⟩, .regular ⟨.polynomial 30,[251, 6, 302],⟨areaIndex (2,5,8),false,(677697/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(677697/1000000)⟩, ⟨areaIndex (1,5,8),false,(47019/62500)⟩, ⟨areaIndex (1,4,8),false,(328219/500000)⟩,
   ⟨areaIndex (0,3,5),true,(37233/100000)⟩, ⟨areaIndex (0,1,8),true,(308579/1000000)⟩, ⟨areaIndex (2,3,5),true,(142193/200000)⟩,
   ⟨areaIndex (2,8,9),true,(65391/500000)⟩, ⟨areaIndex (2,3,8),true,(136303/1000000)⟩, ⟨areaIndex (5,7,8),true,(63377/500000)⟩,
   ⟨areaIndex (2,7,8),true,(22223/200000)⟩, ⟨areaIndex (1,3,8),true,(144867/1000000)⟩, ⟨areaIndex (0,4,8),false,(321059/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 32,[313, 16, 296],⟨areaIndex (2,5,9),true,(62333/200000)⟩⟩, .regular ⟨.polynomial 34,[304, 302, 9],⟨areaIndex (3,5,7),true,(156377/500000)⟩⟩,
   .regular ⟨.polynomial 3,[43, 34, 329, 328, 286],⟨areaIndex (1,2,3),true,(60033/500000)⟩⟩, .regular ⟨.polynomial 6,[0, 308, 329, 319, 23],⟨areaIndex (1,3,9),true,(71161/500000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 305, 21, 307, 18],⟨areaIndex (2,3,8),true,(68153/500000)⟩⟩, .regular ⟨.polynomial 36,[306, 28, 324, 10, 15, 318, 5],⟨areaIndex (1,3,7),true,(837/6250)⟩⟩,
   .regular ⟨.polynomial 14,[11, 304, 5, 312, 322, 305, 282],⟨areaIndex (2,4,8),true,(31861/250000)⟩⟩, .regular ⟨.polynomial 19,[2, 0, 313],⟨areaIndex (2,3,4),true,(1427/4000)⟩⟩,
   .regular ⟨.polynomial 40,[260, 3, 311],⟨areaIndex (2,5,8),false,(338847/500000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (1,2,5),true,(60033/500000)⟩⟩,
   .regular ⟨.polynomial 23,[15],⟨areaIndex (3,4,5),false,(57807/200000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(2573/4000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(2573/4000)⟩, ⟨areaIndex (3,4,5),false,(57807/200000)⟩, ⟨areaIndex (1,2,5),true,(60033/500000)⟩,
   ⟨areaIndex (2,5,8),false,(338847/500000)⟩, ⟨areaIndex (2,3,4),true,(1427/4000)⟩, ⟨areaIndex (2,4,8),true,(31861/250000)⟩,
   ⟨areaIndex (1,3,7),true,(837/6250)⟩, ⟨areaIndex (2,3,8),true,(68153/500000)⟩, ⟨areaIndex (1,3,9),true,(71161/500000)⟩,
   ⟨areaIndex (1,2,3),true,(60033/500000)⟩, ⟨areaIndex (3,5,7),true,(156377/500000)⟩, ⟨areaIndex (2,5,9),true,(62333/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[299, 318, 50, 22, 356, 15, 347],⟨areaIndex (0,5,8),true,(93209/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[15, 67, 332, 334, 307, 24],⟨areaIndex (0,4,7),false,(537261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[15, 22, 333, 29, 11, 19, 9],⟨areaIndex (2,3,7),true,(97771/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[16, 23, 334, 30, 342, 14, 21],⟨areaIndex (2,7,9),true,(31421/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[268, 14, 329, 1, 6, 341],⟨areaIndex (1,5,7),true,(112561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[269, 15, 330, 2, 269],⟨areaIndex (3,5,7),false,(309229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 47, 331, 332, 38, 7],⟨areaIndex (3,4,7),false,(531461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 27, 28, 332, 365, 363, 23],⟨areaIndex (0,1,7),true,(122583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 74, 321, 326, 312, 6],⟨areaIndex (0,4,8),false,(642103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 75, 322, 327, 347, 15],⟨areaIndex (1,3,8),true,(144877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[299, 320, 322, 328, 7, 336, 6],⟨areaIndex (2,7,8),true,(111121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[300, 321, 323, 329, 21, 52, 319],⟨areaIndex (5,7,8),true,(25351/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(25351/200000)⟩, ⟨areaIndex (2,7,8),true,(111121/1000000)⟩, ⟨areaIndex (1,3,8),true,(144877/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(642103/1000000)⟩, ⟨areaIndex (0,1,7),true,(122583/1000000)⟩, ⟨areaIndex (3,4,7),false,(531461/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(309229/500000)⟩, ⟨areaIndex (1,5,7),true,(112561/1000000)⟩, ⟨areaIndex (2,7,9),true,(31421/250000)⟩,
   ⟨areaIndex (2,3,7),true,(97771/500000)⟩, ⟨areaIndex (0,4,7),false,(537261/1000000)⟩, ⟨areaIndex (0,5,8),true,(93209/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 0, 325, 327, 29, 9],⟨areaIndex (2,3,8),true,(27263/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 1, 326, 328, 341, 24, 9],⟨areaIndex (2,8,9),true,(32699/250000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 327],⟨areaIndex (2,3,5),true,(710971/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 359, 346],⟨areaIndex (0,1,8),true,(308583/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[364, 15, 331],⟨areaIndex (0,3,5),true,(186209/500000)⟩⟩, .regular ⟨.polynomial 0,[316, 7, 335],⟨areaIndex (1,4,8),false,(164107/250000)⟩⟩,
   .regular ⟨.polynomial 1,[316, 8, 333],⟨areaIndex (1,5,8),false,(376147/500000)⟩⟩, .regular ⟨.polynomial 30,[283, 6, 334],⟨areaIndex (2,5,8),false,(135537/200000)⟩⟩,
   .regular ⟨.polynomial 32,[345, 16, 328],⟨areaIndex (2,5,9),true,(77921/250000)⟩⟩, .regular ⟨.polynomial 34,[336, 334, 9],⟨areaIndex (3,5,7),true,(62551/200000)⟩⟩,
   .regular ⟨.polynomial 3,[75, 30, 361, 360, 318],⟨areaIndex (1,2,3),true,(120067/1000000)⟩⟩, .regular ⟨.polynomial 9,[349, 1, 348, 70, 315],⟨areaIndex (4,5,7),true,(6257/50000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(6257/50000)⟩, ⟨areaIndex (1,2,3),true,(120067/1000000)⟩, ⟨areaIndex (3,5,7),true,(62551/200000)⟩,
   ⟨areaIndex (2,5,9),true,(77921/250000)⟩, ⟨areaIndex (2,5,8),false,(135537/200000)⟩, ⟨areaIndex (1,5,8),false,(376147/500000)⟩,
   ⟨areaIndex (1,4,8),false,(164107/250000)⟩, ⟨areaIndex (0,3,5),true,(186209/500000)⟩, ⟨areaIndex (0,1,8),true,(308583/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(710971/1000000)⟩, ⟨areaIndex (2,8,9),true,(32699/250000)⟩, ⟨areaIndex (2,3,8),true,(27263/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 36,[337, 26, 355, 9, 14, 349, 4],⟨areaIndex (1,3,7),true,(66963/500000)⟩⟩, .regular ⟨.polynomial 14,[10, 335, 4, 343, 353, 336, 313],⟨areaIndex (2,4,8),true,(127447/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 0, 344],⟨areaIndex (2,3,4),true,(178381/500000)⟩⟩, .regular ⟨.polynomial 20,[353, 352, 3],⟨areaIndex (2,4,5),true,(15557/50000)⟩⟩,
   .regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(120067/1000000)⟩⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (3,4,5),false,(289029/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,4,5),false,(321619/500000)⟩⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,4),false,(34443/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[331, 350, 82, 22, 388, 15, 379],⟨areaIndex (0,5,8),true,(186447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[15, 99, 364, 366, 339, 24],⟨areaIndex (0,4,7),false,(537249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[15, 22, 365, 29, 11, 19, 21],⟨areaIndex (2,3,7),true,(97773/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[16, 23, 366, 30, 374, 14, 21],⟨areaIndex (2,7,9),true,(125689/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(125689/1000000)⟩, ⟨areaIndex (2,3,7),true,(97773/500000)⟩, ⟨areaIndex (0,4,7),false,(537249/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(186447/1000000)⟩, ⟨areaIndex (2,3,4),false,(34443/50000)⟩, ⟨areaIndex (2,4,5),false,(321619/500000)⟩,
   ⟨areaIndex (3,4,5),false,(289029/1000000)⟩, ⟨areaIndex (1,2,5),true,(120067/1000000)⟩, ⟨areaIndex (2,4,5),true,(15557/50000)⟩,
   ⟨areaIndex (2,3,4),true,(178381/500000)⟩, ⟨areaIndex (2,4,8),true,(127447/1000000)⟩, ⟨areaIndex (1,3,7),true,(66963/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[300, 14, 361, 1, 300],⟨areaIndex (3,5,7),false,(309227/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[6, 13, 362, 363, 5, 7],⟨areaIndex (3,4,7),false,(8304/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[18, 26, 27, 363, 396, 394, 22],⟨areaIndex (0,1,7),true,(15323/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[1, 105, 352, 357, 343, 5],⟨areaIndex (0,4,8),false,(642099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 106, 353, 358, 378, 15],⟨areaIndex (1,3,8),true,(144879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,4, true⟩,[3, 107, 354, 359, 3],⟨areaIndex (3,4,8),false,(325367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[4, 108, 355, 360, 4],⟨areaIndex (4,7,8),false,(21591/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[332, 353, 355, 361, 8, 369, 7],⟨areaIndex (2,7,8),true,(55561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[7, 32, 357, 359, 29, 9],⟨areaIndex (2,3,8),true,(136317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,7, false⟩,[8, 33, 358, 360, 337, 370],⟨areaIndex (2,7,8),false,(151983/500000)⟩⟩,
   .regular ⟨.polynomial 25,[2, 359],⟨areaIndex (2,3,5),true,(177743/250000)⟩⟩, .regular ⟨.polynomial 41,[8, 396, 22],⟨areaIndex (0,1,3),true,(34951/100000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(34951/100000)⟩, ⟨areaIndex (2,3,5),true,(177743/250000)⟩, ⟨areaIndex (2,7,8),false,(151983/500000)⟩,
   ⟨areaIndex (2,3,8),true,(136317/1000000)⟩, ⟨areaIndex (2,7,8),true,(55561/500000)⟩, ⟨areaIndex (4,7,8),false,(21591/62500)⟩,
   ⟨areaIndex (3,4,8),false,(325367/1000000)⟩, ⟨areaIndex (1,3,8),true,(144879/1000000)⟩, ⟨areaIndex (0,4,8),false,(642099/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(15323/125000)⟩, ⟨areaIndex (3,4,7),false,(8304/15625)⟩, ⟨areaIndex (3,5,7),false,(309227/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 26,[9, 392, 379],⟨areaIndex (0,1,8),true,(38573/125000)⟩⟩, .regular ⟨.polynomial 27,[397, 16, 364],⟨areaIndex (0,3,5),true,(372447/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[349, 9, 368],⟨areaIndex (1,4,8),false,(328213/500000)⟩⟩, .regular ⟨.polynomial 1,[349, 10, 366],⟨areaIndex (1,5,8),false,(188073/250000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 383, 118],⟨areaIndex (1,4,7),false,(450337/1000000)⟩⟩, .regular ⟨.polynomial 30,[317, 8, 368],⟨areaIndex (2,5,8),false,(677683/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[379, 18, 362],⟨areaIndex (2,5,9),true,(311689/1000000)⟩⟩, .regular ⟨.polynomial 6,[32, 372, 393, 383, 23],⟨areaIndex (1,3,9),true,(142323/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[369, 27, 387, 9, 15, 381, 2],⟨areaIndex (1,3,7),true,(133927/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 368, 7, 107, 413, 375, 355],⟨areaIndex (0,4,8),true,(77031/500000)⟩⟩,
   .regular ⟨.polynomial 43,[406, 0, 376],⟨areaIndex (0,3,4),true,(170031/500000)⟩⟩, .regular ⟨.polynomial 23,[12],⟨areaIndex (3,4,5),false,(72257/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(72257/250000)⟩, ⟨areaIndex (0,3,4),true,(170031/500000)⟩, ⟨areaIndex (0,4,8),true,(77031/500000)⟩,
   ⟨areaIndex (1,3,7),true,(133927/1000000)⟩, ⟨areaIndex (1,3,9),true,(142323/1000000)⟩, ⟨areaIndex (2,5,9),true,(311689/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(677683/1000000)⟩, ⟨areaIndex (1,4,7),false,(450337/1000000)⟩, ⟨areaIndex (1,5,8),false,(188073/250000)⟩,
   ⟨areaIndex (1,4,8),false,(328213/500000)⟩, ⟨areaIndex (0,3,5),true,(372447/1000000)⟩, ⟨areaIndex (0,1,8),true,(38573/125000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[359, 378, 110, 19, 416, 10, 407],⟨areaIndex (0,5,8),true,(186457/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,3, false⟩,[10, 127, 392, 394, 368, 2, 409],⟨areaIndex (0,3,7),false,(50083/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[11, 128, 393, 395, 368, 22],⟨areaIndex (0,4,7),false,(268623/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 51, 19, 388, 421, 419, 14],⟨areaIndex (0,1,7),true,(24517/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, false⟩,[26, 130, 377, 382, 368, 1],⟨areaIndex (0,4,8),false,(321049/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[354, 375, 377, 383, 18, 37, 10],⟨areaIndex (2,5,8),true,(364793/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[2, 415, 9],⟨areaIndex (0,1,3),true,(43689/125000)⟩⟩, .regular ⟨.polynomial 26,[3, 411, 398],⟨areaIndex (0,1,8),true,(61717/200000)⟩⟩,
   .regular ⟨.polynomial 27,[416, 7, 383],⟨areaIndex (0,3,5),true,(372457/1000000)⟩⟩, .regular ⟨.polynomial 3,[122, 13, 408, 407, 365],⟨areaIndex (1,2,3),true,(30017/250000)⟩⟩,
   .regular ⟨.polynomial 42,[3, 381, 1, 120, 426, 388, 368],⟨areaIndex (0,4,8),true,(30813/200000)⟩⟩, .regular ⟨.polynomial 43,[419, 0, 389],⟨areaIndex (0,3,4),true,(68013/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(68013/200000)⟩, ⟨areaIndex (0,4,8),true,(30813/200000)⟩, ⟨areaIndex (1,2,3),true,(30017/250000)⟩,
   ⟨areaIndex (0,3,5),true,(372457/1000000)⟩, ⟨areaIndex (0,1,8),true,(61717/200000)⟩, ⟨areaIndex (0,1,3),true,(43689/125000)⟩,
   ⟨areaIndex (2,5,8),true,(364793/1000000)⟩, ⟨areaIndex (0,4,8),false,(321049/500000)⟩, ⟨areaIndex (0,1,7),true,(24517/200000)⟩,
   ⟨areaIndex (0,4,7),false,(268623/500000)⟩, ⟨areaIndex (0,3,7),false,(50083/100000)⟩, ⟨areaIndex (0,5,8),true,(186457/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 22,[2],⟨areaIndex (1,2,5),true,(30017/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[372, 391, 123, 32, 429, 4, 420],⟨areaIndex (0,5,8),true,(9323/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[22, 62, 405, 69, 4, 27, 29],⟨areaIndex (2,3,7),true,(48887/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[339, 53, 400, 0, 339],⟨areaIndex (3,5,7),false,(154613/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[340, 391, 10, 31, 6, 374],⟨areaIndex (1,3,8),false,(59761/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,5,7, true⟩,[1, 65, 390, 392, 1],⟨areaIndex (5,7,8),false,(108113/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(108113/250000)⟩, ⟨areaIndex (1,3,8),false,(59761/125000)⟩, ⟨areaIndex (3,5,7),false,(154613/250000)⟩,
   ⟨areaIndex (2,3,7),true,(48887/250000)⟩, ⟨areaIndex (0,5,8),true,(9323/50000)⟩, ⟨areaIndex (1,2,5),true,(30017/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(156892810259/200000000000)⟩, ⟨areaIndex (0,1,8),true,(61717/200000)⟩, ⟨areaIndex (0,3,4),true,(68013/200000)⟩,
   ⟨areaIndex (0,3,5),true,(372457/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),false,(50083/100000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(30813/200000)⟩,
   ⟨areaIndex (0,4,8),false,(321049/500000)⟩, ⟨areaIndex (0,5,8),true,(9323/50000)⟩, ⟨areaIndex (1,2,5),true,(30017/250000)⟩,
   ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (1,2,7),false,(243812771739/500000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,7),true,(133927/1000000)⟩, ⟨areaIndex (1,3,8),true,(144879/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(59761/125000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,4,5),false,(112303/200000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),false,(450337/1000000)⟩, ⟨areaIndex (1,4,8),true,(299089/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(188073/250000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(177743/250000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(48887/250000)⟩, ⟨areaIndex (2,3,7),false,(454701991117/1000000000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(364793/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(677683/1000000)⟩, ⟨areaIndex (2,7,8),true,(55561/500000)⟩, ⟨areaIndex (2,7,8),false,(151983/500000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(72257/250000)⟩, ⟨areaIndex (3,4,7),true,(299089/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),false,(325367/1000000)⟩, ⟨areaIndex (3,5,7),true,(62551/200000)⟩,
   ⟨areaIndex (3,5,7),false,(154613/250000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(113089/1000000)⟩, ⟨areaIndex (4,7,8),false,(21591/62500)⟩, ⟨areaIndex (5,7,8),false,(108113/250000)⟩]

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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmmphStage2
