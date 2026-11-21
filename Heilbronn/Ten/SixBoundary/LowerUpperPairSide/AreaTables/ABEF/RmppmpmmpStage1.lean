module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(570847/1000000)), ((21139/200000),(580603/1000000)), ((406669/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((241597/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(181481/250000)), ((212863/1000000),(28101/40000)), ((76939/200000),(907/1000)), ((39889/100000),(871227/1000000)), ((159939/200000),(1)), ((119863/1000000),(596649/1000000))]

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
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (0,2,8) true,
   Bracket.fact (1,5,8) false, Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(386453418063/500000000000)⟩, ⟨areaIndex (2,3,5),false,(962179783/1000000000)⟩, ⟨areaIndex (1,5,9),false,(191473563211/200000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(293619/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(296796724877/500000000000)⟩, ⟨areaIndex (0,2,8),false,(39128316413/50000000000)⟩,
   ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(867191753281/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(292913859303/500000000000)⟩,
   ⟨areaIndex (0,1,8),false,(34607987907/50000000000)⟩, ⟨areaIndex (0,1,4),false,(116878113969/200000000000)⟩, ⟨areaIndex (0,1,3),false,(766018440259/1000000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (386453418063/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (962179783/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (191473563211/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (293619/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (296796724877/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (39128316413/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (846296644443/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (867191753281/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (292913859303/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (34607987907/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (116878113969/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (766018440259/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,3,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,4,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,1,4,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 1 4 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 2 4 5 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 5 1 3 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 7 1 4 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 2 0 4 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 8 2 3 5 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 4 9 0 1 3 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,4,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,4,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,8,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,4,5,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((-1),[(0,1,8),(0,8,9)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,3,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,2,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,5,8) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,4,5) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,4,9) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨1,3,4,7,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 0 3 1 4 7 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 1 8 0 3 7 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 4 9 1 3 7 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,4,7,8)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 0 7 1 2 4 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 7 8 1 3 4 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,7,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 50],⟨areaIndex (4,7,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 50, 21],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 50, 21],⟨areaIndex (0,4,8),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 45, 28],⟨areaIndex (1,5,8),false,(804171/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 43, 23],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 5,[69, 48, 66, 52, 22],⟨areaIndex (1,2,5),true,(95547/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[70, 44, 68, 51, 13],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩, .regular ⟨.polynomial 7,[53, 48, 52, 51, 10],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[70, 27, 59, 47, 11],⟨areaIndex (0,4,8),true,(227501/1000000)⟩⟩, .regular ⟨.polynomial 9,[53, 28, 48, 36, 12],⟨areaIndex (3,4,8),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 36, 53, 41, 11],⟨areaIndex (1,5,7),true,(1481/15625)⟩⟩, .regular ⟨.polynomial 11,[66, 31, 60, 39, 9],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (1,5,7),true,(1481/15625)⟩, ⟨areaIndex (3,4,8),true,(101183/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(227501/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩,
   ⟨areaIndex (1,2,5),true,(95547/1000000)⟩, ⟨areaIndex (1,8,9),false,(104461/200000)⟩, ⟨areaIndex (1,5,8),false,(804171/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(508137/1000000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩, ⟨areaIndex (4,7,8),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[69, 31, 60, 44, 9],⟨areaIndex (2,8,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 13,[52, 37, 50, 3, 12],⟨areaIndex (1,3,8),true,(25229/200000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 33, 62, 52, 22],⟨areaIndex (1,8,9),true,(230123/1000000)⟩⟩, .regular ⟨.polynomial 15,[60, 42, 53, 50, 15],⟨areaIndex (1,3,9),true,(18939/200000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 69, 35, 79, 54, 70, 11],⟨areaIndex (0,3,4),true,(161141/500000)⟩⟩, .regular ⟨.polynomial 17,[51, 72, 48, 0, 50, 73, 30],⟨areaIndex (4,5,7),true,(94403/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 79, 57, 74, 4, 70, 24],⟨areaIndex (0,5,8),true,(2767/25000)⟩⟩, .regular ⟨.polynomial 19,[58, 68, 38, 79, 57, 69, 14],⟨areaIndex (0,4,7),true,(11863/62500)⟩⟩,
   .regular ⟨.polynomial 20,[11, 65, 39, 84, 68, 66, 28],⟨areaIndex (1,2,8),true,(122307/1000000)⟩⟩, .regular ⟨.polynomial 21,[57, 58, 47, 0, 52, 7, 17],⟨areaIndex (2,3,7),true,(429/3125)⟩⟩,
   .regular ⟨.polynomial 22,[85, 41, 76, 60, 81, 49, 30],⟨areaIndex (1,3,8),true,(132293/1000000)⟩⟩, .regular ⟨.polynomial 23,[81, 78, 1],⟨areaIndex (0,2,3),true,(4041/12500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(4041/12500)⟩, ⟨areaIndex (1,3,8),true,(132293/1000000)⟩, ⟨areaIndex (2,3,7),true,(429/3125)⟩,
   ⟨areaIndex (1,2,8),true,(122307/1000000)⟩, ⟨areaIndex (0,4,7),true,(11863/62500)⟩, ⟨areaIndex (0,5,8),true,(2767/25000)⟩,
   ⟨areaIndex (4,5,7),true,(94403/1000000)⟩, ⟨areaIndex (0,3,4),true,(161141/500000)⟩, ⟨areaIndex (1,3,9),true,(18939/200000)⟩,
   ⟨areaIndex (1,8,9),true,(230123/1000000)⟩, ⟨areaIndex (1,3,8),true,(25229/200000)⟩, ⟨areaIndex (2,8,9),true,(51063/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[78, 5, 49],⟨areaIndex (0,3,5),true,(7417/25000)⟩⟩, .regular ⟨.polynomial 25,[80, 74, 13],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 34, 75],⟨areaIndex (4,7,9),false,(597329/1000000)⟩⟩, .regular ⟨.polynomial 27,[18, 35, 46],⟨areaIndex (0,8,9),false,(139909/250000)⟩⟩,
   .regular ⟨.polynomial 28,[31, 13, 47],⟨areaIndex (1,4,8),false,(285591/500000)⟩⟩, .regular ⟨.polynomial 29,[18, 66, 47],⟨areaIndex (1,5,8),true,(17549/62500)⟩⟩,
   .regular ⟨.polynomial 30,[63, 61, 12],⟨areaIndex (2,4,5),true,(280403/1000000)⟩⟩, .regular ⟨.polynomial 31,[63, 18, 50],⟨areaIndex (2,4,9),true,(144063/500000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [91, 4] ⟨areaIndex (0,1,9),true,(31593/250000)⟩, .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [92, 4] ⟨areaIndex (0,1,4),true,(123223/1000000)⟩,
   .regular ⟨.polynomial 34,[26],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 35,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (0,1,4),true,(123223/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(31593/250000)⟩, ⟨areaIndex (2,4,9),true,(144063/500000)⟩, ⟨areaIndex (2,4,5),true,(280403/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(17549/62500)⟩, ⟨areaIndex (1,4,8),false,(285591/500000)⟩, ⟨areaIndex (0,8,9),false,(139909/250000)⟩,
   ⟨areaIndex (4,7,9),false,(597329/1000000)⟩, ⟨areaIndex (0,3,9),true,(144063/500000)⟩, ⟨areaIndex (0,3,5),true,(7417/25000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[72],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 36,[6],⟨areaIndex (2,3,4),false,(719597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[53, 75, 88, 98, 12, 22, 61],⟨areaIndex (3,7,9),true,(23889/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[50, 69, 89, 97, 91, 8, 61],⟨areaIndex (4,5,7),true,(11527/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[49, 65, 21, 94, 16, 76],⟨areaIndex (2,3,8),true,(107491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[49, 61, 90, 21, 105, 87, 86],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[50, 61, 90, 33, 58, 56],⟨areaIndex (0,1,8),false,(523471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[51, 62, 91, 34, 9, 46],⟨areaIndex (1,4,8),false,(503297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[52, 63, 92, 35, 105, 48, 46],⟨areaIndex (1,5,8),false,(729051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[53, 64, 93, 36, 12, 83],⟨areaIndex (1,8,9),true,(58337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[52, 36, 85, 23, 107, 21, 98],⟨areaIndex (0,5,8),true,(78271/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[53, 37, 86, 24, 92, 82, 15],⟨areaIndex (2,8,9),true,(15233/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(15233/125000)⟩, ⟨areaIndex (0,5,8),true,(78271/500000)⟩, ⟨areaIndex (1,8,9),true,(58337/250000)⟩,
   ⟨areaIndex (1,5,8),false,(729051/1000000)⟩, ⟨areaIndex (1,4,8),false,(503297/1000000)⟩, ⟨areaIndex (0,1,8),false,(523471/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (2,3,8),true,(107491/1000000)⟩, ⟨areaIndex (4,5,7),true,(11527/100000)⟩,
   ⟨areaIndex (3,7,9),true,(23889/200000)⟩, ⟨areaIndex (2,3,4),false,(719597/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[53, 73, 18, 25, 13, 12],⟨areaIndex (2,5,8),false,(86391/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 70, 86, 89, 93, 26],⟨areaIndex (1,3,7),true,(152683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[6, 71, 87, 90, 95, 18, 2],⟨areaIndex (2,7,9),true,(134389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[54, 70, 5, 90, 115, 63, 61],⟨areaIndex (0,2,8),false,(334891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[55, 71, 6, 91, 18, 103],⟨areaIndex (0,4,8),true,(57331/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[56, 72, 7, 92, 20, 61],⟨areaIndex (0,8,9),false,(500889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 72, 91, 43, 46, 90, 13],⟨areaIndex (2,3,7),true,(22203/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[19, 81, 86, 0, 20, 98],⟨areaIndex (1,5,7),true,(25571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[20, 82, 87, 1, 18, 19],⟨areaIndex (3,4,7),false,(112963/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[21, 83, 88, 2, 21],⟨areaIndex (3,5,7),false,(79547/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 76, 88, 89, 122, 119, 117],⟨areaIndex (0,1,7),true,(29507/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 80, 83, 49, 103, 9],⟨areaIndex (1,3,8),true,(141623/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(141623/1000000)⟩, ⟨areaIndex (0,1,7),true,(29507/250000)⟩, ⟨areaIndex (3,5,7),false,(79547/125000)⟩,
   ⟨areaIndex (3,4,7),false,(112963/200000)⟩, ⟨areaIndex (1,5,7),true,(25571/250000)⟩, ⟨areaIndex (2,3,7),true,(22203/125000)⟩,
   ⟨areaIndex (0,8,9),false,(500889/1000000)⟩, ⟨areaIndex (0,4,8),true,(57331/250000)⟩, ⟨areaIndex (0,2,8),false,(334891/500000)⟩,
   ⟨areaIndex (2,7,9),true,(134389/1000000)⟩, ⟨areaIndex (1,3,7),true,(152683/1000000)⟩, ⟨areaIndex (2,5,8),false,(86391/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 81, 84, 50, 95, 28, 9],⟨areaIndex (2,8,9),true,(132543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 79, 85, 86, 97, 6],⟨areaIndex (2,3,8),true,(127379/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 112, 99],⟨areaIndex (0,1,8),true,(76007/250000)⟩⟩, .regular ⟨.polynomial 38,[117, 10, 53],⟨areaIndex (0,3,4),true,(423507/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[118, 17, 89],⟨areaIndex (0,3,5),true,(171271/500000)⟩⟩, .regular ⟨.polynomial 40,[120, 114, 26],⟨areaIndex (0,3,9),true,(61089/200000)⟩⟩,
   .regular ⟨.polynomial 41,[24, 106, 99],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 104, 85],⟨areaIndex (1,5,8),true,(72071/250000)⟩⟩,
   .regular ⟨.polynomial 43,[101, 99, 28],⟨areaIndex (2,4,5),true,(30127/100000)⟩⟩, .regular ⟨.polynomial 44,[101, 8, 88],⟨areaIndex (2,4,9),true,(318543/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 54, 115, 114, 73],⟨areaIndex (1,2,3),true,(103793/1000000)⟩⟩, .regular ⟨.polynomial 45,[115, 108, 11, 111, 27],⟨areaIndex (1,3,7),true,(154407/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(154407/1000000)⟩, ⟨areaIndex (1,2,3),true,(103793/1000000)⟩, ⟨areaIndex (2,4,9),true,(318543/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(30127/100000)⟩, ⟨areaIndex (1,5,8),true,(72071/250000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(61089/200000)⟩, ⟨areaIndex (0,3,5),true,(171271/500000)⟩, ⟨areaIndex (0,3,4),true,(423507/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(76007/250000)⟩, ⟨areaIndex (2,3,8),true,(127379/1000000)⟩, ⟨areaIndex (2,8,9),true,(132543/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[1, 99, 116, 107, 34],⟨areaIndex (1,3,9),true,(20621/200000)⟩⟩, .regular ⟨.polynomial 47,[117, 97, 1, 63, 16],⟨areaIndex (1,3,8),true,(35483/250000)⟩⟩,
   .regular ⟨.polynomial 48,[114, 128, 111, 10, 113, 129, 91],⟨areaIndex (4,7,8),true,(4829/50000)⟩⟩, .regular ⟨.polynomial 19,[114, 124, 94, 16, 113, 125, 70],⟨areaIndex (0,4,7),true,(38853/200000)⟩⟩,
   .regular ⟨.polynomial 49,[131, 30, 125, 2, 10, 113, 33],⟨areaIndex (3,7,9),true,(120937/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 96, 101, 115, 114, 104, 50],⟨areaIndex (1,3,8),true,(14657/100000)⟩⟩,
   .regular ⟨.polynomial 25,[133, 127, 1],⟨areaIndex (0,3,9),true,(306937/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 87, 128],⟨areaIndex (4,7,9),false,(74109/125000)⟩⟩,
   .regular ⟨.polynomial 51,[120, 117, 5],⟨areaIndex (1,4,8),true,(14129/50000)⟩⟩, .regular ⟨.polynomial 28,[0, 84, 100],⟨areaIndex (1,8,9),false,(20749/40000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [19, 28] ⟨areaIndex (0,1,9),true,(155167/1000000)⟩, .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [20, 39] ⟨areaIndex (0,1,4),true,(154451/1000000)⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(154451/1000000)⟩, ⟨areaIndex (0,1,9),true,(155167/1000000)⟩, ⟨areaIndex (1,8,9),false,(20749/40000)⟩,
   ⟨areaIndex (1,4,8),true,(14129/50000)⟩, ⟨areaIndex (4,7,9),false,(74109/125000)⟩, ⟨areaIndex (0,3,9),true,(306937/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(14657/100000)⟩, ⟨areaIndex (3,7,9),true,(120937/1000000)⟩, ⟨areaIndex (0,4,7),true,(38853/200000)⟩,
   ⟨areaIndex (4,7,8),true,(4829/50000)⟩, ⟨areaIndex (1,3,8),true,(35483/250000)⟩, ⟨areaIndex (1,3,9),true,(20621/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 34,[13],⟨areaIndex (1,2,5),true,(103793/1000000)⟩⟩, .regular ⟨.polynomial 36,[16],⟨areaIndex (2,3,4),false,(69873/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[43, 123, 136, 27, 7, 13, 109],⟨areaIndex (3,7,9),true,(132803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[44, 124, 137, 28, 138, 125, 106],⟨areaIndex (4,7,9),true,(306547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[36, 118, 138, 146, 140, 19, 110],⟨areaIndex (4,5,7),true,(60959/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[97, 1, 138, 13, 153, 22, 134],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[98, 109, 138, 37, 6, 93],⟨areaIndex (1,4,8),false,(499997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[99, 110, 139, 38, 8, 129],⟨areaIndex (1,8,9),true,(236391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[98, 82, 11, 14, 153, 27, 144],⟨areaIndex (0,5,8),true,(171849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[98, 118, 25, 15, 8, 57],⟨areaIndex (2,5,8),false,(135561/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[3, 19, 131, 134, 138, 16],⟨areaIndex (1,3,7),true,(78173/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[4, 20, 132, 135, 140, 25, 34],⟨areaIndex (2,7,9),true,(71153/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(71153/500000)⟩, ⟨areaIndex (1,3,7),true,(78173/500000)⟩, ⟨areaIndex (2,5,8),false,(135561/200000)⟩,
   ⟨areaIndex (0,5,8),true,(171849/1000000)⟩, ⟨areaIndex (1,8,9),true,(236391/1000000)⟩, ⟨areaIndex (1,4,8),false,(499997/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (4,5,7),true,(60959/500000)⟩, ⟨areaIndex (4,7,9),true,(306547/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(132803/1000000)⟩, ⟨areaIndex (2,3,4),false,(69873/100000)⟩, ⟨areaIndex (1,2,5),true,(103793/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[99, 115, 4, 15, 160, 108, 106],⟨areaIndex (0,2,8),false,(66877/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[100, 116, 5, 16, 13, 148],⟨areaIndex (0,4,8),true,(235349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[101, 117, 6, 17, 15, 106],⟨areaIndex (0,8,9),false,(123593/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[102, 118, 7, 18, 143, 126],⟨areaIndex (3,4,8),true,(20311/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[55, 118, 137, 44, 29, 136, 38],⟨areaIndex (2,3,7),true,(18239/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[65, 127, 132, 0, 16, 144],⟨areaIndex (1,5,7),true,(103087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[66, 128, 133, 1, 16, 65],⟨areaIndex (3,4,7),false,(548111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[67, 129, 134, 2, 67],⟨areaIndex (3,5,7),false,(63161/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 122, 134, 135, 168, 165, 41],⟨areaIndex (0,1,7),true,(60977/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 30, 129, 5, 149, 10],⟨areaIndex (1,3,8),true,(146721/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 31, 130, 6, 141, 36, 10],⟨areaIndex (2,8,9),true,(35101/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 125, 131, 132, 143, 6],⟨areaIndex (2,3,8),true,(64521/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(64521/500000)⟩, ⟨areaIndex (2,8,9),true,(35101/250000)⟩, ⟨areaIndex (1,3,8),true,(146721/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(60977/500000)⟩, ⟨areaIndex (3,5,7),false,(63161/100000)⟩, ⟨areaIndex (3,4,7),false,(548111/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(103087/1000000)⟩, ⟨areaIndex (2,3,7),true,(18239/100000)⟩, ⟨areaIndex (3,4,8),true,(20311/200000)⟩,
   ⟨areaIndex (0,8,9),false,(123593/250000)⟩, ⟨areaIndex (0,4,8),true,(235349/1000000)⟩, ⟨areaIndex (0,2,8),false,(66877/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 0,[158, 33],⟨areaIndex (0,4,9),true,(69643/100000)⟩⟩, .regular ⟨.polynomial 37,[4, 159, 146],⟨areaIndex (0,1,8),true,(153977/500000)⟩⟩,
   .regular ⟨.polynomial 38,[164, 12, 10],⟨areaIndex (0,3,4),true,(26869/62500)⟩⟩, .regular ⟨.polynomial 39,[165, 18, 136],⟨areaIndex (0,3,5),true,(357849/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[167, 161, 25],⟨areaIndex (0,3,9),true,(318803/1000000)⟩⟩, .regular ⟨.polynomial 41,[23, 153, 146],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 151, 132],⟨areaIndex (1,5,8),true,(289087/1000000)⟩⟩, .regular ⟨.polynomial 43,[148, 146, 26],⟨areaIndex (2,4,5),true,(153959/500000)⟩⟩,
   .regular ⟨.polynomial 44,[148, 9, 135],⟨areaIndex (2,4,9),true,(81601/250000)⟩⟩, .regular ⟨.polynomial 7,[3, 44, 162, 161, 120],⟨areaIndex (1,2,3),true,(106841/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[162, 155, 12, 158, 27],⟨areaIndex (1,3,7),true,(1251/8000)⟩⟩, .regular ⟨.polynomial 46,[1, 146, 163, 154, 33],⟨areaIndex (1,3,9),true,(10659/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(10659/100000)⟩, ⟨areaIndex (1,3,7),true,(1251/8000)⟩, ⟨areaIndex (1,2,3),true,(106841/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(81601/250000)⟩, ⟨areaIndex (2,4,5),true,(153959/500000)⟩, ⟨areaIndex (1,5,8),true,(289087/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(30073/100000)⟩, ⟨areaIndex (0,3,9),true,(318803/1000000)⟩, ⟨areaIndex (0,3,5),true,(357849/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(26869/62500)⟩, ⟨areaIndex (0,1,8),true,(153977/500000)⟩, ⟨areaIndex (0,4,9),true,(69643/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 8,[36, 139, 11, 39, 123],⟨areaIndex (0,4,8),true,(236117/1000000)⟩⟩, .regular ⟨.polynomial 48,[161, 175, 158, 10, 40, 176, 138],⟨areaIndex (4,7,8),true,(97791/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 171, 5, 17, 167, 46, 125],⟨areaIndex (0,2,7),true,(47993/500000)⟩⟩, .regular ⟨.polynomial 19,[42, 172, 142, 18, 161, 173, 41],⟨areaIndex (0,4,7),true,(196951/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 143, 148, 162, 161, 151, 44],⟨areaIndex (1,3,8),true,(147981/1000000)⟩⟩, .regular ⟨.polynomial 53,[152, 162, 163, 149, 5, 3, 131],⟨areaIndex (7,8,9),true,(11687/125000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 134, 175],⟨areaIndex (4,7,9),false,(295093/500000)⟩⟩, .regular ⟨.polynomial 54,[177, 176, 1],⟨areaIndex (0,8,9),true,(34937/125000)⟩⟩,
   .regular ⟨.polynomial 51,[168, 165, 6],⟨areaIndex (1,4,8),true,(283791/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 132, 148],⟨areaIndex (1,8,9),false,(258757/500000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [20, 31] ⟨areaIndex (0,1,9),true,(159133/1000000)⟩, .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [21, 40] ⟨areaIndex (0,1,4),true,(157439/1000000)⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(157439/1000000)⟩, ⟨areaIndex (0,1,9),true,(159133/1000000)⟩, ⟨areaIndex (1,8,9),false,(258757/500000)⟩,
   ⟨areaIndex (1,4,8),true,(283791/1000000)⟩, ⟨areaIndex (0,8,9),true,(34937/125000)⟩, ⟨areaIndex (4,7,9),false,(295093/500000)⟩,
   ⟨areaIndex (7,8,9),true,(11687/125000)⟩, ⟨areaIndex (1,3,8),true,(147981/1000000)⟩, ⟨areaIndex (0,4,7),true,(196951/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(47993/500000)⟩, ⟨areaIndex (4,7,8),true,(97791/1000000)⟩, ⟨areaIndex (0,4,8),true,(236117/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 34,[14],⟨areaIndex (1,2,5),true,(106841/1000000)⟩⟩, .regular ⟨.polynomial 36,[17],⟨areaIndex (2,3,4),false,(346041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[91, 171, 184, 29, 21, 14, 157],⟨areaIndex (3,7,9),true,(13553/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[92, 172, 185, 30, 26, 173, 154],⟨areaIndex (4,7,9),true,(306979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[39, 166, 186, 13, 188, 20, 158],⟨areaIndex (4,5,7),true,(61443/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[145, 1, 186, 13, 201, 23, 182],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[146, 157, 10, 17, 154, 152],⟨areaIndex (0,1,8),false,(52347/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[147, 158, 11, 18, 7, 142],⟨areaIndex (1,4,8),false,(499177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[148, 159, 12, 19, 201, 144, 142],⟨areaIndex (1,5,8),false,(728843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[149, 160, 13, 20, 10, 179],⟨areaIndex (1,8,9),true,(237201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[148, 42, 13, 17, 203, 30, 194],⟨areaIndex (0,5,8),true,(44261/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[148, 168, 28, 18, 10, 107],⟨areaIndex (2,5,8),false,(338113/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(338113/500000)⟩, ⟨areaIndex (0,5,8),true,(44261/250000)⟩, ⟨areaIndex (1,8,9),true,(237201/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(728843/1000000)⟩, ⟨areaIndex (1,4,8),false,(499177/1000000)⟩, ⟨areaIndex (0,1,8),false,(52347/100000)⟩,
   ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (4,5,7),true,(61443/500000)⟩, ⟨areaIndex (4,7,9),true,(306979/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(13553/100000)⟩, ⟨areaIndex (2,3,4),false,(346041/500000)⟩, ⟨areaIndex (1,2,5),true,(106841/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 22, 181, 184, 188, 19],⟨areaIndex (1,3,7),true,(78433/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[5, 23, 182, 185, 190, 28, 38],⟨areaIndex (2,7,9),true,(36329/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[149, 165, 4, 17, 210, 158, 156],⟨areaIndex (0,2,8),false,(167107/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[150, 166, 5, 18, 15, 38],⟨areaIndex (0,4,8),true,(237371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[151, 167, 6, 19, 17, 156],⟨areaIndex (0,8,9),false,(492767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[152, 168, 7, 20, 193, 176],⟨areaIndex (3,4,8),true,(101681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 168, 187, 48, 32, 186, 42],⟨areaIndex (2,3,7),true,(92451/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[115, 177, 182, 0, 18, 194],⟨areaIndex (1,5,7),true,(13003/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[116, 178, 183, 1, 18, 115],⟨areaIndex (3,4,7),false,(135603/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[117, 179, 184, 2, 117],⟨areaIndex (3,5,7),false,(314549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 172, 184, 185, 218, 215, 44],⟨areaIndex (0,1,7),true,(61281/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 33, 179, 5, 199, 10],⟨areaIndex (1,3,8),true,(37099/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(37099/250000)⟩, ⟨areaIndex (0,1,7),true,(61281/500000)⟩, ⟨areaIndex (3,5,7),false,(314549/500000)⟩,
   ⟨areaIndex (3,4,7),false,(135603/250000)⟩, ⟨areaIndex (1,5,7),true,(13003/125000)⟩, ⟨areaIndex (2,3,7),true,(92451/500000)⟩,
   ⟨areaIndex (3,4,8),true,(101681/1000000)⟩, ⟨areaIndex (0,8,9),false,(492767/1000000)⟩, ⟨areaIndex (0,4,8),true,(237371/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(167107/250000)⟩, ⟨areaIndex (2,7,9),true,(36329/250000)⟩, ⟨areaIndex (1,3,7),true,(78433/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 34, 180, 6, 191, 39, 10],⟨areaIndex (2,8,9),true,(5713/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 175, 181, 182, 193, 6],⟨areaIndex (2,3,8),true,(16241/125000)⟩⟩,
   .regular ⟨.polynomial 0,[208, 36],⟨areaIndex (0,4,9),true,(697641/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 209, 196],⟨areaIndex (0,1,8),true,(154281/500000)⟩⟩,
   .regular ⟨.polynomial 38,[214, 12, 10],⟨areaIndex (0,3,4),true,(108013/250000)⟩⟩, .regular ⟨.polynomial 39,[215, 18, 186],⟨areaIndex (0,3,5),true,(90761/250000)⟩⟩,
   .regular ⟨.polynomial 40,[217, 211, 27],⟨areaIndex (0,3,9),true,(32153/100000)⟩⟩, .regular ⟨.polynomial 41,[25, 203, 196],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 201, 182],⟨areaIndex (1,5,8),true,(36253/125000)⟩⟩, .regular ⟨.polynomial 43,[198, 196, 28],⟨areaIndex (2,4,5),true,(154443/500000)⟩⟩,
   .regular ⟨.polynomial 44,[198, 9, 185],⟨areaIndex (2,4,9),true,(13153/40000)⟩⟩, .regular ⟨.polynomial 7,[3, 47, 212, 211, 170],⟨areaIndex (1,2,3),true,(108039/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(108039/1000000)⟩, ⟨areaIndex (2,4,9),true,(13153/40000)⟩, ⟨areaIndex (2,4,5),true,(154443/500000)⟩,
   ⟨areaIndex (1,5,8),true,(36253/125000)⟩, ⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,3,9),true,(32153/100000)⟩,
   ⟨areaIndex (0,3,5),true,(90761/250000)⟩, ⟨areaIndex (0,3,4),true,(108013/250000)⟩, ⟨areaIndex (0,1,8),true,(154281/500000)⟩,
   ⟨areaIndex (0,4,9),true,(697641/1000000)⟩, ⟨areaIndex (2,3,8),true,(16241/125000)⟩, ⟨areaIndex (2,8,9),true,(5713/40000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 45,[212, 205, 12, 208, 28],⟨areaIndex (1,3,7),true,(156943/1000000)⟩⟩, .regular ⟨.polynomial 46,[1, 196, 213, 204, 35],⟨areaIndex (1,3,9),true,(4311/40000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 189, 11, 41, 173],⟨areaIndex (0,4,8),true,(47551/200000)⟩⟩, .regular ⟨.polynomial 48,[211, 225, 208, 10, 42, 226, 188],⟨areaIndex (4,7,8),true,(98199/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[8, 221, 5, 17, 217, 48, 175],⟨areaIndex (0,2,7),true,(96841/1000000)⟩⟩, .regular ⟨.polynomial 19,[44, 222, 192, 18, 211, 223, 43],⟨areaIndex (0,4,7),true,(197739/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 193, 198, 212, 211, 201, 47],⟨areaIndex (1,3,8),true,(18593/125000)⟩⟩, .regular ⟨.polynomial 53,[202, 212, 213, 199, 5, 3, 181],⟨areaIndex (7,8,9),true,(3747/40000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 184, 225],⟨areaIndex (4,7,9),false,(294699/500000)⟩⟩, .regular ⟨.polynomial 54,[227, 226, 1],⟨areaIndex (0,8,9),true,(11187/40000)⟩⟩,
   .regular ⟨.polynomial 51,[218, 215, 6],⟨areaIndex (1,4,8),true,(284199/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 182, 198],⟨areaIndex (1,8,9),false,(258553/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(258553/500000)⟩, ⟨areaIndex (1,4,8),true,(284199/1000000)⟩, ⟨areaIndex (0,8,9),true,(11187/40000)⟩,
   ⟨areaIndex (4,7,9),false,(294699/500000)⟩, ⟨areaIndex (7,8,9),true,(3747/40000)⟩, ⟨areaIndex (1,3,8),true,(18593/125000)⟩,
   ⟨areaIndex (0,4,7),true,(197739/1000000)⟩, ⟨areaIndex (0,2,7),true,(96841/1000000)⟩, ⟨areaIndex (4,7,8),true,(98199/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(47551/200000)⟩, ⟨areaIndex (1,3,9),true,(4311/40000)⟩, ⟨areaIndex (1,3,7),true,(156943/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [20, 31] ⟨areaIndex (0,1,9),true,(159931/1000000)⟩, .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [21, 41] ⟨areaIndex (0,1,4),true,(157997/1000000)⟩,
   .regular ⟨.polynomial 34,[14],⟨areaIndex (1,2,5),true,(108039/1000000)⟩⟩, .regular ⟨.polynomial 36,[17],⟨areaIndex (2,3,4),false,(345557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[45, 221, 234, 29, 21, 14, 207],⟨areaIndex (3,7,9),true,(5449/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[46, 222, 235, 30, 26, 223, 204],⟨areaIndex (4,7,9),true,(153597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[39, 216, 236, 13, 238, 20, 208],⟨areaIndex (4,5,7),true,(30759/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[195, 1, 236, 13, 251, 23, 232],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[196, 207, 10, 17, 6, 191],⟨areaIndex (1,4,8),false,(498937/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[197, 208, 11, 18, 250, 193, 191],⟨areaIndex (1,5,8),false,(728767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[198, 209, 12, 19, 9, 228],⟨areaIndex (1,8,9),true,(118713/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[197, 41, 12, 16, 252, 29, 243],⟨areaIndex (0,5,8),true,(2794/15625)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(2794/15625)⟩, ⟨areaIndex (1,8,9),true,(118713/500000)⟩, ⟨areaIndex (1,5,8),false,(728767/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(498937/1000000)⟩, ⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (4,5,7),true,(30759/250000)⟩,
   ⟨areaIndex (4,7,9),true,(153597/500000)⟩, ⟨areaIndex (3,7,9),true,(5449/40000)⟩, ⟨areaIndex (2,3,4),false,(345557/500000)⟩,
   ⟨areaIndex (1,2,5),true,(108039/1000000)⟩, ⟨areaIndex (0,1,4),true,(157997/1000000)⟩, ⟨areaIndex (0,1,9),true,(159931/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[197, 217, 27, 17, 9, 156],⟨areaIndex (2,5,8),false,(135083/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 21, 230, 233, 237, 18],⟨areaIndex (1,3,7),true,(39271/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[5, 22, 231, 234, 239, 27, 37],⟨areaIndex (2,7,9),true,(36561/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[198, 214, 4, 16, 259, 207, 205],⟨areaIndex (0,2,8),false,(83539/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[199, 215, 5, 17, 14, 37],⟨areaIndex (0,4,8),true,(238131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[200, 216, 6, 18, 16, 205],⟨areaIndex (0,8,9),false,(492283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[201, 217, 7, 19, 242, 225],⟨areaIndex (3,4,8),true,(25431/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 217, 236, 47, 31, 235, 41],⟨areaIndex (2,3,7),true,(185939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[164, 226, 231, 0, 17, 243],⟨areaIndex (1,5,7),true,(104393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[165, 227, 232, 1, 17, 164],⟨areaIndex (3,4,7),false,(5413/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[166, 228, 233, 2, 166],⟨areaIndex (3,5,7),false,(628061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 221, 233, 234, 267, 264, 43],⟨areaIndex (0,1,7),true,(122681/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(122681/1000000)⟩, ⟨areaIndex (3,5,7),false,(628061/1000000)⟩, ⟨areaIndex (3,4,7),false,(5413/10000)⟩,
   ⟨areaIndex (1,5,7),true,(104393/1000000)⟩, ⟨areaIndex (2,3,7),true,(185939/1000000)⟩, ⟨areaIndex (3,4,8),true,(25431/250000)⟩,
   ⟨areaIndex (0,8,9),false,(492283/1000000)⟩, ⟨areaIndex (0,4,8),true,(238131/1000000)⟩, ⟨areaIndex (0,2,8),false,(83539/125000)⟩,
   ⟨areaIndex (2,7,9),true,(36561/250000)⟩, ⟨areaIndex (1,3,7),true,(39271/250000)⟩, ⟨areaIndex (2,5,8),false,(135083/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 32, 228, 5, 248, 10],⟨areaIndex (1,3,8),true,(29751/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 33, 229, 6, 240, 38, 10],⟨areaIndex (2,8,9),true,(71761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 224, 230, 231, 242, 6],⟨areaIndex (2,3,8),true,(16287/125000)⟩⟩, .regular ⟨.polynomial 0,[257, 35],⟨areaIndex (0,4,9),true,(698049/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 258, 245],⟨areaIndex (0,1,8),true,(308681/1000000)⟩⟩, .regular ⟨.polynomial 38,[263, 12, 10],⟨areaIndex (0,3,4),true,(86571/200000)⟩⟩,
   .regular ⟨.polynomial 39,[264, 18, 235],⟨areaIndex (0,3,5),true,(22801/62500)⟩⟩, .regular ⟨.polynomial 40,[266, 260, 26],⟨areaIndex (0,3,9),true,(12889/40000)⟩⟩,
   .regular ⟨.polynomial 41,[24, 252, 245],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩, .regular ⟨.polynomial 42,[12, 250, 231],⟨areaIndex (1,5,8),true,(290393/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[247, 245, 27],⟨areaIndex (2,4,5),true,(77259/250000)⟩⟩, .regular ⟨.polynomial 44,[247, 9, 234],⟨areaIndex (2,4,9),true,(164761/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(164761/500000)⟩, ⟨areaIndex (2,4,5),true,(77259/250000)⟩, ⟨areaIndex (1,5,8),true,(290393/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (0,3,9),true,(12889/40000)⟩, ⟨areaIndex (0,3,5),true,(22801/62500)⟩,
   ⟨areaIndex (0,3,4),true,(86571/200000)⟩, ⟨areaIndex (0,1,8),true,(308681/1000000)⟩, ⟨areaIndex (0,4,9),true,(698049/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(16287/125000)⟩, ⟨areaIndex (2,8,9),true,(71761/500000)⟩, ⟨areaIndex (1,3,8),true,(29751/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 7,[3, 46, 261, 260, 219],⟨areaIndex (1,2,3),true,(108441/1000000)⟩⟩, .regular ⟨.polynomial 45,[261, 254, 12, 257, 28],⟨areaIndex (1,3,7),true,(78543/500000)⟩⟩,
   .regular ⟨.polynomial 46,[1, 245, 262, 253, 34],⟨areaIndex (1,3,9),true,(5399/50000)⟩⟩, .regular ⟨.polynomial 8,[37, 238, 11, 40, 222],⟨areaIndex (0,4,8),true,(238261/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[260, 274, 257, 10, 41, 275, 237],⟨areaIndex (4,7,8),true,(49173/500000)⟩⟩, .regular ⟨.polynomial 52,[8, 270, 5, 17, 266, 47, 224],⟨areaIndex (0,2,7),true,(19413/200000)⟩⟩,
   .regular ⟨.polynomial 19,[43, 271, 241, 18, 260, 272, 42],⟨areaIndex (0,4,7),true,(19799/100000)⟩⟩, .regular ⟨.polynomial 50,[5, 242, 247, 261, 260, 250, 46],⟨areaIndex (1,3,8),true,(29793/200000)⟩⟩,
   .regular ⟨.polynomial 53,[251, 261, 262, 248, 5, 3, 230],⟨areaIndex (7,8,9),true,(18743/200000)⟩⟩, .regular ⟨.polynomial 26,[2, 233, 274],⟨areaIndex (4,7,9),false,(589147/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[276, 275, 1],⟨areaIndex (0,8,9),true,(55943/200000)⟩⟩, .regular ⟨.polynomial 51,[267, 264, 6],⟨areaIndex (1,4,8),true,(142173/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(142173/500000)⟩, ⟨areaIndex (0,8,9),true,(55943/200000)⟩, ⟨areaIndex (4,7,9),false,(589147/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(18743/200000)⟩, ⟨areaIndex (1,3,8),true,(29793/200000)⟩, ⟨areaIndex (0,4,7),true,(19799/100000)⟩,
   ⟨areaIndex (0,2,7),true,(19413/200000)⟩, ⟨areaIndex (4,7,8),true,(49173/500000)⟩, ⟨areaIndex (0,4,8),true,(238261/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(5399/50000)⟩, ⟨areaIndex (1,3,7),true,(78543/500000)⟩, ⟨areaIndex (1,2,3),true,(108441/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 28,[0, 231, 247],⟨areaIndex (1,8,9),false,(516959/1000000)⟩⟩, .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [20, 31] ⟨areaIndex (0,1,9),true,(160139/1000000)⟩,
   .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [21, 41] ⟨areaIndex (0,1,4),true,(158131/1000000)⟩, .regular ⟨.polynomial 34,[14],⟨areaIndex (1,2,5),true,(108441/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[17],⟨areaIndex (2,3,4),false,(172741/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[94, 270, 283, 29, 21, 14, 256],⟨areaIndex (3,7,9),true,(27277/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[95, 271, 284, 30, 26, 272, 253],⟨areaIndex (4,7,9),true,(307267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[39, 265, 285, 13, 287, 20, 257],⟨areaIndex (4,5,7),true,(61531/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[244, 1, 285, 13, 300, 23, 281],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[245, 256, 10, 17, 6, 240],⟨areaIndex (1,4,8),false,(249441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[246, 257, 11, 18, 299, 242, 240],⟨areaIndex (1,5,8),false,(583/800)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[247, 258, 12, 19, 9, 277],⟨areaIndex (1,8,9),true,(5937/25000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(5937/25000)⟩, ⟨areaIndex (1,5,8),false,(583/800)⟩, ⟨areaIndex (1,4,8),false,(249441/500000)⟩,
   ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (4,5,7),true,(61531/500000)⟩, ⟨areaIndex (4,7,9),true,(307267/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(27277/200000)⟩, ⟨areaIndex (2,3,4),false,(172741/250000)⟩, ⟨areaIndex (1,2,5),true,(108441/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(158131/1000000)⟩, ⟨areaIndex (0,1,9),true,(160139/1000000)⟩, ⟨areaIndex (1,8,9),false,(516959/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[246, 41, 12, 16, 301, 29, 292],⟨areaIndex (0,5,8),true,(5607/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[246, 266, 27, 17, 9, 205],⟨areaIndex (2,5,8),false,(337587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 21, 279, 282, 286, 18],⟨areaIndex (1,3,7),true,(78571/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[5, 22, 280, 283, 288, 27, 37],⟨areaIndex (2,7,9),true,(146509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[247, 263, 4, 16, 308, 256, 254],⟨areaIndex (0,2,8),false,(668271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[248, 264, 5, 17, 14, 37],⟨areaIndex (0,4,8),true,(23839/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[249, 265, 6, 18, 16, 254],⟨areaIndex (0,8,9),false,(492117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[250, 266, 7, 19, 291, 274],⟨areaIndex (3,4,8),true,(101739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 266, 285, 47, 31, 284, 41],⟨areaIndex (2,3,7),true,(93149/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[213, 275, 280, 0, 17, 292],⟨areaIndex (1,5,7),true,(104517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[214, 276, 281, 1, 17, 213],⟨areaIndex (3,4,7),false,(135261/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[215, 277, 282, 2, 215],⟨areaIndex (3,5,7),false,(313851/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(313851/500000)⟩, ⟨areaIndex (3,4,7),false,(135261/250000)⟩, ⟨areaIndex (1,5,7),true,(104517/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93149/500000)⟩, ⟨areaIndex (3,4,8),true,(101739/1000000)⟩, ⟨areaIndex (0,8,9),false,(492117/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(23839/100000)⟩, ⟨areaIndex (0,2,8),false,(668271/1000000)⟩, ⟨areaIndex (2,7,9),true,(146509/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(78571/500000)⟩, ⟨areaIndex (2,5,8),false,(337587/500000)⟩, ⟨areaIndex (0,5,8),true,(5607/31250)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 270, 282, 283, 316, 313, 43],⟨areaIndex (0,1,7),true,(30677/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 32, 277, 5, 288, 37, 9],⟨areaIndex (2,8,9),true,(143717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 272, 278, 279, 290, 5],⟨areaIndex (2,3,8),true,(16303/125000)⟩⟩, .regular ⟨.polynomial 0,[305, 34],⟨areaIndex (0,4,9),true,(174549/250000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 306, 293],⟨areaIndex (0,1,8),true,(77177/250000)⟩⟩, .regular ⟨.polynomial 38,[311, 11, 9],⟨areaIndex (0,3,4),true,(433129/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[312, 17, 283],⟨areaIndex (0,3,5),true,(22839/62500)⟩⟩, .regular ⟨.polynomial 40,[314, 308, 25],⟨areaIndex (0,3,9),true,(64477/200000)⟩⟩,
   .regular ⟨.polynomial 41,[23, 300, 293],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 42,[11, 298, 279],⟨areaIndex (1,5,8),true,(290517/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[295, 293, 26],⟨areaIndex (2,4,5),true,(154531/500000)⟩⟩, .regular ⟨.polynomial 44,[295, 9, 282],⟨areaIndex (2,4,9),true,(329717/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(329717/1000000)⟩, ⟨areaIndex (2,4,5),true,(154531/500000)⟩, ⟨areaIndex (1,5,8),true,(290517/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(12039/40000)⟩, ⟨areaIndex (0,3,9),true,(64477/200000)⟩, ⟨areaIndex (0,3,5),true,(22839/62500)⟩,
   ⟨areaIndex (0,3,4),true,(433129/1000000)⟩, ⟨areaIndex (0,1,8),true,(77177/250000)⟩, ⟨areaIndex (0,4,9),true,(174549/250000)⟩,
   ⟨areaIndex (2,3,8),true,(16303/125000)⟩, ⟨areaIndex (2,8,9),true,(143717/1000000)⟩, ⟨areaIndex (0,1,7),true,(30677/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 7,[3, 45, 309, 308, 267],⟨areaIndex (1,2,3),true,(10851/100000)⟩⟩, .regular ⟨.polynomial 46,[0, 292, 309, 300, 32],⟨areaIndex (1,3,9),true,(108013/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 285, 10, 38, 269],⟨areaIndex (0,4,8),true,(238437/1000000)⟩⟩, .regular ⟨.polynomial 48,[307, 321, 304, 9, 39, 322, 284],⟨areaIndex (4,7,8),true,(98397/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 317, 4, 15, 313, 45, 271],⟨areaIndex (0,2,7),true,(12141/125000)⟩⟩, .regular ⟨.polynomial 19,[41, 318, 288, 16, 307, 319, 40],⟨areaIndex (0,4,7),true,(198077/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[27, 289, 294, 308, 307, 297, 44],⟨areaIndex (1,3,8),true,(149037/1000000)⟩⟩, .regular ⟨.polynomial 53,[298, 308, 309, 295, 5, 3, 277],⟨areaIndex (7,8,9),true,(3749/40000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 280, 321],⟨areaIndex (4,7,9),false,(29453/50000)⟩⟩, .regular ⟨.polynomial 54,[323, 322, 1],⟨areaIndex (0,8,9),true,(11189/40000)⟩⟩,
   .regular ⟨.polynomial 51,[314, 311, 6],⟨areaIndex (1,4,8),true,(284397/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 278, 294],⟨areaIndex (1,8,9),false,(129227/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(129227/250000)⟩, ⟨areaIndex (1,4,8),true,(284397/1000000)⟩, ⟨areaIndex (0,8,9),true,(11189/40000)⟩,
   ⟨areaIndex (4,7,9),false,(29453/50000)⟩, ⟨areaIndex (7,8,9),true,(3749/40000)⟩, ⟨areaIndex (1,3,8),true,(149037/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(198077/1000000)⟩, ⟨areaIndex (0,2,7),true,(12141/125000)⟩, ⟨areaIndex (4,7,8),true,(98397/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(238437/1000000)⟩, ⟨areaIndex (1,3,9),true,(108013/1000000)⟩, ⟨areaIndex (1,2,3),true,(10851/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [19, 29] ⟨areaIndex (0,1,9),true,(160203/1000000)⟩, .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [20, 39] ⟨areaIndex (0,1,4),true,(158161/1000000)⟩,
   .regular ⟨.polynomial 34,[13],⟨areaIndex (1,2,5),true,(10851/100000)⟩⟩, .regular ⟨.polynomial 36,[16],⟨areaIndex (2,3,4),false,(345469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[141, 317, 330, 27, 20, 14, 303],⟨areaIndex (3,7,9),true,(136419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[36, 311, 331, 12, 333, 18, 303],⟨areaIndex (4,5,7),true,(30767/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[290, 301, 8, 15, 4, 285],⟨areaIndex (1,4,8),false,(124717/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[291, 302, 9, 16, 344, 287, 285],⟨areaIndex (1,5,8),false,(364373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[292, 303, 10, 17, 7, 322],⟨areaIndex (1,8,9),true,(118747/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[291, 37, 10, 14, 346, 26, 337],⟨areaIndex (0,5,8),true,(179633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[291, 311, 24, 15, 7, 250],⟨areaIndex (2,5,8),false,(337551/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 19, 324, 327, 331, 16],⟨areaIndex (1,3,7),true,(3929/25000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(3929/25000)⟩, ⟨areaIndex (2,5,8),false,(337551/500000)⟩, ⟨areaIndex (0,5,8),true,(179633/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(118747/500000)⟩, ⟨areaIndex (1,5,8),false,(364373/500000)⟩, ⟨areaIndex (1,4,8),false,(124717/250000)⟩,
   ⟨areaIndex (4,5,7),true,(30767/250000)⟩, ⟨areaIndex (3,7,9),true,(136419/1000000)⟩, ⟨areaIndex (2,3,4),false,(345469/500000)⟩,
   ⟨areaIndex (1,2,5),true,(10851/100000)⟩, ⟨areaIndex (0,1,4),true,(158161/1000000)⟩, ⟨areaIndex (0,1,9),true,(160203/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[291, 307, 3, 13, 10, 32],⟨areaIndex (0,4,8),true,(238479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[292, 308, 4, 14, 12, 297],⟨areaIndex (0,8,9),false,(24603/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[293, 309, 5, 15, 334, 317],⟨areaIndex (3,4,8),true,(6359/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[7, 309, 328, 41, 26, 327, 36],⟨areaIndex (2,3,7),true,(186371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[256, 318, 323, 0, 13, 335],⟨areaIndex (1,5,7),true,(52269/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 311, 323, 324, 357, 354, 36],⟨areaIndex (0,1,7),true,(24543/200000)⟩⟩,
   .regular ⟨.polynomial 0,[344, 26],⟨areaIndex (0,4,9),true,(698247/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 345, 332],⟨areaIndex (0,1,8),true,(61743/200000)⟩⟩,
   .regular ⟨.polynomial 38,[350, 7, 5],⟨areaIndex (0,3,4),true,(433223/1000000)⟩⟩, .regular ⟨.polynomial 39,[351, 11, 322],⟨areaIndex (0,3,5),true,(365633/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[353, 347, 17],⟨areaIndex (0,3,9),true,(322419/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 336, 317],⟨areaIndex (1,5,8),true,(145269/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(145269/500000)⟩, ⟨areaIndex (0,3,9),true,(322419/1000000)⟩, ⟨areaIndex (0,3,5),true,(365633/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(433223/1000000)⟩, ⟨areaIndex (0,1,8),true,(61743/200000)⟩, ⟨areaIndex (0,4,9),true,(698247/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(24543/200000)⟩, ⟨areaIndex (1,5,7),true,(52269/500000)⟩, ⟨areaIndex (2,3,7),true,(186371/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(6359/62500)⟩, ⟨areaIndex (0,8,9),false,(24603/50000)⟩, ⟨areaIndex (0,4,8),true,(238479/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 43,[333, 331, 18],⟨areaIndex (2,4,5),true,(77267/250000)⟩⟩, .regular ⟨.polynomial 7,[40, 35, 346, 345, 304],⟨areaIndex (1,2,3),true,(108521/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 329, 346, 337, 22],⟨areaIndex (1,3,9),true,(108019/1000000)⟩⟩, .regular ⟨.polynomial 8,[25, 322, 8, 28, 306],⟨areaIndex (0,4,8),true,(7453/31250)⟩⟩,
   .regular ⟨.polynomial 48,[344, 358, 341, 7, 29, 359, 321],⟨areaIndex (4,7,8),true,(49207/500000)⟩⟩, .regular ⟨.polynomial 19,[30, 354, 324, 11, 343, 355, 29],⟨areaIndex (0,4,7),true,(198107/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[18, 325, 330, 344, 343, 333, 33],⟨areaIndex (1,3,8),true,(74531/500000)⟩⟩, .regular ⟨.polynomial 53,[334, 344, 345, 331, 4, 2, 313],⟨areaIndex (7,8,9),true,(2929/31250)⟩⟩,
   .regular ⟨.polynomial 26,[2, 316, 357],⟨areaIndex (4,7,9),false,(58903/100000)⟩⟩, .regular ⟨.polynomial 54,[359, 358, 1],⟨areaIndex (0,8,9),true,(17483/62500)⟩⟩,
   .regular ⟨.polynomial 51,[350, 347, 5],⟨areaIndex (1,4,8),true,(142207/500000)⟩⟩, .regular ⟨.polynomial 28,[0, 314, 330],⟨areaIndex (1,8,9),false,(516891/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(516891/1000000)⟩, ⟨areaIndex (1,4,8),true,(142207/500000)⟩, ⟨areaIndex (0,8,9),true,(17483/62500)⟩,
   ⟨areaIndex (4,7,9),false,(58903/100000)⟩, ⟨areaIndex (7,8,9),true,(2929/31250)⟩, ⟨areaIndex (1,3,8),true,(74531/500000)⟩,
   ⟨areaIndex (0,4,7),true,(198107/1000000)⟩, ⟨areaIndex (4,7,8),true,(49207/500000)⟩, ⟨areaIndex (0,4,8),true,(7453/31250)⟩,
   ⟨areaIndex (1,3,9),true,(108019/1000000)⟩, ⟨areaIndex (1,2,3),true,(108521/1000000)⟩, ⟨areaIndex (2,4,5),true,(77267/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [16, 22] ⟨areaIndex (0,1,9),true,(160223/1000000)⟩, .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [17, 30] ⟨areaIndex (0,1,4),true,(158169/1000000)⟩,
   .regular ⟨.polynomial 34,[12],⟨areaIndex (1,2,5),true,(108521/1000000)⟩⟩, .regular ⟨.polynomial 36,[14],⟨areaIndex (2,3,4),false,(172733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[177, 353, 366, 22, 17, 13, 339],⟨areaIndex (3,7,9),true,(136427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[325, 336, 7, 13, 3, 320],⟨areaIndex (1,4,8),false,(99773/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[326, 337, 8, 14, 5, 356],⟨areaIndex (1,8,9),true,(237499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[325, 28, 8, 12, 380, 21, 371],⟨areaIndex (0,5,8),true,(22463/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[325, 345, 20, 13, 5, 284],⟨areaIndex (2,5,8),false,(337539/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[3, 16, 358, 361, 365, 14],⟨areaIndex (1,3,7),true,(78583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[325, 341, 3, 11, 8, 27],⟨areaIndex (0,4,8),true,(23851/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[326, 342, 4, 12, 10, 331],⟨areaIndex (0,8,9),false,(492041/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(492041/1000000)⟩, ⟨areaIndex (0,4,8),true,(23851/100000)⟩, ⟨areaIndex (1,3,7),true,(78583/500000)⟩,
   ⟨areaIndex (2,5,8),false,(337539/500000)⟩, ⟨areaIndex (0,5,8),true,(22463/125000)⟩, ⟨areaIndex (1,8,9),true,(237499/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(99773/200000)⟩, ⟨areaIndex (3,7,9),true,(136427/1000000)⟩, ⟨areaIndex (2,3,4),false,(172733/250000)⟩,
   ⟨areaIndex (1,2,5),true,(108521/1000000)⟩, ⟨areaIndex (0,1,4),true,(158169/1000000)⟩, ⟨areaIndex (0,1,9),true,(160223/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[327, 343, 5, 13, 368, 351],⟨areaIndex (3,4,8),true,(50873/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 343, 355, 356, 389, 386, 29],⟨areaIndex (0,1,7),true,(122717/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[376, 21],⟨areaIndex (0,4,9),true,(87283/125000)⟩⟩, .regular ⟨.polynomial 37,[1, 377, 364],⟨areaIndex (0,1,8),true,(308717/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[382, 5, 3],⟨areaIndex (0,3,4),true,(54157/125000)⟩⟩, .regular ⟨.polynomial 39,[383, 9, 354],⟨areaIndex (0,3,5),true,(45713/125000)⟩⟩,
   .regular ⟨.polynomial 40,[385, 379, 13],⟨areaIndex (0,3,9),true,(322427/1000000)⟩⟩, .regular ⟨.polynomial 7,[70, 28, 376, 375, 334],⟨areaIndex (1,2,3),true,(108523/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 359, 376, 367, 16],⟨areaIndex (1,3,9),true,(5401/50000)⟩⟩, .regular ⟨.polynomial 8,[19, 352, 6, 22, 336],⟨areaIndex (0,4,8),true,(47703/200000)⟩⟩,
   .regular ⟨.polynomial 48,[374, 388, 371, 5, 23, 389, 351],⟨areaIndex (4,7,8),true,(98421/1000000)⟩⟩, .regular ⟨.polynomial 19,[24, 384, 354, 9, 373, 385, 23],⟨areaIndex (0,4,7),true,(198117/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(198117/1000000)⟩, ⟨areaIndex (4,7,8),true,(98421/1000000)⟩, ⟨areaIndex (0,4,8),true,(47703/200000)⟩,
   ⟨areaIndex (1,3,9),true,(5401/50000)⟩, ⟨areaIndex (1,2,3),true,(108523/1000000)⟩, ⟨areaIndex (0,3,9),true,(322427/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(45713/125000)⟩, ⟨areaIndex (0,3,4),true,(54157/125000)⟩, ⟨areaIndex (0,1,8),true,(308717/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(87283/125000)⟩, ⟨areaIndex (0,1,7),true,(122717/1000000)⟩, ⟨areaIndex (3,4,8),true,(50873/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 50,[14, 355, 360, 374, 373, 363, 27],⟨areaIndex (1,3,8),true,(149071/1000000)⟩⟩, .regular ⟨.polynomial 53,[364, 374, 375, 361, 4, 2, 343],⟨areaIndex (7,8,9),true,(93729/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 346, 387],⟨areaIndex (4,7,9),false,(29451/50000)⟩⟩, .regular ⟨.polynomial 54,[389, 388, 1],⟨areaIndex (0,8,9),true,(279729/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[380, 377, 5],⟨areaIndex (1,4,8),true,(284421/1000000)⟩⟩, .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [13, 17] ⟨areaIndex (0,1,9),true,(16023/100000)⟩,
   .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [14, 24] ⟨areaIndex (0,1,4),true,(158171/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[204, 380, 393, 17, 12, 10, 366],⟨areaIndex (3,7,9),true,(34107/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[352, 363, 4, 10, 1, 347],⟨areaIndex (1,4,8),false,(498863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[353, 364, 5, 11, 3, 383],⟨areaIndex (1,8,9),true,(19/80)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[352, 21, 5, 9, 407, 16, 398],⟨areaIndex (0,5,8),true,(179729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[2, 12, 384, 387, 391, 10],⟨areaIndex (1,3,7),true,(9823/62500)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(9823/62500)⟩, ⟨areaIndex (0,5,8),true,(179729/1000000)⟩, ⟨areaIndex (1,8,9),true,(19/80)⟩,
   ⟨areaIndex (1,4,8),false,(498863/1000000)⟩, ⟨areaIndex (3,7,9),true,(34107/250000)⟩, ⟨areaIndex (0,1,4),true,(158171/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(16023/100000)⟩, ⟨areaIndex (1,4,8),true,(284421/1000000)⟩, ⟨areaIndex (0,8,9),true,(279729/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(29451/50000)⟩, ⟨areaIndex (7,8,9),true,(93729/1000000)⟩, ⟨areaIndex (1,3,8),true,(149071/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[351, 367, 2, 7, 5, 21],⟨areaIndex (0,4,8),true,(238521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[352, 368, 3, 8, 7, 357],⟨areaIndex (0,8,9),false,(492033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[353, 369, 4, 9, 394, 377],⟨areaIndex (3,4,8),true,(101747/1000000)⟩⟩, .regular ⟨.polynomial 0,[401, 16],⟨areaIndex (0,4,9),true,(698271/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[406, 3, 1],⟨areaIndex (0,3,4),true,(108317/250000)⟩⟩, .regular ⟨.polynomial 39,[407, 6, 378],⟨areaIndex (0,3,5),true,(365729/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[409, 403, 10],⟨areaIndex (0,3,9),true,(80607/250000)⟩⟩, .regular ⟨.polynomial 8,[12, 374, 3, 14, 358],⟨areaIndex (0,4,8),true,(238523/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[396, 410, 393, 3, 15, 411, 373],⟨areaIndex (4,7,8),true,(98423/1000000)⟩⟩, .regular ⟨.polynomial 50,[9, 376, 381, 395, 394, 384, 18],⟨areaIndex (1,3,8),true,(74537/500000)⟩⟩,
   .regular ⟨.polynomial 51,[398, 395, 1],⟨areaIndex (1,4,8),true,(284423/1000000)⟩⟩, .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [31, 9] ⟨areaIndex (0,1,9),true,(160233/1000000)⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(160233/1000000)⟩, ⟨areaIndex (1,4,8),true,(284423/1000000)⟩, ⟨areaIndex (1,3,8),true,(74537/500000)⟩,
   ⟨areaIndex (4,7,8),true,(98423/1000000)⟩, ⟨areaIndex (0,4,8),true,(238523/1000000)⟩, ⟨areaIndex (0,3,9),true,(80607/250000)⟩,
   ⟨areaIndex (0,3,5),true,(365729/1000000)⟩, ⟨areaIndex (0,3,4),true,(108317/250000)⟩, ⟨areaIndex (0,4,9),true,(698271/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(101747/1000000)⟩, ⟨areaIndex (0,8,9),false,(492033/1000000)⟩, ⟨areaIndex (0,4,8),true,(238521/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [32, 15] ⟨areaIndex (0,1,4),true,(39543/250000)⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[369, 380, 21, 5, 1, 399],⟨areaIndex (1,8,9),true,(237501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[368, 11, 3, 4, 423, 8, 414],⟨areaIndex (0,5,8),true,(89869/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[366, 382, 1, 4, 2, 11],⟨areaIndex (0,4,8),true,(9541/40000)⟩⟩,
   .regular ⟨.polynomial 0,[414, 7],⟨areaIndex (0,4,9),true,(698273/1000000)⟩⟩, .regular ⟨.polynomial 38,[419, 1, 14],⟨areaIndex (0,3,4),true,(54159/125000)⟩⟩,
   .regular ⟨.polynomial 39,[420, 3, 391],⟨areaIndex (0,3,5),true,(182869/500000)⟩⟩, .regular ⟨.polynomial 48,[407, 421, 404, 1, 8, 422, 384],⟨areaIndex (4,7,8),true,(12303/125000)⟩⟩,
   .regular ⟨.polynomial 51,[408, 405, 0],⟨areaIndex (1,4,8),true,(35553/125000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(35553/125000)⟩, ⟨areaIndex (4,7,8),true,(12303/125000)⟩, ⟨areaIndex (0,3,5),true,(182869/500000)⟩,
   ⟨areaIndex (0,3,4),true,(54159/125000)⟩, ⟨areaIndex (0,4,9),true,(698273/1000000)⟩, ⟨areaIndex (0,4,8),true,(9541/40000)⟩,
   ⟨areaIndex (0,5,8),true,(89869/500000)⟩, ⟨areaIndex (1,8,9),true,(237501/1000000)⟩, ⟨areaIndex (0,1,4),true,(39543/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(182869/500000)⟩, ⟨areaIndex (0,3,9),true,(80607/250000)⟩, ⟨areaIndex (0,4,9),true,(698273/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(279729/1000000)⟩, ⟨areaIndex (1,4,8),true,(35553/125000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmpStage1
