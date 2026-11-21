module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmpmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(280233/500000)), ((21139/200000),(580603/1000000)), ((406669/1000000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(293619/500000)), ((485601/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((39739/200000),(181481/250000)), ((212863/1000000),(28101/40000)), ((390119/1000000),(907/1000)), ((49949/125000),(870719/1000000)), ((159939/200000),(1)), ((119863/1000000),(146143/250000))]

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
   Bracket.fact (1,4,7) false, Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(96158996641/125000000000)⟩, ⟨areaIndex (2,3,5),false,(962179783/1000000000)⟩, ⟨areaIndex (1,5,9),false,(47804566877/50000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,4,5),false,(293619/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(290858647581/500000000000)⟩, ⟨areaIndex (0,2,8),false,(781854570981/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(846296644443/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(432981202059/500000000000)⟩, ⟨areaIndex (0,1,9),false,(287231007959/500000000000)⟩,
   ⟨areaIndex (0,1,8),false,(688476484559/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(58432169191/100000000000)⟩, ⟨areaIndex (0,1,3),false,(380832340001/500000000000)⟩,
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
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (96158996641/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (47804566877/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (290858647581/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (781854570981/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (432981202059/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (287231007959/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (688476484559/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (58432169191/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (380832340001/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation18 : Relation := .six 0 5 1 4 8 9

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

def relation51 : Relation := .six 7 8 1 3 4 9

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,7,8,9)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,4,7,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 0 7 1 2 4 9

def clause54 : Clause := [(relation54.index facts true).getD []]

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
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 50],⟨areaIndex (4,7,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 50, 21],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 50, 21],⟨areaIndex (0,4,8),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 45, 28],⟨areaIndex (1,5,8),false,(804171/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 43, 23],⟨areaIndex (1,8,9),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 5,[70, 48, 67, 52, 22],⟨areaIndex (1,2,5),true,(96093/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[71, 44, 69, 51, 13],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩, .regular ⟨.polynomial 7,[53, 48, 52, 51, 10],⟨areaIndex (1,2,3),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[71, 27, 60, 47, 11],⟨areaIndex (0,4,8),true,(227501/1000000)⟩⟩, .regular ⟨.polynomial 9,[53, 28, 48, 36, 12],⟨areaIndex (3,4,8),true,(101183/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 36, 53, 41, 11],⟨areaIndex (1,5,7),true,(47471/500000)⟩⟩, .regular ⟨.polynomial 11,[67, 31, 60, 39, 9],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (1,5,7),true,(47471/500000)⟩, ⟨areaIndex (3,4,8),true,(101183/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(227501/1000000)⟩, ⟨areaIndex (1,2,3),true,(101183/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩,
   ⟨areaIndex (1,2,5),true,(96093/1000000)⟩, ⟨areaIndex (1,8,9),false,(104461/200000)⟩, ⟨areaIndex (1,5,8),false,(804171/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(508137/1000000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩, ⟨areaIndex (4,7,8),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[70, 31, 60, 44, 9],⟨areaIndex (2,8,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 13,[52, 37, 50, 3, 12],⟨areaIndex (1,3,8),true,(25229/200000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 33, 62, 52, 22],⟨areaIndex (1,8,9),true,(230123/1000000)⟩⟩, .regular ⟨.polynomial 15,[60, 42, 53, 50, 15],⟨areaIndex (1,3,9),true,(95143/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[55, 70, 35, 80, 54, 71, 11],⟨areaIndex (0,3,4),true,(161141/500000)⟩⟩, .regular ⟨.polynomial 17,[51, 73, 48, 0, 50, 74, 30],⟨areaIndex (4,5,7),true,(94537/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[57, 69, 37, 80, 3, 71, 21],⟨areaIndex (0,5,8),true,(60321/500000)⟩⟩, .regular ⟨.polynomial 19,[58, 68, 38, 80, 57, 69, 14],⟨areaIndex (0,4,7),true,(11863/62500)⟩⟩,
   .regular ⟨.polynomial 20,[11, 65, 39, 85, 68, 66, 28],⟨areaIndex (1,2,8),true,(122307/1000000)⟩⟩, .regular ⟨.polynomial 21,[57, 58, 47, 0, 52, 7, 17],⟨areaIndex (2,3,7),true,(429/3125)⟩⟩,
   .regular ⟨.polynomial 22,[86, 41, 77, 60, 82, 49, 30],⟨areaIndex (1,3,8),true,(132293/1000000)⟩⟩, .regular ⟨.polynomial 23,[82, 79, 1],⟨areaIndex (0,2,3),true,(4041/12500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(4041/12500)⟩, ⟨areaIndex (1,3,8),true,(132293/1000000)⟩, ⟨areaIndex (2,3,7),true,(429/3125)⟩,
   ⟨areaIndex (1,2,8),true,(122307/1000000)⟩, ⟨areaIndex (0,4,7),true,(11863/62500)⟩, ⟨areaIndex (0,5,8),true,(60321/500000)⟩,
   ⟨areaIndex (4,5,7),true,(94537/1000000)⟩, ⟨areaIndex (0,3,4),true,(161141/500000)⟩, ⟨areaIndex (1,3,9),true,(95143/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(230123/1000000)⟩, ⟨areaIndex (1,3,8),true,(25229/200000)⟩, ⟨areaIndex (2,8,9),true,(51063/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[79, 5, 49],⟨areaIndex (0,3,5),true,(153321/500000)⟩⟩, .regular ⟨.polynomial 25,[81, 74, 13],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 34, 75],⟨areaIndex (4,7,9),false,(597329/1000000)⟩⟩, .regular ⟨.polynomial 27,[18, 35, 46],⟨areaIndex (0,8,9),false,(139909/250000)⟩⟩,
   .regular ⟨.polynomial 28,[31, 13, 47],⟨areaIndex (1,4,8),false,(285591/500000)⟩⟩, .regular ⟨.polynomial 29,[18, 66, 47],⟨areaIndex (1,5,8),true,(140471/500000)⟩⟩,
   .regular ⟨.polynomial 30,[63, 61, 12],⟨areaIndex (2,4,5),true,(280537/1000000)⟩⟩, .regular ⟨.polynomial 31,[63, 18, 50],⟨areaIndex (2,4,9),true,(144063/500000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [92, 4] ⟨areaIndex (0,1,9),true,(31593/250000)⟩, .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [93, 4] ⟨areaIndex (0,1,4),true,(123223/1000000)⟩,
   .regular ⟨.polynomial 34,[26],⟨areaIndex (1,2,5),true,(101183/1000000)⟩⟩, .regular ⟨.polynomial 35,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(101183/1000000)⟩, ⟨areaIndex (0,1,4),true,(123223/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(31593/250000)⟩, ⟨areaIndex (2,4,9),true,(144063/500000)⟩, ⟨areaIndex (2,4,5),true,(280537/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(140471/500000)⟩, ⟨areaIndex (1,4,8),false,(285591/500000)⟩, ⟨areaIndex (0,8,9),false,(139909/250000)⟩,
   ⟨areaIndex (4,7,9),false,(597329/1000000)⟩, ⟨areaIndex (0,3,9),true,(144063/500000)⟩, ⟨areaIndex (0,3,5),true,(153321/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[72],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 36,[6],⟨areaIndex (2,3,4),false,(719463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[53, 75, 88, 99, 12, 22, 61],⟨areaIndex (3,7,9),true,(119647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[50, 69, 89, 98, 92, 8, 61],⟨areaIndex (4,5,7),true,(115307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[49, 65, 21, 95, 16, 76],⟨areaIndex (2,3,8),true,(107491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[49, 61, 90, 21, 106, 87, 86],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[50, 61, 90, 33, 58, 56],⟨areaIndex (0,1,8),false,(520031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[51, 62, 91, 34, 9, 46],⟨areaIndex (1,4,8),false,(503297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[52, 63, 92, 35, 106, 48, 46],⟨areaIndex (1,5,8),false,(364157/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[53, 64, 93, 36, 12, 83],⟨areaIndex (1,8,9),true,(58337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[52, 36, 85, 23, 108, 21, 99],⟨areaIndex (0,5,8),true,(3193/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[53, 37, 86, 24, 92, 82, 15],⟨areaIndex (2,8,9),true,(15233/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(15233/125000)⟩, ⟨areaIndex (0,5,8),true,(3193/20000)⟩, ⟨areaIndex (1,8,9),true,(58337/250000)⟩,
   ⟨areaIndex (1,5,8),false,(364157/500000)⟩, ⟨areaIndex (1,4,8),false,(503297/1000000)⟩, ⟨areaIndex (0,1,8),false,(520031/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(112653/1000000)⟩, ⟨areaIndex (2,3,8),true,(107491/1000000)⟩, ⟨areaIndex (4,5,7),true,(115307/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(119647/1000000)⟩, ⟨areaIndex (2,3,4),false,(719463/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[53, 73, 18, 25, 13, 12],⟨areaIndex (2,5,8),false,(86391/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[5, 70, 86, 89, 93, 26],⟨areaIndex (1,3,7),true,(152683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[6, 71, 87, 90, 95, 18, 2],⟨areaIndex (2,7,9),true,(134389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[54, 70, 5, 90, 116, 63, 61],⟨areaIndex (0,2,8),false,(166519/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[55, 71, 6, 91, 18, 104],⟨areaIndex (0,4,8),true,(57331/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[56, 72, 7, 92, 20, 61],⟨areaIndex (0,8,9),false,(500889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 72, 91, 43, 46, 90, 13],⟨areaIndex (2,3,7),true,(177703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[19, 81, 86, 0, 20, 98],⟨areaIndex (1,5,7),true,(25571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[20, 82, 87, 1, 18, 19],⟨areaIndex (3,4,7),false,(112937/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[21, 83, 88, 2, 21],⟨areaIndex (3,5,7),false,(636297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 76, 88, 89, 123, 120, 118],⟨areaIndex (0,1,7),true,(29507/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 80, 83, 49, 103, 9],⟨areaIndex (1,3,8),true,(28331/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(28331/200000)⟩, ⟨areaIndex (0,1,7),true,(29507/250000)⟩, ⟨areaIndex (3,5,7),false,(636297/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(112937/200000)⟩, ⟨areaIndex (1,5,7),true,(25571/250000)⟩, ⟨areaIndex (2,3,7),true,(177703/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(500889/1000000)⟩, ⟨areaIndex (0,4,8),true,(57331/250000)⟩, ⟨areaIndex (0,2,8),false,(166519/250000)⟩,
   ⟨areaIndex (2,7,9),true,(134389/1000000)⟩, ⟨areaIndex (1,3,7),true,(152683/1000000)⟩, ⟨areaIndex (2,5,8),false,(86391/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 81, 84, 50, 95, 28, 9],⟨areaIndex (2,8,9),true,(16569/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 79, 85, 86, 97, 6],⟨areaIndex (2,3,8),true,(63703/500000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 112, 99],⟨areaIndex (0,1,8),true,(76007/250000)⟩⟩, .regular ⟨.polynomial 38,[118, 10, 53],⟨areaIndex (0,3,4),true,(423507/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[119, 17, 89],⟨areaIndex (0,3,5),true,(6913/20000)⟩⟩, .regular ⟨.polynomial 40,[121, 114, 26],⟨areaIndex (0,3,9),true,(305647/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[24, 106, 99],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 104, 85],⟨areaIndex (1,5,8),true,(72071/250000)⟩⟩,
   .regular ⟨.polynomial 43,[101, 99, 28],⟨areaIndex (2,4,5),true,(301307/1000000)⟩⟩, .regular ⟨.polynomial 44,[101, 8, 88],⟨areaIndex (2,4,9),true,(39819/125000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 54, 115, 114, 73],⟨areaIndex (1,2,3),true,(51971/500000)⟩⟩, .regular ⟨.polynomial 45,[115, 108, 11, 111, 27],⟨areaIndex (1,3,7),true,(154413/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(154413/1000000)⟩, ⟨areaIndex (1,2,3),true,(51971/500000)⟩, ⟨areaIndex (2,4,9),true,(39819/125000)⟩,
   ⟨areaIndex (2,4,5),true,(301307/1000000)⟩, ⟨areaIndex (1,5,8),true,(72071/250000)⟩, ⟨areaIndex (1,2,4),true,(298653/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(305647/1000000)⟩, ⟨areaIndex (0,3,5),true,(6913/20000)⟩, ⟨areaIndex (0,3,4),true,(423507/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(76007/250000)⟩, ⟨areaIndex (2,3,8),true,(63703/500000)⟩, ⟨areaIndex (2,8,9),true,(16569/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[1, 99, 116, 107, 34],⟨areaIndex (1,3,9),true,(12893/125000)⟩⟩, .regular ⟨.polynomial 47,[117, 97, 1, 63, 16],⟨areaIndex (1,3,8),true,(28393/200000)⟩⟩,
   .regular ⟨.polynomial 48,[114, 129, 111, 10, 113, 130, 91],⟨areaIndex (4,7,8),true,(24283/250000)⟩⟩, .regular ⟨.polynomial 19,[114, 124, 94, 16, 113, 125, 70],⟨areaIndex (0,4,7),true,(38853/200000)⟩⟩,
   .regular ⟨.polynomial 49,[132, 30, 125, 2, 10, 113, 33],⟨areaIndex (3,7,9),true,(121779/1000000)⟩⟩, .regular ⟨.polynomial 50,[5, 96, 101, 115, 114, 104, 50],⟨areaIndex (1,3,8),true,(146571/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[105, 115, 116, 102, 5, 3, 84],⟨areaIndex (7,8,9),true,(93043/1000000)⟩⟩, .regular ⟨.polynomial 25,[135, 128, 2],⟨areaIndex (0,3,9),true,(307779/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 88, 129],⟨areaIndex (4,7,9),false,(74109/125000)⟩⟩, .regular ⟨.polynomial 52,[131, 130, 2],⟨areaIndex (0,8,9),true,(279043/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[122, 119, 7],⟨areaIndex (1,4,8),true,(70783/250000)⟩⟩, .regular ⟨.polynomial 28,[0, 86, 102],⟨areaIndex (1,8,9),false,(518173/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(518173/1000000)⟩, ⟨areaIndex (1,4,8),true,(70783/250000)⟩, ⟨areaIndex (0,8,9),true,(279043/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(74109/125000)⟩, ⟨areaIndex (0,3,9),true,(307779/1000000)⟩, ⟨areaIndex (7,8,9),true,(93043/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(146571/1000000)⟩, ⟨areaIndex (3,7,9),true,(121779/1000000)⟩, ⟨areaIndex (0,4,7),true,(38853/200000)⟩,
   ⟨areaIndex (4,7,8),true,(24283/250000)⟩, ⟨areaIndex (1,3,8),true,(28393/200000)⟩, ⟨areaIndex (1,3,9),true,(12893/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [21, 30] ⟨areaIndex (0,1,9),true,(155167/1000000)⟩, .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [22, 41] ⟨areaIndex (0,1,4),true,(154451/1000000)⟩,
   .regular ⟨.polynomial 34,[15],⟨areaIndex (1,2,5),true,(51971/500000)⟩⟩, .regular ⟨.polynomial 36,[18],⟨areaIndex (2,3,4),false,(698693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[45, 125, 138, 29, 8, 15, 111],⟨areaIndex (3,7,9),true,(16653/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[46, 126, 139, 30, 141, 127, 108],⟨areaIndex (4,7,9),true,(7699/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[38, 120, 140, 149, 143, 21, 112],⟨areaIndex (4,5,7),true,(30521/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[99, 1, 140, 15, 156, 24, 136],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[100, 111, 10, 39, 108, 106],⟨areaIndex (0,1,8),false,(520011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[101, 112, 11, 40, 7, 96],⟨areaIndex (1,4,8),false,(499953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[102, 113, 12, 41, 156, 98, 96],⟨areaIndex (1,5,8),false,(91037/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[103, 114, 13, 42, 10, 133],⟨areaIndex (1,8,9),true,(29553/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(29553/125000)⟩, ⟨areaIndex (1,5,8),false,(91037/125000)⟩, ⟨areaIndex (1,4,8),false,(499953/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(520011/1000000)⟩, ⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (4,5,7),true,(30521/250000)⟩,
   ⟨areaIndex (4,7,9),true,(7699/25000)⟩, ⟨areaIndex (3,7,9),true,(16653/125000)⟩, ⟨areaIndex (2,3,4),false,(698693/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(51971/500000)⟩, ⟨areaIndex (0,1,4),true,(154451/1000000)⟩, ⟨areaIndex (0,1,9),true,(155167/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[102, 86, 13, 18, 158, 31, 149],⟨areaIndex (0,5,8),true,(172987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[102, 122, 29, 19, 10, 61],⟨areaIndex (2,5,8),false,(67779/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 23, 135, 138, 142, 20],⟨areaIndex (1,3,7),true,(3909/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[5, 24, 136, 139, 144, 29, 38],⟨areaIndex (2,7,9),true,(142313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[103, 119, 4, 17, 165, 112, 110],⟨areaIndex (0,2,8),false,(332427/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[104, 120, 5, 18, 15, 153],⟨areaIndex (0,4,8),true,(117889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[105, 121, 6, 19, 17, 110],⟨areaIndex (0,8,9),false,(123457/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[106, 122, 7, 20, 147, 130],⟨areaIndex (3,4,8),true,(101613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 122, 141, 48, 33, 140, 42],⟨areaIndex (2,3,7),true,(36517/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[69, 131, 136, 0, 18, 148],⟨areaIndex (1,5,7),true,(103133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[70, 132, 137, 1, 18, 69],⟨areaIndex (3,4,7),false,(548001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[71, 133, 138, 2, 71],⟨areaIndex (3,5,7),false,(126283/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(126283/200000)⟩, ⟨areaIndex (3,4,7),false,(548001/1000000)⟩, ⟨areaIndex (1,5,7),true,(103133/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(36517/200000)⟩, ⟨areaIndex (3,4,8),true,(101613/1000000)⟩, ⟨areaIndex (0,8,9),false,(123457/250000)⟩,
   ⟨areaIndex (0,4,8),true,(117889/500000)⟩, ⟨areaIndex (0,2,8),false,(332427/500000)⟩, ⟨areaIndex (2,7,9),true,(142313/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(3909/25000)⟩, ⟨areaIndex (2,5,8),false,(67779/100000)⟩, ⟨areaIndex (0,5,8),true,(172987/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 126, 138, 139, 173, 170, 45],⟨areaIndex (0,1,7),true,(24391/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 34, 133, 5, 153, 10],⟨areaIndex (1,3,8),true,(14677/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 35, 134, 6, 145, 40, 10],⟨areaIndex (2,8,9),true,(140421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 129, 135, 136, 147, 6],⟨areaIndex (2,3,8),true,(12911/100000)⟩⟩,
   .regular ⟨.polynomial 0,[162, 37],⟨areaIndex (0,4,9),true,(348491/500000)⟩⟩, .regular ⟨.polynomial 37,[4, 163, 150],⟨areaIndex (0,1,8),true,(61591/200000)⟩⟩,
   .regular ⟨.polynomial 38,[169, 12, 10],⟨areaIndex (0,3,4),true,(430391/1000000)⟩⟩, .regular ⟨.polynomial 39,[170, 18, 140],⟨areaIndex (0,3,5),true,(358987/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[172, 165, 27],⟨areaIndex (0,3,9),true,(39903/125000)⟩⟩, .regular ⟨.polynomial 41,[25, 157, 150],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 155, 136],⟨areaIndex (1,5,8),true,(289133/1000000)⟩⟩, .regular ⟨.polynomial 43,[152, 150, 28],⟨areaIndex (2,4,5),true,(77021/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(77021/250000)⟩, ⟨areaIndex (1,5,8),true,(289133/1000000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩,
   ⟨areaIndex (0,3,9),true,(39903/125000)⟩, ⟨areaIndex (0,3,5),true,(358987/1000000)⟩, ⟨areaIndex (0,3,4),true,(430391/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(61591/200000)⟩, ⟨areaIndex (0,4,9),true,(348491/500000)⟩, ⟨areaIndex (2,3,8),true,(12911/100000)⟩,
   ⟨areaIndex (2,8,9),true,(140421/1000000)⟩, ⟨areaIndex (1,3,8),true,(14677/100000)⟩, ⟨areaIndex (0,1,7),true,(24391/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 44,[152, 9, 139],⟨areaIndex (2,4,9),true,(326421/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 48, 166, 165, 124],⟨areaIndex (1,2,3),true,(53427/500000)⟩⟩,
   .regular ⟨.polynomial 45,[166, 159, 12, 162, 28],⟨areaIndex (1,3,7),true,(156397/1000000)⟩⟩, .regular ⟨.polynomial 46,[1, 150, 167, 158, 35],⟨areaIndex (1,3,9),true,(53299/500000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 143, 11, 41, 127],⟨areaIndex (0,4,8),true,(118361/500000)⟩⟩, .regular ⟨.polynomial 48,[165, 180, 162, 10, 42, 181, 142],⟨areaIndex (4,7,8),true,(98477/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 175, 5, 17, 171, 50, 129],⟨areaIndex (0,2,7),true,(23997/250000)⟩⟩, .regular ⟨.polynomial 19,[44, 176, 146, 18, 165, 177, 43],⟨areaIndex (0,4,7),true,(9863/50000)⟩⟩,
   .regular ⟨.polynomial 50,[5, 147, 152, 166, 165, 155, 47],⟨areaIndex (1,3,8),true,(9249/62500)⟩⟩, .regular ⟨.polynomial 51,[156, 166, 167, 153, 5, 3, 135],⟨areaIndex (7,8,9),true,(93579/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 138, 179],⟨areaIndex (4,7,9),false,(589877/1000000)⟩⟩, .regular ⟨.polynomial 52,[181, 180, 1],⟨areaIndex (0,8,9),true,(279579/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(279579/1000000)⟩, ⟨areaIndex (4,7,9),false,(589877/1000000)⟩, ⟨areaIndex (7,8,9),true,(93579/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(9249/62500)⟩, ⟨areaIndex (0,4,7),true,(9863/50000)⟩, ⟨areaIndex (0,2,7),true,(23997/250000)⟩,
   ⟨areaIndex (4,7,8),true,(98477/1000000)⟩, ⟨areaIndex (0,4,8),true,(118361/500000)⟩, ⟨areaIndex (1,3,9),true,(53299/500000)⟩,
   ⟨areaIndex (1,3,7),true,(156397/1000000)⟩, ⟨areaIndex (1,2,3),true,(53427/500000)⟩, ⟨areaIndex (2,4,9),true,(326421/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 53,[172, 169, 6],⟨areaIndex (1,4,8),true,(284477/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 136, 152],⟨areaIndex (1,8,9),false,(129207/250000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [20, 31] ⟨areaIndex (0,1,9),true,(159297/1000000)⟩, .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [21, 41] ⟨areaIndex (0,1,4),true,(157453/1000000)⟩,
   .regular ⟨.polynomial 34,[14],⟨areaIndex (1,2,5),true,(53427/500000)⟩⟩, .regular ⟨.polynomial 36,[17],⟨areaIndex (2,3,4),false,(172979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[45, 175, 188, 29, 21, 14, 161],⟨areaIndex (3,7,9),true,(13589/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[46, 176, 189, 30, 26, 177, 158],⟨areaIndex (4,7,9),true,(308501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[39, 170, 190, 13, 193, 20, 162],⟨areaIndex (4,5,7),true,(61543/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[149, 1, 190, 13, 206, 23, 186],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[150, 161, 10, 17, 158, 156],⟨areaIndex (0,1,8),false,(64991/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[151, 162, 11, 18, 7, 146],⟨areaIndex (1,4,8),false,(124773/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(124773/250000)⟩, ⟨areaIndex (0,1,8),false,(64991/125000)⟩, ⟨areaIndex (1,2,7),true,(114949/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(61543/500000)⟩, ⟨areaIndex (4,7,9),true,(308501/1000000)⟩, ⟨areaIndex (3,7,9),true,(13589/100000)⟩,
   ⟨areaIndex (2,3,4),false,(172979/250000)⟩, ⟨areaIndex (1,2,5),true,(53427/500000)⟩, ⟨areaIndex (0,1,4),true,(157453/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(159297/1000000)⟩, ⟨areaIndex (1,8,9),false,(129207/250000)⟩, ⟨areaIndex (1,4,8),true,(284477/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[152, 163, 12, 19, 206, 148, 146],⟨areaIndex (1,5,8),false,(728071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[153, 164, 13, 20, 10, 183],⟨areaIndex (1,8,9),true,(59321/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[152, 42, 13, 17, 208, 30, 199],⟨areaIndex (0,5,8),true,(17761/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[152, 172, 28, 18, 10, 111],⟨areaIndex (2,5,8),false,(338111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 22, 185, 188, 192, 19],⟨areaIndex (1,3,7),true,(156893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[5, 23, 186, 189, 194, 28, 38],⟨areaIndex (2,7,9),true,(145331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[153, 169, 4, 17, 215, 162, 160],⟨areaIndex (0,2,8),false,(83057/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[154, 170, 5, 18, 15, 38],⟨areaIndex (0,4,8),true,(119041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[155, 171, 6, 19, 17, 160],⟨areaIndex (0,8,9),false,(19683/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[156, 172, 7, 20, 197, 180],⟨areaIndex (3,4,8),true,(101753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 172, 191, 48, 32, 190, 42],⟨areaIndex (2,3,7),true,(37001/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[119, 181, 186, 0, 18, 198],⟨areaIndex (1,5,7),true,(26007/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(26007/250000)⟩, ⟨areaIndex (2,3,7),true,(37001/200000)⟩, ⟨areaIndex (3,4,8),true,(101753/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(19683/40000)⟩, ⟨areaIndex (0,4,8),true,(119041/500000)⟩, ⟨areaIndex (0,2,8),false,(83057/125000)⟩,
   ⟨areaIndex (2,7,9),true,(145331/1000000)⟩, ⟨areaIndex (1,3,7),true,(156893/1000000)⟩, ⟨areaIndex (2,5,8),false,(338111/500000)⟩,
   ⟨areaIndex (0,5,8),true,(17761/100000)⟩, ⟨areaIndex (1,8,9),true,(59321/250000)⟩, ⟨areaIndex (1,5,8),false,(728071/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[120, 182, 187, 1, 18, 119],⟨areaIndex (3,4,7),false,(542253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[121, 183, 188, 2, 121],⟨areaIndex (3,5,7),false,(125799/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 176, 188, 189, 223, 220, 44],⟨areaIndex (0,1,7),true,(61281/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 33, 183, 5, 203, 10],⟨areaIndex (1,3,8),true,(74233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 34, 184, 6, 195, 39, 10],⟨areaIndex (2,8,9),true,(142853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 179, 185, 186, 197, 6],⟨areaIndex (2,3,8),true,(25993/200000)⟩⟩,
   .regular ⟨.polynomial 0,[212, 36],⟨areaIndex (0,4,9),true,(698327/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 213, 200],⟨areaIndex (0,1,8),true,(154281/500000)⟩⟩,
   .regular ⟨.polynomial 38,[219, 12, 10],⟨areaIndex (0,3,4),true,(86567/200000)⟩⟩, .regular ⟨.polynomial 39,[220, 18, 190],⟨areaIndex (0,3,5),true,(36361/100000)⟩⟩,
   .regular ⟨.polynomial 40,[222, 215, 27],⟨areaIndex (0,3,9),true,(32189/100000)⟩⟩, .regular ⟨.polynomial 41,[25, 207, 200],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,3,9),true,(32189/100000)⟩, ⟨areaIndex (0,3,5),true,(36361/100000)⟩,
   ⟨areaIndex (0,3,4),true,(86567/200000)⟩, ⟨areaIndex (0,1,8),true,(154281/500000)⟩, ⟨areaIndex (0,4,9),true,(698327/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(25993/200000)⟩, ⟨areaIndex (2,8,9),true,(142853/1000000)⟩, ⟨areaIndex (1,3,8),true,(74233/500000)⟩,
   ⟨areaIndex (0,1,7),true,(61281/500000)⟩, ⟨areaIndex (3,5,7),false,(125799/200000)⟩, ⟨areaIndex (3,4,7),false,(542253/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 42,[12, 205, 186],⟨areaIndex (1,5,8),true,(72507/250000)⟩⟩, .regular ⟨.polynomial 43,[202, 200, 28],⟨areaIndex (2,4,5),true,(154543/500000)⟩⟩,
   .regular ⟨.polynomial 44,[202, 9, 189],⟨areaIndex (2,4,9),true,(328853/1000000)⟩⟩, .regular ⟨.polynomial 7,[3, 47, 216, 215, 174],⟨areaIndex (1,2,3),true,(54021/500000)⟩⟩,
   .regular ⟨.polynomial 45,[216, 209, 12, 212, 28],⟨areaIndex (1,3,7),true,(156983/1000000)⟩⟩, .regular ⟨.polynomial 46,[1, 200, 217, 208, 35],⟨areaIndex (1,3,9),true,(107801/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 193, 11, 41, 177],⟨areaIndex (0,4,8),true,(23851/100000)⟩⟩, .regular ⟨.polynomial 48,[215, 230, 212, 10, 42, 231, 192],⟨areaIndex (4,7,8),true,(98939/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 225, 5, 17, 221, 48, 179],⟨areaIndex (0,2,7),true,(96877/1000000)⟩⟩, .regular ⟨.polynomial 19,[44, 226, 196, 18, 215, 227, 43],⟨areaIndex (0,4,7),true,(317/1600)⟩⟩,
   .regular ⟨.polynomial 50,[5, 197, 202, 216, 215, 205, 47],⟨areaIndex (1,3,8),true,(37207/250000)⟩⟩, .regular ⟨.polynomial 51,[206, 216, 217, 203, 5, 3, 185],⟨areaIndex (7,8,9),true,(93767/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(93767/1000000)⟩, ⟨areaIndex (1,3,8),true,(37207/250000)⟩, ⟨areaIndex (0,4,7),true,(317/1600)⟩,
   ⟨areaIndex (0,2,7),true,(96877/1000000)⟩, ⟨areaIndex (4,7,8),true,(98939/1000000)⟩, ⟨areaIndex (0,4,8),true,(23851/100000)⟩,
   ⟨areaIndex (1,3,9),true,(107801/1000000)⟩, ⟨areaIndex (1,3,7),true,(156983/1000000)⟩, ⟨areaIndex (1,2,3),true,(54021/500000)⟩,
   ⟨areaIndex (2,4,9),true,(328853/1000000)⟩, ⟨areaIndex (2,4,5),true,(154543/500000)⟩, ⟨areaIndex (1,5,8),true,(72507/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 26,[2, 188, 229],⟨areaIndex (4,7,9),false,(147253/250000)⟩⟩, .regular ⟨.polynomial 52,[231, 230, 1],⟨areaIndex (0,8,9),true,(279767/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[222, 219, 6],⟨areaIndex (1,4,8),true,(284939/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 186, 202],⟨areaIndex (1,8,9),false,(258183/500000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [20, 31] ⟨areaIndex (0,1,9),true,(8007/50000)⟩, .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [21, 41] ⟨areaIndex (0,1,4),true,(158023/1000000)⟩,
   .regular ⟨.polynomial 34,[14],⟨areaIndex (1,2,5),true,(54021/500000)⟩⟩, .regular ⟨.polynomial 36,[17],⟨areaIndex (2,3,4),false,(345457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[45, 225, 238, 29, 21, 14, 211],⟨areaIndex (3,7,9),true,(136589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[46, 226, 239, 30, 26, 227, 208],⟨areaIndex (4,7,9),true,(38597/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[39, 220, 240, 13, 243, 20, 212],⟨areaIndex (4,5,7),true,(30811/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[199, 1, 240, 13, 256, 23, 236],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (4,5,7),true,(30811/250000)⟩, ⟨areaIndex (4,7,9),true,(38597/125000)⟩,
   ⟨areaIndex (3,7,9),true,(136589/1000000)⟩, ⟨areaIndex (2,3,4),false,(345457/500000)⟩, ⟨areaIndex (1,2,5),true,(54021/500000)⟩,
   ⟨areaIndex (0,1,4),true,(158023/1000000)⟩, ⟨areaIndex (0,1,9),true,(8007/50000)⟩, ⟨areaIndex (1,8,9),false,(258183/500000)⟩,
   ⟨areaIndex (1,4,8),true,(284939/1000000)⟩, ⟨areaIndex (0,8,9),true,(279767/1000000)⟩, ⟨areaIndex (4,7,9),false,(147253/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[200, 211, 10, 17, 208, 206],⟨areaIndex (0,1,8),false,(129977/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[201, 212, 11, 18, 7, 196],⟨areaIndex (1,4,8),false,(12471/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[202, 213, 12, 19, 256, 198, 196],⟨areaIndex (1,5,8),false,(727993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[203, 214, 13, 20, 10, 233],⟨areaIndex (1,8,9),true,(237521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[202, 42, 13, 17, 258, 30, 249],⟨areaIndex (0,5,8),true,(8961/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[202, 222, 28, 18, 10, 161],⟨areaIndex (2,5,8),false,(675337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 22, 235, 238, 242, 19],⟨areaIndex (1,3,7),true,(15713/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[5, 23, 236, 239, 244, 28, 38],⟨areaIndex (2,7,9),true,(18283/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[203, 219, 4, 17, 265, 212, 210],⟨areaIndex (0,2,8),false,(664319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[204, 220, 5, 18, 15, 38],⟨areaIndex (0,4,8),true,(23893/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[205, 221, 6, 19, 17, 210],⟨areaIndex (0,8,9),false,(491533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[206, 222, 7, 20, 247, 230],⟨areaIndex (3,4,8),true,(101801/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(101801/1000000)⟩, ⟨areaIndex (0,8,9),false,(491533/1000000)⟩, ⟨areaIndex (0,4,8),true,(23893/100000)⟩,
   ⟨areaIndex (0,2,8),false,(664319/1000000)⟩, ⟨areaIndex (2,7,9),true,(18283/125000)⟩, ⟨areaIndex (1,3,7),true,(15713/100000)⟩,
   ⟨areaIndex (2,5,8),false,(675337/1000000)⟩, ⟨areaIndex (0,5,8),true,(8961/50000)⟩, ⟨areaIndex (1,8,9),true,(237521/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(727993/1000000)⟩, ⟨areaIndex (1,4,8),false,(12471/25000)⟩, ⟨areaIndex (0,1,8),false,(129977/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 222, 241, 48, 32, 240, 42],⟨areaIndex (2,3,7),true,(186029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[169, 231, 236, 0, 18, 248],⟨areaIndex (1,5,7),true,(52197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[170, 232, 237, 1, 18, 169],⟨areaIndex (3,4,7),false,(135281/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[171, 233, 238, 2, 171],⟨areaIndex (3,5,7),false,(627971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 226, 238, 239, 273, 270, 44],⟨areaIndex (0,1,7),true,(30671/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,3, false⟩,[2, 33, 233, 5, 253, 10],⟨areaIndex (1,3,8),true,(74417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[3, 34, 234, 6, 245, 39, 10],⟨areaIndex (2,8,9),true,(28711/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 229, 235, 236, 247, 6],⟨areaIndex (2,3,8),true,(16291/125000)⟩⟩,
   .regular ⟨.polynomial 0,[262, 36],⟨areaIndex (0,4,9),true,(698789/1000000)⟩⟩, .regular ⟨.polynomial 37,[4, 263, 250],⟨areaIndex (0,1,8),true,(77171/250000)⟩⟩,
   .regular ⟨.polynomial 38,[269, 12, 10],⟨areaIndex (0,3,4),true,(433731/1000000)⟩⟩, .regular ⟨.polynomial 39,[270, 18, 240],⟨areaIndex (0,3,5),true,(18261/50000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(18261/50000)⟩, ⟨areaIndex (0,3,4),true,(433731/1000000)⟩, ⟨areaIndex (0,1,8),true,(77171/250000)⟩,
   ⟨areaIndex (0,4,9),true,(698789/1000000)⟩, ⟨areaIndex (2,3,8),true,(16291/125000)⟩, ⟨areaIndex (2,8,9),true,(28711/200000)⟩,
   ⟨areaIndex (1,3,8),true,(74417/500000)⟩, ⟨areaIndex (0,1,7),true,(30671/250000)⟩, ⟨areaIndex (3,5,7),false,(627971/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(135281/250000)⟩, ⟨areaIndex (1,5,7),true,(52197/500000)⟩, ⟨areaIndex (2,3,7),true,(186029/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 40,[272, 265, 27],⟨areaIndex (0,3,9),true,(322589/1000000)⟩⟩, .regular ⟨.polynomial 41,[25, 257, 250],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 255, 236],⟨areaIndex (1,5,8),true,(145197/500000)⟩⟩, .regular ⟨.polynomial 43,[252, 250, 28],⟨areaIndex (2,4,5),true,(77311/250000)⟩⟩,
   .regular ⟨.polynomial 44,[252, 9, 239],⟨areaIndex (2,4,9),true,(65911/200000)⟩⟩, .regular ⟨.polynomial 7,[3, 47, 266, 265, 224],⟨areaIndex (1,2,3),true,(108449/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[266, 259, 12, 262, 28],⟨areaIndex (1,3,7),true,(157131/1000000)⟩⟩, .regular ⟨.polynomial 46,[1, 250, 267, 258, 35],⟨areaIndex (1,3,9),true,(108013/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 243, 11, 41, 227],⟨areaIndex (0,4,8),true,(239077/1000000)⟩⟩, .regular ⟨.polynomial 48,[265, 280, 262, 10, 42, 281, 242],⟨areaIndex (4,7,8),true,(19821/200000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 275, 5, 17, 271, 48, 229],⟨areaIndex (0,2,7),true,(97111/1000000)⟩⟩, .regular ⟨.polynomial 19,[44, 276, 246, 18, 265, 277, 43],⟨areaIndex (0,4,7),true,(198407/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(198407/1000000)⟩, ⟨areaIndex (0,2,7),true,(97111/1000000)⟩, ⟨areaIndex (4,7,8),true,(19821/200000)⟩,
   ⟨areaIndex (0,4,8),true,(239077/1000000)⟩, ⟨areaIndex (1,3,9),true,(108013/1000000)⟩, ⟨areaIndex (1,3,7),true,(157131/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(108449/1000000)⟩, ⟨areaIndex (2,4,9),true,(65911/200000)⟩, ⟨areaIndex (2,4,5),true,(77311/250000)⟩,
   ⟨areaIndex (1,5,8),true,(145197/500000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (0,3,9),true,(322589/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 50,[5, 247, 252, 266, 265, 255, 47],⟨areaIndex (1,3,8),true,(14907/100000)⟩⟩, .regular ⟨.polynomial 51,[256, 266, 267, 253, 5, 3, 235],⟨areaIndex (7,8,9),true,(9381/100000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 238, 279],⟨areaIndex (4,7,9),false,(58873/100000)⟩⟩, .regular ⟨.polynomial 52,[281, 280, 1],⟨areaIndex (0,8,9),true,(27981/100000)⟩⟩,
   .regular ⟨.polynomial 53,[272, 269, 6],⟨areaIndex (1,4,8),true,(57021/200000)⟩⟩, .regular ⟨.polynomial 28,[0, 236, 252],⟨areaIndex (1,8,9),false,(2581/5000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [20, 31] ⟨areaIndex (0,1,9),true,(80183/500000)⟩, .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [21, 41] ⟨areaIndex (0,1,4),true,(79081/500000)⟩,
   .regular ⟨.polynomial 34,[14],⟨areaIndex (1,2,5),true,(108449/1000000)⟩⟩, .regular ⟨.polynomial 36,[17],⟨areaIndex (2,3,4),false,(172689/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[45, 275, 288, 29, 21, 14, 261],⟨areaIndex (3,7,9),true,(136753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,4,9, true⟩,[46, 276, 289, 30, 26, 277, 258],⟨areaIndex (4,7,9),true,(308867/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(308867/1000000)⟩, ⟨areaIndex (3,7,9),true,(136753/1000000)⟩, ⟨areaIndex (2,3,4),false,(172689/250000)⟩,
   ⟨areaIndex (1,2,5),true,(108449/1000000)⟩, ⟨areaIndex (0,1,4),true,(79081/500000)⟩, ⟨areaIndex (0,1,9),true,(80183/500000)⟩,
   ⟨areaIndex (1,8,9),false,(2581/5000)⟩, ⟨areaIndex (1,4,8),true,(57021/200000)⟩, ⟨areaIndex (0,8,9),true,(27981/100000)⟩,
   ⟨areaIndex (4,7,9),false,(58873/100000)⟩, ⟨areaIndex (7,8,9),true,(9381/100000)⟩, ⟨areaIndex (1,3,8),true,(14907/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[39, 270, 290, 13, 293, 20, 262],⟨areaIndex (4,5,7),true,(15409/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[249, 1, 290, 13, 306, 23, 286],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[250, 261, 10, 17, 258, 256],⟨areaIndex (0,1,8),false,(519901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[251, 262, 11, 18, 7, 246],⟨areaIndex (1,4,8),false,(249391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[252, 263, 12, 19, 306, 248, 246],⟨areaIndex (1,5,8),false,(29119/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[253, 264, 13, 20, 10, 283],⟨areaIndex (1,8,9),true,(237579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[252, 42, 13, 17, 308, 30, 299],⟨areaIndex (0,5,8),true,(179783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[252, 272, 28, 18, 10, 211],⟨areaIndex (2,5,8),false,(337539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 22, 285, 288, 292, 19],⟨areaIndex (1,3,7),true,(157193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[5, 23, 286, 289, 294, 28, 38],⟨areaIndex (2,7,9),true,(36633/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[253, 269, 4, 17, 315, 262, 260],⟨areaIndex (0,2,8),false,(66427/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[254, 270, 5, 18, 15, 38],⟨areaIndex (0,4,8),true,(239221/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(239221/1000000)⟩, ⟨areaIndex (0,2,8),false,(66427/100000)⟩, ⟨areaIndex (2,7,9),true,(36633/250000)⟩,
   ⟨areaIndex (1,3,7),true,(157193/1000000)⟩, ⟨areaIndex (2,5,8),false,(337539/500000)⟩, ⟨areaIndex (0,5,8),true,(179783/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(237579/1000000)⟩, ⟨areaIndex (1,5,8),false,(29119/40000)⟩, ⟨areaIndex (1,4,8),false,(249391/500000)⟩,
   ⟨areaIndex (0,1,8),false,(519901/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (4,5,7),true,(15409/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[255, 271, 6, 19, 17, 260],⟨areaIndex (0,8,9),false,(245673/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[256, 272, 7, 20, 297, 280],⟨areaIndex (3,4,8),true,(50909/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 272, 291, 48, 32, 290, 42],⟨areaIndex (2,3,7),true,(186391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[219, 281, 286, 0, 18, 298],⟨areaIndex (1,5,7),true,(104519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[220, 282, 287, 1, 18, 219],⟨areaIndex (3,4,7),false,(540861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[221, 283, 288, 2, 221],⟨areaIndex (3,5,7),false,(627609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 276, 288, 289, 323, 320, 44],⟨areaIndex (0,1,7),true,(122713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 33, 283, 5, 294, 38, 9],⟨areaIndex (2,8,9),true,(17969/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 278, 284, 285, 296, 5],⟨areaIndex (2,3,8),true,(130457/1000000)⟩⟩, .regular ⟨.polynomial 0,[311, 35],⟨areaIndex (0,4,9),true,(139791/200000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 312, 299],⟨areaIndex (0,1,8),true,(308713/1000000)⟩⟩, .regular ⟨.polynomial 38,[318, 11, 9],⟨areaIndex (0,3,4),true,(434039/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(434039/1000000)⟩, ⟨areaIndex (0,1,8),true,(308713/1000000)⟩, ⟨areaIndex (0,4,9),true,(139791/200000)⟩,
   ⟨areaIndex (2,3,8),true,(130457/1000000)⟩, ⟨areaIndex (2,8,9),true,(17969/125000)⟩, ⟨areaIndex (0,1,7),true,(122713/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(627609/1000000)⟩, ⟨areaIndex (3,4,7),false,(540861/1000000)⟩, ⟨areaIndex (1,5,7),true,(104519/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(186391/1000000)⟩, ⟨areaIndex (3,4,8),true,(50909/500000)⟩, ⟨areaIndex (0,8,9),false,(245673/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 39,[319, 17, 289],⟨areaIndex (0,3,5),true,(365783/1000000)⟩⟩, .regular ⟨.polynomial 40,[321, 314, 26],⟨areaIndex (0,3,9),true,(322753/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[24, 306, 299],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 42,[11, 304, 285],⟨areaIndex (1,5,8),true,(290519/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[301, 299, 27],⟨areaIndex (2,4,5),true,(38659/125000)⟩⟩, .regular ⟨.polynomial 44,[301, 9, 288],⟨areaIndex (2,4,9),true,(41219/125000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 46, 315, 314, 273],⟨areaIndex (1,2,3),true,(108521/1000000)⟩⟩, .regular ⟨.polynomial 46,[0, 298, 315, 306, 33],⟨areaIndex (1,3,9),true,(108047/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 291, 10, 39, 275],⟨areaIndex (0,4,8),true,(119637/500000)⟩⟩, .regular ⟨.polynomial 48,[313, 328, 310, 9, 40, 329, 290],⟨areaIndex (4,7,8),true,(99163/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 323, 4, 15, 319, 46, 277],⟨areaIndex (0,2,7),true,(48589/500000)⟩⟩, .regular ⟨.polynomial 19,[42, 324, 294, 16, 313, 325, 41],⟨areaIndex (0,4,7),true,(99253/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(99253/500000)⟩, ⟨areaIndex (0,2,7),true,(48589/500000)⟩, ⟨areaIndex (4,7,8),true,(99163/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(119637/500000)⟩, ⟨areaIndex (1,3,9),true,(108047/1000000)⟩, ⟨areaIndex (1,2,3),true,(108521/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(41219/125000)⟩, ⟨areaIndex (2,4,5),true,(38659/125000)⟩, ⟨areaIndex (1,5,8),true,(290519/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(12039/40000)⟩, ⟨areaIndex (0,3,9),true,(322753/1000000)⟩, ⟨areaIndex (0,3,5),true,(365783/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 50,[27, 295, 300, 314, 313, 303, 45],⟨areaIndex (1,3,8),true,(149151/1000000)⟩⟩, .regular ⟨.polynomial 51,[304, 314, 315, 301, 5, 3, 283],⟨areaIndex (7,8,9),true,(93821/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 286, 327],⟨areaIndex (4,7,9),false,(588631/1000000)⟩⟩, .regular ⟨.polynomial 52,[329, 328, 1],⟨areaIndex (0,8,9),true,(279821/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[320, 317, 6],⟨areaIndex (1,4,8),true,(285163/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 284, 300],⟨areaIndex (1,8,9),false,(258071/500000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [19, 29] ⟨areaIndex (0,1,9),true,(80219/500000)⟩, .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [20, 39] ⟨areaIndex (0,1,4),true,(79097/500000)⟩,
   .regular ⟨.polynomial 34,[13],⟨areaIndex (1,2,5),true,(108521/1000000)⟩⟩, .regular ⟨.polynomial 36,[16],⟨areaIndex (2,3,4),false,(86341/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[43, 323, 336, 27, 20, 14, 309],⟨areaIndex (3,7,9),true,(136789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[36, 317, 337, 12, 340, 18, 309],⟨areaIndex (4,5,7),true,(61639/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(61639/500000)⟩, ⟨areaIndex (3,7,9),true,(136789/1000000)⟩, ⟨areaIndex (2,3,4),false,(86341/125000)⟩,
   ⟨areaIndex (1,2,5),true,(108521/1000000)⟩, ⟨areaIndex (0,1,4),true,(79097/500000)⟩, ⟨areaIndex (0,1,9),true,(80219/500000)⟩,
   ⟨areaIndex (1,8,9),false,(258071/500000)⟩, ⟨areaIndex (1,4,8),true,(285163/1000000)⟩, ⟨areaIndex (0,8,9),true,(279821/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(588631/1000000)⟩, ⟨areaIndex (7,8,9),true,(93821/1000000)⟩, ⟨areaIndex (1,3,8),true,(149151/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[296, 307, 8, 15, 304, 302],⟨areaIndex (0,1,8),false,(519899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[297, 308, 9, 16, 5, 292],⟨areaIndex (1,4,8),false,(498767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[298, 309, 10, 17, 352, 294, 292],⟨areaIndex (1,5,8),false,(72797/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[299, 310, 11, 18, 8, 329],⟨areaIndex (1,8,9),true,(47519/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[298, 38, 11, 15, 354, 27, 345],⟨areaIndex (0,5,8),true,(179981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[298, 318, 25, 16, 8, 257],⟨areaIndex (2,5,8),false,(674997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 20, 331, 334, 338, 17],⟨areaIndex (1,3,7),true,(157213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[5, 21, 332, 335, 340, 25, 35],⟨areaIndex (2,7,9),true,(146607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,2, true⟩,[299, 315, 4, 15, 361, 308, 306],⟨areaIndex (0,2,8),false,(664253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[300, 316, 5, 16, 13, 35],⟨areaIndex (0,4,8),true,(239323/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[301, 317, 6, 17, 15, 306],⟨areaIndex (0,8,9),false,(491281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[302, 318, 7, 18, 343, 326],⟨areaIndex (3,4,8),true,(1591/15625)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(1591/15625)⟩, ⟨areaIndex (0,8,9),false,(491281/1000000)⟩, ⟨areaIndex (0,4,8),true,(239323/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(664253/1000000)⟩, ⟨areaIndex (2,7,9),true,(146607/1000000)⟩, ⟨areaIndex (1,3,7),true,(157213/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(674997/1000000)⟩, ⟨areaIndex (0,5,8),true,(179981/1000000)⟩, ⟨areaIndex (1,8,9),true,(47519/200000)⟩,
   ⟨areaIndex (1,5,8),false,(72797/100000)⟩, ⟨areaIndex (1,4,8),false,(498767/1000000)⟩, ⟨areaIndex (0,1,8),false,(519899/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[9, 318, 337, 44, 29, 336, 39],⟨areaIndex (2,3,7),true,(93233/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[265, 327, 332, 0, 16, 344],⟨areaIndex (1,5,7),true,(104541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[266, 328, 333, 1, 16, 265],⟨areaIndex (3,4,7),false,(54081/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[267, 329, 334, 2, 267],⟨areaIndex (3,5,7),false,(313767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 322, 334, 335, 369, 366, 41],⟨areaIndex (0,1,7),true,(767/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[2, 31, 329, 5, 340, 35, 9],⟨areaIndex (2,8,9),true,(71903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 324, 330, 331, 342, 5],⟨areaIndex (2,3,8),true,(32621/250000)⟩⟩, .regular ⟨.polynomial 0,[357, 33],⟨areaIndex (0,4,9),true,(699013/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 358, 345],⟨areaIndex (0,1,8),true,(3859/12500)⟩⟩, .regular ⟨.polynomial 38,[364, 11, 9],⟨areaIndex (0,3,4),true,(434147/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[365, 17, 335],⟨areaIndex (0,3,5),true,(365981/1000000)⟩⟩, .regular ⟨.polynomial 40,[367, 360, 24],⟨areaIndex (0,3,9),true,(322789/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(322789/1000000)⟩, ⟨areaIndex (0,3,5),true,(365981/1000000)⟩, ⟨areaIndex (0,3,4),true,(434147/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(3859/12500)⟩, ⟨areaIndex (0,4,9),true,(699013/1000000)⟩, ⟨areaIndex (2,3,8),true,(32621/250000)⟩,
   ⟨areaIndex (2,8,9),true,(71903/500000)⟩, ⟨areaIndex (0,1,7),true,(767/6250)⟩, ⟨areaIndex (3,5,7),false,(313767/500000)⟩,
   ⟨areaIndex (3,4,7),false,(54081/100000)⟩, ⟨areaIndex (1,5,7),true,(104541/1000000)⟩, ⟨areaIndex (2,3,7),true,(93233/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 42,[10, 349, 330],⟨areaIndex (1,5,8),true,(290541/1000000)⟩⟩, .regular ⟨.polynomial 43,[346, 344, 25],⟨areaIndex (2,4,5),true,(154639/500000)⟩⟩,
   .regular ⟨.polynomial 44,[346, 8, 333],⟨areaIndex (2,4,9),true,(164903/500000)⟩⟩, .regular ⟨.polynomial 7,[48, 43, 360, 359, 318],⟨areaIndex (1,2,3),true,(27133/250000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 343, 360, 351, 30],⟨areaIndex (1,3,9),true,(108053/1000000)⟩⟩, .regular ⟨.polynomial 8,[33, 336, 9, 36, 320],⟨areaIndex (0,4,8),true,(239341/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[358, 373, 355, 8, 37, 374, 335],⟨areaIndex (4,7,8),true,(99183/1000000)⟩⟩, .regular ⟨.polynomial 54,[52, 368, 4, 14, 364, 43, 322],⟨areaIndex (0,2,7),true,(48599/500000)⟩⟩,
   .regular ⟨.polynomial 19,[39, 369, 339, 15, 358, 370, 38],⟨areaIndex (0,4,7),true,(9927/50000)⟩⟩, .regular ⟨.polynomial 50,[26, 340, 345, 359, 358, 348, 42],⟨areaIndex (1,3,8),true,(149179/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[349, 359, 360, 346, 5, 3, 328],⟨areaIndex (7,8,9),true,(1466/15625)⟩⟩, .regular ⟨.polynomial 26,[2, 331, 372],⟨areaIndex (4,7,9),false,(588597/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(588597/1000000)⟩, ⟨areaIndex (7,8,9),true,(1466/15625)⟩, ⟨areaIndex (1,3,8),true,(149179/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(9927/50000)⟩, ⟨areaIndex (0,2,7),true,(48599/500000)⟩, ⟨areaIndex (4,7,8),true,(99183/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(239341/1000000)⟩, ⟨areaIndex (1,3,9),true,(108053/1000000)⟩, ⟨areaIndex (1,2,3),true,(27133/250000)⟩,
   ⟨areaIndex (2,4,9),true,(164903/500000)⟩, ⟨areaIndex (2,4,5),true,(154639/500000)⟩, ⟨areaIndex (1,5,8),true,(290541/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 52,[374, 373, 1],⟨areaIndex (0,8,9),true,(17489/62500)⟩⟩, .regular ⟨.polynomial 53,[365, 362, 6],⟨areaIndex (1,4,8),true,(285183/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 329, 345],⟨areaIndex (1,8,9),false,(258061/500000)⟩⟩, .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [18, 28] ⟨areaIndex (0,1,9),true,(160461/1000000)⟩,
   .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [19, 38] ⟨areaIndex (0,1,4),true,(79101/500000)⟩, .regular ⟨.polynomial 34,[13],⟨areaIndex (1,2,5),true,(27133/250000)⟩⟩,
   .regular ⟨.polynomial 36,[16],⟨areaIndex (2,3,4),false,(345361/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[42, 368, 381, 26, 19, 14, 354],⟨areaIndex (3,7,9),true,(136797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[35, 362, 382, 12, 385, 18, 354],⟨areaIndex (4,5,7),true,(1541/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,1, true⟩,[341, 352, 8, 15, 349, 347],⟨areaIndex (0,1,8),false,(259949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[342, 353, 9, 16, 5, 337],⟨areaIndex (1,4,8),false,(498763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,5, false⟩,[343, 354, 10, 17, 397, 339, 337],⟨areaIndex (1,5,8),false,(727969/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(727969/1000000)⟩, ⟨areaIndex (1,4,8),false,(498763/1000000)⟩, ⟨areaIndex (0,1,8),false,(259949/500000)⟩,
   ⟨areaIndex (4,5,7),true,(1541/12500)⟩, ⟨areaIndex (3,7,9),true,(136797/1000000)⟩, ⟨areaIndex (2,3,4),false,(345361/500000)⟩,
   ⟨areaIndex (1,2,5),true,(27133/250000)⟩, ⟨areaIndex (0,1,4),true,(79101/500000)⟩, ⟨areaIndex (0,1,9),true,(160461/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(258061/500000)⟩, ⟨areaIndex (1,4,8),true,(285183/1000000)⟩, ⟨areaIndex (0,8,9),true,(17489/62500)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[344, 355, 11, 18, 8, 374],⟨areaIndex (1,8,9),true,(297/1250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[343, 37, 11, 15, 399, 26, 390],⟨areaIndex (0,5,8),true,(3601/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[343, 363, 25, 16, 8, 302],⟨areaIndex (2,5,8),false,(67497/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[4, 20, 376, 379, 383, 17],⟨areaIndex (1,3,7),true,(7861/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[343, 359, 3, 14, 11, 32],⟨areaIndex (0,4,8),true,(119679/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[344, 360, 4, 15, 13, 349],⟨areaIndex (0,8,9),false,(491259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[345, 361, 5, 16, 386, 369],⟨areaIndex (3,4,8),true,(50913/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[7, 361, 380, 41, 27, 379, 36],⟨areaIndex (2,3,7),true,(186479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[308, 370, 375, 0, 14, 387],⟨areaIndex (1,5,7),true,(20909/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[6, 363, 375, 376, 410, 407, 36],⟨areaIndex (0,1,7),true,(61361/500000)⟩⟩,
   .regular ⟨.polynomial 0,[396, 27],⟨areaIndex (0,4,9),true,(699033/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 397, 384],⟨areaIndex (0,1,8),true,(154361/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(154361/500000)⟩, ⟨areaIndex (0,4,9),true,(699033/1000000)⟩, ⟨areaIndex (0,1,7),true,(61361/500000)⟩,
   ⟨areaIndex (1,5,7),true,(20909/200000)⟩, ⟨areaIndex (2,3,7),true,(186479/1000000)⟩, ⟨areaIndex (3,4,8),true,(50913/500000)⟩,
   ⟨areaIndex (0,8,9),false,(491259/1000000)⟩, ⟨areaIndex (0,4,8),true,(119679/500000)⟩, ⟨areaIndex (1,3,7),true,(7861/50000)⟩,
   ⟨areaIndex (2,5,8),false,(67497/100000)⟩, ⟨areaIndex (0,5,8),true,(3601/20000)⟩, ⟨areaIndex (1,8,9),true,(297/1250)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 38,[403, 7, 5],⟨areaIndex (0,3,4),true,(54273/125000)⟩⟩, .regular ⟨.polynomial 39,[404, 11, 374],⟨areaIndex (0,3,5),true,(7321/20000)⟩⟩,
   .regular ⟨.polynomial 40,[406, 399, 18],⟨areaIndex (0,3,9),true,(322797/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 388, 369],⟨areaIndex (1,5,8),true,(58109/200000)⟩⟩,
   .regular ⟨.polynomial 43,[385, 383, 19],⟨areaIndex (2,4,5),true,(1933/6250)⟩⟩, .regular ⟨.polynomial 7,[86, 36, 398, 397, 356],⟨areaIndex (1,2,3),true,(54267/500000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 381, 398, 389, 23],⟨areaIndex (1,3,9),true,(54027/500000)⟩⟩, .regular ⟨.polynomial 8,[26, 374, 8, 29, 358],⟨areaIndex (0,4,8),true,(59841/250000)⟩⟩,
   .regular ⟨.polynomial 48,[396, 411, 393, 7, 30, 412, 373],⟨areaIndex (4,7,8),true,(9919/100000)⟩⟩, .regular ⟨.polynomial 19,[31, 406, 376, 11, 395, 407, 30],⟨areaIndex (0,4,7),true,(24819/125000)⟩⟩,
   .regular ⟨.polynomial 50,[18, 377, 382, 396, 395, 385, 34],⟨areaIndex (1,3,8),true,(149189/1000000)⟩⟩, .regular ⟨.polynomial 51,[386, 396, 397, 383, 4, 2, 365],⟨areaIndex (7,8,9),true,(3753/40000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(3753/40000)⟩, ⟨areaIndex (1,3,8),true,(149189/1000000)⟩, ⟨areaIndex (0,4,7),true,(24819/125000)⟩,
   ⟨areaIndex (4,7,8),true,(9919/100000)⟩, ⟨areaIndex (0,4,8),true,(59841/250000)⟩, ⟨areaIndex (1,3,9),true,(54027/500000)⟩,
   ⟨areaIndex (1,2,3),true,(54267/500000)⟩, ⟨areaIndex (2,4,5),true,(1933/6250)⟩, ⟨areaIndex (1,5,8),true,(58109/200000)⟩,
   ⟨areaIndex (0,3,9),true,(322797/1000000)⟩, ⟨areaIndex (0,3,5),true,(7321/20000)⟩, ⟨areaIndex (0,3,4),true,(54273/125000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 26,[2, 368, 409],⟨areaIndex (4,7,9),false,(117717/200000)⟩⟩, .regular ⟨.polynomial 52,[411, 410, 1],⟨areaIndex (0,8,9),true,(11193/40000)⟩⟩,
   .regular ⟨.polynomial 53,[402, 399, 5],⟨areaIndex (1,4,8),true,(28519/100000)⟩⟩, .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [15, 21] ⟨areaIndex (0,1,9),true,(160469/1000000)⟩,
   .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [16, 29] ⟨areaIndex (0,1,4),true,(39551/250000)⟩, .regular ⟨.polynomial 34,[11],⟨areaIndex (1,2,5),true,(54267/500000)⟩⟩,
   .regular ⟨.polynomial 36,[13],⟨areaIndex (2,3,4),false,(4317/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,9, true⟩,[33, 404, 417, 21, 16, 12, 390],⟨areaIndex (3,7,9),true,(136799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[376, 387, 6, 12, 3, 371],⟨areaIndex (1,4,8),false,(249381/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[377, 388, 7, 13, 5, 407],⟨areaIndex (1,8,9),true,(237601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[376, 27, 7, 11, 432, 20, 423],⟨areaIndex (0,5,8),true,(90037/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[376, 396, 19, 12, 5, 335],⟨areaIndex (2,5,8),false,(674961/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(674961/1000000)⟩, ⟨areaIndex (0,5,8),true,(90037/500000)⟩, ⟨areaIndex (1,8,9),true,(237601/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(249381/500000)⟩, ⟨areaIndex (3,7,9),true,(136799/1000000)⟩, ⟨areaIndex (2,3,4),false,(4317/6250)⟩,
   ⟨areaIndex (1,2,5),true,(54267/500000)⟩, ⟨areaIndex (0,1,4),true,(39551/250000)⟩, ⟨areaIndex (0,1,9),true,(160469/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(28519/100000)⟩, ⟨areaIndex (0,8,9),true,(11193/40000)⟩, ⟨areaIndex (4,7,9),false,(117717/200000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,1,3, false⟩,[3, 15, 409, 412, 416, 13],⟨areaIndex (1,3,7),true,(78611/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[376, 392, 3, 10, 8, 26],⟨areaIndex (0,4,8),true,(23937/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,9, true⟩,[377, 393, 4, 11, 10, 382],⟨areaIndex (0,8,9),false,(122813/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[378, 394, 5, 12, 419, 402],⟨areaIndex (3,4,8),true,(101827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 394, 406, 407, 441, 438, 28],⟨areaIndex (0,1,7),true,(122723/1000000)⟩⟩, .regular ⟨.polynomial 0,[427, 20],⟨areaIndex (0,4,9),true,(4369/6250)⟩⟩,
   .regular ⟨.polynomial 37,[1, 428, 415],⟨areaIndex (0,1,8),true,(308723/1000000)⟩⟩, .regular ⟨.polynomial 38,[434, 5, 3],⟨areaIndex (0,3,4),true,(434197/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[435, 9, 405],⟨areaIndex (0,3,5),true,(183037/500000)⟩⟩, .regular ⟨.polynomial 40,[437, 430, 13],⟨areaIndex (0,3,9),true,(322799/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[115, 27, 427, 426, 385],⟨areaIndex (1,2,3),true,(21707/200000)⟩⟩, .regular ⟨.polynomial 46,[0, 410, 427, 418, 16],⟨areaIndex (1,3,9),true,(21611/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(21611/200000)⟩, ⟨areaIndex (1,2,3),true,(21707/200000)⟩, ⟨areaIndex (0,3,9),true,(322799/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(183037/500000)⟩, ⟨areaIndex (0,3,4),true,(434197/1000000)⟩, ⟨areaIndex (0,1,8),true,(308723/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(4369/6250)⟩, ⟨areaIndex (0,1,7),true,(122723/1000000)⟩, ⟨areaIndex (3,4,8),true,(101827/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(122813/250000)⟩, ⟨areaIndex (0,4,8),true,(23937/100000)⟩, ⟨areaIndex (1,3,7),true,(78611/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 8,[19, 403, 6, 21, 387],⟨areaIndex (0,4,8),true,(59843/250000)⟩⟩, .regular ⟨.polynomial 48,[425, 440, 422, 5, 22, 441, 402],⟨areaIndex (4,7,8),true,(99193/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 405, 410, 424, 423, 413, 25],⟨areaIndex (1,3,8),true,(18649/125000)⟩⟩, .regular ⟨.polynomial 51,[414, 424, 425, 411, 3, 1, 393],⟨areaIndex (7,8,9),true,(46913/500000)⟩⟩,
   .regular ⟨.polynomial 52,[438, 437, 0],⟨areaIndex (0,8,9),true,(139913/500000)⟩⟩, .regular ⟨.polynomial 53,[429, 426, 3],⟨areaIndex (1,4,8),true,(285193/1000000)⟩⟩,
   .support 32 ⟨areaIndex (0,1,8), areaIndex (0,8,9), areaIndex (0,1,9), (1023/1000)⟩ [11, 15] ⟨areaIndex (0,1,9),true,(160471/1000000)⟩, .support 33 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [12, 22] ⟨areaIndex (0,1,4),true,(31641/200000)⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[400, 411, 3, 7, 1, 430],⟨areaIndex (1,8,9),true,(118801/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[399, 17, 3, 6, 455, 12, 446],⟨areaIndex (0,5,8),true,(180083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[397, 413, 1, 4, 2, 16],⟨areaIndex (0,4,8),true,(383/1600)⟩⟩, .regular ⟨.polynomial 0,[445, 9],⟨areaIndex (0,4,9),true,(699043/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(699043/1000000)⟩, ⟨areaIndex (0,4,8),true,(383/1600)⟩, ⟨areaIndex (0,5,8),true,(180083/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(118801/500000)⟩, ⟨areaIndex (0,1,4),true,(31641/200000)⟩, ⟨areaIndex (0,1,9),true,(160471/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(285193/1000000)⟩, ⟨areaIndex (0,8,9),true,(139913/500000)⟩, ⟨areaIndex (7,8,9),true,(46913/500000)⟩,
   ⟨areaIndex (1,3,8),true,(18649/125000)⟩, ⟨areaIndex (4,7,8),true,(99193/1000000)⟩, ⟨areaIndex (0,4,8),true,(59843/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 38,[451, 1, 20],⟨areaIndex (0,3,4),true,(217101/500000)⟩⟩, .regular ⟨.polynomial 39,[452, 3, 422],⟨areaIndex (0,3,5),true,(366083/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[438, 453, 435, 1, 8, 454, 415],⟨areaIndex (4,7,8),true,(49597/500000)⟩⟩, .regular ⟨.polynomial 53,[439, 436, 0],⟨areaIndex (1,4,8),true,(142597/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(142597/500000)⟩, ⟨areaIndex (4,7,8),true,(49597/500000)⟩, ⟨areaIndex (0,3,5),true,(366083/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(217101/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(366083/1000000)⟩, ⟨areaIndex (0,3,9),true,(322799/1000000)⟩, ⟨areaIndex (0,4,9),true,(699043/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(139913/500000)⟩, ⟨areaIndex (1,4,8),true,(142597/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpmmppStage0
