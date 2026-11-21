module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppppmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppppmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((96917/250000),(168467/200000)), ((75939/500000),(589857/1000000)), ((558911/1000000),(440339/500000)), ((576859/1000000),(907/1000)), ((558911/1000000),(440339/500000)), ((576859/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((75939/500000),(298121/500000)), ((8011/62500),(10958/15625)), ((89479/250000),(393839/500000)), ((71373/250000),(146819/200000)), ((180841/250000),(1)), ((127601/1000000),(105227/200000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (5,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(204698159231/250000000000)⟩, ⟨areaIndex (3,5,9),false,(201281537/250000000)⟩, ⟨areaIndex (2,5,9),false,(147030327797/200000000000)⟩,
   ⟨areaIndex (2,4,9),false,(441089/1000000)⟩, ⟨areaIndex (2,4,5),false,(440339/500000)⟩, ⟨areaIndex (2,3,5),false,(948021277/1000000000)⟩,
   ⟨areaIndex (1,4,5),false,(440339/500000)⟩, ⟨areaIndex (1,3,5),false,(492937673/500000000)⟩, ⟨areaIndex (1,3,4),false,(613321350653/1000000000000)⟩,
   ⟨areaIndex (1,2,4),false,(911/1250)⟩, ⟨areaIndex (0,2,9),false,(3328036709/5000000000)⟩, ⟨areaIndex (0,2,4),false,(440339/500000)⟩,
   ⟨areaIndex (0,2,3),false,(89928404287/100000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(59661/500000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(14538842163/50000000000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(10071595713/100000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (204698159231/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (201281537/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (147030327797/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (441089/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (440339/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (948021277/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (440339/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (492937673/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (613321350653/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (911/1250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (3328036709/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (440339/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (89928404287/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (59661/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (14538842163/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (10071595713/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,0,1,2,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 2 1 3 7 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 7 2 3 5 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 9 2 3 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 0 5 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 4 3 5 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 5 0 1 3 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 5 0 3 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 0 4 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 9 0 1 3 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 3 7 0 2 4 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 3 7 2 4 5 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 0 2 3 4

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 8 0 2 4 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 9 0 1 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,2,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,2,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,2,4,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (4,5,8,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (4,7,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[(1,2,4),(1,3,4)]), ((-1023/1000),[(1,2,4)]), ((1023/1000),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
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

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (0,1,3) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,3,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (0,4,9) 8

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (1,2,4) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,3,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,5,8) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (2,5,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (3,5,9) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (3,7,9) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨0,4,5,7,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 4 0 3 7 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 4 0 5 7 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 2 5 1 3 7 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 4 8 2 3 5 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 5 9 2 3 7 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 7 8 2 3 4 5

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (0,1,3,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,3,7,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def terms63 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause63 : Clause := [(terms63.index facts).getD []]

theorem clause63_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause63).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms63 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms63,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms64 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation65 : Relation := .fan (0,1,8) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (0,2,8) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨0,3,5,7,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 2 5 0 4 7 8

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 5 7 0 1 2 3

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (0,1,7,8)

def clause72 : Clause := [(relation72.index facts false).getD []]

def terms73 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation74 : Relation := .affine (0,3,8,9)

def clause74 : Clause := [(relation74.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   clause63_holds S hs,
   clause64_holds S hs,
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   clause73_holds S hs,
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 59, 54],⟨areaIndex (2,3,7),false,(142657/200000)⟩⟩, .regular ⟨.polynomial 1,[12, 60, 52],⟨areaIndex (2,4,7),false,(347339/500000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 60, 32],⟨areaIndex (0,4,8),false,(254339/500000)⟩⟩, .regular ⟨.polynomial 3,[69, 36, 65, 45, 13],⟨areaIndex (1,2,3),true,(109961/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[70, 36, 64, 48, 15],⟨areaIndex (1,2,5),true,(102749/1000000)⟩⟩, .regular ⟨.polynomial 5,[67, 35, 63, 41, 16],⟨areaIndex (2,3,8),true,(6943/62500)⟩⟩,
   .regular ⟨.polynomial 6,[67, 39, 63, 42, 18],⟨areaIndex (2,4,9),true,(108789/1000000)⟩⟩, .regular ⟨.polynomial 7,[68, 36, 67, 38, 11],⟨areaIndex (0,2,7),true,(102749/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[73, 41, 61, 4, 20],⟨areaIndex (1,3,9),true,(21177/200000)⟩⟩, .regular ⟨.polynomial 9,[72, 39, 67, 46, 6],⟨areaIndex (1,2,8),true,(102017/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 67, 30, 76, 1, 2, 22],⟨areaIndex (1,7,9),true,(127509/1000000)⟩⟩, .regular ⟨.polynomial 11,[46, 56, 33, 3, 44, 60, 13],⟨areaIndex (0,3,7),true,(138553/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(138553/1000000)⟩, ⟨areaIndex (1,7,9),true,(127509/1000000)⟩, ⟨areaIndex (1,2,8),true,(102017/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(21177/200000)⟩, ⟨areaIndex (0,2,7),true,(102749/1000000)⟩, ⟨areaIndex (2,4,9),true,(108789/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(6943/62500)⟩, ⟨areaIndex (1,2,5),true,(102749/1000000)⟩, ⟨areaIndex (1,2,3),true,(109961/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(254339/500000)⟩, ⟨areaIndex (2,4,7),false,(347339/500000)⟩, ⟨areaIndex (2,3,7),false,(142657/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 57, 41, 65, 46, 59, 22],⟨areaIndex (3,5,7),true,(174931/1000000)⟩⟩, .regular ⟨.polynomial 13,[61, 6, 28, 74, 60, 43, 17],⟨areaIndex (0,8,9),true,(18919/200000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 44, 30, 50, 35, 46, 12],⟨areaIndex (3,5,8),true,(66151/500000)⟩⟩, .regular ⟨.polynomial 15,[80, 44, 54, 75, 3, 10, 20],⟨areaIndex (0,1,7),true,(110467/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[36, 76, 61, 51, 69, 45, 18],⟨areaIndex (0,3,7),true,(158383/1000000)⟩⟩, .regular ⟨.polynomial 17,[35, 77, 62, 49, 67, 46, 19],⟨areaIndex (0,4,7),true,(159873/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[57, 75, 1, 60, 2, 51, 31],⟨areaIndex (2,7,9),true,(29201/250000)⟩⟩, .regular ⟨.polynomial 19,[80, 40, 49, 2, 77, 44, 18],⟨areaIndex (0,4,8),true,(18439/125000)⟩⟩,
   .regular ⟨.polynomial 20,[52, 41, 48, 45, 50, 7, 19],⟨areaIndex (4,5,8),true,(14967/100000)⟩⟩, .regular ⟨.polynomial 21,[57, 67, 77, 48, 82, 42, 33],⟨areaIndex (4,7,8),true,(3781/40000)⟩⟩,
   .regular ⟨.polynomial 22,[54, 68, 74, 49, 82, 0, 33],⟨areaIndex (5,7,8),true,(93089/1000000)⟩⟩, .regular ⟨.polynomial 23,[63, 68, 78, 12, 87, 43, 36],⟨areaIndex (5,7,9),true,(1453/12500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(1453/12500)⟩, ⟨areaIndex (5,7,8),true,(93089/1000000)⟩, ⟨areaIndex (4,7,8),true,(3781/40000)⟩,
   ⟨areaIndex (4,5,8),true,(14967/100000)⟩, ⟨areaIndex (0,4,8),true,(18439/125000)⟩, ⟨areaIndex (2,7,9),true,(29201/250000)⟩,
   ⟨areaIndex (0,4,7),true,(159873/1000000)⟩, ⟨areaIndex (0,3,7),true,(158383/1000000)⟩, ⟨areaIndex (0,1,7),true,(110467/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(66151/500000)⟩, ⟨areaIndex (0,8,9),true,(18919/200000)⟩, ⟨areaIndex (3,5,7),true,(174931/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[16, 70, 51],⟨areaIndex (0,2,8),true,(288749/1000000)⟩⟩, .regular ⟨.polynomial 25,[17, 70, 6],⟨areaIndex (0,2,9),true,(312553/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 63, 56],⟨areaIndex (1,2,4),true,(288017/1000000)⟩⟩, .regular ⟨.polynomial 27,[21, 54, 48],⟨areaIndex (2,3,7),true,(4642/15625)⟩⟩,
   .regular ⟨.polynomial 28,[58, 55, 6],⟨areaIndex (2,4,7),true,(11221/40000)⟩⟩, .regular ⟨.polynomial 29,[58, 56, 6],⟨areaIndex (2,5,8),true,(279089/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 49, 45],⟨areaIndex (3,5,9),true,(159151/500000)⟩⟩, .regular ⟨.polynomial 31,[10, 48, 46],⟨areaIndex (4,5,9),true,(33567/100000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 49, 46],⟨areaIndex (4,7,9),true,(11221/40000)⟩⟩, .support 33 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [6, 41] ⟨areaIndex (1,2,3),true,(115341/1000000)⟩,
   .regular ⟨.polynomial 34,[0],⟨areaIndex (1,2,5),true,(115341/1000000)⟩⟩, .regular ⟨.polynomial 35,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(115341/1000000)⟩, ⟨areaIndex (1,2,3),true,(115341/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(11221/40000)⟩, ⟨areaIndex (4,5,9),true,(33567/100000)⟩, ⟨areaIndex (3,5,9),true,(159151/500000)⟩,
   ⟨areaIndex (2,5,8),true,(279089/1000000)⟩, ⟨areaIndex (2,4,7),true,(11221/40000)⟩, ⟨areaIndex (2,3,7),true,(4642/15625)⟩,
   ⟨areaIndex (1,2,4),true,(288017/1000000)⟩, ⟨areaIndex (0,2,9),true,(312553/1000000)⟩, ⟨areaIndex (0,2,8),true,(288749/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[49, 75, 19, 20, 10, 78, 69],⟨areaIndex (2,7,9),true,(16257/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[48, 67, 17, 12, 99, 73],⟨areaIndex (2,3,8),true,(14051/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[48, 1, 83, 30, 93, 73, 7],⟨areaIndex (3,5,7),true,(26469/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[49, 2, 84, 31, 91, 71, 7],⟨areaIndex (4,5,7),true,(214433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[50, 3, 85, 32, 88, 10, 55],⟨areaIndex (5,7,8),true,(119/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[5, 2, 70, 13, 107, 106, 105],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[6, 3, 71, 14, 6],⟨areaIndex (2,3,7),false,(75281/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[7, 4, 72, 15, 79, 47],⟨areaIndex (2,4,7),false,(71567/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[8, 5, 73, 16, 47, 67, 44],⟨areaIndex (4,7,9),false,(637121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,3, true⟩,[2, 66, 72, 7, 107, 28],⟨areaIndex (0,3,8),true,(13673/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[3, 67, 73, 8, 107, 102, 28],⟨areaIndex (0,4,8),true,(203373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,5, false⟩,[4, 68, 74, 9, 82, 8],⟨areaIndex (3,5,8),true,(146691/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(146691/1000000)⟩, ⟨areaIndex (0,4,8),true,(203373/1000000)⟩, ⟨areaIndex (0,3,8),true,(13673/100000)⟩,
   ⟨areaIndex (4,7,9),false,(637121/1000000)⟩, ⟨areaIndex (2,4,7),false,(71567/125000)⟩, ⟨areaIndex (2,3,7),false,(75281/125000)⟩,
   ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (5,7,8),true,(119/1000)⟩, ⟨areaIndex (4,5,7),true,(214433/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(26469/125000)⟩, ⟨areaIndex (2,3,8),true,(14051/125000)⟩, ⟨areaIndex (2,7,9),true,(16257/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[5, 69, 75, 10, 80, 74, 8],⟨areaIndex (4,5,8),true,(26059/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[53, 9, 78, 20, 60, 101],⟨areaIndex (0,4,7),false,(47753/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[6, 28, 77, 80, 83, 73, 70],⟨areaIndex (3,8,9),true,(30803/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[51, 66, 68, 2, 33, 100, 96],⟨areaIndex (0,7,8),true,(20119/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,2, false⟩,[7, 66, 69, 30, 25, 95, 94],⟨areaIndex (1,2,8),true,(60733/500000)⟩⟩, .regular ⟨.polynomial 36,[1, 74],⟨areaIndex (0,1,3),true,(140089/200000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 32],⟨areaIndex (0,2,4),true,(70197/100000)⟩⟩, .regular ⟨.polynomial 38,[76, 14],⟨areaIndex (1,3,5),true,(14377/20000)⟩⟩,
   .regular ⟨.polynomial 39,[77, 15],⟨areaIndex (2,3,5),true,(14377/20000)⟩⟩, .regular ⟨.polynomial 40,[35, 16],⟨areaIndex (2,4,5),true,(5763/8000)⟩⟩,
   .regular ⟨.polynomial 41,[71, 16, 97],⟨areaIndex (0,3,7),false,(89371/200000)⟩⟩, .regular ⟨.polynomial 42,[13, 45, 8],⟨areaIndex (0,3,9),true,(354537/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(354537/1000000)⟩, ⟨areaIndex (0,3,7),false,(89371/200000)⟩, ⟨areaIndex (2,4,5),true,(5763/8000)⟩,
   ⟨areaIndex (2,3,5),true,(14377/20000)⟩, ⟨areaIndex (1,3,5),true,(14377/20000)⟩, ⟨areaIndex (0,2,4),true,(70197/100000)⟩,
   ⟨areaIndex (0,1,3),true,(140089/200000)⟩, ⟨areaIndex (1,2,8),true,(60733/500000)⟩, ⟨areaIndex (0,7,8),true,(20119/200000)⟩,
   ⟨areaIndex (3,8,9),true,(30803/250000)⟩, ⟨areaIndex (0,4,7),false,(47753/100000)⟩, ⟨areaIndex (4,5,8),true,(26059/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 43,[13, 46, 77],⟨areaIndex (0,4,9),true,(48871/125000)⟩⟩, .regular ⟨.polynomial 44,[8, 98, 91],⟨areaIndex (1,2,4),true,(153733/500000)⟩⟩,
   .regular ⟨.polynomial 45,[24, 89, 83],⟨areaIndex (2,3,7),true,(37301/125000)⟩⟩, .regular ⟨.polynomial 46,[92, 90, 22],⟨areaIndex (2,5,8),true,(61/200)⟩⟩,
   .regular ⟨.polynomial 47,[93, 27, 40],⟨areaIndex (2,5,9),true,(37181/100000)⟩⟩, .regular ⟨.polynomial 48,[17, 14, 80],⟨areaIndex (3,5,9),true,(362903/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[87, 15, 80],⟨areaIndex (3,7,9),true,(77303/250000)⟩⟩, .regular ⟨.polynomial 50,[119, 112, 6, 116, 17],⟨areaIndex (0,5,9),true,(94253/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 97, 128, 39, 72],⟨areaIndex (0,2,7),true,(103751/1000000)⟩⟩, .regular ⟨.polynomial 51,[105, 5, 12, 99, 73],⟨areaIndex (2,3,8),true,(58617/500000)⟩⟩,
   .regular ⟨.polynomial 52,[106, 5, 103, 12, 34],⟨areaIndex (2,4,9),true,(61389/500000)⟩⟩, .regular ⟨.polynomial 53,[37, 5, 15, 104, 35],⟨areaIndex (1,3,9),true,(119857/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(119857/1000000)⟩, ⟨areaIndex (2,4,9),true,(61389/500000)⟩, ⟨areaIndex (2,3,8),true,(58617/500000)⟩,
   ⟨areaIndex (0,2,7),true,(103751/1000000)⟩, ⟨areaIndex (0,5,9),true,(94253/1000000)⟩, ⟨areaIndex (3,7,9),true,(77303/250000)⟩,
   ⟨areaIndex (3,5,9),true,(362903/1000000)⟩, ⟨areaIndex (2,5,9),true,(37181/100000)⟩, ⟨areaIndex (2,5,8),true,(61/200)⟩,
   ⟨areaIndex (2,3,7),true,(37301/125000)⟩, ⟨areaIndex (1,2,4),true,(153733/500000)⟩, ⟨areaIndex (0,4,9),true,(48871/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 54,[30, 93, 20, 111, 13],⟨areaIndex (1,7,8),true,(23747/250000)⟩⟩, .regular ⟨.polynomial 55,[56, 103, 94, 18, 21, 109, 29],⟨areaIndex (0,3,8),true,(40179/250000)⟩⟩,
   .regular ⟨.polynomial 56,[123, 3, 119, 16, 6, 45, 85],⟨areaIndex (5,7,9),true,(5953/50000)⟩⟩, .regular ⟨.polynomial 13,[123, 4, 90, 20, 7, 105, 79],⟨areaIndex (0,8,9),true,(48523/500000)⟩⟩,
   .regular ⟨.polynomial 14,[37, 106, 35, 112, 97, 18, 32],⟨areaIndex (3,5,8),true,(17621/100000)⟩⟩, .regular ⟨.polynomial 16,[10, 137, 122, 20, 17, 106, 79],⟨areaIndex (0,3,7),true,(34981/200000)⟩⟩,
   .regular ⟨.polynomial 17,[45, 138, 123, 20, 17, 107, 80],⟨areaIndex (0,4,7),true,(176077/1000000)⟩⟩, .regular ⟨.polynomial 57,[118, 14, 12, 44, 7, 108, 43],⟨areaIndex (1,7,9),true,(82991/500000)⟩⟩,
   .regular ⟨.polynomial 58,[14, 110, 15, 104, 113, 31, 44],⟨areaIndex (4,8,9),true,(9671/100000)⟩⟩, .regular ⟨.polynomial 59,[18, 96, 102, 16, 11, 6, 82],⟨areaIndex (2,7,8),true,(94753/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[118, 41, 108, 0, 24, 103, 46],⟨areaIndex (4,7,8),true,(19847/200000)⟩⟩, .regular ⟨.polynomial 23,[27, 128, 138, 3, 147, 16, 96],⟨areaIndex (5,7,9),true,(3153/25000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(3153/25000)⟩, ⟨areaIndex (4,7,8),true,(19847/200000)⟩, ⟨areaIndex (2,7,8),true,(94753/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(9671/100000)⟩, ⟨areaIndex (1,7,9),true,(82991/500000)⟩, ⟨areaIndex (0,4,7),true,(176077/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(34981/200000)⟩, ⟨areaIndex (3,5,8),true,(17621/100000)⟩, ⟨areaIndex (0,8,9),true,(48523/500000)⟩,
   ⟨areaIndex (5,7,9),true,(5953/50000)⟩, ⟨areaIndex (0,3,8),true,(40179/250000)⟩, ⟨areaIndex (1,7,8),true,(23747/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 61,[97, 42, 6],⟨areaIndex (1,3,7),false,(11019/20000)⟩⟩, .regular ⟨.polynomial 25,[16, 130, 48],⟨areaIndex (0,2,9),true,(359321/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[124, 13, 107],⟨areaIndex (1,3,7),true,(70247/250000)⟩⟩, .regular ⟨.polynomial 27,[17, 5, 108],⟨areaIndex (2,3,7),true,(304987/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[118, 6, 5],⟨areaIndex (2,4,7),true,(71747/250000)⟩⟩, .regular ⟨.polynomial 29,[118, 7, 48],⟨areaIndex (2,5,8),true,(306753/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 39, 105],⟨areaIndex (3,5,9),true,(196211/500000)⟩⟩, .regular ⟨.polynomial 31,[42, 10, 106],⟨areaIndex (4,5,9),true,(199091/500000)⟩⟩,
   .support 33 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [30, 100] ⟨areaIndex (1,2,3),true,(12313/100000)⟩, .support 63 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [26, 8] ⟨areaIndex (1,3,9),true,(142681/1000000)⟩,
   .regular ⟨.polynomial 34,[1],⟨areaIndex (1,2,5),true,(12313/100000)⟩⟩, .regular ⟨.polynomial 35,[38],⟨areaIndex (3,4,5),false,(5623/20000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(5623/20000)⟩, ⟨areaIndex (1,2,5),true,(12313/100000)⟩, ⟨areaIndex (1,3,9),true,(142681/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(12313/100000)⟩, ⟨areaIndex (4,5,9),true,(199091/500000)⟩, ⟨areaIndex (3,5,9),true,(196211/500000)⟩,
   ⟨areaIndex (2,5,8),true,(306753/1000000)⟩, ⟨areaIndex (2,4,7),true,(71747/250000)⟩, ⟨areaIndex (2,3,7),true,(304987/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(70247/250000)⟩, ⟨areaIndex (0,2,9),true,(359321/1000000)⟩, ⟨areaIndex (1,3,7),false,(11019/20000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 64,[38],⟨areaIndex (2,3,4),false,(2237/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[110, 10, 19, 55, 11, 139, 130],⟨areaIndex (2,7,9),true,(177991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[108, 0, 143, 29, 153, 41, 7],⟨areaIndex (3,5,7),true,(227117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[109, 1, 144, 30, 151, 41, 7],⟨areaIndex (4,5,7),true,(57057/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[110, 2, 145, 31, 148, 10, 115],⟨areaIndex (5,7,8),true,(61433/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[65, 2, 130, 13, 167, 47, 165],⟨areaIndex (0,1,7),true,(38821/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[66, 3, 131, 14, 66],⟨areaIndex (2,3,7),false,(586883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[67, 4, 132, 15, 139, 107],⟨areaIndex (2,4,7),false,(557617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[68, 5, 133, 16, 107, 127, 104],⟨areaIndex (4,7,9),false,(630723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[2, 126, 23, 35, 50, 161, 26],⟨areaIndex (0,4,8),true,(211047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[3, 127, 24, 36, 48, 132, 6],⟨areaIndex (4,5,8),true,(219429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[111, 7, 136, 18, 52, 167],⟨areaIndex (0,2,7),true,(52217/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(52217/500000)⟩, ⟨areaIndex (4,5,8),true,(219429/1000000)⟩, ⟨areaIndex (0,4,8),true,(211047/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(630723/1000000)⟩, ⟨areaIndex (2,4,7),false,(557617/1000000)⟩, ⟨areaIndex (2,3,7),false,(586883/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(38821/250000)⟩, ⟨areaIndex (5,7,8),true,(61433/500000)⟩, ⟨areaIndex (4,5,7),true,(57057/250000)⟩,
   ⟨areaIndex (3,5,7),true,(227117/1000000)⟩, ⟨areaIndex (2,7,9),true,(177991/1000000)⟩, ⟨areaIndex (2,3,4),false,(2237/8000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[112, 1, 18, 138, 119, 160],⟨areaIndex (0,4,8),false,(94221/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[113, 2, 19, 139, 145, 52],⟨areaIndex (2,3,8),true,(3671/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[114, 3, 20, 140, 114],⟨areaIndex (2,5,8),false,(568249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[115, 4, 21, 141, 14, 15],⟨areaIndex (3,4,8),false,(91421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[8, 29, 30, 142, 145, 135, 45],⟨areaIndex (3,8,9),true,(6453/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[114, 128, 0, 36, 35, 162, 158],⟨areaIndex (0,7,8),true,(5123/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[9, 128, 33, 31, 166, 163, 46],⟨areaIndex (0,5,8),true,(93197/1000000)⟩⟩, .regular ⟨.polynomial 36,[1, 136],⟨areaIndex (0,1,3),true,(70231/100000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 33],⟨areaIndex (0,2,4),true,(141709/200000)⟩⟩, .regular ⟨.polynomial 38,[138, 16],⟨areaIndex (1,3,5),true,(180679/250000)⟩⟩,
   .regular ⟨.polynomial 39,[139, 17],⟨areaIndex (2,3,5),true,(180679/250000)⟩⟩, .regular ⟨.polynomial 40,[36, 18],⟨areaIndex (2,4,5),true,(728951/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(728951/1000000)⟩, ⟨areaIndex (2,3,5),true,(180679/250000)⟩, ⟨areaIndex (1,3,5),true,(180679/250000)⟩,
   ⟨areaIndex (0,2,4),true,(141709/200000)⟩, ⟨areaIndex (0,1,3),true,(70231/100000)⟩, ⟨areaIndex (0,5,8),true,(93197/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(5123/50000)⟩, ⟨areaIndex (3,8,9),true,(6453/50000)⟩, ⟨areaIndex (3,4,8),false,(91421/500000)⟩,
   ⟨areaIndex (2,5,8),false,(568249/1000000)⟩, ⟨areaIndex (2,3,8),true,(3671/31250)⟩, ⟨areaIndex (0,4,8),false,(94221/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[133, 18, 33],⟨areaIndex (0,3,7),false,(444207/1000000)⟩⟩, .regular ⟨.polynomial 65,[19, 7, 48],⟨areaIndex (0,1,8),true,(88183/250000)⟩⟩,
   .regular ⟨.polynomial 66,[14, 8, 40],⟨areaIndex (0,2,8),true,(301647/1000000)⟩⟩, .regular ⟨.polynomial 42,[49, 47, 10],⟨areaIndex (0,3,9),true,(193411/500000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 42, 145],⟨areaIndex (2,3,7),true,(12209/40000)⟩⟩, .regular ⟨.polynomial 46,[154, 43, 24],⟨areaIndex (2,5,8),true,(310619/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[155, 28, 42],⟨areaIndex (2,5,9),true,(397111/1000000)⟩⟩, .regular ⟨.polynomial 48,[50, 14, 142],⟨areaIndex (3,5,9),true,(39827/100000)⟩⟩,
   .regular ⟨.polynomial 49,[149, 15, 142],⟨areaIndex (3,7,9),true,(15753/50000)⟩⟩, .regular ⟨.polynomial 67,[184, 174, 5, 178, 8],⟨areaIndex (0,5,9),true,(12557/125000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 159, 190, 41, 134],⟨areaIndex (0,2,7),true,(13141/125000)⟩⟩, .regular ⟨.polynomial 51,[167, 5, 12, 161, 135],⟨areaIndex (2,3,8),true,(29601/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(29601/250000)⟩, ⟨areaIndex (0,2,7),true,(13141/125000)⟩, ⟨areaIndex (0,5,9),true,(12557/125000)⟩,
   ⟨areaIndex (3,7,9),true,(15753/50000)⟩, ⟨areaIndex (3,5,9),true,(39827/100000)⟩, ⟨areaIndex (2,5,9),true,(397111/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(310619/1000000)⟩, ⟨areaIndex (2,3,7),true,(12209/40000)⟩, ⟨areaIndex (0,3,9),true,(193411/500000)⟩,
   ⟨areaIndex (0,2,8),true,(301647/1000000)⟩, ⟨areaIndex (0,1,8),true,(88183/250000)⟩, ⟨areaIndex (0,3,7),false,(444207/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 52,[168, 5, 165, 12, 96],⟨areaIndex (2,4,9),true,(63493/500000)⟩⟩, .regular ⟨.polynomial 9,[11, 163, 10, 170, 24],⟨areaIndex (1,2,8),true,(129179/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[172, 51, 171, 155, 22],⟨areaIndex (1,7,8),true,(97777/1000000)⟩⟩, .regular ⟨.polynomial 55,[57, 165, 156, 18, 21, 171, 31],⟨areaIndex (0,3,8),true,(169267/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[21, 3, 151, 19, 6, 166, 140],⟨areaIndex (0,8,9),true,(98869/1000000)⟩⟩, .regular ⟨.polynomial 14,[38, 167, 36, 173, 158, 17, 33],⟨areaIndex (3,5,8),true,(37149/200000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 198, 183, 19, 14, 167, 140],⟨areaIndex (0,3,7),true,(90109/500000)⟩⟩, .regular ⟨.polynomial 69,[56, 199, 25, 19, 33, 168, 28],⟨areaIndex (0,4,7),true,(22777/125000)⟩⟩,
   .regular ⟨.polynomial 57,[53, 13, 11, 45, 46, 169, 104],⟨areaIndex (1,7,9),true,(7217/40000)⟩⟩, .regular ⟨.polynomial 58,[13, 171, 14, 165, 174, 34, 105],⟨areaIndex (4,8,9),true,(52027/500000)⟩⟩,
   .regular ⟨.polynomial 59,[17, 157, 163, 15, 10, 58, 143],⟨areaIndex (2,7,8),true,(49837/500000)⟩⟩, .regular ⟨.polynomial 60,[179, 42, 169, 0, 23, 164, 107],⟨areaIndex (4,7,8),true,(101127/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(101127/1000000)⟩, ⟨areaIndex (2,7,8),true,(49837/500000)⟩, ⟨areaIndex (4,8,9),true,(52027/500000)⟩,
   ⟨areaIndex (1,7,9),true,(7217/40000)⟩, ⟨areaIndex (0,4,7),true,(22777/125000)⟩, ⟨areaIndex (0,3,7),true,(90109/500000)⟩,
   ⟨areaIndex (3,5,8),true,(37149/200000)⟩, ⟨areaIndex (0,8,9),true,(98869/1000000)⟩, ⟨areaIndex (0,3,8),true,(169267/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(97777/1000000)⟩, ⟨areaIndex (1,2,8),true,(129179/1000000)⟩, ⟨areaIndex (2,4,9),true,(63493/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 23,[26, 189, 199, 3, 208, 15, 157],⟨areaIndex (5,7,9),true,(128671/1000000)⟩⟩, .regular ⟨.polynomial 61,[158, 43, 6],⟨areaIndex (1,3,7),false,(544977/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[15, 191, 48],⟨areaIndex (0,2,9),true,(376119/1000000)⟩⟩, .regular ⟨.polynomial 26,[13, 184, 177],⟨areaIndex (1,2,4),true,(315179/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[186, 13, 169],⟨areaIndex (1,3,7),true,(283777/1000000)⟩⟩, .regular ⟨.polynomial 27,[17, 6, 170],⟨areaIndex (2,3,7),true,(155539/500000)⟩⟩,
   .regular ⟨.polynomial 28,[180, 7, 6],⟨areaIndex (2,4,7),true,(293801/1000000)⟩⟩, .regular ⟨.polynomial 29,[180, 8, 50],⟨areaIndex (2,5,8),true,(15777/50000)⟩⟩,
   .regular ⟨.polynomial 30,[14, 39, 167],⟨areaIndex (3,5,9),true,(81561/200000)⟩⟩, .regular ⟨.polynomial 31,[46, 11, 168],⟨areaIndex (4,5,9),true,(416483/1000000)⟩⟩,
   .support 33 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [6, 162] ⟨areaIndex (1,2,3),true,(126219/1000000)⟩, .support 63 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [26, 9] ⟨areaIndex (1,3,9),true,(147219/1000000)⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(147219/1000000)⟩, ⟨areaIndex (1,2,3),true,(126219/1000000)⟩, ⟨areaIndex (4,5,9),true,(416483/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(81561/200000)⟩, ⟨areaIndex (2,5,8),true,(15777/50000)⟩, ⟨areaIndex (2,4,7),true,(293801/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(155539/500000)⟩, ⟨areaIndex (1,3,7),true,(283777/1000000)⟩, ⟨areaIndex (1,2,4),true,(315179/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(376119/1000000)⟩, ⟨areaIndex (1,3,7),false,(544977/1000000)⟩, ⟨areaIndex (5,7,9),true,(128671/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 34,[1],⟨areaIndex (1,2,5),true,(126219/1000000)⟩⟩, .regular ⟨.polynomial 35,[38],⟨areaIndex (3,4,5),false,(69321/250000)⟩⟩,
   .regular ⟨.polynomial 64,[38],⟨areaIndex (2,3,4),false,(271049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[172, 10, 20, 57, 12, 201, 192],⟨areaIndex (2,7,9),true,(23031/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[170, 0, 205, 29, 215, 41, 7],⟨areaIndex (3,5,7),true,(115353/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[171, 1, 206, 30, 213, 41, 7],⟨areaIndex (4,5,7),true,(58237/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[172, 2, 207, 31, 47, 10, 177],⟨areaIndex (5,7,8),true,(31037/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[127, 2, 192, 13, 229, 47, 227],⟨areaIndex (0,1,7),true,(38869/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[128, 3, 193, 14, 128],⟨areaIndex (2,3,7),false,(291647/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[129, 4, 194, 15, 201, 169],⟨areaIndex (2,4,7),false,(138533/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[130, 5, 195, 16, 169, 189, 166],⟨areaIndex (4,7,9),false,(157307/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[2, 188, 24, 35, 50, 223, 27],⟨areaIndex (0,4,8),true,(214171/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(214171/1000000)⟩, ⟨areaIndex (4,7,9),false,(157307/250000)⟩, ⟨areaIndex (2,4,7),false,(138533/250000)⟩,
   ⟨areaIndex (2,3,7),false,(291647/500000)⟩, ⟨areaIndex (0,1,7),true,(38869/250000)⟩, ⟨areaIndex (5,7,8),true,(31037/250000)⟩,
   ⟨areaIndex (4,5,7),true,(58237/250000)⟩, ⟨areaIndex (3,5,7),true,(115353/500000)⟩, ⟨areaIndex (2,7,9),true,(23031/125000)⟩,
   ⟨areaIndex (2,3,4),false,(271049/1000000)⟩, ⟨areaIndex (3,4,5),false,(69321/250000)⟩, ⟨areaIndex (1,2,5),true,(126219/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[3, 189, 25, 36, 48, 194, 6],⟨areaIndex (4,5,8),true,(222803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[173, 7, 198, 18, 52, 229],⟨areaIndex (0,2,7),true,(13231/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[174, 1, 18, 200, 181, 222],⟨areaIndex (0,4,8),false,(231159/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[175, 2, 19, 201, 207, 52],⟨areaIndex (2,3,8),true,(119071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[176, 3, 20, 202, 176],⟨areaIndex (2,5,8),false,(4519/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[177, 4, 21, 203, 14, 15],⟨areaIndex (3,4,8),false,(88179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[8, 30, 31, 204, 207, 197, 45],⟨areaIndex (3,8,9),true,(32567/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[175, 190, 33, 6, 35, 224, 220],⟨areaIndex (0,7,8),true,(103133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[9, 190, 34, 32, 228, 225, 46],⟨areaIndex (0,5,8),true,(47099/500000)⟩⟩, .regular ⟨.polynomial 36,[1, 198],⟨areaIndex (0,1,3),true,(702983/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 34],⟨areaIndex (0,2,4),true,(71111/100000)⟩⟩, .regular ⟨.polynomial 38,[200, 16],⟨areaIndex (1,3,5),true,(361999/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(361999/500000)⟩, ⟨areaIndex (0,2,4),true,(71111/100000)⟩, ⟨areaIndex (0,1,3),true,(702983/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(47099/500000)⟩, ⟨areaIndex (0,7,8),true,(103133/1000000)⟩, ⟨areaIndex (3,8,9),true,(32567/250000)⟩,
   ⟨areaIndex (3,4,8),false,(88179/500000)⟩, ⟨areaIndex (2,5,8),false,(4519/8000)⟩, ⟨areaIndex (2,3,8),true,(119071/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(231159/500000)⟩, ⟨areaIndex (0,2,7),true,(13231/125000)⟩, ⟨areaIndex (4,5,8),true,(222803/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 39,[201, 17],⟨areaIndex (2,3,5),true,(361999/500000)⟩⟩, .regular ⟨.polynomial 40,[37, 18],⟨areaIndex (2,4,5),true,(5857/8000)⟩⟩,
   .regular ⟨.polynomial 41,[195, 18, 33],⟨areaIndex (0,3,7),false,(220613/500000)⟩⟩, .regular ⟨.polynomial 65,[19, 7, 48],⟨areaIndex (0,1,8),true,(178193/500000)⟩⟩,
   .regular ⟨.polynomial 66,[14, 8, 41],⟨areaIndex (0,2,8),true,(61731/200000)⟩⟩, .regular ⟨.polynomial 42,[49, 48, 10],⟨areaIndex (0,3,9),true,(99601/250000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 43, 207],⟨areaIndex (2,3,7),true,(62349/200000)⟩⟩, .regular ⟨.polynomial 46,[216, 44, 24],⟨areaIndex (2,5,8),true,(158411/500000)⟩⟩,
   .regular ⟨.polynomial 47,[217, 28, 43],⟨areaIndex (2,5,9),true,(405919/1000000)⟩⟩, .regular ⟨.polynomial 48,[51, 14, 204],⟨areaIndex (3,5,9),true,(409013/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[211, 15, 204],⟨areaIndex (3,7,9),true,(79067/250000)⟩⟩, .regular ⟨.polynomial 67,[246, 236, 5, 240, 8],⟨areaIndex (0,5,9),true,(12947/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(12947/125000)⟩, ⟨areaIndex (3,7,9),true,(79067/250000)⟩, ⟨areaIndex (3,5,9),true,(409013/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(405919/1000000)⟩, ⟨areaIndex (2,5,8),true,(158411/500000)⟩, ⟨areaIndex (2,3,7),true,(62349/200000)⟩,
   ⟨areaIndex (0,3,9),true,(99601/250000)⟩, ⟨areaIndex (0,2,8),true,(61731/200000)⟩, ⟨areaIndex (0,1,8),true,(178193/500000)⟩,
   ⟨areaIndex (0,3,7),false,(220613/500000)⟩, ⟨areaIndex (2,4,5),true,(5857/8000)⟩, ⟨areaIndex (2,3,5),true,(361999/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 7,[13, 221, 252, 41, 196],⟨areaIndex (0,2,7),true,(106119/1000000)⟩⟩, .regular ⟨.polynomial 51,[229, 5, 12, 223, 197],⟨areaIndex (2,3,8),true,(5969/50000)⟩⟩,
   .regular ⟨.polynomial 52,[230, 5, 227, 12, 158],⟨areaIndex (2,4,9),true,(12847/100000)⟩⟩, .regular ⟨.polynomial 70,[204, 37, 201, 36, 13],⟨areaIndex (1,3,4),false,(75259/125000)⟩⟩,
   .regular ⟨.polynomial 9,[12, 226, 11, 233, 25],⟨areaIndex (1,2,8),true,(133779/1000000)⟩⟩, .regular ⟨.polynomial 68,[235, 53, 234, 218, 23],⟨areaIndex (1,7,8),true,(10237/100000)⟩⟩,
   .regular ⟨.polynomial 55,[59, 228, 219, 19, 22, 234, 32],⟨areaIndex (0,3,8),true,(171799/1000000)⟩⟩, .regular ⟨.polynomial 13,[22, 4, 214, 20, 7, 229, 203],⟨areaIndex (0,8,9),true,(24943/250000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 230, 37, 236, 221, 18, 34],⟨areaIndex (3,5,8),true,(47081/250000)⟩⟩, .regular ⟨.polynomial 16,[10, 261, 246, 20, 15, 230, 203],⟨areaIndex (0,3,7),true,(90999/500000)⟩⟩,
   .regular ⟨.polynomial 69,[58, 262, 26, 20, 34, 231, 29],⟨areaIndex (0,4,7),true,(185579/1000000)⟩⟩, .regular ⟨.polynomial 57,[54, 14, 12, 46, 47, 232, 167],⟨areaIndex (1,7,9),true,(186109/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(186109/1000000)⟩, ⟨areaIndex (0,4,7),true,(185579/1000000)⟩, ⟨areaIndex (0,3,7),true,(90999/500000)⟩,
   ⟨areaIndex (3,5,8),true,(47081/250000)⟩, ⟨areaIndex (0,8,9),true,(24943/250000)⟩, ⟨areaIndex (0,3,8),true,(171799/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(10237/100000)⟩, ⟨areaIndex (1,2,8),true,(133779/1000000)⟩, ⟨areaIndex (1,3,4),false,(75259/125000)⟩,
   ⟨areaIndex (2,4,9),true,(12847/100000)⟩, ⟨areaIndex (2,3,8),true,(5969/50000)⟩, ⟨areaIndex (0,2,7),true,(106119/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 58,[14, 234, 15, 228, 237, 35, 168],⟨areaIndex (4,8,9),true,(21281/200000)⟩⟩, .regular ⟨.polynomial 59,[18, 220, 226, 16, 11, 60, 206],⟨areaIndex (2,7,8),true,(4079/40000)⟩⟩,
   .regular ⟨.polynomial 60,[242, 43, 232, 0, 24, 227, 170],⟨areaIndex (4,7,8),true,(101857/1000000)⟩⟩, .regular ⟨.polynomial 23,[27, 252, 262, 3, 271, 16, 220],⟨areaIndex (5,7,9),true,(25907/200000)⟩⟩,
   .regular ⟨.polynomial 61,[221, 44, 6],⟨areaIndex (1,3,7),false,(108601/200000)⟩⟩, .regular ⟨.polynomial 25,[16, 254, 49],⟨areaIndex (0,2,9),true,(383367/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 247, 240],⟨areaIndex (1,2,4),true,(319779/1000000)⟩⟩, .regular ⟨.polynomial 62,[249, 13, 232],⟨areaIndex (1,3,7),true,(28837/100000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 6, 233],⟨areaIndex (2,3,7),true,(62871/200000)⟩⟩, .regular ⟨.polynomial 28,[243, 7, 6],⟨areaIndex (2,4,7),true,(4638/15625)⟩⟩,
   .regular ⟨.polynomial 29,[243, 8, 51],⟨areaIndex (2,5,8),true,(319123/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 40, 230],⟨areaIndex (3,5,9),true,(51449/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(51449/125000)⟩, ⟨areaIndex (2,5,8),true,(319123/1000000)⟩, ⟨areaIndex (2,4,7),true,(4638/15625)⟩,
   ⟨areaIndex (2,3,7),true,(62871/200000)⟩, ⟨areaIndex (1,3,7),true,(28837/100000)⟩, ⟨areaIndex (1,2,4),true,(319779/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(383367/1000000)⟩, ⟨areaIndex (1,3,7),false,(108601/200000)⟩, ⟨areaIndex (5,7,9),true,(25907/200000)⟩,
   ⟨areaIndex (4,7,8),true,(101857/1000000)⟩, ⟨areaIndex (2,7,8),true,(4079/40000)⟩, ⟨areaIndex (4,8,9),true,(21281/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 31,[47, 11, 231],⟨areaIndex (4,5,9),true,(6597/15625)⟩⟩, .support 33 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [6, 21] ⟨areaIndex (1,2,3),true,(131577/1000000)⟩,
   .support 63 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [27, 9] ⟨areaIndex (1,3,9),true,(148393/1000000)⟩, .regular ⟨.polynomial 34,[1],⟨areaIndex (1,2,5),true,(131577/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[39],⟨areaIndex (3,4,5),false,(138001/500000)⟩⟩, .regular ⟨.polynomial 64,[39],⟨areaIndex (2,3,4),false,(2143/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[235, 10, 20, 58, 12, 264, 255],⟨areaIndex (2,7,9),true,(188099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[233, 0, 268, 30, 278, 42, 7],⟨areaIndex (3,5,7),true,(115979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[234, 1, 269, 31, 276, 42, 7],⟨areaIndex (4,5,7),true,(117393/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[235, 2, 270, 32, 48, 10, 240],⟨areaIndex (5,7,8),true,(31233/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[190, 2, 255, 13, 292, 48, 290],⟨areaIndex (0,1,7),true,(31109/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[191, 3, 256, 14, 191],⟨areaIndex (2,3,7),false,(291021/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(291021/500000)⟩, ⟨areaIndex (0,1,7),true,(31109/200000)⟩, ⟨areaIndex (5,7,8),true,(31233/250000)⟩,
   ⟨areaIndex (4,5,7),true,(117393/500000)⟩, ⟨areaIndex (3,5,7),true,(115979/500000)⟩, ⟨areaIndex (2,7,9),true,(188099/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(2143/8000)⟩, ⟨areaIndex (3,4,5),false,(138001/500000)⟩, ⟨areaIndex (1,2,5),true,(131577/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(148393/1000000)⟩, ⟨areaIndex (1,2,3),true,(131577/1000000)⟩, ⟨areaIndex (4,5,9),true,(6597/15625)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[192, 4, 257, 15, 231, 251, 228],⟨areaIndex (4,7,9),false,(628707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[1, 250, 23, 35, 50, 285, 26],⟨areaIndex (0,4,8),true,(215651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[2, 251, 24, 36, 48, 256, 5],⟨areaIndex (4,5,8),true,(224201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[235, 6, 260, 17, 52, 291],⟨areaIndex (0,2,7),true,(106439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[236, 7, 261, 18, 236],⟨areaIndex (2,4,7),false,(138223/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[237, 2, 18, 263, 244, 285],⟨areaIndex (0,4,8),false,(91747/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[238, 3, 19, 264, 270, 53],⟨areaIndex (2,3,8),true,(29923/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[239, 4, 20, 265, 239],⟨areaIndex (2,5,8),false,(563477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[240, 5, 21, 266, 14, 15],⟨areaIndex (3,4,8),false,(173921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[4, 30, 31, 267, 270, 260, 46],⟨areaIndex (3,8,9),true,(26111/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[238, 253, 33, 7, 35, 287, 283],⟨areaIndex (0,7,8),true,(20703/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[10, 253, 34, 32, 291, 288, 47],⟨areaIndex (0,5,8),true,(94713/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(94713/1000000)⟩, ⟨areaIndex (0,7,8),true,(20703/200000)⟩, ⟨areaIndex (3,8,9),true,(26111/200000)⟩,
   ⟨areaIndex (3,4,8),false,(173921/1000000)⟩, ⟨areaIndex (2,5,8),false,(563477/1000000)⟩, ⟨areaIndex (2,3,8),true,(29923/250000)⟩,
   ⟨areaIndex (0,4,8),false,(91747/200000)⟩, ⟨areaIndex (2,4,7),false,(138223/250000)⟩, ⟨areaIndex (0,2,7),true,(106439/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(224201/1000000)⟩, ⟨areaIndex (0,4,8),true,(215651/1000000)⟩, ⟨areaIndex (4,7,9),false,(628707/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 36,[1, 261],⟨areaIndex (0,1,3),true,(140673/200000)⟩⟩, .regular ⟨.polynomial 37,[2, 34],⟨areaIndex (0,2,4),true,(356111/500000)⟩⟩,
   .regular ⟨.polynomial 38,[263, 16],⟨areaIndex (1,3,5),true,(362391/500000)⟩⟩, .regular ⟨.polynomial 39,[264, 17],⟨areaIndex (2,3,5),true,(362391/500000)⟩⟩,
   .regular ⟨.polynomial 40,[37, 18],⟨areaIndex (2,4,5),true,(733639/1000000)⟩⟩, .regular ⟨.polynomial 41,[258, 18, 33],⟨areaIndex (0,3,7),false,(109141/250000)⟩⟩,
   .regular ⟨.polynomial 65,[19, 7, 48],⟨areaIndex (0,1,8),true,(36143/100000)⟩⟩, .regular ⟨.polynomial 66,[15, 8, 41],⟨areaIndex (0,2,8),true,(311929/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[49, 48, 10],⟨areaIndex (0,3,9),true,(201063/500000)⟩⟩, .regular ⟨.polynomial 45,[14, 43, 270],⟨areaIndex (2,3,7),true,(314667/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[279, 44, 24],⟨areaIndex (2,5,8),true,(319907/1000000)⟩⟩, .regular ⟨.polynomial 47,[280, 28, 43],⟨areaIndex (2,5,9),true,(205317/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(205317/500000)⟩, ⟨areaIndex (2,5,8),true,(319907/1000000)⟩, ⟨areaIndex (2,3,7),true,(314667/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(201063/500000)⟩, ⟨areaIndex (0,2,8),true,(311929/1000000)⟩, ⟨areaIndex (0,1,8),true,(36143/100000)⟩,
   ⟨areaIndex (0,3,7),false,(109141/250000)⟩, ⟨areaIndex (2,4,5),true,(733639/1000000)⟩, ⟨areaIndex (2,3,5),true,(362391/500000)⟩,
   ⟨areaIndex (1,3,5),true,(362391/500000)⟩, ⟨areaIndex (0,2,4),true,(356111/500000)⟩, ⟨areaIndex (0,1,3),true,(140673/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 48,[51, 14, 267],⟨areaIndex (3,5,9),true,(411879/1000000)⟩⟩, .regular ⟨.polynomial 49,[274, 15, 267],⟨areaIndex (3,7,9),true,(63311/200000)⟩⟩,
   .regular ⟨.polynomial 67,[309, 299, 5, 303, 8],⟨areaIndex (0,5,9),true,(4219/40000)⟩⟩, .regular ⟨.polynomial 7,[13, 284, 315, 41, 259],⟨areaIndex (0,2,7),true,(26639/250000)⟩⟩,
   .regular ⟨.polynomial 51,[292, 5, 12, 286, 260],⟨areaIndex (2,3,8),true,(119881/1000000)⟩⟩, .regular ⟨.polynomial 52,[293, 5, 290, 12, 221],⟨areaIndex (2,4,9),true,(25849/200000)⟩⟩,
   .regular ⟨.polynomial 70,[267, 37, 264, 36, 13],⟨areaIndex (1,3,4),false,(297873/500000)⟩⟩, .regular ⟨.polynomial 9,[12, 289, 11, 296, 25],⟨areaIndex (1,2,8),true,(136511/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[298, 53, 297, 281, 23],⟨areaIndex (1,7,8),true,(20839/200000)⟩⟩, .regular ⟨.polynomial 55,[59, 291, 282, 19, 22, 297, 28],⟨areaIndex (0,3,8),true,(172753/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[22, 4, 277, 20, 7, 292, 266],⟨areaIndex (0,8,9),true,(12531/125000)⟩⟩, .regular ⟨.polynomial 14,[39, 293, 37, 299, 284, 18, 30],⟨areaIndex (3,5,8),true,(189381/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(189381/1000000)⟩, ⟨areaIndex (0,8,9),true,(12531/125000)⟩, ⟨areaIndex (0,3,8),true,(172753/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(20839/200000)⟩, ⟨areaIndex (1,2,8),true,(136511/1000000)⟩, ⟨areaIndex (1,3,4),false,(297873/500000)⟩,
   ⟨areaIndex (2,4,9),true,(25849/200000)⟩, ⟨areaIndex (2,3,8),true,(119881/1000000)⟩, ⟨areaIndex (0,2,7),true,(26639/250000)⟩,
   ⟨areaIndex (0,5,9),true,(4219/40000)⟩, ⟨areaIndex (3,7,9),true,(63311/200000)⟩, ⟨areaIndex (3,5,9),true,(411879/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 16,[10, 324, 309, 20, 15, 293, 266],⟨areaIndex (0,3,7),true,(45651/250000)⟩⟩, .regular ⟨.polynomial 69,[58, 325, 26, 20, 35, 294, 29],⟨areaIndex (0,4,7),true,(93589/500000)⟩⟩,
   .regular ⟨.polynomial 57,[54, 14, 12, 46, 47, 295, 230],⟨areaIndex (1,7,9),true,(191693/1000000)⟩⟩, .regular ⟨.polynomial 58,[14, 297, 15, 291, 300, 36, 231],⟨areaIndex (4,8,9),true,(4293/40000)⟩⟩,
   .regular ⟨.polynomial 71,[334, 44, 50, 317, 27, 297, 280],⟨areaIndex (1,5,7),true,(55167/500000)⟩⟩, .regular ⟨.polynomial 59,[19, 284, 290, 17, 12, 61, 270],⟨areaIndex (2,7,8),true,(51533/500000)⟩⟩,
   .regular ⟨.polynomial 60,[306, 44, 296, 0, 25, 291, 234],⟨areaIndex (4,7,8),true,(102227/1000000)⟩⟩, .regular ⟨.polynomial 23,[28, 316, 326, 4, 335, 17, 284],⟨areaIndex (5,7,9),true,(65119/500000)⟩⟩,
   .regular ⟨.polynomial 61,[285, 45, 7],⟨areaIndex (1,3,7),false,(54233/100000)⟩⟩, .regular ⟨.polynomial 72,[46, 34, 12],⟨areaIndex (0,1,8),true,(72651/200000)⟩⟩,
   .regular ⟨.polynomial 24,[18, 35, 4],⟨areaIndex (0,2,8),true,(313137/1000000)⟩⟩, .regular ⟨.polynomial 25,[19, 320, 52],⟨areaIndex (0,2,9),true,(77531/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(77531/200000)⟩, ⟨areaIndex (0,2,8),true,(313137/1000000)⟩, ⟨areaIndex (0,1,8),true,(72651/200000)⟩,
   ⟨areaIndex (1,3,7),false,(54233/100000)⟩, ⟨areaIndex (5,7,9),true,(65119/500000)⟩, ⟨areaIndex (4,7,8),true,(102227/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(51533/500000)⟩, ⟨areaIndex (1,5,7),true,(55167/500000)⟩, ⟨areaIndex (4,8,9),true,(4293/40000)⟩,
   ⟨areaIndex (1,7,9),true,(191693/1000000)⟩, ⟨areaIndex (0,4,7),true,(93589/500000)⟩, ⟨areaIndex (0,3,7),true,(45651/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 26,[16, 313, 306],⟨areaIndex (1,2,4),true,(322511/1000000)⟩⟩, .regular ⟨.polynomial 62,[315, 16, 298],⟨areaIndex (1,3,7),true,(58039/200000)⟩⟩,
   .regular ⟨.polynomial 27,[21, 8, 299],⟨areaIndex (2,3,7),true,(315947/1000000)⟩⟩, .regular ⟨.polynomial 28,[309, 9, 8],⟨areaIndex (2,4,7),true,(298293/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[309, 10, 54],⟨areaIndex (2,5,8),true,(160499/500000)⟩⟩, .regular ⟨.polynomial 30,[17, 43, 296],⟨areaIndex (3,5,9),true,(51617/125000)⟩⟩,
   .regular ⟨.polynomial 31,[51, 14, 297],⟨areaIndex (4,5,9),true,(212263/500000)⟩⟩, .support 33 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [6, 24] ⟨areaIndex (1,2,3),true,(16837/125000)⟩,
   .support 63 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [30, 11] ⟨areaIndex (1,3,9),true,(148737/1000000)⟩, .regular ⟨.polynomial 34,[1],⟨areaIndex (1,2,5),true,(16837/125000)⟩⟩,
   .regular ⟨.polynomial 35,[42],⟨areaIndex (3,4,5),false,(137609/500000)⟩⟩, .regular ⟨.polynomial 64,[42],⟨areaIndex (2,3,4),false,(266361/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(266361/1000000)⟩, ⟨areaIndex (3,4,5),false,(137609/500000)⟩, ⟨areaIndex (1,2,5),true,(16837/125000)⟩,
   ⟨areaIndex (1,3,9),true,(148737/1000000)⟩, ⟨areaIndex (1,2,3),true,(16837/125000)⟩, ⟨areaIndex (4,5,9),true,(212263/500000)⟩,
   ⟨areaIndex (3,5,9),true,(51617/125000)⟩, ⟨areaIndex (2,5,8),true,(160499/500000)⟩, ⟨areaIndex (2,4,7),true,(298293/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(315947/1000000)⟩, ⟨areaIndex (1,3,7),true,(58039/200000)⟩, ⟨areaIndex (1,2,4),true,(322511/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[301, 10, 23, 61, 12, 330, 321],⟨areaIndex (2,7,9),true,(95057/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[302, 327, 27, 15, 353, 296],⟨areaIndex (1,5,8),false,(84811/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[301, 320, 60, 15, 350, 294],⟨areaIndex (2,5,8),false,(562207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[301, 2, 336, 35, 346, 47, 9],⟨areaIndex (3,5,7),true,(232491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[302, 3, 337, 36, 344, 47, 9],⟨areaIndex (4,5,7),true,(3681/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[303, 4, 338, 37, 53, 12, 308],⟨areaIndex (5,7,8),true,(25069/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[4, 0, 33, 25, 335, 320, 318],⟨areaIndex (3,4,7),true,(127361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[259, 3, 324, 16, 361, 54, 359],⟨areaIndex (0,1,7),true,(2431/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[260, 4, 325, 17, 260],⟨areaIndex (2,3,7),false,(581509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[261, 5, 326, 18, 300, 320, 297],⟨areaIndex (4,7,9),false,(125697/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[1, 319, 28, 41, 56, 354, 32],⟨areaIndex (0,4,8),true,(216337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[2, 320, 29, 42, 54, 325, 6],⟨areaIndex (4,5,8),true,(4497/20000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(4497/20000)⟩, ⟨areaIndex (0,4,8),true,(216337/1000000)⟩, ⟨areaIndex (4,7,9),false,(125697/200000)⟩,
   ⟨areaIndex (2,3,7),false,(581509/1000000)⟩, ⟨areaIndex (0,1,7),true,(2431/15625)⟩, ⟨areaIndex (3,4,7),true,(127361/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(25069/200000)⟩, ⟨areaIndex (4,5,7),true,(3681/15625)⟩, ⟨areaIndex (3,5,7),true,(232491/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(562207/1000000)⟩, ⟨areaIndex (1,5,8),false,(84811/125000)⟩, ⟨areaIndex (2,7,9),true,(95057/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[304, 7, 329, 20, 58, 360],⟨areaIndex (0,2,7),true,(10671/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[305, 8, 330, 21, 305],⟨areaIndex (2,4,7),false,(276047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[306, 2, 21, 332, 313, 354],⟨areaIndex (0,4,8),false,(22843/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[307, 3, 22, 333, 339, 59],⟨areaIndex (2,3,8),true,(30007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[308, 4, 23, 334, 16, 17],⟨areaIndex (3,4,8),false,(172643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[3, 34, 35, 335, 338, 328, 51],⟨areaIndex (3,8,9),true,(130657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[306, 321, 38, 6, 40, 355, 351],⟨areaIndex (0,7,8),true,(6481/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[9, 321, 39, 36, 359, 356, 52],⟨areaIndex (0,5,8),true,(95029/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 329],⟨areaIndex (0,1,3),true,(351773/500000)⟩⟩, .regular ⟨.polynomial 37,[2, 38],⟨areaIndex (0,2,4),true,(712773/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[331, 16],⟨areaIndex (1,3,5),true,(145039/200000)⟩⟩, .regular ⟨.polynomial 39,[332, 17],⟨areaIndex (2,3,5),true,(145039/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(145039/200000)⟩, ⟨areaIndex (1,3,5),true,(145039/200000)⟩, ⟨areaIndex (0,2,4),true,(712773/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(351773/500000)⟩, ⟨areaIndex (0,5,8),true,(95029/1000000)⟩, ⟨areaIndex (0,7,8),true,(6481/62500)⟩,
   ⟨areaIndex (3,8,9),true,(130657/1000000)⟩, ⟨areaIndex (3,4,8),false,(172643/1000000)⟩, ⟨areaIndex (2,3,8),true,(30007/250000)⟩,
   ⟨areaIndex (0,4,8),false,(22843/50000)⟩, ⟨areaIndex (2,4,7),false,(276047/500000)⟩, ⟨areaIndex (0,2,7),true,(10671/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 40,[41, 18],⟨areaIndex (2,4,5),true,(367211/500000)⟩⟩, .regular ⟨.polynomial 41,[326, 17, 35],⟨areaIndex (0,3,7),false,(4347/10000)⟩⟩,
   .regular ⟨.polynomial 65,[18, 7, 53],⟨areaIndex (0,1,8),true,(14539/40000)⟩⟩, .regular ⟨.polynomial 66,[14, 8, 45],⟨areaIndex (0,2,8),true,(4898/15625)⟩⟩,
   .regular ⟨.polynomial 42,[54, 53, 10],⟨areaIndex (0,3,9),true,(201829/500000)⟩⟩, .regular ⟨.polynomial 45,[13, 47, 338],⟨areaIndex (2,3,7),true,(158047/500000)⟩⟩,
   .regular ⟨.polynomial 46,[347, 48, 24],⟨areaIndex (2,5,8),true,(321411/1000000)⟩⟩, .regular ⟨.polynomial 47,[348, 30, 47],⟨areaIndex (2,5,9),true,(51669/125000)⟩⟩,
   .regular ⟨.polynomial 48,[56, 14, 335],⟨areaIndex (3,5,9),true,(206519/500000)⟩⟩, .regular ⟨.polynomial 49,[342, 15, 335],⟨areaIndex (3,7,9),true,(316657/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[377, 367, 5, 371, 8],⟨areaIndex (0,5,9),true,(21251/200000)⟩⟩, .regular ⟨.polynomial 7,[13, 352, 383, 43, 327],⟨areaIndex (0,2,7),true,(106769/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(106769/1000000)⟩, ⟨areaIndex (0,5,9),true,(21251/200000)⟩, ⟨areaIndex (3,7,9),true,(316657/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(206519/500000)⟩, ⟨areaIndex (2,5,9),true,(51669/125000)⟩, ⟨areaIndex (2,5,8),true,(321411/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(158047/500000)⟩, ⟨areaIndex (0,3,9),true,(201829/500000)⟩, ⟨areaIndex (0,2,8),true,(4898/15625)⟩,
   ⟨areaIndex (0,1,8),true,(14539/40000)⟩, ⟨areaIndex (0,3,7),false,(4347/10000)⟩, ⟨areaIndex (2,4,5),true,(367211/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 51,[360, 5, 12, 354, 328],⟨areaIndex (2,3,8),true,(1877/15625)⟩⟩, .regular ⟨.polynomial 52,[361, 5, 358, 12, 289],⟨areaIndex (2,4,9),true,(129683/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[335, 39, 332, 38, 13],⟨areaIndex (1,3,4),false,(592517/1000000)⟩⟩, .regular ⟨.polynomial 9,[12, 357, 11, 364, 24],⟨areaIndex (1,2,8),true,(137801/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[366, 57, 365, 349, 23],⟨areaIndex (1,7,8),true,(21033/200000)⟩⟩, .regular ⟨.polynomial 55,[64, 359, 350, 19, 22, 365, 27],⟨areaIndex (0,3,8),true,(173237/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[22, 4, 345, 20, 7, 360, 334],⟨areaIndex (0,8,9),true,(100483/1000000)⟩⟩, .regular ⟨.polynomial 14,[39, 361, 37, 367, 352, 18, 29],⟨areaIndex (3,5,8),true,(94983/500000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 392, 377, 20, 15, 361, 334],⟨areaIndex (0,3,7),true,(182863/1000000)⟩⟩, .regular ⟨.polynomial 69,[62, 393, 26, 20, 34, 362, 42],⟨areaIndex (0,4,7),true,(47039/250000)⟩⟩,
   .regular ⟨.polynomial 57,[56, 14, 12, 48, 49, 363, 298],⟨areaIndex (1,7,9),true,(6079/31250)⟩⟩, .regular ⟨.polynomial 20,[22, 356, 16, 40, 365, 43, 38],⟨areaIndex (4,5,8),true,(28129/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(28129/125000)⟩, ⟨areaIndex (1,7,9),true,(6079/31250)⟩, ⟨areaIndex (0,4,7),true,(47039/250000)⟩,
   ⟨areaIndex (0,3,7),true,(182863/1000000)⟩, ⟨areaIndex (3,5,8),true,(94983/500000)⟩, ⟨areaIndex (0,8,9),true,(100483/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(173237/1000000)⟩, ⟨areaIndex (1,7,8),true,(21033/200000)⟩, ⟨areaIndex (1,2,8),true,(137801/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(592517/1000000)⟩, ⟨areaIndex (2,4,9),true,(129683/1000000)⟩, ⟨areaIndex (2,3,8),true,(1877/15625)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 58,[15, 366, 16, 360, 369, 0, 300],⟨areaIndex (4,8,9),true,(3369/31250)⟩⟩, .regular ⟨.polynomial 71,[403, 45, 53, 386, 28, 366, 349],⟨areaIndex (1,5,7),true,(11073/100000)⟩⟩,
   .regular ⟨.polynomial 59,[20, 353, 359, 18, 13, 66, 339],⟨areaIndex (2,7,8),true,(10369/100000)⟩⟩, .regular ⟨.polynomial 60,[375, 45, 365, 0, 26, 360, 303],⟨areaIndex (4,7,8),true,(51213/500000)⟩⟩,
   .regular ⟨.polynomial 23,[29, 385, 395, 5, 404, 18, 353],⟨areaIndex (5,7,9),true,(130591/1000000)⟩⟩, .regular ⟨.polynomial 61,[354, 45, 8],⟨areaIndex (1,3,7),false,(33877/62500)⟩⟩,
   .regular ⟨.polynomial 72,[46, 35, 13],⟨areaIndex (0,1,8),true,(72889/200000)⟩⟩, .regular ⟨.polynomial 24,[19, 36, 4],⟨areaIndex (0,2,8),true,(62831/200000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 389, 55],⟨areaIndex (0,2,9),true,(389883/1000000)⟩⟩, .regular ⟨.polynomial 26,[17, 382, 375],⟨areaIndex (1,2,4),true,(323801/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[384, 17, 367],⟨areaIndex (1,3,7),true,(58233/200000)⟩⟩, .regular ⟨.polynomial 27,[22, 8, 368],⟨areaIndex (2,3,7),true,(158409/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(158409/500000)⟩, ⟨areaIndex (1,3,7),true,(58233/200000)⟩, ⟨areaIndex (1,2,4),true,(323801/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(389883/1000000)⟩, ⟨areaIndex (0,2,8),true,(62831/200000)⟩, ⟨areaIndex (0,1,8),true,(72889/200000)⟩,
   ⟨areaIndex (1,3,7),false,(33877/62500)⟩, ⟨areaIndex (5,7,9),true,(130591/1000000)⟩, ⟨areaIndex (4,7,8),true,(51213/500000)⟩,
   ⟨areaIndex (2,7,8),true,(10369/100000)⟩, ⟨areaIndex (1,5,7),true,(11073/100000)⟩, ⟨areaIndex (4,8,9),true,(3369/31250)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 28,[378, 9, 8],⟨areaIndex (2,4,7),true,(74779/250000)⟩⟩, .regular ⟨.polynomial 29,[378, 10, 55],⟨areaIndex (2,5,8),true,(64407/200000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 44, 365],⟨areaIndex (3,5,9),true,(413623/1000000)⟩⟩, .regular ⟨.polynomial 31,[15, 14, 366],⟨areaIndex (4,5,9),true,(5323/12500)⟩⟩,
   .support 33 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [6, 25] ⟨areaIndex (1,2,3),true,(2129/15625)⟩, .support 63 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [31, 11] ⟨areaIndex (1,3,9),true,(148877/1000000)⟩,
   .regular ⟨.polynomial 34,[1],⟨areaIndex (1,2,5),true,(2129/15625)⟩⟩, .regular ⟨.polynomial 35,[43],⟨areaIndex (3,4,5),false,(54961/200000)⟩⟩,
   .regular ⟨.polynomial 64,[43],⟨areaIndex (2,3,4),false,(132789/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[370, 10, 24, 61, 12, 399, 390],⟨areaIndex (2,7,9),true,(23897/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[371, 396, 28, 15, 422, 365],⟨areaIndex (1,5,8),false,(338973/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[370, 389, 60, 15, 419, 363],⟨areaIndex (2,5,8),false,(561521/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(561521/1000000)⟩, ⟨areaIndex (1,5,8),false,(338973/500000)⟩, ⟨areaIndex (2,7,9),true,(23897/125000)⟩,
   ⟨areaIndex (2,3,4),false,(132789/500000)⟩, ⟨areaIndex (3,4,5),false,(54961/200000)⟩, ⟨areaIndex (1,2,5),true,(2129/15625)⟩,
   ⟨areaIndex (1,3,9),true,(148877/1000000)⟩, ⟨areaIndex (1,2,3),true,(2129/15625)⟩, ⟨areaIndex (4,5,9),true,(5323/12500)⟩,
   ⟨areaIndex (3,5,9),true,(413623/1000000)⟩, ⟨areaIndex (2,5,8),true,(64407/200000)⟩, ⟨areaIndex (2,4,7),true,(74779/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[370, 2, 405, 36, 415, 48, 9],⟨areaIndex (3,5,7),true,(116381/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[371, 3, 406, 37, 413, 48, 9],⟨areaIndex (4,5,7),true,(236011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[372, 4, 407, 38, 54, 12, 377],⟨areaIndex (5,7,8),true,(7849/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[4, 0, 34, 25, 404, 389, 387],⟨areaIndex (3,4,7),true,(63727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[328, 3, 393, 16, 430, 55, 428],⟨areaIndex (0,1,7),true,(77801/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[329, 4, 394, 17, 329],⟨areaIndex (2,3,7),false,(290619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[330, 5, 395, 18, 369, 389, 366],⟨areaIndex (4,7,9),false,(157093/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[1, 388, 28, 42, 57, 423, 33],⟨areaIndex (0,4,8),true,(108359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,4,5, false⟩,[2, 389, 29, 43, 55, 394, 6],⟨areaIndex (4,5,8),true,(112593/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[373, 7, 398, 20, 59, 429],⟨areaIndex (0,2,7),true,(21371/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[374, 8, 399, 21, 374],⟨areaIndex (2,4,7),false,(551667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[375, 2, 21, 401, 382, 423],⟨areaIndex (0,4,8),false,(455823/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(455823/1000000)⟩, ⟨areaIndex (2,4,7),false,(551667/1000000)⟩, ⟨areaIndex (0,2,7),true,(21371/200000)⟩,
   ⟨areaIndex (4,5,8),true,(112593/500000)⟩, ⟨areaIndex (0,4,8),true,(108359/500000)⟩, ⟨areaIndex (4,7,9),false,(157093/250000)⟩,
   ⟨areaIndex (2,3,7),false,(290619/500000)⟩, ⟨areaIndex (0,1,7),true,(77801/500000)⟩, ⟨areaIndex (3,4,7),true,(63727/500000)⟩,
   ⟨areaIndex (5,7,8),true,(7849/62500)⟩, ⟨areaIndex (4,5,7),true,(236011/1000000)⟩, ⟨areaIndex (3,5,7),true,(116381/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[376, 3, 22, 402, 408, 60],⟨areaIndex (2,3,8),true,(120213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[377, 4, 23, 403, 16, 17],⟨areaIndex (3,4,8),false,(171959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[3, 34, 35, 404, 407, 397, 52],⟨areaIndex (3,8,9),true,(8169/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[375, 390, 38, 6, 41, 424, 420],⟨areaIndex (0,7,8),true,(103807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[9, 390, 39, 36, 428, 425, 53],⟨areaIndex (0,5,8),true,(2379/25000)⟩⟩, .regular ⟨.polynomial 36,[1, 398],⟨areaIndex (0,1,3),true,(703657/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 38],⟨areaIndex (0,2,4),true,(713083/1000000)⟩⟩, .regular ⟨.polynomial 38,[400, 16],⟨areaIndex (1,3,5),true,(362717/500000)⟩⟩,
   .regular ⟨.polynomial 39,[401, 17],⟨areaIndex (2,3,5),true,(362717/500000)⟩⟩, .regular ⟨.polynomial 40,[41, 18],⟨areaIndex (2,4,5),true,(36743/50000)⟩⟩,
   .regular ⟨.polynomial 41,[395, 17, 35],⟨areaIndex (0,3,7),false,(27107/62500)⟩⟩, .regular ⟨.polynomial 65,[18, 7, 54],⟨areaIndex (0,1,8),true,(182287/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(182287/500000)⟩, ⟨areaIndex (0,3,7),false,(27107/62500)⟩, ⟨areaIndex (2,4,5),true,(36743/50000)⟩,
   ⟨areaIndex (2,3,5),true,(362717/500000)⟩, ⟨areaIndex (1,3,5),true,(362717/500000)⟩, ⟨areaIndex (0,2,4),true,(713083/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(703657/1000000)⟩, ⟨areaIndex (0,5,8),true,(2379/25000)⟩, ⟨areaIndex (0,7,8),true,(103807/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(8169/62500)⟩, ⟨areaIndex (3,4,8),false,(171959/1000000)⟩, ⟨areaIndex (2,3,8),true,(120213/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 66,[14, 8, 45],⟨areaIndex (0,2,8),true,(19647/62500)⟩⟩, .regular ⟨.polynomial 42,[55, 54, 10],⟨areaIndex (0,3,9),true,(50553/125000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 47, 407],⟨areaIndex (2,3,7),true,(316903/1000000)⟩⟩, .regular ⟨.polynomial 46,[416, 48, 24],⟨areaIndex (2,5,8),true,(161137/500000)⟩⟩,
   .regular ⟨.polynomial 47,[417, 30, 47],⟨areaIndex (2,5,9),true,(414767/1000000)⟩⟩, .regular ⟨.polynomial 48,[57, 14, 404],⟨areaIndex (3,5,9),true,(41367/100000)⟩⟩,
   .regular ⟨.polynomial 49,[411, 15, 404],⟨areaIndex (3,7,9),true,(9897/31250)⟩⟩, .regular ⟨.polynomial 67,[446, 436, 5, 440, 8],⟨areaIndex (0,5,9),true,(106661/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 421, 452, 43, 396],⟨areaIndex (0,2,7),true,(13361/125000)⟩⟩, .regular ⟨.polynomial 51,[429, 5, 12, 423, 397],⟨areaIndex (2,3,8),true,(12027/100000)⟩⟩,
   .regular ⟨.polynomial 52,[430, 5, 427, 12, 358],⟨areaIndex (2,4,9),true,(64957/500000)⟩⟩, .regular ⟨.polynomial 70,[404, 39, 401, 38, 13],⟨areaIndex (1,3,4),false,(18463/31250)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(18463/31250)⟩, ⟨areaIndex (2,4,9),true,(64957/500000)⟩, ⟨areaIndex (2,3,8),true,(12027/100000)⟩,
   ⟨areaIndex (0,2,7),true,(13361/125000)⟩, ⟨areaIndex (0,5,9),true,(106661/1000000)⟩, ⟨areaIndex (3,7,9),true,(9897/31250)⟩,
   ⟨areaIndex (3,5,9),true,(41367/100000)⟩, ⟨areaIndex (2,5,9),true,(414767/1000000)⟩, ⟨areaIndex (2,5,8),true,(161137/500000)⟩,
   ⟨areaIndex (2,3,7),true,(316903/1000000)⟩, ⟨areaIndex (0,3,9),true,(50553/125000)⟩, ⟨areaIndex (0,2,8),true,(19647/62500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 9,[12, 426, 11, 433, 24],⟨areaIndex (1,2,8),true,(69259/500000)⟩⟩, .regular ⟨.polynomial 68,[435, 57, 434, 418, 23],⟨areaIndex (1,7,8),true,(105691/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[65, 428, 419, 19, 22, 434, 27],⟨areaIndex (0,3,8),true,(173491/1000000)⟩⟩, .regular ⟨.polynomial 13,[22, 4, 414, 20, 7, 429, 403],⟨areaIndex (0,8,9),true,(50301/500000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 430, 37, 436, 421, 18, 29],⟨areaIndex (3,5,8),true,(47571/250000)⟩⟩, .regular ⟨.polynomial 16,[10, 461, 446, 20, 15, 430, 403],⟨areaIndex (0,3,7),true,(45749/250000)⟩⟩,
   .regular ⟨.polynomial 69,[62, 462, 26, 20, 34, 431, 42],⟨areaIndex (0,4,7),true,(47177/250000)⟩⟩, .regular ⟨.polynomial 57,[56, 14, 12, 48, 49, 432, 367],⟨areaIndex (1,7,9),true,(195991/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[22, 425, 16, 40, 434, 43, 38],⟨areaIndex (4,5,8),true,(225491/1000000)⟩⟩, .regular ⟨.polynomial 58,[15, 435, 16, 429, 438, 0, 369],⟨areaIndex (4,8,9),true,(21613/200000)⟩⟩,
   .regular ⟨.polynomial 71,[472, 45, 53, 455, 28, 435, 418],⟨areaIndex (1,5,7),true,(110931/1000000)⟩⟩, .regular ⟨.polynomial 59,[20, 422, 428, 18, 13, 66, 408],⟨areaIndex (2,7,8),true,(52011/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(52011/500000)⟩, ⟨areaIndex (1,5,7),true,(110931/1000000)⟩, ⟨areaIndex (4,8,9),true,(21613/200000)⟩,
   ⟨areaIndex (4,5,8),true,(225491/1000000)⟩, ⟨areaIndex (1,7,9),true,(195991/1000000)⟩, ⟨areaIndex (0,4,7),true,(47177/250000)⟩,
   ⟨areaIndex (0,3,7),true,(45749/250000)⟩, ⟨areaIndex (3,5,8),true,(47571/250000)⟩, ⟨areaIndex (0,8,9),true,(50301/500000)⟩,
   ⟨areaIndex (0,3,8),true,(173491/1000000)⟩, ⟨areaIndex (1,7,8),true,(105691/1000000)⟩, ⟨areaIndex (1,2,8),true,(69259/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 60,[444, 45, 434, 0, 26, 429, 372],⟨areaIndex (4,7,8),true,(12817/125000)⟩⟩, .regular ⟨.polynomial 23,[29, 454, 464, 5, 473, 18, 422],⟨areaIndex (5,7,9),true,(16347/125000)⟩⟩,
   .regular ⟨.polynomial 61,[423, 45, 8],⟨areaIndex (1,3,7),false,(541881/1000000)⟩⟩, .regular ⟨.polynomial 72,[46, 35, 13],⟨areaIndex (0,1,8),true,(3651/10000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 36, 4],⟨areaIndex (0,2,8),true,(314717/1000000)⟩⟩, .regular ⟨.polynomial 25,[20, 458, 55],⟨areaIndex (0,2,9),true,(48883/125000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 451, 444],⟨areaIndex (1,2,4),true,(162259/500000)⟩⟩, .regular ⟨.polynomial 62,[453, 17, 436],⟨areaIndex (1,3,7),true,(291691/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 8, 437],⟨areaIndex (2,3,7),true,(79323/250000)⟩⟩, .regular ⟨.polynomial 28,[447, 9, 8],⟨areaIndex (2,4,7),true,(149779/500000)⟩⟩,
   .regular ⟨.polynomial 29,[447, 10, 55],⟨areaIndex (2,5,8),true,(161303/500000)⟩⟩, .regular ⟨.polynomial 30,[18, 44, 434],⟨areaIndex (3,5,9),true,(103497/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(103497/250000)⟩, ⟨areaIndex (2,5,8),true,(161303/500000)⟩, ⟨areaIndex (2,4,7),true,(149779/500000)⟩,
   ⟨areaIndex (2,3,7),true,(79323/250000)⟩, ⟨areaIndex (1,3,7),true,(291691/1000000)⟩, ⟨areaIndex (1,2,4),true,(162259/500000)⟩,
   ⟨areaIndex (0,2,9),true,(48883/125000)⟩, ⟨areaIndex (0,2,8),true,(314717/1000000)⟩, ⟨areaIndex (0,1,8),true,(3651/10000)⟩,
   ⟨areaIndex (1,3,7),false,(541881/1000000)⟩, ⟨areaIndex (5,7,9),true,(16347/125000)⟩, ⟨areaIndex (4,7,8),true,(12817/125000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 31,[15, 14, 435],⟨areaIndex (4,5,9),true,(106639/250000)⟩⟩, .support 33 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [6, 25] ⟨areaIndex (1,2,3),true,(68549/500000)⟩,
   .support 63 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [31, 11] ⟨areaIndex (1,3,9),true,(74473/500000)⟩, .regular ⟨.polynomial 34,[1],⟨areaIndex (1,2,5),true,(68549/500000)⟩⟩,
   .regular ⟨.polynomial 35,[43],⟨areaIndex (3,4,5),false,(137283/500000)⟩⟩, .regular ⟨.polynomial 64,[43],⟨areaIndex (2,3,4),false,(13257/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[439, 10, 24, 61, 12, 468, 459],⟨areaIndex (2,7,9),true,(2996/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[440, 465, 28, 15, 491, 434],⟨areaIndex (1,5,8),false,(338831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[439, 458, 60, 15, 488, 432],⟨areaIndex (2,5,8),false,(28057/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[439, 2, 474, 36, 484, 48, 9],⟨areaIndex (3,5,7),true,(232911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[440, 3, 475, 37, 482, 48, 9],⟨areaIndex (4,5,7),true,(118123/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[441, 4, 476, 38, 54, 12, 446],⟨areaIndex (5,7,8),true,(125703/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(125703/1000000)⟩, ⟨areaIndex (4,5,7),true,(118123/500000)⟩, ⟨areaIndex (3,5,7),true,(232911/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(28057/50000)⟩, ⟨areaIndex (1,5,8),false,(338831/500000)⟩, ⟨areaIndex (2,7,9),true,(2996/15625)⟩,
   ⟨areaIndex (2,3,4),false,(13257/50000)⟩, ⟨areaIndex (3,4,5),false,(137283/500000)⟩, ⟨areaIndex (1,2,5),true,(68549/500000)⟩,
   ⟨areaIndex (1,3,9),true,(74473/500000)⟩, ⟨areaIndex (1,2,3),true,(68549/500000)⟩, ⟨areaIndex (4,5,9),true,(106639/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[4, 0, 34, 25, 473, 458, 456],⟨areaIndex (3,4,7),true,(63751/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[397, 3, 462, 16, 499, 55, 497],⟨areaIndex (0,1,7),true,(77807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[398, 4, 463, 17, 398],⟨areaIndex (2,3,7),false,(581089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[399, 5, 464, 18, 438, 458, 435],⟨areaIndex (4,7,9),false,(62831/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[1, 457, 28, 42, 57, 492, 33],⟨areaIndex (0,4,8),true,(216933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[441, 6, 466, 19, 58, 497],⟨areaIndex (0,2,7),true,(21387/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[442, 7, 467, 20, 442],⟨areaIndex (2,4,7),false,(68929/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[443, 34, 20, 469, 450, 491],⟨areaIndex (0,4,8),false,(113813/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[444, 35, 21, 470, 476, 59],⟨areaIndex (2,3,8),true,(24063/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[445, 36, 22, 471, 15, 16],⟨areaIndex (3,4,8),false,(6863/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[3, 33, 34, 472, 475, 465, 51],⟨areaIndex (3,8,9),true,(16341/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[443, 458, 37, 38, 40, 492, 488],⟨areaIndex (0,7,8),true,(10387/100000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(10387/100000)⟩, ⟨areaIndex (3,8,9),true,(16341/125000)⟩, ⟨areaIndex (3,4,8),false,(6863/40000)⟩,
   ⟨areaIndex (2,3,8),true,(24063/200000)⟩, ⟨areaIndex (0,4,8),false,(113813/250000)⟩, ⟨areaIndex (2,4,7),false,(68929/125000)⟩,
   ⟨areaIndex (0,2,7),true,(21387/200000)⟩, ⟨areaIndex (0,4,8),true,(216933/1000000)⟩, ⟨areaIndex (4,7,9),false,(62831/100000)⟩,
   ⟨areaIndex (2,3,7),false,(581089/1000000)⟩, ⟨areaIndex (0,1,7),true,(77807/500000)⟩, ⟨areaIndex (3,4,7),true,(63751/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[8, 458, 38, 35, 496, 493, 52],⟨areaIndex (0,5,8),true,(95229/1000000)⟩⟩, .regular ⟨.polynomial 36,[1, 466],⟨areaIndex (0,1,3),true,(17593/25000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 37],⟨areaIndex (0,2,4),true,(89157/125000)⟩⟩, .regular ⟨.polynomial 38,[468, 15],⟨areaIndex (1,3,5),true,(725553/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[469, 16],⟨areaIndex (2,3,5),true,(725553/1000000)⟩⟩, .regular ⟨.polynomial 40,[40, 17],⟨areaIndex (2,4,5),true,(735089/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[463, 16, 34],⟨areaIndex (0,3,7),false,(216587/500000)⟩⟩, .regular ⟨.polynomial 65,[17, 7, 53],⟨areaIndex (0,1,8),true,(14607/40000)⟩⟩,
   .regular ⟨.polynomial 66,[14, 8, 44],⟨areaIndex (0,2,8),true,(314827/1000000)⟩⟩, .regular ⟨.polynomial 42,[54, 53, 10],⟨areaIndex (0,3,9),true,(404821/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 46, 475],⟨areaIndex (2,3,7),true,(317337/1000000)⟩⟩, .regular ⟨.polynomial 46,[484, 47, 23],⟨areaIndex (2,5,8),true,(12909/40000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(12909/40000)⟩, ⟨areaIndex (2,3,7),true,(317337/1000000)⟩, ⟨areaIndex (0,3,9),true,(404821/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(314827/1000000)⟩, ⟨areaIndex (0,1,8),true,(14607/40000)⟩, ⟨areaIndex (0,3,7),false,(216587/500000)⟩,
   ⟨areaIndex (2,4,5),true,(735089/1000000)⟩, ⟨areaIndex (2,3,5),true,(725553/1000000)⟩, ⟨areaIndex (1,3,5),true,(725553/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(89157/125000)⟩, ⟨areaIndex (0,1,3),true,(17593/25000)⟩, ⟨areaIndex (0,5,8),true,(95229/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 47,[485, 29, 46],⟨areaIndex (2,5,9),true,(2597/6250)⟩⟩, .regular ⟨.polynomial 48,[56, 14, 472],⟨areaIndex (3,5,9),true,(103503/250000)⟩⟩,
   .regular ⟨.polynomial 49,[479, 15, 472],⟨areaIndex (3,7,9),true,(39591/125000)⟩⟩, .regular ⟨.polynomial 67,[514, 504, 5, 508, 8],⟨areaIndex (0,5,9),true,(106879/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 489, 520, 42, 464],⟨areaIndex (0,2,7),true,(106953/1000000)⟩⟩, .regular ⟨.polynomial 51,[497, 5, 12, 491, 465],⟨areaIndex (2,3,8),true,(15043/125000)⟩⟩,
   .regular ⟨.polynomial 52,[498, 5, 495, 12, 426],⟨areaIndex (2,4,9),true,(130037/1000000)⟩⟩, .regular ⟨.polynomial 70,[472, 38, 469, 37, 13],⟨areaIndex (1,3,4),false,(58987/100000)⟩⟩,
   .regular ⟨.polynomial 9,[12, 494, 11, 501, 24],⟨areaIndex (1,2,8),true,(4341/31250)⟩⟩, .regular ⟨.polynomial 68,[503, 56, 502, 486, 23],⟨areaIndex (1,7,8),true,(105987/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[64, 496, 487, 19, 22, 502, 27],⟨areaIndex (0,3,8),true,(17363/100000)⟩⟩, .regular ⟨.polynomial 13,[22, 4, 482, 20, 7, 497, 471],⟨areaIndex (0,8,9),true,(100667/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(100667/1000000)⟩, ⟨areaIndex (0,3,8),true,(17363/100000)⟩, ⟨areaIndex (1,7,8),true,(105987/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(4341/31250)⟩, ⟨areaIndex (1,3,4),false,(58987/100000)⟩, ⟨areaIndex (2,4,9),true,(130037/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(15043/125000)⟩, ⟨areaIndex (0,2,7),true,(106953/1000000)⟩, ⟨areaIndex (0,5,9),true,(106879/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(39591/125000)⟩, ⟨areaIndex (3,5,9),true,(103503/250000)⟩, ⟨areaIndex (2,5,9),true,(2597/6250)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 14,[38, 498, 36, 504, 489, 18, 29],⟨areaIndex (3,5,8),true,(38091/200000)⟩⟩, .regular ⟨.polynomial 16,[10, 529, 514, 20, 15, 498, 471],⟨areaIndex (0,3,7),true,(22883/125000)⟩⟩,
   .regular ⟨.polynomial 69,[61, 530, 26, 20, 33, 499, 41],⟨areaIndex (0,4,7),true,(37803/200000)⟩⟩, .regular ⟨.polynomial 57,[55, 14, 12, 47, 48, 500, 435],⟨areaIndex (1,7,9),true,(98389/500000)⟩⟩,
   .regular ⟨.polynomial 20,[22, 493, 16, 39, 502, 42, 37],⟨areaIndex (4,5,8),true,(112867/500000)⟩⟩, .regular ⟨.polynomial 58,[15, 503, 16, 497, 506, 0, 437],⟨areaIndex (4,8,9),true,(54101/500000)⟩⟩,
   .regular ⟨.polynomial 71,[540, 44, 52, 523, 28, 503, 486],⟨areaIndex (1,5,7),true,(347/3125)⟩⟩, .regular ⟨.polynomial 59,[20, 490, 496, 18, 13, 65, 476],⟨areaIndex (2,7,8),true,(104199/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[512, 44, 502, 0, 26, 497, 440],⟨areaIndex (4,7,8),true,(51297/500000)⟩⟩, .regular ⟨.polynomial 23,[29, 522, 532, 5, 541, 18, 490],⟨areaIndex (5,7,9),true,(65437/500000)⟩⟩,
   .regular ⟨.polynomial 61,[491, 44, 8],⟨areaIndex (1,3,7),false,(541801/1000000)⟩⟩, .regular ⟨.polynomial 72,[45, 35, 13],⟨areaIndex (0,1,8),true,(365471/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(365471/1000000)⟩, ⟨areaIndex (1,3,7),false,(541801/1000000)⟩, ⟨areaIndex (5,7,9),true,(65437/500000)⟩,
   ⟨areaIndex (4,7,8),true,(51297/500000)⟩, ⟨areaIndex (2,7,8),true,(104199/1000000)⟩, ⟨areaIndex (1,5,7),true,(347/3125)⟩,
   ⟨areaIndex (4,8,9),true,(54101/500000)⟩, ⟨areaIndex (4,5,8),true,(112867/500000)⟩, ⟨areaIndex (1,7,9),true,(98389/500000)⟩,
   ⟨areaIndex (0,4,7),true,(37803/200000)⟩, ⟨areaIndex (0,3,7),true,(22883/125000)⟩, ⟨areaIndex (3,5,8),true,(38091/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 24,[19, 36, 4],⟨areaIndex (0,2,8),true,(157511/500000)⟩⟩, .regular ⟨.polynomial 25,[20, 526, 54],⟨areaIndex (0,2,9),true,(391697/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 519, 512],⟨areaIndex (1,2,4),true,(20307/62500)⟩⟩, .regular ⟨.polynomial 62,[521, 17, 504],⟨areaIndex (1,3,7),true,(291987/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 8, 505],⟨areaIndex (2,3,7),true,(317543/1000000)⟩⟩, .regular ⟨.polynomial 28,[515, 9, 8],⟨areaIndex (2,4,7),true,(299793/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[515, 10, 54],⟨areaIndex (2,5,8),true,(161451/500000)⟩⟩, .regular ⟨.polynomial 30,[18, 44, 502],⟨areaIndex (3,5,9),true,(414183/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 14, 503],⟨areaIndex (4,5,9),true,(53367/125000)⟩⟩, .support 33 ⟨areaIndex (1,2,4), areaIndex (1,3,4), areaIndex (1,2,3), (1023/1000)⟩ [6, 25] ⟨areaIndex (1,2,3),true,(27513/200000)⟩,
   .support 63 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [31, 11] ⟨areaIndex (1,3,9),true,(74491/500000)⟩, .regular ⟨.polynomial 34,[1],⟨areaIndex (1,2,5),true,(27513/200000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(27513/200000)⟩, ⟨areaIndex (1,3,9),true,(74491/500000)⟩, ⟨areaIndex (1,2,3),true,(27513/200000)⟩,
   ⟨areaIndex (4,5,9),true,(53367/125000)⟩, ⟨areaIndex (3,5,9),true,(414183/1000000)⟩, ⟨areaIndex (2,5,8),true,(161451/500000)⟩,
   ⟨areaIndex (2,4,7),true,(299793/1000000)⟩, ⟨areaIndex (2,3,7),true,(317543/1000000)⟩, ⟨areaIndex (1,3,7),true,(291987/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(20307/62500)⟩, ⟨areaIndex (0,2,9),true,(391697/1000000)⟩, ⟨areaIndex (0,2,8),true,(157511/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 35,[43],⟨areaIndex (3,4,5),false,(274447/1000000)⟩⟩, .regular ⟨.polynomial 64,[43],⟨areaIndex (2,3,4),false,(264911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[507, 10, 24, 60, 12, 536, 527],⟨areaIndex (2,7,9),true,(96027/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[508, 533, 28, 15, 559, 502],⟨areaIndex (1,5,8),false,(338753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[507, 526, 59, 15, 556, 500],⟨areaIndex (2,5,8),false,(22437/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[507, 2, 542, 36, 552, 48, 9],⟨areaIndex (3,5,7),true,(23299/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[508, 3, 543, 37, 550, 48, 9],⟨areaIndex (4,5,7),true,(59093/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[509, 4, 544, 38, 54, 12, 514],⟨areaIndex (5,7,8),true,(25153/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[4, 0, 34, 25, 541, 526, 524],⟨areaIndex (3,4,7),true,(127527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[465, 3, 530, 16, 567, 55, 565],⟨areaIndex (0,1,7),true,(7781/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[466, 4, 531, 17, 466],⟨areaIndex (2,3,7),false,(58101/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[467, 5, 532, 18, 506, 526, 503],⟨areaIndex (4,7,9),false,(628277/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(628277/1000000)⟩, ⟨areaIndex (2,3,7),false,(58101/100000)⟩, ⟨areaIndex (0,1,7),true,(7781/50000)⟩,
   ⟨areaIndex (3,4,7),true,(127527/1000000)⟩, ⟨areaIndex (5,7,8),true,(25153/200000)⟩, ⟨areaIndex (4,5,7),true,(59093/250000)⟩,
   ⟨areaIndex (3,5,7),true,(23299/100000)⟩, ⟨areaIndex (2,5,8),false,(22437/40000)⟩, ⟨areaIndex (1,5,8),false,(338753/500000)⟩,
   ⟨areaIndex (2,7,9),true,(96027/500000)⟩, ⟨areaIndex (2,3,4),false,(264911/1000000)⟩, ⟨areaIndex (3,4,5),false,(274447/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[1, 525, 28, 42, 57, 560, 33],⟨areaIndex (0,4,8),true,(54263/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[509, 6, 534, 19, 509],⟨areaIndex (2,4,7),false,(275653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[510, 33, 19, 536, 542, 57],⟨areaIndex (2,3,8),true,(7523/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[511, 34, 20, 537, 13, 14],⟨areaIndex (3,4,8),false,(171377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[2, 31, 32, 538, 541, 531, 49],⟨areaIndex (3,8,9),true,(6537/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[509, 524, 35, 36, 38, 558, 554],⟨areaIndex (0,7,8),true,(20781/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[6, 524, 36, 33, 562, 559, 50],⟨areaIndex (0,5,8),true,(47633/500000)⟩⟩, .regular ⟨.polynomial 36,[1, 532],⟨areaIndex (0,1,3),true,(140751/200000)⟩⟩,
   .regular ⟨.polynomial 37,[2, 35],⟨areaIndex (0,2,4),true,(713349/1000000)⟩⟩, .regular ⟨.polynomial 38,[534, 13],⟨areaIndex (1,3,5),true,(145123/200000)⟩⟩,
   .regular ⟨.polynomial 39,[535, 14],⟨areaIndex (2,3,5),true,(145123/200000)⟩⟩, .regular ⟨.polynomial 40,[38, 15],⟨areaIndex (2,4,5),true,(735209/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(735209/1000000)⟩, ⟨areaIndex (2,3,5),true,(145123/200000)⟩, ⟨areaIndex (1,3,5),true,(145123/200000)⟩,
   ⟨areaIndex (0,2,4),true,(713349/1000000)⟩, ⟨areaIndex (0,1,3),true,(140751/200000)⟩, ⟨areaIndex (0,5,8),true,(47633/500000)⟩,
   ⟨areaIndex (0,7,8),true,(20781/200000)⟩, ⟨areaIndex (3,8,9),true,(6537/50000)⟩, ⟨areaIndex (3,4,8),false,(171377/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(7523/62500)⟩, ⟨areaIndex (2,4,7),false,(275653/500000)⟩, ⟨areaIndex (0,4,8),true,(54263/250000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 41,[529, 14, 32],⟨areaIndex (0,3,7),false,(54109/125000)⟩⟩, .regular ⟨.polynomial 42,[50, 49, 8],⟨areaIndex (0,3,9),true,(405037/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[11, 42, 539],⟨areaIndex (2,3,7),true,(317567/1000000)⟩⟩, .regular ⟨.polynomial 46,[548, 43, 19],⟨areaIndex (2,5,8),true,(80741/250000)⟩⟩,
   .regular ⟨.polynomial 47,[549, 25, 42],⟨areaIndex (2,5,9),true,(51991/125000)⟩⟩, .regular ⟨.polynomial 48,[52, 12, 536],⟨areaIndex (3,5,9),true,(82839/200000)⟩⟩,
   .regular ⟨.polynomial 49,[543, 13, 536],⟨areaIndex (3,7,9),true,(15837/50000)⟩⟩, .regular ⟨.polynomial 67,[578, 568, 5, 572, 6],⟨areaIndex (0,5,9),true,(107/1000)⟩⟩,
   .regular ⟨.polynomial 7,[11, 553, 584, 38, 528],⟨areaIndex (0,2,7),true,(26747/250000)⟩⟩, .regular ⟨.polynomial 51,[561, 5, 10, 555, 529],⟨areaIndex (2,3,8),true,(120383/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[562, 5, 559, 10, 490],⟨areaIndex (2,4,9),true,(130103/1000000)⟩⟩, .regular ⟨.polynomial 68,[565, 50, 564, 548, 19],⟨areaIndex (1,7,8),true,(106141/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(106141/1000000)⟩, ⟨areaIndex (2,4,9),true,(130103/1000000)⟩, ⟨areaIndex (2,3,8),true,(120383/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(26747/250000)⟩, ⟨areaIndex (0,5,9),true,(107/1000)⟩, ⟨areaIndex (3,7,9),true,(15837/50000)⟩,
   ⟨areaIndex (3,5,9),true,(82839/200000)⟩, ⟨areaIndex (2,5,9),true,(51991/125000)⟩, ⟨areaIndex (2,5,8),true,(80741/250000)⟩,
   ⟨areaIndex (2,3,7),true,(317567/1000000)⟩, ⟨areaIndex (0,3,9),true,(405037/1000000)⟩, ⟨areaIndex (0,3,7),false,(54109/125000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 55,[58, 558, 549, 15, 18, 564, 22],⟨areaIndex (0,3,8),true,(21713/125000)⟩⟩, .regular ⟨.polynomial 13,[18, 2, 544, 16, 5, 559, 533],⟨areaIndex (0,8,9),true,(50351/500000)⟩⟩,
   .regular ⟨.polynomial 14,[32, 560, 30, 566, 551, 14, 24],⟨areaIndex (3,5,8),true,(38109/200000)⟩⟩, .regular ⟨.polynomial 16,[8, 591, 576, 16, 13, 560, 533],⟨areaIndex (0,3,7),true,(183101/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[55, 592, 22, 16, 27, 561, 35],⟨areaIndex (0,4,7),true,(37837/200000)⟩⟩, .regular ⟨.polynomial 57,[49, 12, 10, 41, 42, 562, 497],⟨areaIndex (1,7,9),true,(98607/500000)⟩⟩,
   .regular ⟨.polynomial 20,[18, 555, 14, 33, 564, 36, 31],⟨areaIndex (4,5,8),true,(225863/1000000)⟩⟩, .regular ⟨.polynomial 58,[13, 565, 14, 559, 568, 0, 499],⟨areaIndex (4,8,9),true,(27069/250000)⟩⟩,
   .regular ⟨.polynomial 71,[602, 38, 46, 585, 24, 565, 548],⟨areaIndex (1,5,7),true,(1111/10000)⟩⟩, .regular ⟨.polynomial 59,[18, 552, 558, 16, 11, 59, 538],⟨areaIndex (2,7,8),true,(52147/500000)⟩⟩,
   .regular ⟨.polynomial 60,[574, 38, 564, 0, 22, 559, 502],⟨areaIndex (4,7,8),true,(3207/31250)⟩⟩, .regular ⟨.polynomial 23,[25, 584, 594, 5, 603, 16, 552],⟨areaIndex (5,7,9),true,(8183/62500)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(8183/62500)⟩, ⟨areaIndex (4,7,8),true,(3207/31250)⟩, ⟨areaIndex (2,7,8),true,(52147/500000)⟩,
   ⟨areaIndex (1,5,7),true,(1111/10000)⟩, ⟨areaIndex (4,8,9),true,(27069/250000)⟩, ⟨areaIndex (4,5,8),true,(225863/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(98607/500000)⟩, ⟨areaIndex (0,4,7),true,(37837/200000)⟩, ⟨areaIndex (0,3,7),true,(183101/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(38109/200000)⟩, ⟨areaIndex (0,8,9),true,(50351/500000)⟩, ⟨areaIndex (0,3,8),true,(21713/125000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 72,[38, 30, 12],⟨areaIndex (0,1,8),true,(182833/500000)⟩⟩, .regular ⟨.polynomial 24,[16, 31, 3],⟨areaIndex (0,2,8),true,(315187/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[17, 587, 47],⟨areaIndex (0,2,9),true,(196021/500000)⟩⟩, .regular ⟨.polynomial 62,[581, 15, 564],⟨areaIndex (1,3,7),true,(292141/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 6, 565],⟨areaIndex (2,3,7),true,(317677/1000000)⟩⟩, .regular ⟨.polynomial 28,[575, 7, 6],⟨areaIndex (2,4,7),true,(149959/500000)⟩⟩,
   .regular ⟨.polynomial 29,[575, 8, 46],⟨areaIndex (2,5,8),true,(323059/1000000)⟩⟩, .regular ⟨.polynomial 30,[16, 38, 562],⟨areaIndex (3,5,9),true,(82857/200000)⟩⟩,
   .regular ⟨.polynomial 31,[13, 12, 563],⟨areaIndex (4,5,9),true,(427139/1000000)⟩⟩, .regular ⟨.polynomial 35,[34],⟨areaIndex (3,4,5),false,(54877/200000)⟩⟩,
   .regular ⟨.polynomial 64,[34],⟨areaIndex (2,3,4),false,(264791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[564, 7, 19, 49, 8, 593, 584],⟨areaIndex (2,7,9),true,(192221/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(192221/1000000)⟩, ⟨areaIndex (2,3,4),false,(264791/1000000)⟩, ⟨areaIndex (3,4,5),false,(54877/200000)⟩,
   ⟨areaIndex (4,5,9),true,(427139/1000000)⟩, ⟨areaIndex (3,5,9),true,(82857/200000)⟩, ⟨areaIndex (2,5,8),true,(323059/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(149959/500000)⟩, ⟨areaIndex (2,3,7),true,(317677/1000000)⟩, ⟨areaIndex (1,3,7),true,(292141/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(196021/500000)⟩, ⟨areaIndex (0,2,8),true,(315187/1000000)⟩, ⟨areaIndex (0,1,8),true,(182833/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[565, 590, 23, 11, 616, 559],⟨areaIndex (1,5,8),false,(677423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[564, 583, 48, 11, 613, 557],⟨areaIndex (2,5,8),false,(280403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[564, 2, 599, 29, 609, 39, 6],⟨areaIndex (3,5,7),true,(29129/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[565, 3, 600, 30, 607, 39, 6],⟨areaIndex (4,5,7),true,(236439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[566, 4, 601, 31, 45, 9, 571],⟨areaIndex (5,7,8),true,(62899/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,3,4, false⟩,[4, 0, 29, 20, 598, 583, 581],⟨areaIndex (3,4,7),true,(6377/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[522, 3, 587, 13, 624, 46, 622],⟨areaIndex (0,1,7),true,(19453/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[523, 4, 588, 14, 523],⟨areaIndex (2,3,7),false,(72621/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,9, false⟩,[524, 5, 589, 15, 563, 583, 560],⟨areaIndex (4,7,9),false,(31413/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,4, true⟩,[1, 582, 23, 35, 48, 617, 28],⟨areaIndex (0,4,8),true,(54279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[566, 6, 591, 16, 49, 622],⟨areaIndex (0,2,7),true,(107001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[567, 7, 592, 17, 567],⟨areaIndex (2,4,7),false,(551239/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(551239/1000000)⟩, ⟨areaIndex (0,2,7),true,(107001/1000000)⟩, ⟨areaIndex (0,4,8),true,(54279/250000)⟩,
   ⟨areaIndex (4,7,9),false,(31413/50000)⟩, ⟨areaIndex (2,3,7),false,(72621/125000)⟩, ⟨areaIndex (0,1,7),true,(19453/125000)⟩,
   ⟨areaIndex (3,4,7),true,(6377/50000)⟩, ⟨areaIndex (5,7,8),true,(62899/500000)⟩, ⟨areaIndex (4,5,7),true,(236439/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(29129/125000)⟩, ⟨areaIndex (2,5,8),false,(280403/500000)⟩, ⟨areaIndex (1,5,8),false,(677423/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[568, 29, 17, 594, 575, 616],⟨areaIndex (0,4,8),false,(454799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[569, 30, 18, 595, 601, 50],⟨areaIndex (2,3,8),true,(30099/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[570, 31, 19, 596, 15, 16],⟨areaIndex (3,4,8),false,(21409/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[3, 28, 29, 597, 600, 590, 44],⟨areaIndex (3,8,9),true,(130747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[568, 583, 32, 33, 35, 617, 613],⟨areaIndex (0,7,8),true,(25981/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[8, 583, 33, 30, 621, 618, 45],⟨areaIndex (0,5,8),true,(47643/500000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 591],⟨areaIndex (0,1,3),true,(351887/500000)⟩⟩, .regular ⟨.polynomial 73,[2, 592],⟨areaIndex (0,2,3),true,(351887/500000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 33],⟨areaIndex (0,2,4),true,(356699/500000)⟩⟩, .regular ⟨.polynomial 39,[594, 16],⟨areaIndex (2,3,5),true,(45353/62500)⟩⟩,
   .regular ⟨.polynomial 40,[35, 17],⟨areaIndex (2,4,5),true,(91909/125000)⟩⟩, .regular ⟨.polynomial 41,[588, 16, 31],⟨areaIndex (0,3,7),false,(216357/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(216357/500000)⟩, ⟨areaIndex (2,4,5),true,(91909/125000)⟩, ⟨areaIndex (2,3,5),true,(45353/62500)⟩,
   ⟨areaIndex (0,2,4),true,(356699/500000)⟩, ⟨areaIndex (0,2,3),true,(351887/500000)⟩, ⟨areaIndex (0,1,3),true,(351887/500000)⟩,
   ⟨areaIndex (0,5,8),true,(47643/500000)⟩, ⟨areaIndex (0,7,8),true,(25981/250000)⟩, ⟨areaIndex (3,8,9),true,(130747/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(21409/125000)⟩, ⟨areaIndex (2,3,8),true,(30099/250000)⟩, ⟨areaIndex (0,4,8),false,(454799/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 65,[17, 7, 48],⟨areaIndex (0,1,8),true,(365689/1000000)⟩⟩, .regular ⟨.polynomial 66,[14, 8, 39],⟨areaIndex (0,2,8),true,(315219/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[49, 48, 10],⟨areaIndex (0,3,9),true,(405153/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 41, 600],⟨areaIndex (2,3,7),true,(31769/100000)⟩⟩,
   .regular ⟨.polynomial 46,[609, 42, 23],⟨areaIndex (2,5,8),true,(80773/250000)⟩⟩, .regular ⟨.polynomial 47,[610, 29, 41],⟨areaIndex (2,5,9),true,(416149/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[51, 14, 597],⟨areaIndex (3,5,9),true,(103573/250000)⟩⟩, .regular ⟨.polynomial 49,[604, 15, 597],⟨areaIndex (3,7,9),true,(316747/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[639, 629, 5, 633, 8],⟨areaIndex (0,5,9),true,(13383/125000)⟩⟩, .regular ⟨.polynomial 7,[12, 614, 645, 39, 589],⟨areaIndex (0,2,7),true,(53503/500000)⟩⟩,
   .regular ⟨.polynomial 51,[622, 5, 12, 616, 590],⟨areaIndex (2,3,8),true,(30101/250000)⟩⟩, .regular ⟨.polynomial 52,[623, 5, 620, 12, 551],⟨areaIndex (2,4,9),true,(65069/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(65069/500000)⟩, ⟨areaIndex (2,3,8),true,(30101/250000)⟩, ⟨areaIndex (0,2,7),true,(53503/500000)⟩,
   ⟨areaIndex (0,5,9),true,(13383/125000)⟩, ⟨areaIndex (3,7,9),true,(316747/1000000)⟩, ⟨areaIndex (3,5,9),true,(103573/250000)⟩,
   ⟨areaIndex (2,5,9),true,(416149/1000000)⟩, ⟨areaIndex (2,5,8),true,(80773/250000)⟩, ⟨areaIndex (2,3,7),true,(31769/100000)⟩,
   ⟨areaIndex (0,3,9),true,(405153/1000000)⟩, ⟨areaIndex (0,2,8),true,(315219/1000000)⟩, ⟨areaIndex (0,1,8),true,(365689/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 9,[11, 618, 10, 625, 23],⟨areaIndex (1,2,8),true,(34809/250000)⟩⟩, .regular ⟨.polynomial 68,[627, 50, 626, 610, 22],⟨areaIndex (1,7,8),true,(106223/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[58, 620, 611, 17, 21, 626, 26],⟨areaIndex (0,3,8),true,(10859/62500)⟩⟩, .regular ⟨.polynomial 13,[21, 3, 606, 18, 6, 621, 595],⟨areaIndex (0,8,9),true,(100721/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[8, 652, 637, 18, 13, 621, 594],⟨areaIndex (0,3,7),true,(183121/1000000)⟩⟩, .regular ⟨.polynomial 69,[54, 653, 24, 18, 31, 622, 39],⟨areaIndex (0,4,7),true,(189277/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[19, 615, 13, 36, 624, 39, 34],⟨areaIndex (4,5,8),true,(56483/250000)⟩⟩, .regular ⟨.polynomial 58,[12, 625, 13, 619, 628, 0, 559],⟨areaIndex (4,8,9),true,(27079/250000)⟩⟩,
   .regular ⟨.polynomial 59,[16, 611, 617, 14, 9, 56, 597],⟨areaIndex (2,7,8),true,(20869/200000)⟩⟩, .regular ⟨.polynomial 60,[633, 40, 623, 0, 22, 618, 561],⟨areaIndex (4,7,8),true,(1283/12500)⟩⟩,
   .regular ⟨.polynomial 72,[39, 29, 8],⟨areaIndex (0,1,8),true,(365771/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 644, 47],⟨areaIndex (0,2,9),true,(392227/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(392227/1000000)⟩, ⟨areaIndex (0,1,8),true,(365771/1000000)⟩, ⟨areaIndex (4,7,8),true,(1283/12500)⟩,
   ⟨areaIndex (2,7,8),true,(20869/200000)⟩, ⟨areaIndex (4,8,9),true,(27079/250000)⟩, ⟨areaIndex (4,5,8),true,(56483/250000)⟩,
   ⟨areaIndex (0,4,7),true,(189277/1000000)⟩, ⟨areaIndex (0,3,7),true,(183121/1000000)⟩, ⟨areaIndex (0,8,9),true,(100721/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(10859/62500)⟩, ⟨areaIndex (1,7,8),true,(106223/1000000)⟩, ⟨areaIndex (1,2,8),true,(34809/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 74,[9, 8, 32],⟨areaIndex (0,3,9),true,(101303/250000)⟩⟩, .regular ⟨.polynomial 26,[12, 638, 631],⟨areaIndex (1,2,4),true,(81309/250000)⟩⟩,
   .regular ⟨.polynomial 62,[640, 12, 623],⟨areaIndex (1,3,7),true,(292223/1000000)⟩⟩, .regular ⟨.polynomial 28,[633, 6, 5],⟨areaIndex (2,4,7),true,(59997/200000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 8, 619],⟨areaIndex (4,5,9),true,(26703/62500)⟩⟩, .regular ⟨.polynomial 64,[30],⟨areaIndex (2,3,4),false,(33091/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[619, 3, 13, 47, 6, 648, 639],⟨areaIndex (2,7,9),true,(19231/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[617, 0, 652, 21, 659, 32, 2],⟨areaIndex (4,5,7),true,(118237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[612, 0, 637, 4, 35, 668],⟨areaIndex (0,2,7),true,(107013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[609, 624, 13, 14, 15, 658, 654],⟨areaIndex (0,7,8),true,(20787/200000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(20787/200000)⟩, ⟨areaIndex (0,2,7),true,(107013/1000000)⟩, ⟨areaIndex (4,5,7),true,(118237/500000)⟩,
   ⟨areaIndex (2,7,9),true,(19231/100000)⟩, ⟨areaIndex (2,3,4),false,(33091/125000)⟩, ⟨areaIndex (4,5,9),true,(26703/62500)⟩,
   ⟨areaIndex (2,4,7),true,(59997/200000)⟩, ⟨areaIndex (1,3,7),true,(292223/1000000)⟩, ⟨areaIndex (1,2,4),true,(81309/250000)⟩,
   ⟨areaIndex (0,3,9),true,(101303/250000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(351887/500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(365771/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(351887/500000)⟩, ⟨areaIndex (0,2,7),true,(107013/1000000)⟩, ⟨areaIndex (0,2,9),true,(392227/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(10859/62500)⟩, ⟨areaIndex (0,3,9),true,(101303/250000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(20787/200000)⟩, ⟨areaIndex (1,2,4),true,(81309/250000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(33091/125000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(59997/200000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(316747/1000000)⟩]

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
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppppmpmmStage0
