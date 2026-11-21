module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpppm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpppmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((219859/500000),(7689/10000)), ((165987/1000000),(201211/500000)), ((611261/1000000),(880279/1000000)), ((324937/500000),(907/1000)), ((611261/1000000),(880279/1000000)), ((335409/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((60109/250000),(591133/1000000)), ((119243/500000),(18389/31250)), ((144433/250000),(393643/500000)), ((84143/250000),(564219/1000000)), ((384627/500000),(1)), ((32549/250000),(470769/1000000))]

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
   Bracket.fact (1,3,8) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(402540096769/500000000000)⟩, ⟨areaIndex (3,5,9),false,(399131689/500000000)⟩, ⟨areaIndex (2,8,9),false,(117559171821/500000000000)⟩,
   ⟨areaIndex (2,5,9),false,(676501729709/1000000000000)⟩, ⟨areaIndex (2,5,8),false,(520910070159/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(880279/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(943152727/1000000000)⟩, ⟨areaIndex (1,5,9),false,(912154534003/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(97005013287/125000000000)⟩,
   ⟨areaIndex (1,4,5),false,(880279/1000000)⟩, ⟨areaIndex (1,2,8),false,(100754279487/250000000000)⟩, ⟨areaIndex (1,2,4),false,(178573/250000)⟩,
   ⟨areaIndex (1,2,3),false,(161965711/250000000)⟩, ⟨areaIndex (0,2,9),false,(586664146809/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(480230692659/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(880279/1000000)⟩, ⟨areaIndex (0,2,3),false,(8904665299/10000000000)⟩, ⟨areaIndex (0,1,9),false,(719414129703/1000000000000)⟩,
   ⟨areaIndex (0,1,8),false,(571369820253/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(7698462473/10000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(255338786563/1000000000000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(119721/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(20699677301/31250000000)⟩,
   ⟨areaIndex (1,3,4),true,(164161701/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(70046480151/500000000000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(42819444929/200000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(1095334701/10000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(118650290993/250000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (402540096769/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (399131689/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (117559171821/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (676501729709/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (520910070159/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (880279/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (943152727/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (912154534003/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (97005013287/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (880279/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (100754279487/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (178573/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (161965711/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (586664146809/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (480230692659/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (880279/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8904665299/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (719414129703/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (571369820253/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (7698462473/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,8) true true
      [((1),[4, 11]), ((1),[5, 10]), ((-1),[4, 5]), ((-1),[10])] (255338786563/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (119721/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (20699677301/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (164161701/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (70046480151/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (42819444929/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1095334701/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (118650290993/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (4,5,9) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,4,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,0,2,4,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 2 1 3 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 0 2 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 0 5 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 0 5 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 3 2 4 5 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 4 0 1 3 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 4 0 5 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 1 3 5 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 5 0 4 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 0 2 3 4

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 8 9 1 2 3 5

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,2,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,2,7,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (2,3,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (3,5,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (4,5,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,1,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,9) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,2,3) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,2,4) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,3,9) 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,5,8) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (2,3,7) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,5,8) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,5,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (3,5,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (3,7,9) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨2,1,4,5,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨2,3,4,5,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 0 8 1 2 5 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 5 0 1 7 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 2 5 0 3 7 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 5 1 3 4 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 5 1 3 7 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 4 8 2 3 5 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 7 8 2 3 4 5

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 7 9 0 1 3 5

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (1,2,3,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (1,2,4,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,5,7,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,4,5,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (0,2,8) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 1 3 0 2 7 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,1,3,7)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (2,5,7,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (4,7,8,9)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 2 5 0 4 7 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 7 9 0 2 4 5

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .fan (1,5,9) 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 2 4 1 5 8 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 2 5 1 3 7 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (2,3,5,8)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .fan (0,2,3) 7

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (0,2,4) 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (2,3,5) 8

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 0 8 2 3 5 7

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 2 5 0 3 7 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (0,2,3,8)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (1,2,4,5)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (1,3,5) 7

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨8,0,1,2,4⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .six 3 8 1 2 4 5

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .six 5 7 1 2 3 8

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .fan (2,3,5) 7

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause101 : Clause := [(relation101.index facts false).getD []]

def relation102 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨7,3,4,5,8⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .six 3 7 2 4 5 8

def clause106 : Clause := [(relation106.index facts false).getD []]

def relation107 : Relation := .six 3 8 0 2 5 7

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .affine (0,2,3,7)

def clause108 : Clause := [(relation108.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 62, 37],⟨areaIndex (0,4,7),false,(508279/1000000)⟩⟩, .regular ⟨.polynomial 1,[57, 52, 25],⟨areaIndex (0,4,9),true,(400097/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 39, 37],⟨areaIndex (4,5,7),false,(508279/1000000)⟩⟩, .regular ⟨.polynomial 3,[8, 39, 37],⟨areaIndex (4,5,8),false,(508279/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[30, 28, 26],⟨areaIndex (4,5,9),true,(220669/500000)⟩⟩, .regular ⟨.polynomial 5,[74, 62, 72, 68, 24],⟨areaIndex (0,2,5),true,(2971/31250)⟩⟩,
   .regular ⟨.polynomial 6,[70, 42, 67, 47, 21],⟨areaIndex (2,3,8),true,(3477/31250)⟩⟩, .regular ⟨.polynomial 7,[70, 46, 67, 48, 23],⟨areaIndex (2,4,9),true,(109991/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[71, 43, 2, 45, 13],⟨areaIndex (0,2,7),true,(25863/250000)⟩⟩, .regular ⟨.polynomial 9,[66, 32, 64, 4, 6],⟨areaIndex (0,5,9),true,(12221/125000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 35, 62, 47, 9],⟨areaIndex (2,7,9),true,(53917/500000)⟩⟩, .regular ⟨.polynomial 11,[59, 72, 41, 80, 56, 74, 27],⟨areaIndex (1,4,8),true,(33407/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(33407/250000)⟩, ⟨areaIndex (2,7,9),true,(53917/500000)⟩, ⟨areaIndex (0,5,9),true,(12221/125000)⟩,
   ⟨areaIndex (0,2,7),true,(25863/250000)⟩, ⟨areaIndex (2,4,9),true,(109991/1000000)⟩, ⟨areaIndex (2,3,8),true,(3477/31250)⟩,
   ⟨areaIndex (0,2,5),true,(2971/31250)⟩, ⟨areaIndex (4,5,9),true,(220669/500000)⟩, ⟨areaIndex (4,5,8),false,(508279/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(508279/1000000)⟩, ⟨areaIndex (0,4,9),true,(400097/1000000)⟩, ⟨areaIndex (0,4,7),false,(508279/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[75, 57, 48, 80, 73, 60, 24],⟨areaIndex (0,4,8),true,(238447/1000000)⟩⟩, .regular ⟨.polynomial 13,[68, 58, 66, 60, 67, 59, 33],⟨areaIndex (5,7,8),true,(95697/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[69, 58, 66, 61, 4, 60, 34],⟨areaIndex (5,7,9),true,(3663/31250)⟩⟩, .regular ⟨.polynomial 15,[53, 60, 49, 63, 51, 62, 27],⟨areaIndex (4,5,8),true,(265403/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[54, 61, 50, 64, 52, 63, 12],⟨areaIndex (1,2,3),true,(338289/1000000)⟩⟩, .regular ⟨.polynomial 16,[85, 53, 62, 80, 82, 58, 28],⟨areaIndex (0,3,8),true,(198913/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[72, 10, 40, 81, 8, 54, 23],⟨areaIndex (0,8,9),true,(95269/1000000)⟩⟩, .regular ⟨.polynomial 18,[66, 55, 62, 60, 64, 57, 30],⟨areaIndex (3,5,8),true,(111681/500000)⟩⟩,
   .regular ⟨.polynomial 19,[45, 14, 72, 58, 18, 55, 23],⟨areaIndex (0,4,7),true,(11851/62500)⟩⟩, .regular ⟨.polynomial 20,[62, 74, 80, 54, 84, 49, 37],⟨areaIndex (4,7,8),true,(12053/125000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 44, 69, 54, 72, 49, 28],⟨areaIndex (1,8,9),true,(56243/500000)⟩⟩, .regular ⟨.polynomial 22,[14, 76, 56],⟨areaIndex (0,2,8),true,(72363/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(72363/250000)⟩, ⟨areaIndex (1,8,9),true,(56243/500000)⟩, ⟨areaIndex (4,7,8),true,(12053/125000)⟩,
   ⟨areaIndex (0,4,7),true,(11851/62500)⟩, ⟨areaIndex (3,5,8),true,(111681/500000)⟩, ⟨areaIndex (0,8,9),true,(95269/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(198913/1000000)⟩, ⟨areaIndex (1,2,3),true,(338289/1000000)⟩, ⟨areaIndex (4,5,8),true,(265403/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(3663/31250)⟩, ⟨areaIndex (5,7,8),true,(95697/1000000)⟩, ⟨areaIndex (0,4,8),true,(238447/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[15, 76, 13],⟨areaIndex (0,2,9),true,(152143/500000)⟩⟩, .regular ⟨.polynomial 24,[18, 58, 53],⟨areaIndex (2,3,7),true,(18579/62500)⟩⟩,
   .regular ⟨.polynomial 25,[62, 59, 4],⟨areaIndex (2,4,7),true,(35303/125000)⟩⟩, .regular ⟨.polynomial 26,[62, 60, 13],⟨areaIndex (2,5,8),true,(281697/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[32, 30, 50],⟨areaIndex (2,5,9),false,(663029/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 56, 51],⟨areaIndex (3,5,9),true,(204681/500000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 54, 52],⟨areaIndex (4,5,9),true,(451403/1000000)⟩⟩, .regular ⟨.polynomial 30,[14],⟨areaIndex (1,2,5),true,(338289/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[63],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[51, 75, 86, 99, 8, 82, 65],⟨areaIndex (2,7,9),true,(12739/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, false⟩,[49, 70, 21, 10, 98, 75],⟨areaIndex (2,3,8),true,(56343/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[48, 1, 87, 26, 93, 75, 5],⟨areaIndex (3,5,7),true,(244059/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(244059/1000000)⟩, ⟨areaIndex (2,3,8),true,(56343/500000)⟩, ⟨areaIndex (2,7,9),true,(12739/100000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(338289/1000000)⟩, ⟨areaIndex (4,5,9),true,(451403/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(204681/500000)⟩, ⟨areaIndex (2,5,9),false,(663029/1000000)⟩, ⟨areaIndex (2,5,8),true,(281697/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(35303/125000)⟩, ⟨areaIndex (2,3,7),true,(18579/62500)⟩, ⟨areaIndex (0,2,9),true,(152143/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[49, 2, 88, 27, 93, 74, 5],⟨areaIndex (4,5,7),true,(251473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[50, 3, 89, 28, 91, 9, 59],⟨areaIndex (5,7,8),true,(3841/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,5, true⟩,[46, 62, 15, 26, 105, 95, 28],⟨areaIndex (0,5,8),true,(93821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[6, 3, 74, 13, 108, 107, 106],⟨areaIndex (0,1,7),true,(132127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[7, 4, 75, 14, 8, 87],⟨areaIndex (1,5,7),true,(79473/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[46, 4, 76, 14, 57, 100, 99],⟨areaIndex (0,3,7),false,(469289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[47, 5, 77, 15, 47],⟨areaIndex (4,5,7),false,(100971/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[48, 27, 15, 79, 82, 72, 13],⟨areaIndex (3,8,9),true,(126423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[45, 66, 0, 24, 27, 12, 93],⟨areaIndex (1,2,8),true,(160423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[45, 67, 69, 29, 24, 100, 97],⟨areaIndex (0,7,8),true,(651/6250)⟩⟩,
   .regular ⟨.polynomial 32,[0, 24],⟨areaIndex (0,2,4),true,(353717/500000)⟩⟩, .regular ⟨.polynomial 33,[75, 9],⟨areaIndex (2,3,5),true,(361381/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(361381/500000)⟩, ⟨areaIndex (0,2,4),true,(353717/500000)⟩, ⟨areaIndex (0,7,8),true,(651/6250)⟩,
   ⟨areaIndex (1,2,8),true,(160423/1000000)⟩, ⟨areaIndex (3,8,9),true,(126423/1000000)⟩, ⟨areaIndex (4,5,7),false,(100971/200000)⟩,
   ⟨areaIndex (0,3,7),false,(469289/1000000)⟩, ⟨areaIndex (1,5,7),true,(79473/500000)⟩, ⟨areaIndex (0,1,7),true,(132127/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(93821/1000000)⟩, ⟨areaIndex (5,7,8),true,(3841/31250)⟩, ⟨areaIndex (4,5,7),true,(251473/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[26, 10],⟨areaIndex (2,4,5),true,(363093/500000)⟩⟩, .regular ⟨.polynomial 35,[9, 3, 91],⟨areaIndex (0,1,8),true,(329287/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[32, 31, 6],⟨areaIndex (0,3,9),true,(84121/200000)⟩⟩, .regular ⟨.polynomial 37,[6, 96, 16],⟨areaIndex (1,2,3),true,(366109/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 40, 88],⟨areaIndex (1,2,4),true,(387051/1000000)⟩⟩, .regular ⟨.polynomial 39,[98, 30, 9],⟨areaIndex (1,3,9),true,(331909/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 96, 16],⟨areaIndex (1,5,8),true,(187429/500000)⟩⟩, .regular ⟨.polynomial 41,[20, 88, 83],⟨areaIndex (2,3,7),true,(149343/500000)⟩⟩,
   .regular ⟨.polynomial 42,[91, 89, 18],⟨areaIndex (2,5,8),true,(19307/62500)⟩⟩, .regular ⟨.polynomial 43,[92, 23, 42],⟨areaIndex (2,5,9),true,(168803/500000)⟩⟩,
   .regular ⟨.polynomial 44,[38, 14, 80],⟨areaIndex (3,5,9),true,(88557/200000)⟩⟩, .regular ⟨.polynomial 45,[87, 15, 80],⟨areaIndex (3,7,9),true,(312423/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(312423/1000000)⟩, ⟨areaIndex (3,5,9),true,(88557/200000)⟩, ⟨areaIndex (2,5,9),true,(168803/500000)⟩,
   ⟨areaIndex (2,5,8),true,(19307/62500)⟩, ⟨areaIndex (2,3,7),true,(149343/500000)⟩, ⟨areaIndex (1,5,8),true,(187429/500000)⟩,
   ⟨areaIndex (1,3,9),true,(331909/1000000)⟩, ⟨areaIndex (1,2,4),true,(387051/1000000)⟩, ⟨areaIndex (1,2,3),true,(366109/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(84121/200000)⟩, ⟨areaIndex (0,1,8),true,(329287/1000000)⟩, ⟨areaIndex (2,4,5),true,(363093/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 5,[129, 117, 127, 13, 79],⟨areaIndex (0,2,5),true,(19339/200000)⟩⟩, .regular ⟨.polynomial 8,[14, 96, 0, 34, 66],⟨areaIndex (0,2,7),true,(52881/500000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 97, 30, 35, 67],⟨areaIndex (1,2,7),true,(74713/500000)⟩⟩, .regular ⟨.polynomial 47,[10, 6, 31, 99, 68],⟨areaIndex (1,2,8),true,(34313/200000)⟩⟩,
   .regular ⟨.polynomial 48,[105, 7, 16, 100, 69],⟨areaIndex (2,3,8),true,(118371/1000000)⟩⟩, .regular ⟨.polynomial 49,[106, 7, 104, 16, 32],⟨areaIndex (2,4,9),true,(59511/500000)⟩⟩,
   .regular ⟨.polynomial 50,[133, 17, 123, 34, 75],⟨areaIndex (0,2,5),true,(112459/1000000)⟩⟩, .regular ⟨.polynomial 9,[124, 52, 122, 36, 24],⟨areaIndex (0,5,9),true,(52373/500000)⟩⟩,
   .regular ⟨.polynomial 51,[6, 8, 120, 12, 26],⟨areaIndex (2,7,9),true,(81/625)⟩⟩, .regular ⟨.polynomial 52,[37, 23, 104, 19, 6, 30, 83],⟨areaIndex (1,5,7),true,(83167/500000)⟩⟩,
   .regular ⟨.polynomial 15,[21, 115, 13, 118, 106, 117, 82],⟨areaIndex (4,5,8),true,(277603/1000000)⟩⟩, .regular ⟨.polynomial 16,[139, 107, 116, 24, 21, 112, 82],⟨areaIndex (0,3,8),true,(20909/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(20909/100000)⟩, ⟨areaIndex (4,5,8),true,(277603/1000000)⟩, ⟨areaIndex (1,5,7),true,(83167/500000)⟩,
   ⟨areaIndex (2,7,9),true,(81/625)⟩, ⟨areaIndex (0,5,9),true,(52373/500000)⟩, ⟨areaIndex (0,2,5),true,(112459/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(59511/500000)⟩, ⟨areaIndex (2,3,8),true,(118371/1000000)⟩, ⟨areaIndex (1,2,8),true,(34313/200000)⟩,
   ⟨areaIndex (1,2,7),true,(74713/500000)⟩, ⟨areaIndex (0,2,7),true,(52881/500000)⟩, ⟨areaIndex (0,2,5),true,(19339/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[33, 6, 94, 25, 4, 108, 77],⟨areaIndex (0,8,9),true,(9849/100000)⟩⟩, .regular ⟨.polynomial 18,[120, 109, 18, 114, 118, 24, 84],⟨areaIndex (3,5,8),true,(12181/50000)⟩⟩,
   .regular ⟨.polynomial 53,[116, 7, 28, 42, 24, 109, 78],⟨areaIndex (0,1,7),true,(14651/100000)⟩⟩, .regular ⟨.polynomial 54,[15, 8, 127, 27, 24, 110, 46],⟨areaIndex (0,3,7),true,(106683/500000)⟩⟩,
   .regular ⟨.polynomial 55,[124, 19, 106, 44, 121, 27, 43],⟨areaIndex (1,4,8),true,(82529/500000)⟩⟩, .regular ⟨.polynomial 56,[123, 19, 17, 45, 23, 112, 44],⟨areaIndex (1,7,9),true,(7407/40000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 114, 20, 108, 117, 7, 45],⟨areaIndex (4,8,9),true,(54241/500000)⟩⟩, .regular ⟨.polynomial 58,[120, 41, 110, 112, 30, 107, 46],⟨areaIndex (4,7,8),true,(100219/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[127, 132, 138, 2, 147, 20, 100],⟨areaIndex (5,7,9),true,(26169/200000)⟩⟩, .regular ⟨.polynomial 21,[29, 103, 128, 113, 49, 37, 48],⟨areaIndex (1,8,9),true,(15261/100000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 134, 13],⟨areaIndex (0,2,9),true,(164181/500000)⟩⟩, .regular ⟨.polynomial 60,[19, 128, 18],⟨areaIndex (1,2,3),true,(47867/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(47867/125000)⟩, ⟨areaIndex (0,2,9),true,(164181/500000)⟩, ⟨areaIndex (1,8,9),true,(15261/100000)⟩,
   ⟨areaIndex (5,7,9),true,(26169/200000)⟩, ⟨areaIndex (4,7,8),true,(100219/1000000)⟩, ⟨areaIndex (4,8,9),true,(54241/500000)⟩,
   ⟨areaIndex (1,7,9),true,(7407/40000)⟩, ⟨areaIndex (1,4,8),true,(82529/500000)⟩, ⟨areaIndex (0,3,7),true,(106683/500000)⟩,
   ⟨areaIndex (0,1,7),true,(14651/100000)⟩, ⟨areaIndex (3,5,8),true,(12181/50000)⟩, ⟨areaIndex (0,8,9),true,(9849/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 61,[20, 7, 120],⟨areaIndex (1,2,4),true,(429623/1000000)⟩⟩, .regular ⟨.polynomial 62,[15, 127, 47],⟨areaIndex (1,5,8),true,(191123/500000)⟩⟩,
   .regular ⟨.polynomial 24,[21, 119, 114],⟨areaIndex (2,3,7),true,(304371/1000000)⟩⟩, .regular ⟨.polynomial 63,[92, 123, 16],⟨areaIndex (2,5,8),false,(127419/250000)⟩⟩,
   .regular ⟨.polynomial 25,[124, 121, 8],⟨areaIndex (2,4,7),true,(286219/1000000)⟩⟩, .regular ⟨.polynomial 27,[1, 91, 111],⟨areaIndex (2,5,9),false,(130359/200000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 11, 112],⟨areaIndex (4,5,9),true,(95817/200000)⟩⟩, .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(47867/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,9, false⟩,[110, 134, 46, 17, 9, 141, 124],⟨areaIndex (2,7,9),true,(131309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[110, 15, 145, 18, 54, 7, 115],⟨areaIndex (5,7,8),true,(65301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[108, 127, 48, 32, 152, 46, 20],⟨areaIndex (3,5,7),true,(262763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[109, 128, 49, 33, 152, 46, 24],⟨areaIndex (4,5,7),true,(27099/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(27099/100000)⟩, ⟨areaIndex (3,5,7),true,(262763/1000000)⟩, ⟨areaIndex (5,7,8),true,(65301/500000)⟩,
   ⟨areaIndex (2,7,9),true,(131309/1000000)⟩, ⟨areaIndex (1,2,5),true,(47867/125000)⟩, ⟨areaIndex (4,5,9),true,(95817/200000)⟩,
   ⟨areaIndex (2,5,9),false,(130359/200000)⟩, ⟨areaIndex (2,4,7),true,(286219/1000000)⟩, ⟨areaIndex (2,5,8),false,(127419/250000)⟩,
   ⟨areaIndex (2,3,7),true,(304371/1000000)⟩, ⟨areaIndex (1,5,8),true,(191123/500000)⟩, ⟨areaIndex (1,2,4),true,(429623/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,0,5, true⟩,[107, 132, 19, 32, 163, 29, 153],⟨areaIndex (0,5,8),true,(12187/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[64, 2, 132, 10, 5, 144],⟨areaIndex (1,5,7),true,(178857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[103, 2, 133, 9, 51, 31],⟨areaIndex (0,2,7),true,(13913/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[104, 3, 134, 10, 115, 158, 157],⟨areaIndex (0,3,7),false,(465049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[105, 4, 135, 11, 105],⟨areaIndex (2,4,7),false,(516289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[106, 5, 136, 12, 106],⟨areaIndex (4,5,7),false,(25053/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[107, 31, 45, 138, 17, 10],⟨areaIndex (1,2,8),true,(95611/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[2, 23, 136, 139, 142, 132, 43],⟨areaIndex (3,8,9),true,(5301/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[105, 126, 0, 30, 28, 159, 156],⟨areaIndex (0,7,8),true,(53511/500000)⟩⟩, .regular ⟨.polynomial 32,[0, 25],⟨areaIndex (0,2,4),true,(714091/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[134, 12],⟨areaIndex (2,3,5),true,(182613/250000)⟩⟩, .regular ⟨.polynomial 34,[27, 13],⟨areaIndex (2,4,5),true,(737671/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(737671/1000000)⟩, ⟨areaIndex (2,3,5),true,(182613/250000)⟩, ⟨areaIndex (0,2,4),true,(714091/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(53511/500000)⟩, ⟨areaIndex (3,8,9),true,(5301/40000)⟩, ⟨areaIndex (1,2,8),true,(95611/500000)⟩,
   ⟨areaIndex (4,5,7),false,(25053/50000)⟩, ⟨areaIndex (2,4,7),false,(516289/1000000)⟩, ⟨areaIndex (0,3,7),false,(465049/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(13913/125000)⟩, ⟨areaIndex (1,5,7),true,(178857/1000000)⟩, ⟨areaIndex (0,5,8),true,(12187/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[33, 3, 150],⟨areaIndex (0,1,8),true,(86633/250000)⟩⟩, .regular ⟨.polynomial 64,[10, 4, 142],⟨areaIndex (0,2,8),true,(155663/500000)⟩⟩,
   .regular ⟨.polynomial 36,[38, 37, 6],⟨areaIndex (0,3,9),true,(88021/200000)⟩⟩, .regular ⟨.polynomial 37,[8, 156, 46],⟨areaIndex (1,2,3),true,(402593/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 35, 148],⟨areaIndex (1,2,4),true,(1404/3125)⟩⟩, .regular ⟨.polynomial 39,[158, 31, 9],⟨areaIndex (1,3,9),true,(75627/200000)⟩⟩,
   .regular ⟨.polynomial 40,[16, 156, 20],⟨areaIndex (1,5,8),true,(402459/1000000)⟩⟩, .regular ⟨.polynomial 42,[150, 148, 21],⟨areaIndex (2,5,8),true,(158301/500000)⟩⟩,
   .regular ⟨.polynomial 43,[151, 23, 35],⟨areaIndex (2,5,9),true,(177577/500000)⟩⟩, .regular ⟨.polynomial 44,[43, 13, 139],⟨areaIndex (3,5,9),true,(93829/200000)⟩⟩,
   .regular ⟨.polynomial 45,[146, 14, 139],⟨areaIndex (3,7,9),true,(12741/40000)⟩⟩, .regular ⟨.polynomial 8,[13, 154, 52, 30, 124],⟨areaIndex (0,2,7),true,(14001/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(14001/125000)⟩, ⟨areaIndex (3,7,9),true,(12741/40000)⟩, ⟨areaIndex (3,5,9),true,(93829/200000)⟩,
   ⟨areaIndex (2,5,9),true,(177577/500000)⟩, ⟨areaIndex (2,5,8),true,(158301/500000)⟩, ⟨areaIndex (1,5,8),true,(402459/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(75627/200000)⟩, ⟨areaIndex (1,2,4),true,(1404/3125)⟩, ⟨areaIndex (1,2,3),true,(402593/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(88021/200000)⟩, ⟨areaIndex (0,2,8),true,(155663/500000)⟩, ⟨areaIndex (0,1,8),true,(86633/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 46,[7, 155, 28, 31, 125],⟨areaIndex (1,2,7),true,(6879/40000)⟩⟩, .regular ⟨.polynomial 47,[8, 5, 29, 157, 126],⟨areaIndex (1,2,8),true,(40409/200000)⟩⟩,
   .regular ⟨.polynomial 48,[163, 6, 15, 158, 127],⟨areaIndex (2,3,8),true,(120229/1000000)⟩⟩, .regular ⟨.polynomial 49,[164, 6, 162, 15, 90],⟨areaIndex (2,4,9),true,(30629/250000)⟩⟩,
   .regular ⟨.polynomial 50,[191, 16, 181, 32, 133],⟨areaIndex (0,2,5),true,(11839/100000)⟩⟩, .regular ⟨.polynomial 9,[182, 44, 180, 34, 23],⟨areaIndex (0,5,9),true,(56603/500000)⟩⟩,
   .regular ⟨.polynomial 51,[6, 7, 178, 39, 26],⟨areaIndex (2,7,9),true,(27517/200000)⟩⟩, .regular ⟨.polynomial 52,[35, 22, 162, 18, 6, 30, 141],⟨areaIndex (1,5,7),true,(187361/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[8, 173, 23, 16, 18, 174, 148],⟨areaIndex (2,7,8),true,(10001/100000)⟩⟩, .regular ⟨.polynomial 15,[21, 174, 13, 177, 165, 176, 141],⟨areaIndex (4,5,8),true,(703/2500)⟩⟩,
   .regular ⟨.polynomial 16,[198, 166, 175, 24, 21, 171, 141],⟨areaIndex (0,3,8),true,(212847/1000000)⟩⟩, .regular ⟨.polynomial 17,[34, 7, 153, 25, 5, 167, 136],⟨areaIndex (0,8,9),true,(100971/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(100971/1000000)⟩, ⟨areaIndex (0,3,8),true,(212847/1000000)⟩, ⟨areaIndex (4,5,8),true,(703/2500)⟩,
   ⟨areaIndex (2,7,8),true,(10001/100000)⟩, ⟨areaIndex (1,5,7),true,(187361/1000000)⟩, ⟨areaIndex (2,7,9),true,(27517/200000)⟩,
   ⟨areaIndex (0,5,9),true,(56603/500000)⟩, ⟨areaIndex (0,2,5),true,(11839/100000)⟩, ⟨areaIndex (2,4,9),true,(30629/250000)⟩,
   ⟨areaIndex (2,3,8),true,(120229/1000000)⟩, ⟨areaIndex (1,2,8),true,(40409/200000)⟩, ⟨areaIndex (1,2,7),true,(6879/40000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 18,[179, 168, 17, 173, 177, 24, 143],⟨areaIndex (3,5,8),true,(249741/1000000)⟩⟩, .regular ⟨.polynomial 53,[175, 8, 28, 41, 24, 168, 45],⟨areaIndex (0,1,7),true,(82621/500000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 9, 186, 27, 23, 169, 44],⟨areaIndex (0,3,7),true,(112437/500000)⟩⟩, .regular ⟨.polynomial 55,[183, 19, 165, 43, 180, 27, 102],⟨areaIndex (1,4,8),true,(34441/200000)⟩⟩,
   .regular ⟨.polynomial 56,[182, 19, 17, 44, 22, 171, 103],⟨areaIndex (1,7,9),true,(209669/1000000)⟩⟩, .regular ⟨.polynomial 57,[19, 173, 20, 167, 176, 7, 104],⟨areaIndex (4,8,9),true,(113353/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[179, 44, 169, 9, 30, 166, 105],⟨areaIndex (4,7,8),true,(103131/1000000)⟩⟩, .regular ⟨.polynomial 59,[186, 191, 197, 2, 206, 20, 159],⟨areaIndex (5,7,9),true,(16787/125000)⟩⟩,
   .regular ⟨.polynomial 21,[28, 162, 187, 172, 48, 36, 107],⟨areaIndex (1,8,9),true,(165151/1000000)⟩⟩, .regular ⟨.polynomial 66,[7, 6, 187],⟨areaIndex (0,1,3),true,(120779/250000)⟩⟩,
   .regular ⟨.polynomial 60,[20, 187, 19],⟨areaIndex (1,2,3),true,(207637/500000)⟩⟩, .regular ⟨.polynomial 61,[21, 7, 179],⟨areaIndex (1,2,4),true,(1869/4000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(1869/4000)⟩, ⟨areaIndex (1,2,3),true,(207637/500000)⟩, ⟨areaIndex (0,1,3),true,(120779/250000)⟩,
   ⟨areaIndex (1,8,9),true,(165151/1000000)⟩, ⟨areaIndex (5,7,9),true,(16787/125000)⟩, ⟨areaIndex (4,7,8),true,(103131/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(113353/1000000)⟩, ⟨areaIndex (1,7,9),true,(209669/1000000)⟩, ⟨areaIndex (1,4,8),true,(34441/200000)⟩,
   ⟨areaIndex (0,3,7),true,(112437/500000)⟩, ⟨areaIndex (0,1,7),true,(82621/500000)⟩, ⟨areaIndex (3,5,8),true,(249741/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 62,[16, 186, 50],⟨areaIndex (1,5,8),true,(410963/1000000)⟩⟩, .regular ⟨.polynomial 24,[22, 16, 173],⟨areaIndex (2,3,7),true,(313239/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[151, 182, 16],⟨areaIndex (2,5,8),false,(506079/1000000)⟩⟩, .regular ⟨.polynomial 25,[183, 18, 8],⟨areaIndex (2,4,7),true,(296141/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[183, 19, 54],⟨areaIndex (2,5,8),true,(80903/250000)⟩⟩, .regular ⟨.polynomial 67,[184, 22, 9],⟨areaIndex (2,5,9),true,(364881/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[3, 152, 172],⟨areaIndex (2,5,9),false,(324099/500000)⟩⟩, .regular ⟨.polynomial 29,[21, 13, 173],⟨areaIndex (4,5,9),true,(487553/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[13, 14, 173],⟨areaIndex (4,7,9),true,(77371/250000)⟩⟩, .regular ⟨.polynomial 30,[10],⟨areaIndex (1,2,5),true,(207637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[171, 17, 206, 20, 57, 9, 176],⟨areaIndex (5,7,8),true,(135413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[169, 26, 50, 35, 213, 48, 22],⟨areaIndex (3,5,7),true,(271617/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(271617/1000000)⟩, ⟨areaIndex (5,7,8),true,(135413/1000000)⟩, ⟨areaIndex (1,2,5),true,(207637/500000)⟩,
   ⟨areaIndex (4,7,9),true,(77371/250000)⟩, ⟨areaIndex (4,5,9),true,(487553/1000000)⟩, ⟨areaIndex (2,5,9),false,(324099/500000)⟩,
   ⟨areaIndex (2,5,9),true,(364881/1000000)⟩, ⟨areaIndex (2,5,8),true,(80903/250000)⟩, ⟨areaIndex (2,4,7),true,(296141/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(506079/1000000)⟩, ⟨areaIndex (2,3,7),true,(313239/1000000)⟩, ⟨areaIndex (1,5,8),true,(410963/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[170, 27, 51, 36, 213, 48, 26],⟨areaIndex (4,5,7),true,(280563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,5, true⟩,[168, 193, 21, 35, 224, 32, 214],⟨areaIndex (0,5,8),true,(99121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[169, 194, 22, 36, 4, 163],⟨areaIndex (2,5,8),false,(249689/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[126, 3, 194, 13, 5, 206],⟨areaIndex (1,5,7),true,(192279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[165, 3, 195, 12, 54, 35],⟨areaIndex (0,2,7),true,(11527/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[166, 4, 196, 13, 177, 220, 219],⟨areaIndex (0,3,7),false,(113491/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[167, 5, 197, 14, 167],⟨areaIndex (2,4,7),false,(126679/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[168, 6, 198, 15, 168],⟨areaIndex (4,5,7),false,(245569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[169, 34, 15, 200, 20, 10],⟨areaIndex (1,2,8),true,(43129/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[170, 35, 16, 201, 206, 58],⟨areaIndex (2,3,8),true,(121183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[171, 36, 17, 202, 133, 197],⟨areaIndex (3,5,8),false,(443553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[4, 28, 38, 203, 206, 196, 48],⟨areaIndex (3,8,9),true,(134391/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(134391/1000000)⟩, ⟨areaIndex (3,5,8),false,(443553/1000000)⟩, ⟨areaIndex (2,3,8),true,(121183/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(43129/200000)⟩, ⟨areaIndex (4,5,7),false,(245569/500000)⟩, ⟨areaIndex (2,4,7),false,(126679/250000)⟩,
   ⟨areaIndex (0,3,7),false,(113491/250000)⟩, ⟨areaIndex (0,2,7),true,(11527/100000)⟩, ⟨areaIndex (1,5,7),true,(192279/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(249689/500000)⟩, ⟨areaIndex (0,5,8),true,(99121/1000000)⟩, ⟨areaIndex (4,5,7),true,(280563/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,7, false⟩,[169, 190, 0, 35, 33, 223, 220],⟨areaIndex (0,7,8),true,(108363/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 30],⟨areaIndex (0,2,4),true,(89793/125000)⟩⟩,
   .regular ⟨.polynomial 33,[198, 15],⟨areaIndex (2,3,5),true,(735263/1000000)⟩⟩, .regular ⟨.polynomial 34,[32, 16],⟨areaIndex (2,4,5),true,(372697/500000)⟩⟩,
   .regular ⟨.polynomial 35,[38, 3, 214],⟨areaIndex (0,1,8),true,(73321/200000)⟩⟩, .regular ⟨.polynomial 64,[12, 4, 44],⟨areaIndex (0,2,8),true,(323643/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[43, 42, 6],⟨areaIndex (0,3,9),true,(448209/1000000)⟩⟩, .regular ⟨.polynomial 37,[10, 220, 9],⟨areaIndex (1,2,3),true,(107457/250000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 40, 212],⟨areaIndex (1,2,4),true,(9617/20000)⟩⟩, .regular ⟨.polynomial 39,[222, 36, 9],⟨areaIndex (1,3,9),true,(196271/500000)⟩⟩,
   .regular ⟨.polynomial 40,[18, 220, 23],⟨areaIndex (1,5,8),true,(105173/250000)⟩⟩, .regular ⟨.polynomial 41,[13, 50, 207],⟨areaIndex (2,3,7),true,(314193/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(314193/1000000)⟩, ⟨areaIndex (1,5,8),true,(105173/250000)⟩, ⟨areaIndex (1,3,9),true,(196271/500000)⟩,
   ⟨areaIndex (1,2,4),true,(9617/20000)⟩, ⟨areaIndex (1,2,3),true,(107457/250000)⟩, ⟨areaIndex (0,3,9),true,(448209/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(323643/1000000)⟩, ⟨areaIndex (0,1,8),true,(73321/200000)⟩, ⟨areaIndex (2,4,5),true,(372697/500000)⟩,
   ⟨areaIndex (2,3,5),true,(735263/1000000)⟩, ⟨areaIndex (0,2,4),true,(89793/125000)⟩, ⟨areaIndex (0,7,8),true,(108363/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 42,[215, 51, 25],⟨areaIndex (2,5,8),true,(328423/1000000)⟩⟩, .regular ⟨.polynomial 44,[48, 13, 203],⟨areaIndex (3,5,9),true,(119283/250000)⟩⟩,
   .regular ⟨.polynomial 45,[210, 14, 203],⟨areaIndex (3,7,9),true,(320391/1000000)⟩⟩, .regular ⟨.polynomial 8,[13, 218, 58, 35, 188],⟨areaIndex (0,2,7),true,(2893/25000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 219, 30, 36, 189],⟨areaIndex (1,2,7),true,(95253/500000)⟩⟩, .regular ⟨.polynomial 47,[8, 4, 31, 221, 190],⟨areaIndex (1,2,8),true,(223273/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[227, 5, 15, 222, 191],⟨areaIndex (2,3,8),true,(24469/200000)⟩⟩, .regular ⟨.polynomial 49,[228, 37, 226, 15, 154],⟨areaIndex (2,4,9),true,(7787/62500)⟩⟩,
   .regular ⟨.polynomial 50,[255, 16, 245, 34, 197],⟨areaIndex (0,2,5),true,(61311/500000)⟩⟩, .regular ⟨.polynomial 9,[246, 49, 244, 37, 25],⟨areaIndex (0,5,9),true,(471/4000)⟩⟩,
   .regular ⟨.polynomial 51,[6, 7, 242, 10, 28],⟨areaIndex (2,7,9),true,(146037/1000000)⟩⟩, .regular ⟨.polynomial 69,[4, 36, 10, 219, 24],⟨areaIndex (2,7,8),true,(106211/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(106211/1000000)⟩, ⟨areaIndex (2,7,9),true,(146037/1000000)⟩, ⟨areaIndex (0,5,9),true,(471/4000)⟩,
   ⟨areaIndex (0,2,5),true,(61311/500000)⟩, ⟨areaIndex (2,4,9),true,(7787/62500)⟩, ⟨areaIndex (2,3,8),true,(24469/200000)⟩,
   ⟨areaIndex (1,2,8),true,(223273/1000000)⟩, ⟨areaIndex (1,2,7),true,(95253/500000)⟩, ⟨areaIndex (0,2,7),true,(2893/25000)⟩,
   ⟨areaIndex (3,7,9),true,(320391/1000000)⟩, ⟨areaIndex (3,5,9),true,(119283/250000)⟩, ⟨areaIndex (2,5,8),true,(328423/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 52,[38, 23, 227, 19, 7, 34, 206],⟨areaIndex (1,5,7),true,(102011/500000)⟩⟩, .regular ⟨.polynomial 12,[23, 238, 229, 51, 19, 241, 205],⟨areaIndex (0,4,8),true,(63619/250000)⟩⟩,
   .regular ⟨.polynomial 15,[22, 239, 13, 242, 230, 241, 206],⟨areaIndex (4,5,8),true,(35663/125000)⟩⟩, .regular ⟨.polynomial 16,[53, 231, 240, 25, 22, 236, 206],⟨areaIndex (0,3,8),true,(108937/500000)⟩⟩,
   .regular ⟨.polynomial 17,[38, 8, 218, 26, 6, 232, 201],⟨areaIndex (0,8,9),true,(102361/1000000)⟩⟩, .regular ⟨.polynomial 18,[244, 233, 18, 238, 242, 25, 208],⟨areaIndex (3,5,8),true,(253803/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[240, 9, 29, 44, 25, 233, 39],⟨areaIndex (0,1,7),true,(90611/500000)⟩⟩, .regular ⟨.polynomial 54,[16, 10, 251, 28, 24, 234, 48],⟨areaIndex (0,3,7),true,(230407/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[61, 11, 31, 28, 6, 235, 41],⟨areaIndex (0,4,7),true,(117231/500000)⟩⟩, .regular ⟨.polynomial 55,[249, 20, 231, 47, 246, 29, 168],⟨areaIndex (1,4,8),true,(44613/250000)⟩⟩,
   .regular ⟨.polynomial 56,[248, 52, 19, 48, 24, 237, 169],⟨areaIndex (1,7,9),true,(44871/200000)⟩⟩, .regular ⟨.polynomial 57,[21, 239, 53, 233, 242, 8, 170],⟨areaIndex (4,8,9),true,(11559/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(11559/100000)⟩, ⟨areaIndex (1,7,9),true,(44871/200000)⟩, ⟨areaIndex (1,4,8),true,(44613/250000)⟩,
   ⟨areaIndex (0,4,7),true,(117231/500000)⟩, ⟨areaIndex (0,3,7),true,(230407/1000000)⟩, ⟨areaIndex (0,1,7),true,(90611/500000)⟩,
   ⟨areaIndex (3,5,8),true,(253803/1000000)⟩, ⟨areaIndex (0,8,9),true,(102361/1000000)⟩, ⟨areaIndex (0,3,8),true,(108937/500000)⟩,
   ⟨areaIndex (4,5,8),true,(35663/125000)⟩, ⟨areaIndex (0,4,8),true,(63619/250000)⟩, ⟨areaIndex (1,5,7),true,(102011/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 58,[245, 49, 235, 12, 32, 232, 171],⟨areaIndex (4,7,8),true,(52597/500000)⟩⟩, .regular ⟨.polynomial 71,[33, 257, 262, 14, 16, 52, 220],⟨areaIndex (5,7,9),true,(137289/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[30, 228, 253, 238, 52, 38, 173],⟨areaIndex (1,8,9),true,(86761/500000)⟩⟩, .regular ⟨.polynomial 66,[8, 7, 253],⟨areaIndex (0,1,3),true,(504629/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[22, 253, 21],⟨areaIndex (1,2,3),true,(219309/500000)⟩⟩, .regular ⟨.polynomial 61,[23, 7, 245],⟨areaIndex (1,2,4),true,(19789/40000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 252, 55],⟨areaIndex (1,5,8),true,(86487/200000)⟩⟩, .regular ⟨.polynomial 25,[247, 19, 6],⟨areaIndex (2,4,7),true,(60881/200000)⟩⟩,
   .regular ⟨.polynomial 26,[247, 20, 57],⟨areaIndex (2,5,8),true,(10457/31250)⟩⟩, .regular ⟨.polynomial 67,[248, 22, 7],⟨areaIndex (2,5,9),true,(188163/500000)⟩⟩,
   .regular ⟨.polynomial 27,[55, 216, 236],⟨areaIndex (2,5,9),false,(641497/1000000)⟩⟩, .regular ⟨.polynomial 29,[20, 11, 237],⟨areaIndex (4,5,9),true,(246947/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(246947/500000)⟩, ⟨areaIndex (2,5,9),false,(641497/1000000)⟩, ⟨areaIndex (2,5,9),true,(188163/500000)⟩,
   ⟨areaIndex (2,5,8),true,(10457/31250)⟩, ⟨areaIndex (2,4,7),true,(60881/200000)⟩, ⟨areaIndex (1,5,8),true,(86487/200000)⟩,
   ⟨areaIndex (1,2,4),true,(19789/40000)⟩, ⟨areaIndex (1,2,3),true,(219309/500000)⟩, ⟨areaIndex (0,1,3),true,(504629/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(86761/500000)⟩, ⟨areaIndex (5,7,9),true,(137289/1000000)⟩, ⟨areaIndex (4,7,8),true,(52597/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 68,[11, 12, 237],⟨areaIndex (4,7,9),true,(39223/125000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (1,2,5),true,(219309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[235, 15, 270, 19, 60, 7, 240],⟨areaIndex (5,7,8),true,(34697/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[233, 27, 50, 35, 276, 47, 24],⟨areaIndex (4,5,7),true,(5731/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,5, true⟩,[231, 256, 18, 34, 287, 31, 277],⟨areaIndex (0,5,8),true,(251/2500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[232, 257, 19, 35, 3, 226],⟨areaIndex (2,5,8),false,(1527/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[227, 2, 257, 10, 52, 33],⟨areaIndex (0,2,7),true,(23659/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[228, 3, 258, 11, 239, 282, 281],⟨areaIndex (0,3,7),false,(444731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[229, 4, 259, 12, 229],⟨areaIndex (2,4,7),false,(500729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[230, 5, 260, 13, 230],⟨areaIndex (4,5,7),false,(241437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[231, 31, 13, 262, 16, 8],⟨areaIndex (1,2,8),true,(234401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[232, 32, 14, 263, 268, 56],⟨areaIndex (2,3,8),true,(123189/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(123189/1000000)⟩, ⟨areaIndex (1,2,8),true,(234401/1000000)⟩, ⟨areaIndex (4,5,7),false,(241437/500000)⟩,
   ⟨areaIndex (2,4,7),false,(500729/1000000)⟩, ⟨areaIndex (0,3,7),false,(444731/1000000)⟩, ⟨areaIndex (0,2,7),true,(23659/200000)⟩,
   ⟨areaIndex (2,5,8),false,(1527/3125)⟩, ⟨areaIndex (0,5,8),true,(251/2500)⟩, ⟨areaIndex (4,5,7),true,(5731/20000)⟩,
   ⟨areaIndex (5,7,8),true,(34697/250000)⟩, ⟨areaIndex (1,2,5),true,(219309/500000)⟩, ⟨areaIndex (4,7,9),true,(39223/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[233, 33, 15, 264, 195, 259],⟨areaIndex (3,5,8),false,(431043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[4, 24, 37, 265, 268, 258, 46],⟨areaIndex (3,8,9),true,(135233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,5, true⟩,[8, 11, 38, 265, 12, 19],⟨areaIndex (1,5,7),true,(206883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[231, 253, 27, 36, 30, 286, 283],⟨areaIndex (0,7,8),true,(109341/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 27],⟨areaIndex (0,2,4),true,(144277/200000)⟩⟩, .regular ⟨.polynomial 33,[261, 14],⟨areaIndex (2,3,5),true,(369319/500000)⟩⟩,
   .regular ⟨.polynomial 34,[29, 15],⟨areaIndex (2,4,5),true,(46927/62500)⟩⟩, .regular ⟨.polynomial 35,[36, 3, 277],⟨areaIndex (0,1,8),true,(383563/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[13, 4, 44],⟨areaIndex (0,2,8),true,(333847/1000000)⟩⟩, .regular ⟨.polynomial 36,[41, 40, 7],⟨areaIndex (0,3,9),true,(113867/250000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 283, 10],⟨areaIndex (1,2,3),true,(45059/100000)⟩⟩, .regular ⟨.polynomial 38,[12, 37, 275],⟨areaIndex (1,2,4),true,(505853/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(505853/1000000)⟩, ⟨areaIndex (1,2,3),true,(45059/100000)⟩, ⟨areaIndex (0,3,9),true,(113867/250000)⟩,
   ⟨areaIndex (0,2,8),true,(333847/1000000)⟩, ⟨areaIndex (0,1,8),true,(383563/1000000)⟩, ⟨areaIndex (2,4,5),true,(46927/62500)⟩,
   ⟨areaIndex (2,3,5),true,(369319/500000)⟩, ⟨areaIndex (0,2,4),true,(144277/200000)⟩, ⟨areaIndex (0,7,8),true,(109341/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(206883/1000000)⟩, ⟨areaIndex (3,8,9),true,(135233/1000000)⟩, ⟨areaIndex (3,5,8),false,(431043/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 39,[285, 33, 10],⟨areaIndex (1,3,9),true,(80351/200000)⟩⟩, .regular ⟨.polynomial 40,[10, 283, 22],⟨areaIndex (1,5,8),true,(438671/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 50, 270],⟨areaIndex (2,3,7),true,(403/1250)⟩⟩, .regular ⟨.polynomial 42,[278, 51, 24],⟨areaIndex (2,5,8),true,(337999/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[46, 14, 266],⟨areaIndex (3,5,9),true,(120509/250000)⟩⟩, .regular ⟨.polynomial 45,[273, 15, 266],⟨areaIndex (3,7,9),true,(321233/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 281, 57, 34, 251],⟨areaIndex (0,2,7),true,(14827/125000)⟩⟩, .regular ⟨.polynomial 46,[7, 282, 29, 35, 252],⟨areaIndex (1,2,7),true,(102559/500000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 4, 30, 284, 253],⟨areaIndex (1,2,8),true,(24057/100000)⟩⟩, .regular ⟨.polynomial 48,[290, 5, 15, 285, 254],⟨areaIndex (2,3,8),true,(31001/250000)⟩⟩,
   .regular ⟨.polynomial 49,[291, 36, 289, 15, 217],⟨areaIndex (2,4,9),true,(6333/50000)⟩⟩, .regular ⟨.polynomial 50,[318, 16, 308, 33, 260],⟨areaIndex (0,2,5),true,(125663/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(125663/1000000)⟩, ⟨areaIndex (2,4,9),true,(6333/50000)⟩, ⟨areaIndex (2,3,8),true,(31001/250000)⟩,
   ⟨areaIndex (1,2,8),true,(24057/100000)⟩, ⟨areaIndex (1,2,7),true,(102559/500000)⟩, ⟨areaIndex (0,2,7),true,(14827/125000)⟩,
   ⟨areaIndex (3,7,9),true,(321233/1000000)⟩, ⟨areaIndex (3,5,9),true,(120509/250000)⟩, ⟨areaIndex (2,5,8),true,(337999/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(403/1250)⟩, ⟨areaIndex (1,5,8),true,(438671/1000000)⟩, ⟨areaIndex (1,3,9),true,(80351/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 9,[309, 46, 307, 36, 26],⟨areaIndex (0,5,9),true,(121563/1000000)⟩⟩, .regular ⟨.polynomial 51,[6, 7, 305, 10, 29],⟨areaIndex (2,7,9),true,(19137/125000)⟩⟩,
   .regular ⟨.polynomial 69,[4, 35, 10, 282, 25],⟨areaIndex (2,7,8),true,(28213/250000)⟩⟩, .regular ⟨.polynomial 52,[37, 23, 290, 19, 7, 34, 269],⟨areaIndex (1,5,7),true,(217029/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[23, 301, 292, 48, 19, 304, 268],⟨areaIndex (0,4,8),true,(130293/500000)⟩⟩, .regular ⟨.polynomial 15,[22, 302, 13, 305, 293, 304, 269],⟨areaIndex (4,5,8),true,(288511/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 294, 303, 25, 22, 299, 269],⟨areaIndex (0,3,8),true,(223913/1000000)⟩⟩, .regular ⟨.polynomial 17,[38, 8, 281, 26, 6, 295, 264],⟨areaIndex (0,8,9),true,(51751/500000)⟩⟩,
   .regular ⟨.polynomial 18,[307, 296, 18, 301, 305, 25, 271],⟨areaIndex (3,5,8),true,(64381/250000)⟩⟩, .regular ⟨.polynomial 53,[303, 9, 29, 43, 25, 296, 39],⟨areaIndex (0,1,7),true,(39013/200000)⟩⟩,
   .regular ⟨.polynomial 54,[16, 10, 314, 28, 24, 297, 47],⟨areaIndex (0,3,7),true,(5901/25000)⟩⟩, .regular ⟨.polynomial 70,[58, 11, 31, 28, 6, 298, 41],⟨areaIndex (0,4,7),true,(244659/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(244659/1000000)⟩, ⟨areaIndex (0,3,7),true,(5901/25000)⟩, ⟨areaIndex (0,1,7),true,(39013/200000)⟩,
   ⟨areaIndex (3,5,8),true,(64381/250000)⟩, ⟨areaIndex (0,8,9),true,(51751/500000)⟩, ⟨areaIndex (0,3,8),true,(223913/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(288511/1000000)⟩, ⟨areaIndex (0,4,8),true,(130293/500000)⟩, ⟨areaIndex (1,5,7),true,(217029/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(28213/250000)⟩, ⟨areaIndex (2,7,9),true,(19137/125000)⟩, ⟨areaIndex (0,5,9),true,(121563/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 55,[312, 20, 294, 46, 309, 29, 231],⟨areaIndex (1,4,8),true,(183137/1000000)⟩⟩, .regular ⟨.polynomial 56,[311, 51, 19, 47, 24, 300, 232],⟨areaIndex (1,7,9),true,(117563/500000)⟩⟩,
   .regular ⟨.polynomial 57,[21, 302, 52, 296, 305, 8, 233],⟨areaIndex (4,8,9),true,(23519/200000)⟩⟩, .regular ⟨.polynomial 58,[308, 48, 298, 12, 32, 295, 234],⟨areaIndex (4,7,8),true,(53439/500000)⟩⟩,
   .regular ⟨.polynomial 71,[33, 320, 325, 14, 16, 51, 283],⟨areaIndex (5,7,9),true,(35073/250000)⟩⟩, .regular ⟨.polynomial 21,[30, 291, 316, 301, 51, 39, 236],⟨areaIndex (1,8,9),true,(179517/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[8, 7, 316],⟨areaIndex (0,1,3),true,(104821/200000)⟩⟩, .regular ⟨.polynomial 60,[22, 316, 21],⟨areaIndex (1,2,3),true,(228787/500000)⟩⟩,
   .regular ⟨.polynomial 61,[23, 7, 308],⟨areaIndex (1,2,4),true,(516707/1000000)⟩⟩, .regular ⟨.polynomial 62,[17, 315, 54],⟨areaIndex (1,5,8),true,(448817/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[310, 19, 6],⟨areaIndex (2,4,7),true,(31273/100000)⟩⟩, .regular ⟨.polynomial 26,[310, 20, 56],⟨areaIndex (2,5,8),true,(1077/3125)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(1077/3125)⟩, ⟨areaIndex (2,4,7),true,(31273/100000)⟩, ⟨areaIndex (1,5,8),true,(448817/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(516707/1000000)⟩, ⟨areaIndex (1,2,3),true,(228787/500000)⟩, ⟨areaIndex (0,1,3),true,(104821/200000)⟩,
   ⟨areaIndex (1,8,9),true,(179517/1000000)⟩, ⟨areaIndex (5,7,9),true,(35073/250000)⟩, ⟨areaIndex (4,7,8),true,(53439/500000)⟩,
   ⟨areaIndex (4,8,9),true,(23519/200000)⟩, ⟨areaIndex (1,7,9),true,(117563/500000)⟩, ⟨areaIndex (1,4,8),true,(183137/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 67,[311, 22, 7],⟨areaIndex (2,5,9),true,(96597/250000)⟩⟩, .regular ⟨.polynomial 27,[55, 279, 299],⟨areaIndex (2,5,9),false,(630759/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 11, 300],⟨areaIndex (4,5,9),true,(249553/500000)⟩⟩, .regular ⟨.polynomial 68,[11, 12, 300],⟨areaIndex (4,7,9),true,(317473/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8],⟨areaIndex (1,2,5),true,(228787/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[298, 15, 333, 19, 60, 7, 303],⟨areaIndex (5,7,8),true,(28283/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[296, 27, 50, 35, 339, 47, 24],⟨areaIndex (4,5,7),true,(72767/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,5, true⟩,[294, 319, 18, 34, 350, 31, 340],⟨areaIndex (0,5,8),true,(50687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[295, 320, 19, 35, 3, 289],⟨areaIndex (2,5,8),false,(240199/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[290, 2, 320, 10, 52, 33],⟨areaIndex (0,2,7),true,(15107/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[291, 3, 321, 11, 302, 345, 344],⟨areaIndex (0,3,7),false,(43543/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[292, 4, 322, 12, 292],⟨areaIndex (2,4,7),false,(496211/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(496211/1000000)⟩, ⟨areaIndex (0,3,7),false,(43543/100000)⟩, ⟨areaIndex (0,2,7),true,(15107/125000)⟩,
   ⟨areaIndex (2,5,8),false,(240199/500000)⟩, ⟨areaIndex (0,5,8),true,(50687/500000)⟩, ⟨areaIndex (4,5,7),true,(72767/250000)⟩,
   ⟨areaIndex (5,7,8),true,(28283/200000)⟩, ⟨areaIndex (1,2,5),true,(228787/500000)⟩, ⟨areaIndex (4,7,9),true,(317473/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(249553/500000)⟩, ⟨areaIndex (2,5,9),false,(630759/1000000)⟩, ⟨areaIndex (2,5,9),true,(96597/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[293, 5, 323, 13, 293],⟨areaIndex (4,5,7),false,(474549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[294, 31, 13, 325, 16, 8],⟨areaIndex (1,2,8),true,(250639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, false⟩,[295, 32, 14, 326, 331, 56],⟨areaIndex (2,3,8),true,(31227/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[296, 33, 15, 327, 258, 322],⟨areaIndex (3,5,8),false,(83933/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[297, 34, 16, 328, 297],⟨areaIndex (4,5,8),false,(442639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[5, 25, 38, 329, 332, 322, 47],⟨areaIndex (3,8,9),true,(5431/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,5, true⟩,[9, 12, 39, 329, 13, 20],⟨areaIndex (1,5,7),true,(110791/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[295, 317, 28, 37, 31, 350, 347],⟨areaIndex (0,7,8),true,(110519/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 28],⟨areaIndex (0,2,4),true,(724247/1000000)⟩⟩, .regular ⟨.polynomial 33,[325, 15],⟨areaIndex (2,3,5),true,(148253/200000)⟩⟩,
   .regular ⟨.polynomial 34,[30, 16],⟨areaIndex (2,4,5),true,(755143/1000000)⟩⟩, .regular ⟨.polynomial 35,[37, 3, 341],⟨areaIndex (0,1,8),true,(49823/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(49823/125000)⟩, ⟨areaIndex (2,4,5),true,(755143/1000000)⟩, ⟨areaIndex (2,3,5),true,(148253/200000)⟩,
   ⟨areaIndex (0,2,4),true,(724247/1000000)⟩, ⟨areaIndex (0,7,8),true,(110519/1000000)⟩, ⟨areaIndex (1,5,7),true,(110791/500000)⟩,
   ⟨areaIndex (3,8,9),true,(5431/40000)⟩, ⟨areaIndex (4,5,8),false,(442639/1000000)⟩, ⟨areaIndex (3,5,8),false,(83933/200000)⟩,
   ⟨areaIndex (2,3,8),true,(31227/250000)⟩, ⟨areaIndex (1,2,8),true,(250639/1000000)⟩, ⟨areaIndex (4,5,7),false,(474549/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 64,[14, 4, 45],⟨areaIndex (0,2,8),true,(344227/1000000)⟩⟩, .regular ⟨.polynomial 36,[42, 41, 7],⟨areaIndex (0,3,9),true,(46319/100000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 37, 338],⟨areaIndex (1,2,4),true,(65847/125000)⟩⟩, .regular ⟨.polynomial 39,[348, 33, 9],⟨areaIndex (1,3,9),true,(102073/250000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 346, 22],⟨areaIndex (1,5,8),true,(455997/1000000)⟩⟩, .regular ⟨.polynomial 72,[10, 39, 36],⟨areaIndex (1,5,9),true,(597/1000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 51, 334],⟨areaIndex (2,3,7),true,(8269/25000)⟩⟩, .regular ⟨.polynomial 42,[342, 52, 25],⟨areaIndex (2,5,8),true,(347267/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[47, 14, 330],⟨areaIndex (3,5,9),true,(486299/1000000)⟩⟩, .regular ⟨.polynomial 45,[337, 15, 330],⟨areaIndex (3,7,9),true,(12871/40000)⟩⟩,
   .regular ⟨.polynomial 8,[13, 345, 58, 35, 315],⟨areaIndex (0,2,7),true,(60579/500000)⟩⟩, .regular ⟨.polynomial 46,[8, 346, 30, 36, 316],⟨areaIndex (1,2,7),true,(218211/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(218211/1000000)⟩, ⟨areaIndex (0,2,7),true,(60579/500000)⟩, ⟨areaIndex (3,7,9),true,(12871/40000)⟩,
   ⟨areaIndex (3,5,9),true,(486299/1000000)⟩, ⟨areaIndex (2,5,8),true,(347267/1000000)⟩, ⟨areaIndex (2,3,7),true,(8269/25000)⟩,
   ⟨areaIndex (1,5,9),true,(597/1000)⟩, ⟨areaIndex (1,5,8),true,(455997/1000000)⟩, ⟨areaIndex (1,3,9),true,(102073/250000)⟩,
   ⟨areaIndex (1,2,4),true,(65847/125000)⟩, ⟨areaIndex (0,3,9),true,(46319/100000)⟩, ⟨areaIndex (0,2,8),true,(344227/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 47,[9, 4, 31, 348, 317],⟨areaIndex (1,2,8),true,(256153/1000000)⟩⟩, .regular ⟨.polynomial 49,[354, 36, 352, 14, 280],⟨areaIndex (2,4,9),true,(128431/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[361, 344, 359, 345, 22],⟨areaIndex (1,3,4),true,(83699/500000)⟩⟩, .regular ⟨.polynomial 50,[382, 16, 372, 34, 324],⟨areaIndex (0,2,5),true,(128121/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[373, 47, 371, 37, 27],⟨areaIndex (0,5,9),true,(62653/500000)⟩⟩, .regular ⟨.polynomial 51,[6, 7, 369, 10, 30],⟨areaIndex (2,7,9),true,(160177/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[354, 57, 10, 348, 25],⟨areaIndex (2,3,8),true,(31767/250000)⟩⟩, .regular ⟨.polynomial 69,[0, 37, 11, 347, 27],⟨areaIndex (2,7,8),true,(59887/500000)⟩⟩,
   .regular ⟨.polynomial 52,[39, 24, 355, 20, 8, 36, 334],⟨areaIndex (1,5,7),true,(57139/250000)⟩⟩, .regular ⟨.polynomial 12,[24, 366, 357, 50, 20, 6, 333],⟨areaIndex (0,4,8),true,(134071/500000)⟩⟩,
   .regular ⟨.polynomial 15,[23, 367, 14, 7, 358, 369, 334],⟨areaIndex (4,5,8),true,(293213/1000000)⟩⟩, .regular ⟨.polynomial 16,[52, 359, 368, 26, 23, 364, 334],⟨areaIndex (0,3,8),true,(229339/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(229339/1000000)⟩, ⟨areaIndex (4,5,8),true,(293213/1000000)⟩, ⟨areaIndex (0,4,8),true,(134071/500000)⟩,
   ⟨areaIndex (1,5,7),true,(57139/250000)⟩, ⟨areaIndex (2,7,8),true,(59887/500000)⟩, ⟨areaIndex (2,3,8),true,(31767/250000)⟩,
   ⟨areaIndex (2,7,9),true,(160177/1000000)⟩, ⟨areaIndex (0,5,9),true,(62653/500000)⟩, ⟨areaIndex (0,2,5),true,(128121/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(83699/500000)⟩, ⟨areaIndex (2,4,9),true,(128431/1000000)⟩, ⟨areaIndex (1,2,8),true,(256153/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 17,[40, 10, 346, 27, 7, 360, 329],⟨areaIndex (0,8,9),true,(3267/31250)⟩⟩, .regular ⟨.polynomial 18,[372, 361, 20, 366, 370, 26, 336],⟨areaIndex (3,5,8),true,(260989/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[21, 12, 348, 23, 20, 362, 331],⟨areaIndex (1,8,9),true,(92627/500000)⟩⟩, .regular ⟨.polynomial 53,[369, 11, 31, 46, 27, 362, 42],⟨areaIndex (0,1,7),true,(3238/15625)⟩⟩,
   .regular ⟨.polynomial 54,[18, 12, 380, 30, 26, 363, 50],⟨areaIndex (0,3,7),true,(121473/500000)⟩⟩, .regular ⟨.polynomial 70,[61, 13, 33, 30, 7, 364, 44],⟨areaIndex (0,4,7),true,(254139/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[15, 22, 360, 49, 375, 31, 297],⟨areaIndex (1,4,8),true,(188439/1000000)⟩⟩, .regular ⟨.polynomial 56,[377, 54, 21, 50, 27, 366, 298],⟨areaIndex (1,7,9),true,(30477/125000)⟩⟩,
   .regular ⟨.polynomial 57,[23, 368, 55, 362, 371, 9, 299],⟨areaIndex (4,8,9),true,(59773/500000)⟩⟩, .regular ⟨.polynomial 58,[374, 51, 364, 13, 34, 361, 300],⟨areaIndex (4,7,8),true,(13547/125000)⟩⟩,
   .regular ⟨.polynomial 71,[35, 386, 391, 16, 18, 54, 349],⟨areaIndex (5,7,9),true,(35727/250000)⟩⟩, .regular ⟨.polynomial 66,[7, 6, 381],⟨areaIndex (0,1,3),true,(271589/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(271589/500000)⟩, ⟨areaIndex (5,7,9),true,(35727/250000)⟩, ⟨areaIndex (4,7,8),true,(13547/125000)⟩,
   ⟨areaIndex (4,8,9),true,(59773/500000)⟩, ⟨areaIndex (1,7,9),true,(30477/125000)⟩, ⟨areaIndex (1,4,8),true,(188439/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(254139/1000000)⟩, ⟨areaIndex (0,3,7),true,(121473/500000)⟩, ⟨areaIndex (0,1,7),true,(3238/15625)⟩,
   ⟨areaIndex (1,8,9),true,(92627/500000)⟩, ⟨areaIndex (3,5,8),true,(260989/1000000)⟩, ⟨areaIndex (0,8,9),true,(3267/31250)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 60,[23, 381, 17],⟨areaIndex (1,2,3),true,(476221/1000000)⟩⟩, .regular ⟨.polynomial 61,[24, 6, 373],⟨areaIndex (1,2,4),true,(67199/125000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 380, 56],⟨areaIndex (1,5,8),true,(462971/1000000)⟩⟩, .regular ⟨.polynomial 24,[20, 19, 367],⟨areaIndex (2,3,7),true,(169921/500000)⟩⟩,
   .regular ⟨.polynomial 25,[376, 20, 6],⟨areaIndex (2,4,7),true,(6423/20000)⟩⟩, .regular ⟨.polynomial 26,[376, 21, 59],⟨areaIndex (2,5,8),true,(354189/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[377, 24, 7],⟨areaIndex (2,5,9),true,(79217/200000)⟩⟩, .regular ⟨.polynomial 27,[58, 345, 365],⟨areaIndex (2,5,9),false,(622517/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[10, 11, 365],⟨areaIndex (4,7,9),true,(160461/500000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (1,2,5),true,(476221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[363, 14, 398, 18, 62, 7, 368],⟨areaIndex (5,7,8),true,(8979/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[361, 27, 51, 36, 404, 48, 24],⟨areaIndex (4,5,7),true,(59179/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(59179/200000)⟩, ⟨areaIndex (5,7,8),true,(8979/62500)⟩, ⟨areaIndex (1,2,5),true,(476221/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(160461/500000)⟩, ⟨areaIndex (2,5,9),false,(622517/1000000)⟩, ⟨areaIndex (2,5,9),true,(79217/200000)⟩,
   ⟨areaIndex (2,5,8),true,(354189/1000000)⟩, ⟨areaIndex (2,4,7),true,(6423/20000)⟩, ⟨areaIndex (2,3,7),true,(169921/500000)⟩,
   ⟨areaIndex (1,5,8),true,(462971/1000000)⟩, ⟨areaIndex (1,2,4),true,(67199/125000)⟩, ⟨areaIndex (1,2,3),true,(476221/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 8,0,5, true⟩,[359, 384, 17, 35, 415, 32, 405],⟨areaIndex (0,5,8),true,(20453/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[360, 385, 18, 36, 3, 354],⟨areaIndex (2,5,8),false,(117859/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[355, 2, 385, 9, 53, 34],⟨areaIndex (0,2,7),true,(123257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[356, 3, 386, 10, 367, 410, 409],⟨areaIndex (0,3,7),false,(426023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[357, 4, 387, 11, 357],⟨areaIndex (2,4,7),false,(61423/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[358, 30, 11, 389, 15, 7],⟨areaIndex (1,2,8),true,(266617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[359, 31, 12, 390, 359],⟨areaIndex (2,4,8),false,(232877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[360, 32, 13, 391, 322, 386],⟨areaIndex (3,5,8),false,(204409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[361, 33, 14, 392, 361],⟨areaIndex (4,5,8),false,(43309/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[4, 23, 37, 393, 396, 386, 47],⟨areaIndex (3,8,9),true,(68149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,5, true⟩,[8, 11, 38, 393, 12, 19],⟨areaIndex (1,5,7),true,(59113/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, true⟩,[9, 12, 39, 394, 364, 4],⟨areaIndex (2,4,7),false,(484313/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(484313/1000000)⟩, ⟨areaIndex (1,5,7),true,(59113/250000)⟩, ⟨areaIndex (3,8,9),true,(68149/500000)⟩,
   ⟨areaIndex (4,5,8),false,(43309/100000)⟩, ⟨areaIndex (3,5,8),false,(204409/500000)⟩, ⟨areaIndex (2,4,8),false,(232877/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(266617/1000000)⟩, ⟨areaIndex (2,4,7),false,(61423/125000)⟩, ⟨areaIndex (0,3,7),false,(426023/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(123257/1000000)⟩, ⟨areaIndex (2,5,8),false,(117859/250000)⟩, ⟨areaIndex (0,5,8),true,(20453/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[360, 382, 27, 37, 30, 415, 412],⟨areaIndex (0,7,8),true,(55807/500000)⟩⟩, .regular ⟨.polynomial 32,[0, 27],⟨areaIndex (0,2,4),true,(18171/25000)⟩⟩,
   .regular ⟨.polynomial 33,[390, 15],⟨areaIndex (2,3,5),true,(371757/500000)⟩⟩, .regular ⟨.polynomial 34,[29, 16],⟨areaIndex (2,4,5),true,(75889/100000)⟩⟩,
   .regular ⟨.polynomial 35,[36, 3, 406],⟨areaIndex (0,1,8),true,(205923/500000)⟩⟩, .regular ⟨.polynomial 64,[14, 4, 45],⟨areaIndex (0,2,8),true,(70929/200000)⟩⟩,
   .regular ⟨.polynomial 36,[42, 41, 8],⟨areaIndex (0,3,9),true,(470181/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 36, 403],⟨areaIndex (1,2,4),true,(68507/125000)⟩⟩,
   .regular ⟨.polynomial 39,[413, 41, 10],⟨areaIndex (1,3,9),true,(51819/125000)⟩⟩, .regular ⟨.polynomial 40,[10, 411, 22],⟨areaIndex (1,5,8),true,(118279/250000)⟩⟩,
   .regular ⟨.polynomial 72,[11, 38, 35],⟨areaIndex (1,5,9),true,(77897/125000)⟩⟩, .regular ⟨.polynomial 42,[406, 51, 24],⟨areaIndex (2,5,8),true,(178219/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(178219/500000)⟩, ⟨areaIndex (1,5,9),true,(77897/125000)⟩, ⟨areaIndex (1,5,8),true,(118279/250000)⟩,
   ⟨areaIndex (1,3,9),true,(51819/125000)⟩, ⟨areaIndex (1,2,4),true,(68507/125000)⟩, ⟨areaIndex (0,3,9),true,(470181/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(70929/200000)⟩, ⟨areaIndex (0,1,8),true,(205923/500000)⟩, ⟨areaIndex (2,4,5),true,(75889/100000)⟩,
   ⟨areaIndex (2,3,5),true,(371757/500000)⟩, ⟨areaIndex (0,2,4),true,(18171/25000)⟩, ⟨areaIndex (0,7,8),true,(55807/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 44,[46, 14, 394],⟨areaIndex (3,5,9),true,(490287/1000000)⟩⟩, .regular ⟨.polynomial 45,[401, 15, 394],⟨areaIndex (3,7,9),true,(161149/500000)⟩⟩,
   .regular ⟨.polynomial 8,[12, 409, 58, 33, 379],⟨areaIndex (0,2,7),true,(123531/1000000)⟩⟩, .regular ⟨.polynomial 46,[7, 410, 29, 34, 380],⟨areaIndex (1,2,7),true,(231639/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 4, 30, 412, 381],⟨areaIndex (1,2,8),true,(272227/1000000)⟩⟩, .regular ⟨.polynomial 49,[418, 34, 416, 13, 344],⟨areaIndex (2,4,9),true,(26019/200000)⟩⟩,
   .regular ⟨.polynomial 73,[425, 408, 423, 409, 22],⟨areaIndex (1,3,4),true,(171839/1000000)⟩⟩, .regular ⟨.polynomial 50,[446, 15, 436, 33, 388],⟨areaIndex (0,2,5),true,(130487/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 6, 432, 40, 28],⟨areaIndex (2,7,9),true,(167641/1000000)⟩⟩, .regular ⟨.polynomial 74,[417, 55, 9, 411, 24],⟨areaIndex (2,3,8),true,(132583/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 35, 10, 410, 26],⟨areaIndex (2,7,8),true,(5107/40000)⟩⟩, .regular ⟨.polynomial 52,[37, 22, 418, 18, 7, 34, 397],⟨areaIndex (1,5,7),true,(119883/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(119883/500000)⟩, ⟨areaIndex (2,7,8),true,(5107/40000)⟩, ⟨areaIndex (2,3,8),true,(132583/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(167641/1000000)⟩, ⟨areaIndex (0,2,5),true,(130487/1000000)⟩, ⟨areaIndex (1,3,4),true,(171839/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(26019/200000)⟩, ⟨areaIndex (1,2,8),true,(272227/1000000)⟩, ⟨areaIndex (1,2,7),true,(231639/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(123531/1000000)⟩, ⟨areaIndex (3,7,9),true,(161149/500000)⟩, ⟨areaIndex (3,5,9),true,(490287/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 12,[22, 429, 420, 48, 18, 5, 396],⟨areaIndex (0,4,8),true,(2211/8000)⟩⟩, .regular ⟨.polynomial 15,[21, 430, 13, 6, 421, 432, 397],⟨areaIndex (4,5,8),true,(74641/250000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 422, 431, 24, 21, 427, 397],⟨areaIndex (0,3,8),true,(234383/1000000)⟩⟩, .regular ⟨.polynomial 18,[434, 423, 17, 428, 432, 23, 398],⟨areaIndex (3,5,8),true,(132173/500000)⟩⟩,
   .regular ⟨.polynomial 75,[18, 10, 410, 20, 17, 424, 393],⟨areaIndex (1,8,9),true,(193659/1000000)⟩⟩, .regular ⟨.polynomial 53,[431, 9, 28, 43, 24, 424, 39],⟨areaIndex (0,1,7),true,(54933/250000)⟩⟩,
   .regular ⟨.polynomial 54,[16, 10, 442, 27, 23, 425, 46],⟨areaIndex (0,3,7),true,(1991/8000)⟩⟩, .regular ⟨.polynomial 70,[57, 11, 30, 27, 6, 426, 41],⟨areaIndex (0,4,7),true,(264187/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 20, 422, 46, 437, 28, 359],⟨areaIndex (1,4,8),true,(194173/1000000)⟩⟩, .regular ⟨.polynomial 76,[439, 21, 421, 47, 438, 428, 360],⟨areaIndex (1,7,8),true,(94913/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[440, 51, 20, 48, 25, 429, 361],⟨areaIndex (1,7,9),true,(126171/500000)⟩⟩, .regular ⟨.polynomial 57,[22, 431, 52, 425, 434, 9, 362],⟨areaIndex (4,8,9),true,(60749/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(60749/500000)⟩, ⟨areaIndex (1,7,9),true,(126171/500000)⟩, ⟨areaIndex (1,7,8),true,(94913/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(194173/1000000)⟩, ⟨areaIndex (0,4,7),true,(264187/1000000)⟩, ⟨areaIndex (0,3,7),true,(1991/8000)⟩,
   ⟨areaIndex (0,1,7),true,(54933/250000)⟩, ⟨areaIndex (1,8,9),true,(193659/1000000)⟩, ⟨areaIndex (3,5,8),true,(132173/500000)⟩,
   ⟨areaIndex (0,3,8),true,(234383/1000000)⟩, ⟨areaIndex (4,5,8),true,(74641/250000)⟩, ⟨areaIndex (0,4,8),true,(2211/8000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 58,[437, 49, 427, 13, 32, 424, 363],⟨areaIndex (4,7,8),true,(109867/1000000)⟩⟩, .regular ⟨.polynomial 71,[33, 449, 454, 16, 17, 52, 412],⟨areaIndex (5,7,9),true,(145457/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[8, 7, 444],⟨areaIndex (0,1,3),true,(561607/1000000)⟩⟩, .regular ⟨.polynomial 22,[24, 38, 16],⟨areaIndex (0,2,8),true,(18141/50000)⟩⟩,
   .regular ⟨.polynomial 60,[23, 445, 18],⟨areaIndex (1,2,3),true,(49781/100000)⟩⟩, .regular ⟨.polynomial 61,[24, 8, 437],⟨areaIndex (1,2,4),true,(2797/5000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 8, 55],⟨areaIndex (1,5,8),true,(478343/1000000)⟩⟩, .regular ⟨.polynomial 77,[21, 31, 15],⟨areaIndex (2,3,5),true,(753367/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 21, 432],⟨areaIndex (2,3,7),true,(176629/500000)⟩⟩, .regular ⟨.polynomial 25,[441, 22, 8],⟨areaIndex (2,4,7),true,(165271/500000)⟩⟩,
   .regular ⟨.polynomial 26,[441, 23, 59],⟨areaIndex (2,5,8),true,(364339/1000000)⟩⟩, .regular ⟨.polynomial 67,[442, 26, 9],⟨areaIndex (2,5,9),true,(203049/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(203049/500000)⟩, ⟨areaIndex (2,5,8),true,(364339/1000000)⟩, ⟨areaIndex (2,4,7),true,(165271/500000)⟩,
   ⟨areaIndex (2,3,7),true,(176629/500000)⟩, ⟨areaIndex (2,3,5),true,(753367/1000000)⟩, ⟨areaIndex (1,5,8),true,(478343/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(2797/5000)⟩, ⟨areaIndex (1,2,3),true,(49781/100000)⟩, ⟨areaIndex (0,2,8),true,(18141/50000)⟩,
   ⟨areaIndex (0,1,3),true,(561607/1000000)⟩, ⟨areaIndex (5,7,9),true,(145457/1000000)⟩, ⟨areaIndex (4,7,8),true,(109867/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 68,[11, 12, 429],⟨areaIndex (4,7,9),true,(64873/200000)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (1,2,5),true,(49781/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[427, 15, 462, 20, 61, 7, 432],⟨areaIndex (5,7,8),true,(146063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[425, 28, 50, 36, 469, 7, 23],⟨areaIndex (3,5,7),true,(72639/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[426, 29, 51, 37, 469, 48, 26],⟨areaIndex (4,5,7),true,(150321/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,0,5, true⟩,[424, 449, 20, 36, 480, 33, 470],⟨areaIndex (0,5,8),true,(10319/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[425, 450, 21, 37, 4, 419],⟨areaIndex (2,5,8),false,(461559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[382, 3, 450, 10, 454, 7],⟨areaIndex (2,7,9),true,(83851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[421, 3, 451, 10, 54, 36],⟨areaIndex (0,2,7),true,(62893/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[422, 31, 10, 453, 15, 7],⟨areaIndex (1,2,8),true,(284123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[423, 32, 11, 454, 423],⟨areaIndex (2,4,8),false,(6793/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[424, 33, 12, 455, 386, 450],⟨areaIndex (3,5,8),false,(397287/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(397287/1000000)⟩, ⟨areaIndex (2,4,8),false,(6793/31250)⟩, ⟨areaIndex (1,2,8),true,(284123/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(62893/500000)⟩, ⟨areaIndex (2,7,9),true,(83851/500000)⟩, ⟨areaIndex (2,5,8),false,(461559/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(10319/100000)⟩, ⟨areaIndex (4,5,7),true,(150321/500000)⟩, ⟨areaIndex (3,5,7),true,(72639/250000)⟩,
   ⟨areaIndex (5,7,8),true,(146063/1000000)⟩, ⟨areaIndex (1,2,5),true,(49781/100000)⟩, ⟨areaIndex (4,7,9),true,(64873/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[425, 34, 13, 456, 425],⟨areaIndex (4,5,8),false,(21147/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[61, 24, 38, 457, 460, 450, 47],⟨areaIndex (3,8,9),true,(13703/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,5, true⟩,[7, 11, 39, 457, 12, 19],⟨areaIndex (1,5,7),true,(63479/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, true⟩,[8, 12, 40, 458, 428, 4],⟨areaIndex (2,4,7),false,(468141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[424, 446, 28, 38, 32, 479, 476],⟨areaIndex (0,7,8),true,(56387/500000)⟩⟩, .regular ⟨.polynomial 34,[28, 14],⟨areaIndex (2,4,5),true,(38139/50000)⟩⟩,
   .regular ⟨.polynomial 35,[36, 1, 32],⟨areaIndex (0,1,8),true,(427419/1000000)⟩⟩, .regular ⟨.polynomial 78,[443, 10, 22],⟨areaIndex (0,3,7),false,(411423/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[28, 43, 464],⟨areaIndex (0,2,4),true,(146439/200000)⟩⟩, .regular ⟨.polynomial 64,[12, 4, 46],⟨areaIndex (0,2,8),true,(73247/200000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 37, 466],⟨areaIndex (1,2,4),true,(17853/31250)⟩⟩, .regular ⟨.polynomial 39,[476, 42, 9],⟨areaIndex (1,3,9),true,(423689/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(423689/1000000)⟩, ⟨areaIndex (1,2,4),true,(17853/31250)⟩, ⟨areaIndex (0,2,8),true,(73247/200000)⟩,
   ⟨areaIndex (0,2,4),true,(146439/200000)⟩, ⟨areaIndex (0,3,7),false,(411423/1000000)⟩, ⟨areaIndex (0,1,8),true,(427419/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(38139/50000)⟩, ⟨areaIndex (0,7,8),true,(56387/500000)⟩, ⟨areaIndex (2,4,7),false,(468141/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(63479/250000)⟩, ⟨areaIndex (3,8,9),true,(13703/100000)⟩, ⟨areaIndex (4,5,8),false,(21147/50000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 40,[9, 38, 21],⟨areaIndex (1,5,8),true,(123723/250000)⟩⟩, .regular ⟨.polynomial 72,[10, 38, 35],⟨areaIndex (1,5,9),true,(130343/200000)⟩⟩,
   .regular ⟨.polynomial 80,[52, 27, 46],⟨areaIndex (2,3,5),true,(190317/250000)⟩⟩, .regular ⟨.polynomial 42,[470, 52, 24],⟨areaIndex (2,5,8),true,(183369/500000)⟩⟩,
   .regular ⟨.polynomial 43,[471, 20, 38],⟨areaIndex (2,5,9),true,(406159/1000000)⟩⟩, .regular ⟨.polynomial 44,[49, 15, 459],⟨areaIndex (3,5,9),true,(61797/125000)⟩⟩,
   .regular ⟨.polynomial 45,[466, 16, 459],⟨areaIndex (3,7,9),true,(32303/100000)⟩⟩, .regular ⟨.polynomial 8,[10, 474, 59, 33, 444],⟨areaIndex (0,2,7),true,(7897/62500)⟩⟩,
   .regular ⟨.polynomial 47,[9, 4, 30, 476, 445],⟨areaIndex (1,2,8),true,(290603/1000000)⟩⟩, .regular ⟨.polynomial 49,[482, 4, 480, 15, 408],⟨areaIndex (2,4,9),true,(131823/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[489, 472, 487, 473, 22],⟨areaIndex (1,3,4),true,(176827/1000000)⟩⟩, .regular ⟨.polynomial 50,[510, 17, 500, 33, 452],⟨areaIndex (0,2,5),true,(133179/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(133179/1000000)⟩, ⟨areaIndex (1,3,4),true,(176827/1000000)⟩, ⟨areaIndex (2,4,9),true,(131823/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(290603/1000000)⟩, ⟨areaIndex (0,2,7),true,(7897/62500)⟩, ⟨areaIndex (3,7,9),true,(32303/100000)⟩,
   ⟨areaIndex (3,5,9),true,(61797/125000)⟩, ⟨areaIndex (2,5,9),true,(406159/1000000)⟩, ⟨areaIndex (2,5,8),true,(183369/500000)⟩,
   ⟨areaIndex (2,3,5),true,(190317/250000)⟩, ⟨areaIndex (1,5,9),true,(130343/200000)⟩, ⟨areaIndex (1,5,8),true,(123723/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 81,[34, 33, 11, 479, 29],⟨areaIndex (1,5,7),true,(257251/1000000)⟩⟩, .regular ⟨.polynomial 51,[5, 6, 497, 40, 17],⟨areaIndex (2,7,9),true,(179057/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[482, 58, 10, 476, 25],⟨areaIndex (2,3,8),true,(8673/62500)⟩⟩, .regular ⟨.polynomial 69,[0, 36, 11, 475, 27],⟨areaIndex (2,7,8),true,(136867/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[13, 23, 483, 61, 43, 34, 462],⟨areaIndex (3,5,7),true,(300067/1000000)⟩⟩, .regular ⟨.polynomial 12,[20, 494, 485, 50, 19, 6, 461],⟨areaIndex (0,4,8),true,(285683/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[24, 495, 14, 7, 486, 497, 462],⟨areaIndex (4,5,8),true,(152339/500000)⟩⟩, .regular ⟨.polynomial 16,[52, 487, 496, 22, 24, 492, 462],⟨areaIndex (0,3,8),true,(24009/100000)⟩⟩,
   .regular ⟨.polynomial 18,[499, 488, 19, 493, 497, 26, 463],⟨areaIndex (3,5,8),true,(268503/1000000)⟩⟩, .regular ⟨.polynomial 75,[20, 11, 475, 22, 19, 489, 458],⟨areaIndex (1,8,9),true,(203319/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[60, 10, 29, 44, 27, 489, 39],⟨areaIndex (0,1,7),true,(117569/500000)⟩⟩, .regular ⟨.polynomial 83,[483, 11, 30, 20, 3, 490, 40],⟨areaIndex (0,3,7),true,(261213/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(261213/1000000)⟩, ⟨areaIndex (0,1,7),true,(117569/500000)⟩, ⟨areaIndex (1,8,9),true,(203319/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(268503/1000000)⟩, ⟨areaIndex (0,3,8),true,(24009/100000)⟩, ⟨areaIndex (4,5,8),true,(152339/500000)⟩,
   ⟨areaIndex (0,4,8),true,(285683/1000000)⟩, ⟨areaIndex (3,5,7),true,(300067/1000000)⟩, ⟨areaIndex (2,7,8),true,(136867/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(8673/62500)⟩, ⟨areaIndex (2,7,9),true,(179057/1000000)⟩, ⟨areaIndex (1,5,7),true,(257251/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 70,[59, 12, 31, 30, 6, 491, 41],⟨areaIndex (0,4,7),true,(55127/200000)⟩⟩, .regular ⟨.polynomial 55,[14, 21, 487, 47, 502, 31, 424],⟨areaIndex (1,4,8),true,(100377/500000)⟩⟩,
   .regular ⟨.polynomial 76,[504, 22, 486, 48, 503, 493, 425],⟨areaIndex (1,7,8),true,(49091/500000)⟩⟩, .regular ⟨.polynomial 56,[505, 22, 20, 49, 27, 494, 426],⟨areaIndex (1,7,9),true,(52477/200000)⟩⟩,
   .regular ⟨.polynomial 57,[22, 496, 23, 490, 499, 9, 427],⟨areaIndex (4,8,9),true,(123577/1000000)⟩⟩, .regular ⟨.polynomial 58,[502, 50, 492, 13, 35, 489, 428],⟨areaIndex (4,7,8),true,(4461/40000)⟩⟩,
   .regular ⟨.polynomial 71,[36, 514, 519, 16, 18, 53, 477],⟨areaIndex (5,7,9),true,(148577/1000000)⟩⟩, .regular ⟨.polynomial 66,[8, 7, 509],⟨areaIndex (0,1,3),true,(589351/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[34, 12, 17],⟨areaIndex (0,2,3),true,(745093/1000000)⟩⟩, .regular ⟨.polynomial 22,[25, 40, 17],⟨areaIndex (0,2,8),true,(375993/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[25, 511, 19],⟨areaIndex (1,2,3),true,(522371/1000000)⟩⟩, .regular ⟨.polynomial 85,[478, 57, 41],⟨areaIndex (1,4,5),true,(273149/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(273149/500000)⟩, ⟨areaIndex (1,2,3),true,(522371/1000000)⟩, ⟨areaIndex (0,2,8),true,(375993/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(745093/1000000)⟩, ⟨areaIndex (0,1,3),true,(589351/1000000)⟩, ⟨areaIndex (5,7,9),true,(148577/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(4461/40000)⟩, ⟨areaIndex (4,8,9),true,(123577/1000000)⟩, ⟨areaIndex (1,7,9),true,(52477/200000)⟩,
   ⟨areaIndex (1,7,8),true,(49091/500000)⟩, ⟨areaIndex (1,4,8),true,(100377/500000)⟩, ⟨areaIndex (0,4,7),true,(55127/200000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 61,[27, 10, 504],⟨areaIndex (1,2,4),true,(584357/1000000)⟩⟩, .regular ⟨.polynomial 62,[24, 10, 58],⟨areaIndex (1,5,8),true,(62687/125000)⟩⟩,
   .regular ⟨.polynomial 77,[23, 34, 17],⟨areaIndex (2,3,5),true,(774009/1000000)⟩⟩, .regular ⟨.polynomial 24,[24, 23, 499],⟨areaIndex (2,3,7),true,(73727/200000)⟩⟩,
   .regular ⟨.polynomial 26,[507, 24, 61],⟨areaIndex (2,5,8),true,(37593/100000)⟩⟩, .regular ⟨.polynomial 67,[508, 27, 10],⟨areaIndex (2,5,9),true,(210317/500000)⟩⟩,
   .regular ⟨.polynomial 30,[7],⟨areaIndex (1,2,5),true,(522371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[492, 15, 527, 20, 61, 5, 497],⟨areaIndex (5,7,8),true,(149523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,0,5, true⟩,[487, 512, 18, 35, 543, 32, 533],⟨areaIndex (0,5,8),true,(26073/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[488, 513, 19, 36, 2, 482],⟨areaIndex (2,5,8),false,(450251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[445, 29, 513, 6, 13, 34],⟨areaIndex (0,2,7),true,(130527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[446, 30, 514, 7, 518, 5],⟨areaIndex (2,7,9),true,(36099/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(36099/200000)⟩, ⟨areaIndex (0,2,7),true,(130527/1000000)⟩, ⟨areaIndex (2,5,8),false,(450251/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(26073/250000)⟩, ⟨areaIndex (5,7,8),true,(149523/1000000)⟩, ⟨areaIndex (1,2,5),true,(522371/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(210317/500000)⟩, ⟨areaIndex (2,5,8),true,(37593/100000)⟩, ⟨areaIndex (2,3,7),true,(73727/200000)⟩,
   ⟨areaIndex (2,3,5),true,(774009/1000000)⟩, ⟨areaIndex (1,5,8),true,(62687/125000)⟩, ⟨areaIndex (1,2,4),true,(584357/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[485, 29, 7, 516, 495, 537],⟨areaIndex (0,4,8),false,(100381/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,1,2, false⟩,[486, 30, 8, 517, 12, 6],⟨areaIndex (1,2,8),true,(304741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, false⟩,[487, 31, 9, 518, 493, 14],⟨areaIndex (1,4,8),false,(276069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[488, 32, 10, 519, 450, 514],⟨areaIndex (3,5,8),false,(9603/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[489, 33, 11, 520, 489],⟨areaIndex (4,5,8),false,(411349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,3,9, true⟩,[61, 23, 37, 521, 524, 514, 46],⟨areaIndex (3,8,9),true,(138697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,5, true⟩,[8, 10, 38, 521, 11, 16],⟨areaIndex (1,5,7),true,(277057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,8, true⟩,[9, 11, 39, 522, 9],⟨areaIndex (2,7,8),false,(12983/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, false⟩,[10, 12, 40, 523, 17, 35],⟨areaIndex (3,5,7),true,(156249/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[489, 511, 28, 38, 32, 544, 541],⟨areaIndex (0,7,8),true,(114097/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[35, 0, 31],⟨areaIndex (0,1,8),true,(447417/1000000)⟩⟩, .regular ⟨.polynomial 79,[25, 41, 527],⟨areaIndex (0,2,4),true,(188669/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(188669/250000)⟩, ⟨areaIndex (0,1,8),true,(447417/1000000)⟩, ⟨areaIndex (0,7,8),true,(114097/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(156249/500000)⟩, ⟨areaIndex (2,7,8),false,(12983/62500)⟩, ⟨areaIndex (1,5,7),true,(277057/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(138697/1000000)⟩, ⟨areaIndex (4,5,8),false,(411349/1000000)⟩, ⟨areaIndex (3,5,8),false,(9603/25000)⟩,
   ⟨areaIndex (1,4,8),false,(276069/1000000)⟩, ⟨areaIndex (1,2,8),true,(304741/1000000)⟩, ⟨areaIndex (0,4,8),false,(100381/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 64,[13, 2, 44],⟨areaIndex (0,2,8),true,(381491/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 538, 46],⟨areaIndex (1,2,3),true,(536509/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 36, 530],⟨areaIndex (1,2,4),true,(119699/200000)⟩⟩, .regular ⟨.polynomial 86,[541, 8, 6],⟨areaIndex (1,3,5),true,(136511/200000)⟩⟩,
   .regular ⟨.polynomial 39,[541, 42, 10],⟨areaIndex (1,3,9),true,(54377/125000)⟩⟩, .regular ⟨.polynomial 40,[10, 38, 21],⟨areaIndex (1,5,8),true,(262381/500000)⟩⟩,
   .regular ⟨.polynomial 80,[51, 25, 45],⟨areaIndex (2,3,5),true,(783201/1000000)⟩⟩, .regular ⟨.polynomial 3,[535, 26, 48],⟨areaIndex (2,4,5),true,(96701/125000)⟩⟩,
   .regular ⟨.polynomial 42,[535, 52, 24],⟨areaIndex (2,5,8),true,(37939/100000)⟩⟩, .regular ⟨.polynomial 43,[536, 21, 38],⟨areaIndex (2,5,9),true,(52759/125000)⟩⟩,
   .regular ⟨.polynomial 44,[49, 16, 524],⟨areaIndex (3,5,9),true,(2501/5000)⟩⟩, .regular ⟨.polynomial 45,[531, 17, 524],⟨areaIndex (3,7,9),true,(324697/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(324697/1000000)⟩, ⟨areaIndex (3,5,9),true,(2501/5000)⟩, ⟨areaIndex (2,5,9),true,(52759/125000)⟩,
   ⟨areaIndex (2,5,8),true,(37939/100000)⟩, ⟨areaIndex (2,4,5),true,(96701/125000)⟩, ⟨areaIndex (2,3,5),true,(783201/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(262381/500000)⟩, ⟨areaIndex (1,3,9),true,(54377/125000)⟩, ⟨areaIndex (1,3,5),true,(136511/200000)⟩,
   ⟨areaIndex (1,2,4),true,(119699/200000)⟩, ⟨areaIndex (1,2,3),true,(536509/1000000)⟩, ⟨areaIndex (0,2,8),true,(381491/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 47,[9, 3, 29, 540, 509],⟨areaIndex (1,2,8),true,(313131/1000000)⟩⟩, .regular ⟨.polynomial 73,[9, 535, 550, 536, 21],⟨areaIndex (1,3,4),true,(187771/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[573, 6, 563, 31, 515],⟨areaIndex (0,2,5),true,(68459/500000)⟩⟩, .regular ⟨.polynomial 87,[0, 538, 564, 8, 512],⟨areaIndex (0,3,5),true,(97209/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[33, 32, 10, 543, 30],⟨areaIndex (1,5,7),true,(281863/1000000)⟩⟩, .regular ⟨.polynomial 88,[18, 545, 16, 51, 519],⟨areaIndex (0,4,8),true,(73319/250000)⟩⟩,
   .regular ⟨.polynomial 89,[19, 540, 0, 555, 27],⟨areaIndex (0,3,8),true,(124759/500000)⟩⟩, .regular ⟨.polynomial 90,[18, 541, 0, 547, 30],⟨areaIndex (2,3,8),true,(18269/125000)⟩⟩,
   .regular ⟨.polynomial 91,[19, 540, 22, 0, 24],⟨areaIndex (0,3,8),true,(251069/1000000)⟩⟩, .regular ⟨.polynomial 92,[523, 29, 558, 12, 15],⟨areaIndex (2,3,8),false,(28471/125000)⟩⟩,
   .regular ⟨.polynomial 93,[56, 13, 16, 550, 524],⟨areaIndex (4,5,8),true,(155039/500000)⟩⟩, .regular ⟨.polynomial 94,[560, 0, 17, 545, 32],⟨areaIndex (3,5,8),true,(140617/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(140617/500000)⟩, ⟨areaIndex (4,5,8),true,(155039/500000)⟩, ⟨areaIndex (2,3,8),false,(28471/125000)⟩,
   ⟨areaIndex (0,3,8),true,(251069/1000000)⟩, ⟨areaIndex (2,3,8),true,(18269/125000)⟩, ⟨areaIndex (0,3,8),true,(124759/500000)⟩,
   ⟨areaIndex (0,4,8),true,(73319/250000)⟩, ⟨areaIndex (1,5,7),true,(281863/1000000)⟩, ⟨areaIndex (0,3,5),true,(97209/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(68459/500000)⟩, ⟨areaIndex (1,3,4),true,(187771/1000000)⟩, ⟨areaIndex (1,2,8),true,(313131/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 74,[552, 0, 15, 546, 31],⟨areaIndex (2,3,8),true,(149357/1000000)⟩⟩, .regular ⟨.polynomial 69,[0, 41, 16, 545, 33],⟨areaIndex (2,7,8),true,(149993/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[26, 563, 554, 54, 25, 12, 530],⟨areaIndex (0,4,8),true,(303501/1000000)⟩⟩, .regular ⟨.polynomial 15,[19, 564, 18, 13, 555, 23, 531],⟨areaIndex (4,5,8),true,(318989/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[61, 13, 30, 45, 29, 555, 42],⟨areaIndex (0,1,7),true,(254643/1000000)⟩⟩, .regular ⟨.polynomial 83,[549, 14, 31, 22, 8, 556, 43],⟨areaIndex (0,3,7),true,(17413/62500)⟩⟩,
   .regular ⟨.polynomial 70,[60, 15, 32, 22, 3, 557, 44],⟨areaIndex (0,4,7),true,(1829/6250)⟩⟩, .regular ⟨.polynomial 55,[17, 22, 553, 48, 568, 23, 490],⟨areaIndex (1,4,8),true,(211427/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[570, 23, 552, 49, 569, 559, 491],⟨areaIndex (1,7,8),true,(50999/500000)⟩⟩, .regular ⟨.polynomial 56,[571, 23, 21, 50, 28, 560, 492],⟨areaIndex (1,7,9),true,(54977/200000)⟩⟩,
   .regular ⟨.polynomial 95,[26, 571, 58, 9, 51, 556, 537],⟨areaIndex (3,5,8),true,(70741/250000)⟩⟩, .regular ⟨.polynomial 57,[24, 563, 25, 557, 566, 7, 494],⟨areaIndex (4,8,9),true,(127273/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(127273/1000000)⟩, ⟨areaIndex (3,5,8),true,(70741/250000)⟩, ⟨areaIndex (1,7,9),true,(54977/200000)⟩,
   ⟨areaIndex (1,7,8),true,(50999/500000)⟩, ⟨areaIndex (1,4,8),true,(211427/1000000)⟩, ⟨areaIndex (0,4,7),true,(1829/6250)⟩,
   ⟨areaIndex (0,3,7),true,(17413/62500)⟩, ⟨areaIndex (0,1,7),true,(254643/1000000)⟩, ⟨areaIndex (4,5,8),true,(318989/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(303501/1000000)⟩, ⟨areaIndex (2,7,8),true,(149993/1000000)⟩, ⟨areaIndex (2,3,8),true,(149357/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 96,[34, 52, 11, 19, 573, 563, 538],⟨areaIndex (3,5,7),true,(324967/1000000)⟩⟩, .regular ⟨.polynomial 58,[570, 53, 560, 11, 29, 557, 496],⟨areaIndex (4,7,8),true,(57219/500000)⟩⟩,
   .regular ⟨.polynomial 84,[37, 17, 13],⟨areaIndex (0,2,3),true,(781917/1000000)⟩⟩, .regular ⟨.polynomial 60,[26, 576, 14],⟨areaIndex (1,2,3),true,(17359/31250)⟩⟩,
   .regular ⟨.polynomial 85,[543, 57, 32],⟨areaIndex (1,4,5),true,(581687/1000000)⟩⟩, .regular ⟨.polynomial 62,[24, 8, 57],⟨areaIndex (1,5,8),true,(66673/125000)⟩⟩,
   .regular ⟨.polynomial 77,[17, 33, 7],⟨areaIndex (2,3,5),true,(811711/1000000)⟩⟩, .regular ⟨.polynomial 24,[18, 17, 563],⟨areaIndex (2,3,7),true,(7847/20000)⟩⟩,
   .regular ⟨.polynomial 25,[572, 18, 6],⟨areaIndex (2,4,7),true,(357431/1000000)⟩⟩, .regular ⟨.polynomial 26,[572, 19, 61],⟨areaIndex (2,5,8),true,(98129/250000)⟩⟩,
   .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(17359/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[557, 14, 49, 18, 598, 33, 569],⟨areaIndex (3,4,7),true,(28719/250000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(28719/250000)⟩, ⟨areaIndex (1,2,5),true,(17359/31250)⟩, ⟨areaIndex (2,5,8),true,(98129/250000)⟩,
   ⟨areaIndex (2,4,7),true,(357431/1000000)⟩, ⟨areaIndex (2,3,7),true,(7847/20000)⟩, ⟨areaIndex (2,3,5),true,(811711/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(66673/125000)⟩, ⟨areaIndex (1,4,5),true,(581687/1000000)⟩, ⟨areaIndex (1,2,3),true,(17359/31250)⟩,
   ⟨areaIndex (0,2,3),true,(781917/1000000)⟩, ⟨areaIndex (4,7,8),true,(57219/500000)⟩, ⟨areaIndex (3,5,7),true,(324967/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[557, 14, 592, 19, 607, 547],⟨areaIndex (1,5,7),false,(205087/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[558, 15, 593, 20, 64, 7, 563],⟨areaIndex (5,7,8),true,(154243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[553, 578, 18, 37, 3, 547],⟨areaIndex (2,5,8),false,(216393/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[510, 14, 578, 7, 12, 36],⟨areaIndex (0,2,7),true,(69701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[511, 15, 579, 8, 511],⟨areaIndex (3,5,7),false,(8433/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[512, 18, 7, 28, 512],⟨areaIndex (3,5,8),false,(365127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, false⟩,[551, 26, 8, 582, 562, 605, 38],⟨areaIndex (0,3,8),false,(340221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[552, 27, 9, 583, 562, 604],⟨areaIndex (0,4,8),false,(192469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,1,4, false⟩,[553, 28, 10, 584, 559, 15],⟨areaIndex (1,4,8),false,(32359/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[554, 29, 11, 585, 554],⟨areaIndex (4,5,8),false,(394763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, true⟩,[7, 8, 32, 585, 517, 36],⟨areaIndex (2,3,7),false,(13681/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,8, true⟩,[8, 9, 33, 586, 8],⟨areaIndex (2,7,8),false,(185543/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(185543/1000000)⟩, ⟨areaIndex (2,3,7),false,(13681/31250)⟩, ⟨areaIndex (4,5,8),false,(394763/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(32359/125000)⟩, ⟨areaIndex (0,4,8),false,(192469/500000)⟩, ⟨areaIndex (0,3,8),false,(340221/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(365127/1000000)⟩, ⟨areaIndex (3,5,7),false,(8433/20000)⟩, ⟨areaIndex (0,2,7),true,(69701/500000)⟩,
   ⟨areaIndex (2,5,8),false,(216393/500000)⟩, ⟨areaIndex (5,7,8),true,(154243/1000000)⟩, ⟨areaIndex (1,5,7),false,(205087/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,5, false⟩,[9, 10, 34, 587, 17, 25],⟨areaIndex (3,5,7),true,(70019/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,8, false⟩,[10, 11, 35, 588, 589, 3],⟨areaIndex (4,7,8),false,(68049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[554, 576, 26, 34, 31, 609, 606],⟨areaIndex (0,7,8),true,(116061/1000000)⟩⟩, .regular ⟨.polynomial 35,[34, 0, 30],⟨areaIndex (0,1,8),true,(236351/500000)⟩⟩,
   .regular ⟨.polynomial 78,[572, 12, 20],⟨areaIndex (0,3,7),false,(71743/200000)⟩⟩, .regular ⟨.polynomial 64,[13, 2, 39],⟨areaIndex (0,2,8),true,(25341/62500)⟩⟩,
   .regular ⟨.polynomial 97,[22, 593, 5],⟨areaIndex (2,3,5),true,(167089/200000)⟩⟩, .regular ⟨.polynomial 3,[595, 21, 39],⟨areaIndex (2,4,5),true,(160901/200000)⟩⟩,
   .regular ⟨.polynomial 42,[595, 42, 18],⟨areaIndex (2,5,8),true,(99309/250000)⟩⟩, .regular ⟨.polynomial 98,[628, 596, 616, 22, 20],⟨areaIndex (0,2,5),true,(147033/1000000)⟩⟩,
   .regular ⟨.polynomial 99,[40, 597, 617, 26, 17],⟨areaIndex (0,2,7),true,(147987/1000000)⟩⟩, .regular ⟨.polynomial 100,[0, 591, 8, 27, 6],⟨areaIndex (2,7,8),true,(16531/100000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(16531/100000)⟩, ⟨areaIndex (0,2,7),true,(147987/1000000)⟩, ⟨areaIndex (0,2,5),true,(147033/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(99309/250000)⟩, ⟨areaIndex (2,4,5),true,(160901/200000)⟩, ⟨areaIndex (2,3,5),true,(167089/200000)⟩,
   ⟨areaIndex (0,2,8),true,(25341/62500)⟩, ⟨areaIndex (0,3,7),false,(71743/200000)⟩, ⟨areaIndex (0,1,8),true,(236351/500000)⟩,
   ⟨areaIndex (0,7,8),true,(116061/1000000)⟩, ⟨areaIndex (4,7,8),false,(68049/500000)⟩, ⟨areaIndex (3,5,7),true,(70019/200000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 101,[27, 592, 0, 24, 13],⟨areaIndex (4,7,8),true,(59653/500000)⟩⟩, .regular ⟨.polynomial 102,[28, 23, 600, 0, 13],⟨areaIndex (4,5,7),true,(178467/500000)⟩⟩,
   .regular ⟨.polynomial 103,[26, 24, 594, 0, 12],⟨areaIndex (3,5,7),true,(74819/200000)⟩⟩, .regular ⟨.polynomial 88,[11, 603, 9, 43, 577],⟨areaIndex (0,4,8),true,(160893/500000)⟩⟩,
   .regular ⟨.polynomial 89,[12, 598, 0, 613, 19],⟨areaIndex (0,3,8),true,(14271/50000)⟩⟩, .regular ⟨.polynomial 90,[11, 599, 0, 605, 21],⟨areaIndex (2,3,8),true,(166913/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[12, 598, 15, 0, 18],⟨areaIndex (0,3,8),true,(153817/500000)⟩⟩, .regular ⟨.polynomial 91,[13, 599, 16, 1, 24],⟨areaIndex (2,7,8),true,(167771/1000000)⟩⟩,
   .regular ⟨.polynomial 104,[608, 600, 0, 602, 18],⟨areaIndex (2,3,8),true,(11137/62500)⟩⟩, .regular ⟨.polynomial 105,[27, 19, 603, 31, 601],⟨areaIndex (4,5,8),false,(380091/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[602, 12, 19, 15, 3, 609, 31],⟨areaIndex (0,3,7),true,(20109/62500)⟩⟩, .regular ⟨.polynomial 106,[15, 603, 14, 35, 611, 8, 1],⟨areaIndex (2,3,7),true,(81687/200000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(81687/200000)⟩, ⟨areaIndex (0,3,7),true,(20109/62500)⟩, ⟨areaIndex (4,5,8),false,(380091/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(11137/62500)⟩, ⟨areaIndex (2,7,8),true,(167771/1000000)⟩, ⟨areaIndex (0,3,8),true,(153817/500000)⟩,
   ⟨areaIndex (2,3,8),true,(166913/1000000)⟩, ⟨areaIndex (0,3,8),true,(14271/50000)⟩, ⟨areaIndex (0,4,8),true,(160893/500000)⟩,
   ⟨areaIndex (3,5,7),true,(74819/200000)⟩, ⟨areaIndex (4,5,7),true,(178467/500000)⟩, ⟨areaIndex (4,7,8),true,(59653/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 107,[14, 604, 611, 5, 631, 3, 30],⟨areaIndex (0,2,7),true,(20149/125000)⟩⟩, .regular ⟨.polynomial 108,[0, 2, 1],⟨areaIndex (0,2,3),true,(891371/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(891371/1000000)⟩, ⟨areaIndex (0,2,7),true,(20149/125000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 594)
    (index := areaIndex (0,2,3)) (low := (891371/1000000))
    (high := (8904665299/10000000000)) hb49
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpppmStage2
