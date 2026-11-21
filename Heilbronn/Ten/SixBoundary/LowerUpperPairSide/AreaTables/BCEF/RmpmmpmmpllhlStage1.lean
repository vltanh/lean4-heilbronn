module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLLHL-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhlStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((128063/1000000),(66177/200000)), ((137527/1000000),(46643/200000)), ((624651/1000000),(862451/1000000)), ((127941/200000),(804293/1000000)), ((137527/1000000),(46643/200000)), ((330227/500000),(321717/400000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((63479/125000),(178761/250000)), ((221119/1000000),(43073/100000)), ((352143/500000),(161617/200000)), ((116281/200000),(711293/1000000)), ((51227/62500),(1)), ((64087/500000),(680741/2000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(132480472833/250000000000)⟩, ⟨areaIndex (2,3,8),false,(112524321601/500000000000)⟩, ⟨areaIndex (2,3,5),false,(1608585862451/2000000000000)⟩,
   ⟨areaIndex (2,3,4),false,(191784855833/250000000000)⟩, ⟨areaIndex (1,4,8),false,(335279/500000)⟩, ⟨areaIndex (1,3,5),false,(321717046643/400000000000)⟩,
   ⟨areaIndex (1,3,4),false,(862473/1000000)⟩, ⟨areaIndex (1,2,5),false,(58305093627/100000000000)⟩, ⟨areaIndex (1,2,4),false,(181231/250000)⟩,
   ⟨areaIndex (1,2,3),false,(145762824683/250000000000)⟩, ⟨areaIndex (0,3,9),false,(676119/1000000)⟩, ⟨areaIndex (0,3,5),false,(1352459/2000000)⟩,
   ⟨areaIndex (0,3,4),false,(400786205333/500000000000)⟩, ⟨areaIndex (0,2,8),false,(121298617217/200000000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(78282953357/400000000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(149688960157/400000000000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(23286082023/100000000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(446713093309/1000000000000)⟩,
   ⟨areaIndex (1,4,8),true,(471071/1000000)⟩, ⟨areaIndex (1,4,5),true,(137527/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(131123004393/200000000000)⟩, ⟨areaIndex (1,3,4),true,(153357/200000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(97859/250000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(38253147517/100000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(18668675583/50000000000)⟩, ⟨areaIndex (0,2,4),true,(23173448763/50000000000)⟩, ⟨areaIndex (0,2,3),true,(223830343471/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(38134935813/250000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(137527/1000000)⟩, ⟨areaIndex (0,1,3),true,(99213794667/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (132480472833/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (112524321601/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (1608585862451/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (191784855833/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false false
      [((-1),[4, 11]), ((1),[1, 11]), ((1),[10]), ((-1),[1])] (335279/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (321717046643/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (862473/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (58305093627/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (181231/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (145762824683/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (676119/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (1352459/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (400786205333/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (121298617217/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,5) true true
      [((-1),[4, 5]), ((1),[3, 4]), ((1),[5]), ((-1),[])] (78282953357/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (149688960157/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (23286082023/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (446713093309/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (471071/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (137527/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (131123004393/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (153357/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (97859/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (38253147517/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (18668675583/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (23173448763/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (223830343471/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (38134935813/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (137527/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (99213794667/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 8 1 3 4 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 2 4 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 1 3 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 7 0 3 5 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 7 1 3 4 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 7 1 3 4 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 3 7 0 1 2 4

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 9 2 4 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,2,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,3,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,3,4,7)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,4,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,5,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,2,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,2,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,2,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,3,5) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,4,8) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,5,8) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 3 5 0 2 4 8

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,3,4,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,3,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (3,4,7,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (3,5,7,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,3,4) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,3,5) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (3,4,7) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 0 4 1 2 3 5

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (1,3,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (2,3,5,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (2,3,4) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨3,4,5,7,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨5,1,2,3,4⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 2 4 0 3 5 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,3,4,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 41, 16],⟨areaIndex (0,5,8),false,(49023/100000)⟩⟩, .regular ⟨.polynomial 1,[4, 27, 23],⟨areaIndex (3,4,7),false,(29057/50000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 21, 44, 24, 2],⟨areaIndex (0,2,7),true,(146863/1000000)⟩⟩, .regular ⟨.polynomial 3,[40, 22, 39, 25, 3],⟨areaIndex (1,2,7),true,(117659/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[31, 26, 30, 27, 7],⟨areaIndex (2,5,7),true,(56181/500000)⟩⟩, .regular ⟨.polynomial 5,[33, 24, 30, 27, 5],⟨areaIndex (2,3,7),true,(34529/250000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 22, 47, 39, 17],⟨areaIndex (1,3,8),true,(58727/500000)⟩⟩, .regular ⟨.polynomial 7,[51, 23, 48, 34, 8],⟨areaIndex (0,3,5),true,(58973/125000)⟩⟩,
   .regular ⟨.polynomial 7,[52, 24, 49, 35, 19],⟨areaIndex (2,3,8),true,(157009/1000000)⟩⟩, .regular ⟨.polynomial 7,[20, 10, 50, 36, 53],⟨areaIndex (3,5,8),false,(195779/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 26, 1, 28, 12],⟨areaIndex (3,4,8),true,(118451/1000000)⟩⟩, .regular ⟨.polynomial 9,[39, 26, 5, 0, 12],⟨areaIndex (3,4,7),true,(179743/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(179743/500000)⟩, ⟨areaIndex (3,4,8),true,(118451/1000000)⟩, ⟨areaIndex (3,5,8),false,(195779/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(157009/1000000)⟩, ⟨areaIndex (0,3,5),true,(58973/125000)⟩, ⟨areaIndex (1,3,8),true,(58727/500000)⟩,
   ⟨areaIndex (2,3,7),true,(34529/250000)⟩, ⟨areaIndex (2,5,7),true,(56181/500000)⟩, ⟨areaIndex (1,2,7),true,(117659/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(146863/1000000)⟩, ⟨areaIndex (3,4,7),false,(29057/50000)⟩, ⟨areaIndex (0,5,8),false,(49023/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[49, 0, 46, 34, 15],⟨areaIndex (1,4,7),true,(138193/500000)⟩⟩, .regular ⟨.polynomial 11,[55, 29, 54, 33, 14],⟨areaIndex (0,5,8),true,(308939/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[34, 29, 33, 30, 15],⟨areaIndex (5,7,8),true,(48269/250000)⟩⟩, .regular ⟨.polynomial 13,[3, 60, 2, 56, 47, 54, 21],⟨areaIndex (0,7,8),true,(13463/100000)⟩⟩,
   .regular ⟨.polynomial 14,[38, 9, 35, 50, 37, 48, 25],⟨areaIndex (4,7,8),true,(185543/1000000)⟩⟩, .regular ⟨.polynomial 15,[49, 38, 32, 54, 10, 39, 20],⟨areaIndex (1,7,8),true,(19103/200000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 37, 34, 15, 59, 13, 17],⟨areaIndex (2,3,7),true,(138677/1000000)⟩⟩, .regular ⟨.polynomial 17,[37, 15, 50, 0, 52, 41, 25],⟨areaIndex (2,5,7),true,(59753/500000)⟩⟩,
   .regular ⟨.polynomial 18,[54, 39, 9, 16, 13, 42, 24],⟨areaIndex (2,3,7),true,(143419/1000000)⟩⟩, .regular ⟨.polynomial 19,[71, 9, 64, 53, 69, 0, 29],⟨areaIndex (0,3,7),true,(8299/62500)⟩⟩,
   .regular ⟨.polynomial 20,[44, 36, 5, 46, 41, 39, 22],⟨areaIndex (3,7,9),true,(97847/1000000)⟩⟩, .regular ⟨.polynomial 21,[20, 7, 42],⟨areaIndex (0,2,8),true,(374493/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(374493/1000000)⟩, ⟨areaIndex (3,7,9),true,(97847/1000000)⟩, ⟨areaIndex (0,3,7),true,(8299/62500)⟩,
   ⟨areaIndex (2,3,7),true,(143419/1000000)⟩, ⟨areaIndex (2,5,7),true,(59753/500000)⟩, ⟨areaIndex (2,3,7),true,(138677/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(19103/200000)⟩, ⟨areaIndex (4,7,8),true,(185543/1000000)⟩, ⟨areaIndex (0,7,8),true,(13463/100000)⟩,
   ⟨areaIndex (5,7,8),true,(48269/250000)⟩, ⟨areaIndex (0,5,8),true,(308939/1000000)⟩, ⟨areaIndex (1,4,7),true,(138193/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[65, 10, 40],⟨areaIndex (0,3,5),true,(494939/1000000)⟩⟩, .regular ⟨.polynomial 23,[3, 63, 2],⟨areaIndex (0,3,9),true,(323631/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[22, 58, 5],⟨areaIndex (1,2,3),true,(177039/500000)⟩⟩, .regular ⟨.polynomial 25,[23, 9, 46],⟨areaIndex (1,2,8),true,(153087/500000)⟩⟩,
   .regular ⟨.polynomial 26,[62, 60, 26],⟨areaIndex (1,4,7),true,(55729/200000)⟩⟩, .regular ⟨.polynomial 27,[51, 48, 12],⟨areaIndex (2,4,8),true,(371543/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 49, 15],⟨areaIndex (2,5,8),true,(202791/500000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (1,2,5),true,(177039/500000)⟩⟩,
   .regular ⟨.polynomial 29,[39],⟨areaIndex (1,2,3),false,(583051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[46, 52, 17, 30, 7, 57, 47],⟨areaIndex (3,7,9),true,(25673/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[46, 23, 73, 75, 83, 68],⟨areaIndex (1,3,8),true,(59143/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[47, 24, 74, 76, 81, 67, 6],⟨areaIndex (1,7,8),true,(57269/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(57269/500000)⟩, ⟨areaIndex (1,3,8),true,(59143/500000)⟩, ⟨areaIndex (3,7,9),true,(25673/200000)⟩,
   ⟨areaIndex (1,2,3),false,(583051/1000000)⟩, ⟨areaIndex (1,2,5),true,(177039/500000)⟩, ⟨areaIndex (2,5,8),true,(202791/500000)⟩,
   ⟨areaIndex (2,4,8),true,(371543/1000000)⟩, ⟨areaIndex (1,4,7),true,(55729/200000)⟩, ⟨areaIndex (1,2,8),true,(153087/500000)⟩,
   ⟨areaIndex (1,2,3),true,(177039/500000)⟩, ⟨areaIndex (0,3,9),true,(323631/1000000)⟩, ⟨areaIndex (0,3,5),true,(494939/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[47, 52, 22, 77, 79, 39, 59],⟨areaIndex (2,4,8),false,(46037/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[47, 3, 75, 15, 87, 10, 72],⟨areaIndex (1,2,7),true,(128911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[5, 17, 70, 0, 83, 14, 79],⟨areaIndex (0,7,8),true,(30509/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[45, 28, 69, 4, 86, 14, 79],⟨areaIndex (0,5,8),true,(312533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[43, 29, 10, 31, 90, 89, 88],⟨areaIndex (0,1,8),true,(76587/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[44, 30, 11, 32, 44],⟨areaIndex (3,4,8),false,(59647/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[5, 25, 61, 64, 92, 90, 1],⟨areaIndex (0,1,7),true,(2283/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[6, 26, 62, 65, 86, 19],⟨areaIndex (0,2,7),true,(169277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[7, 27, 63, 66, 81, 16],⟨areaIndex (1,2,7),true,(5637/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[8, 28, 64, 67, 73, 36],⟨areaIndex (2,3,7),true,(171913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,4, false⟩,[9, 29, 65, 68, 9],⟨areaIndex (2,4,7),false,(181827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,5, true⟩,[10, 30, 66, 69, 70, 16],⟨areaIndex (2,5,7),true,(32243/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(32243/250000)⟩, ⟨areaIndex (2,4,7),false,(181827/1000000)⟩, ⟨areaIndex (2,3,7),true,(171913/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(5637/40000)⟩, ⟨areaIndex (0,2,7),true,(169277/1000000)⟩, ⟨areaIndex (0,1,7),true,(2283/20000)⟩,
   ⟨areaIndex (3,4,8),false,(59647/250000)⟩, ⟨areaIndex (0,1,8),true,(76587/500000)⟩, ⟨areaIndex (0,5,8),true,(312533/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(30509/200000)⟩, ⟨areaIndex (1,2,7),true,(128911/1000000)⟩, ⟨areaIndex (2,4,8),false,(46037/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[11, 31, 67, 70, 51, 6],⟨areaIndex (3,4,7),false,(126349/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[12, 32, 68, 71, 51, 67, 39],⟨areaIndex (3,5,7),false,(95871/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[1, 33, 65, 39, 78, 4],⟨areaIndex (2,3,8),true,(167997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[1, 36, 66, 67, 54, 74, 4],⟨areaIndex (2,4,8),false,(114893/250000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 13, 71],⟨areaIndex (0,2,8),true,(207411/500000)⟩⟩, .regular ⟨.polynomial 0,[94, 13, 69],⟨areaIndex (0,3,5),true,(498533/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 86, 8],⟨areaIndex (1,2,3),true,(202919/500000)⟩⟩, .regular ⟨.polynomial 32,[10, 19, 74],⟨areaIndex (1,2,8),true,(348463/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 85, 72],⟨areaIndex (1,3,5),true,(657999/1000000)⟩⟩, .regular ⟨.polynomial 1,[60, 11, 79],⟨areaIndex (3,4,7),false,(502227/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 80, 77],⟨areaIndex (4,7,8),false,(68393/250000)⟩⟩, .regular ⟨.polynomial 35,[11, 78, 44],⟨areaIndex (2,5,8),true,(51881/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(51881/125000)⟩, ⟨areaIndex (4,7,8),false,(68393/250000)⟩, ⟨areaIndex (3,4,7),false,(502227/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(657999/1000000)⟩, ⟨areaIndex (1,2,8),true,(348463/1000000)⟩, ⟨areaIndex (1,2,3),true,(202919/500000)⟩,
   ⟨areaIndex (0,3,5),true,(498533/1000000)⟩, ⟨areaIndex (0,2,8),true,(207411/500000)⟩, ⟨areaIndex (2,4,8),false,(114893/250000)⟩,
   ⟨areaIndex (2,3,8),true,(167997/1000000)⟩, ⟨areaIndex (3,5,7),false,(95871/200000)⟩, ⟨areaIndex (3,4,7),false,(126349/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 2,[103, 79, 7, 82, 8],⟨areaIndex (0,2,7),true,(44433/250000)⟩⟩, .regular ⟨.polynomial 36,[6, 84, 29, 89, 63],⟨areaIndex (1,2,4),true,(211511/500000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 81, 6, 84, 10],⟨areaIndex (1,2,7),true,(156119/1000000)⟩⟩, .regular ⟨.polynomial 4,[90, 85, 17, 86, 66],⟨areaIndex (2,5,7),true,(34079/250000)⟩⟩,
   .regular ⟨.polynomial 5,[92, 83, 13, 86, 12],⟨areaIndex (2,3,7),true,(34887/200000)⟩⟩, .regular ⟨.polynomial 8,[93, 81, 14, 83, 67],⟨areaIndex (3,4,8),true,(969/8000)⟩⟩,
   .regular ⟨.polynomial 9,[94, 81, 1, 0, 8],⟨areaIndex (2,3,8),true,(170581/1000000)⟩⟩, .regular ⟨.polynomial 37,[114, 94, 13, 35, 72],⟨areaIndex (0,2,5),true,(149859/500000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 84, 109, 8, 69],⟨areaIndex (0,5,8),true,(171469/500000)⟩⟩, .regular ⟨.polynomial 11,[68, 70, 110, 9, 16],⟨areaIndex (3,5,8),false,(172909/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[40, 85, 89, 4, 71],⟨areaIndex (4,7,8),true,(25449/125000)⟩⟩, .regular ⟨.polynomial 12,[11, 86, 90, 87, 72],⟨areaIndex (5,7,8),true,(209947/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(209947/1000000)⟩, ⟨areaIndex (4,7,8),true,(25449/125000)⟩, ⟨areaIndex (3,5,8),false,(172909/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(171469/500000)⟩, ⟨areaIndex (0,2,5),true,(149859/500000)⟩, ⟨areaIndex (2,3,8),true,(170581/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(969/8000)⟩, ⟨areaIndex (2,3,7),true,(34887/200000)⟩, ⟨areaIndex (2,5,7),true,(34079/250000)⟩,
   ⟨areaIndex (1,2,7),true,(156119/1000000)⟩, ⟨areaIndex (1,2,4),true,(211511/500000)⟩, ⟨areaIndex (0,2,7),true,(44433/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 14,[94, 37, 91, 106, 42, 104, 13],⟨areaIndex (1,2,3),true,(213591/500000)⟩⟩, .regular ⟨.polynomial 39,[116, 89, 43, 19, 20, 91, 75],⟨areaIndex (0,4,8),true,(15393/40000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 35, 93],⟨areaIndex (0,2,8),true,(423277/1000000)⟩⟩, .regular ⟨.polynomial 22,[116, 6, 91],⟨areaIndex (0,3,5),true,(264469/500000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 40, 95],⟨areaIndex (1,2,8),true,(363657/1000000)⟩⟩, .regular ⟨.polynomial 26,[111, 109, 19],⟨areaIndex (1,4,7),true,(178779/500000)⟩⟩,
   .regular ⟨.polynomial 40,[81, 13, 100],⟨areaIndex (3,4,7),false,(99941/200000)⟩⟩, .regular ⟨.polynomial 41,[81, 12, 95],⟨areaIndex (2,5,8),false,(67589/125000)⟩⟩,
   .regular ⟨.polynomial 27,[102, 99, 9],⟨areaIndex (2,4,8),true,(48699/125000)⟩⟩, .regular ⟨.polynomial 28,[17, 100, 9],⟨areaIndex (2,5,8),true,(439263/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 97, 11],⟨areaIndex (3,4,7),true,(417717/1000000)⟩⟩, .regular ⟨.polynomial 42,[4, 98, 12],⟨areaIndex (3,4,8),false,(203113/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(203113/1000000)⟩, ⟨areaIndex (3,4,7),true,(417717/1000000)⟩, ⟨areaIndex (2,5,8),true,(439263/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(48699/125000)⟩, ⟨areaIndex (2,5,8),false,(67589/125000)⟩, ⟨areaIndex (3,4,7),false,(99941/200000)⟩,
   ⟨areaIndex (1,4,7),true,(178779/500000)⟩, ⟨areaIndex (1,2,8),true,(363657/1000000)⟩, ⟨areaIndex (0,3,5),true,(264469/500000)⟩,
   ⟨areaIndex (0,2,8),true,(423277/1000000)⟩, ⟨areaIndex (0,4,8),true,(15393/40000)⟩, ⟨areaIndex (1,2,3),true,(213591/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 43,[100, 99, 12],⟨areaIndex (3,5,7),true,(395947/1000000)⟩⟩, .regular ⟨.polynomial 29,[12],⟨areaIndex (1,2,5),true,(213591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[98, 20, 12, 127, 135, 120],⟨areaIndex (1,3,8),true,(29737/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[99, 21, 13, 128, 44, 119, 9],⟨areaIndex (1,7,8),true,(12689/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[55, 23, 120, 25, 47, 13, 129],⟨areaIndex (0,7,8),true,(163683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[92, 6, 111, 24, 139, 138, 137],⟨areaIndex (0,1,7),true,(23181/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[93, 7, 112, 25, 4, 33, 121],⟨areaIndex (1,5,7),true,(44793/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[94, 8, 113, 26, 118, 114],⟨areaIndex (2,5,7),true,(68541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[95, 26, 11, 25, 142, 141, 140],⟨areaIndex (0,1,8),true,(78221/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[96, 27, 12, 26, 25, 17, 133],⟨areaIndex (0,5,8),true,(34703/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[97, 28, 13, 27, 8, 37, 125],⟨areaIndex (1,5,8),true,(447583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[97, 111, 13, 28, 123, 113],⟨areaIndex (3,4,8),true,(60877/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(60877/500000)⟩, ⟨areaIndex (1,5,8),true,(447583/1000000)⟩, ⟨areaIndex (0,5,8),true,(34703/100000)⟩,
   ⟨areaIndex (0,1,8),true,(78221/500000)⟩, ⟨areaIndex (2,5,7),true,(68541/500000)⟩, ⟨areaIndex (1,5,7),true,(44793/125000)⟩,
   ⟨areaIndex (0,1,7),true,(23181/200000)⟩, ⟨areaIndex (0,7,8),true,(163683/1000000)⟩, ⟨areaIndex (1,7,8),true,(12689/100000)⟩,
   ⟨areaIndex (1,3,8),true,(29737/250000)⟩, ⟨areaIndex (1,2,5),true,(213591/500000)⟩, ⟨areaIndex (3,5,7),true,(395947/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[44, 25, 115, 118, 139, 21],⟨areaIndex (0,2,7),true,(179443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[45, 26, 116, 119, 125, 30],⟨areaIndex (2,3,7),true,(87479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[46, 27, 117, 120, 101, 14],⟨areaIndex (3,4,7),false,(248881/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[47, 28, 118, 121, 101, 117, 29],⟨areaIndex (3,5,7),false,(474163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[20, 28, 119, 8, 14, 23],⟨areaIndex (1,2,7),true,(41417/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[21, 29, 120, 9, 124, 49],⟨areaIndex (2,4,7),false,(32407/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[3, 31, 117, 6, 130, 4],⟨areaIndex (2,3,8),true,(172459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[3, 31, 118, 119, 106, 126, 1],⟨areaIndex (2,4,8),false,(452323/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 15, 123],⟨areaIndex (0,2,8),true,(218063/500000)⟩⟩, .regular ⟨.polynomial 44,[146, 31, 9],⟨areaIndex (0,3,4),true,(599579/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[147, 12, 122],⟨areaIndex (0,3,5),true,(53303/100000)⟩⟩, .regular ⟨.polynomial 31,[6, 139, 9],⟨areaIndex (1,2,3),true,(216813/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(216813/500000)⟩, ⟨areaIndex (0,3,5),true,(53303/100000)⟩, ⟨areaIndex (0,3,4),true,(599579/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(218063/500000)⟩, ⟨areaIndex (2,4,8),false,(452323/1000000)⟩, ⟨areaIndex (2,3,8),true,(172459/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(32407/200000)⟩, ⟨areaIndex (1,2,7),true,(41417/250000)⟩, ⟨areaIndex (3,5,7),false,(474163/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(248881/500000)⟩, ⟨areaIndex (2,3,7),true,(87479/500000)⟩, ⟨areaIndex (0,2,7),true,(179443/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[7, 20, 127],⟨areaIndex (1,2,8),true,(192779/500000)⟩⟩, .regular ⟨.polynomial 33,[22, 14, 125],⟨areaIndex (1,3,5),true,(659531/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 18, 25],⟨areaIndex (2,3,5),true,(707987/1000000)⟩⟩, .regular ⟨.polynomial 34,[7, 133, 130],⟨areaIndex (4,7,8),false,(266323/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[20, 131, 40],⟨areaIndex (2,5,8),true,(440029/1000000)⟩⟩, .regular ⟨.polynomial 46,[17, 128, 42],⟨areaIndex (3,4,7),true,(209173/500000)⟩⟩,
   .regular ⟨.polynomial 2,[157, 133, 9, 136, 10],⟨areaIndex (0,2,7),true,(184961/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 138, 29, 143, 117],⟨areaIndex (1,2,4),true,(247073/500000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 135, 7, 138, 12],⟨areaIndex (1,2,7),true,(180871/1000000)⟩⟩, .regular ⟨.polynomial 47,[166, 21, 158, 151, 129],⟨areaIndex (1,3,8),true,(119103/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[146, 134, 15, 136, 120],⟨areaIndex (3,4,8),true,(122211/1000000)⟩⟩, .regular ⟨.polynomial 37,[166, 8, 12, 33, 124],⟨areaIndex (0,2,5),true,(364971/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(364971/1000000)⟩, ⟨areaIndex (3,4,8),true,(122211/1000000)⟩, ⟨areaIndex (1,3,8),true,(119103/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(180871/1000000)⟩, ⟨areaIndex (1,2,4),true,(247073/500000)⟩, ⟨areaIndex (0,2,7),true,(184961/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(209173/500000)⟩, ⟨areaIndex (2,5,8),true,(440029/1000000)⟩, ⟨areaIndex (4,7,8),false,(266323/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(707987/1000000)⟩, ⟨areaIndex (1,3,5),true,(659531/1000000)⟩, ⟨areaIndex (1,2,8),true,(192779/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 48,[142, 135, 139, 6, 8],⟨areaIndex (2,3,7),true,(89281/500000)⟩⟩, .regular ⟨.polynomial 11,[16, 137, 162, 8, 122],⟨areaIndex (0,5,8),true,(72413/200000)⟩⟩,
   .regular ⟨.polynomial 38,[41, 137, 141, 3, 10],⟨areaIndex (2,3,8),true,(178721/1000000)⟩⟩, .regular ⟨.polynomial 38,[42, 138, 142, 4, 124],⟨areaIndex (4,7,8),true,(211499/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11, 139, 143, 140, 125],⟨areaIndex (5,7,8),true,(220271/1000000)⟩⟩, .regular ⟨.polynomial 49,[17, 165, 14, 173, 39, 19, 130],⟨areaIndex (0,2,4),true,(122413/250000)⟩⟩,
   .regular ⟨.polynomial 17,[144, 9, 157, 5, 16, 148, 132],⟨areaIndex (2,5,7),true,(140631/1000000)⟩⟩, .regular ⟨.polynomial 39,[1, 143, 46, 20, 22, 145, 129],⟨areaIndex (0,4,8),true,(210467/500000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 39, 147],⟨areaIndex (0,2,8),true,(110411/250000)⟩⟩, .regular ⟨.polynomial 22,[170, 7, 145],⟨areaIndex (0,3,5),true,(109613/200000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 162, 9],⟨areaIndex (1,2,3),true,(452433/1000000)⟩⟩, .regular ⟨.polynomial 25,[14, 43, 150],⟨areaIndex (1,2,8),true,(400761/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(400761/1000000)⟩, ⟨areaIndex (1,2,3),true,(452433/1000000)⟩, ⟨areaIndex (0,3,5),true,(109613/200000)⟩,
   ⟨areaIndex (0,2,8),true,(110411/250000)⟩, ⟨areaIndex (0,4,8),true,(210467/500000)⟩, ⟨areaIndex (2,5,7),true,(140631/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(122413/250000)⟩, ⟨areaIndex (5,7,8),true,(220271/1000000)⟩, ⟨areaIndex (4,7,8),true,(211499/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(178721/1000000)⟩, ⟨areaIndex (0,5,8),true,(72413/200000)⟩, ⟨areaIndex (2,3,7),true,(89281/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 50,[14, 37, 148],⟨areaIndex (1,3,5),true,(329843/500000)⟩⟩, .regular ⟨.polynomial 51,[12, 6, 48],⟨areaIndex (2,3,5),true,(35757/50000)⟩⟩,
   .regular ⟨.polynomial 41,[136, 11, 150],⟨areaIndex (2,5,8),false,(133143/250000)⟩⟩, .regular ⟨.polynomial 27,[157, 154, 11],⟨areaIndex (2,4,8),true,(397499/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 155, 11],⟨areaIndex (2,5,8),true,(226951/500000)⟩⟩, .regular ⟨.polynomial 42,[18, 152, 13],⟨areaIndex (3,4,7),true,(42671/100000)⟩⟩,
   .regular ⟨.polynomial 43,[154, 153, 13],⟨areaIndex (3,5,7),true,(406271/1000000)⟩⟩, .regular ⟨.polynomial 29,[8],⟨areaIndex (1,2,5),true,(452433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[152, 21, 12, 181, 189, 174],⟨areaIndex (1,3,8),true,(7451/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[152, 157, 19, 182, 51, 173, 50],⟨areaIndex (1,7,8),true,(66321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[109, 21, 174, 25, 49, 13, 183],⟨areaIndex (0,7,8),true,(4201/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[146, 5, 165, 22, 193, 192, 191],⟨areaIndex (0,1,7),true,(23229/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(23229/200000)⟩, ⟨areaIndex (0,7,8),true,(4201/25000)⟩, ⟨areaIndex (1,7,8),true,(66321/500000)⟩,
   ⟨areaIndex (1,3,8),true,(7451/62500)⟩, ⟨areaIndex (1,2,5),true,(452433/1000000)⟩, ⟨areaIndex (3,5,7),true,(406271/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(42671/100000)⟩, ⟨areaIndex (2,5,8),true,(226951/500000)⟩, ⟨areaIndex (2,4,8),true,(397499/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(133143/250000)⟩, ⟨areaIndex (2,3,5),true,(35757/50000)⟩, ⟨areaIndex (1,3,5),true,(329843/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[147, 6, 166, 23, 4, 11, 175],⟨areaIndex (1,5,7),true,(375989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[148, 26, 9, 22, 25, 15, 185],⟨areaIndex (0,5,8),true,(186061/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[149, 27, 10, 23, 6, 13, 177],⟨areaIndex (1,5,8),true,(229127/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[150, 28, 11, 24, 149, 165],⟨areaIndex (3,5,8),false,(38643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[44, 24, 167, 170, 22, 19],⟨areaIndex (0,2,7),true,(191479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[45, 25, 168, 171, 177, 26],⟨areaIndex (2,3,7),true,(44859/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,5, true⟩,[46, 26, 169, 172, 173, 13],⟨areaIndex (2,5,7),true,(70601/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[47, 27, 170, 173, 153, 169, 3],⟨areaIndex (3,5,7),false,(232551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[17, 27, 171, 1, 12, 20],⟨areaIndex (1,2,7),true,(9263/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[18, 28, 172, 2, 176, 49],⟨areaIndex (2,4,7),false,(72797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 29, 169, 170, 20, 4],⟨areaIndex (2,3,8),true,(1431/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[3, 30, 170, 171, 158, 178, 1],⟨areaIndex (2,4,8),false,(221451/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(221451/500000)⟩, ⟨areaIndex (2,3,8),true,(1431/8000)⟩, ⟨areaIndex (2,4,7),false,(72797/500000)⟩,
   ⟨areaIndex (1,2,7),true,(9263/50000)⟩, ⟨areaIndex (3,5,7),false,(232551/500000)⟩, ⟨areaIndex (2,5,7),true,(70601/500000)⟩,
   ⟨areaIndex (2,3,7),true,(44859/250000)⟩, ⟨areaIndex (0,2,7),true,(191479/1000000)⟩, ⟨areaIndex (3,5,8),false,(38643/250000)⟩,
   ⟨areaIndex (1,5,8),true,(229127/500000)⟩, ⟨areaIndex (0,5,8),true,(186061/500000)⟩, ⟨areaIndex (1,5,7),true,(375989/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,3,4, false⟩,[4, 31, 171, 172, 174, 18],⟨areaIndex (3,4,8),true,(15557/125000)⟩⟩, .regular ⟨.polynomial 30,[8, 14, 176],⟨areaIndex (0,2,8),true,(452519/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[199, 30, 1],⟨areaIndex (0,3,4),true,(63839/100000)⟩⟩, .regular ⟨.polynomial 0,[200, 13, 175],⟨areaIndex (0,3,5),true,(279061/500000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 192, 10],⟨areaIndex (1,2,3),true,(14303/31250)⟩⟩, .regular ⟨.polynomial 32,[8, 19, 180],⟨areaIndex (1,2,8),true,(205451/500000)⟩⟩,
   .regular ⟨.polynomial 33,[21, 15, 178],⟨areaIndex (1,3,5),true,(67047/100000)⟩⟩, .regular ⟨.polynomial 52,[8, 27, 6],⟨areaIndex (2,3,4),true,(70083/100000)⟩⟩,
   .regular ⟨.polynomial 45,[14, 13, 25],⟨areaIndex (2,3,5),true,(726909/1000000)⟩⟩, .regular ⟨.polynomial 34,[9, 187, 184],⟨areaIndex (4,7,8),false,(128451/500000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 185, 41],⟨areaIndex (2,5,8),true,(454473/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 182, 43],⟨areaIndex (3,4,7),true,(85791/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(85791/200000)⟩, ⟨areaIndex (2,5,8),true,(454473/1000000)⟩, ⟨areaIndex (4,7,8),false,(128451/500000)⟩,
   ⟨areaIndex (2,3,5),true,(726909/1000000)⟩, ⟨areaIndex (2,3,4),true,(70083/100000)⟩, ⟨areaIndex (1,3,5),true,(67047/100000)⟩,
   ⟨areaIndex (1,2,8),true,(205451/500000)⟩, ⟨areaIndex (1,2,3),true,(14303/31250)⟩, ⟨areaIndex (0,3,5),true,(279061/500000)⟩,
   ⟨areaIndex (0,3,4),true,(63839/100000)⟩, ⟨areaIndex (0,2,8),true,(452519/1000000)⟩, ⟨areaIndex (3,4,8),true,(15557/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 36,[7, 191, 28, 4, 170],⟨areaIndex (1,2,4),true,(263373/500000)⟩⟩, .regular ⟨.polynomial 3,[0, 188, 7, 191, 13],⟨areaIndex (1,2,7),true,(98443/500000)⟩⟩,
   .regular ⟨.polynomial 47,[219, 13, 211, 204, 182],⟨areaIndex (1,3,8),true,(29943/250000)⟩⟩, .regular ⟨.polynomial 53,[189, 186, 3, 187, 19],⟨areaIndex (3,4,8),true,(24981/200000)⟩⟩,
   .regular ⟨.polynomial 54,[32, 190, 203, 7, 177],⟨areaIndex (2,4,5),true,(14649/62500)⟩⟩, .regular ⟨.polynomial 48,[195, 188, 192, 5, 7],⟨areaIndex (2,3,7),true,(3779/20000)⟩⟩,
   .regular ⟨.polynomial 38,[38, 189, 193, 2, 8],⟨areaIndex (2,3,8),true,(189113/1000000)⟩⟩, .regular ⟨.polynomial 38,[39, 190, 194, 3, 176],⟨areaIndex (4,7,8),true,(5397/25000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 191, 195, 192, 177],⟨areaIndex (5,7,8),true,(226239/1000000)⟩⟩, .regular ⟨.polynomial 49,[16, 217, 12, 225, 37, 18, 182],⟨areaIndex (0,2,4),true,(536327/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 42, 194, 0, 219, 5, 181],⟨areaIndex (0,5,8),true,(95657/250000)⟩⟩, .regular ⟨.polynomial 17,[197, 9, 210, 5, 16, 201, 185],⟨areaIndex (2,5,7),true,(147101/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(147101/1000000)⟩, ⟨areaIndex (0,5,8),true,(95657/250000)⟩, ⟨areaIndex (0,2,4),true,(536327/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(226239/1000000)⟩, ⟨areaIndex (4,7,8),true,(5397/25000)⟩, ⟨areaIndex (2,3,8),true,(189113/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(3779/20000)⟩, ⟨areaIndex (2,4,5),true,(14649/62500)⟩, ⟨areaIndex (3,4,8),true,(24981/200000)⟩,
   ⟨areaIndex (1,3,8),true,(29943/250000)⟩, ⟨areaIndex (1,2,7),true,(98443/500000)⟩, ⟨areaIndex (1,2,4),true,(263373/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 39,[2, 196, 44, 20, 22, 198, 182],⟨areaIndex (0,4,8),true,(447961/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 213, 7],⟨areaIndex (1,2,3),true,(119709/250000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 40, 201],⟨areaIndex (1,2,8),true,(6602/15625)⟩⟩, .regular ⟨.polynomial 50,[12, 36, 199],⟨areaIndex (1,3,5),true,(335513/500000)⟩⟩,
   .regular ⟨.polynomial 56,[9, 48, 12],⟨areaIndex (2,3,4),true,(711517/1000000)⟩⟩, .regular ⟨.polynomial 51,[11, 5, 46],⟨areaIndex (2,3,5),true,(371161/500000)⟩⟩,
   .regular ⟨.polynomial 41,[188, 11, 202],⟨areaIndex (2,5,8),false,(26109/50000)⟩⟩, .regular ⟨.polynomial 27,[209, 206, 11],⟨areaIndex (2,4,8),true,(10047/25000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 207, 11],⟨areaIndex (2,5,8),true,(23317/50000)⟩⟩, .regular ⟨.polynomial 42,[17, 204, 13],⟨areaIndex (3,4,7),true,(86757/200000)⟩⟩,
   .regular ⟨.polynomial 29,[8],⟨areaIndex (1,2,5),true,(119709/250000)⟩⟩, .regular ⟨.polynomial 57,[18],⟨areaIndex (2,3,4),false,(47851/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(47851/62500)⟩, ⟨areaIndex (1,2,5),true,(119709/250000)⟩, ⟨areaIndex (3,4,7),true,(86757/200000)⟩,
   ⟨areaIndex (2,5,8),true,(23317/50000)⟩, ⟨areaIndex (2,4,8),true,(10047/25000)⟩, ⟨areaIndex (2,5,8),false,(26109/50000)⟩,
   ⟨areaIndex (2,3,5),true,(371161/500000)⟩, ⟨areaIndex (2,3,4),true,(711517/1000000)⟩, ⟨areaIndex (1,3,5),true,(335513/500000)⟩,
   ⟨areaIndex (1,2,8),true,(6602/15625)⟩, ⟨areaIndex (1,2,3),true,(119709/250000)⟩, ⟨areaIndex (0,4,8),true,(447961/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[204, 20, 11, 233, 241, 226],⟨areaIndex (1,3,8),true,(119883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[204, 209, 14, 234, 49, 225, 48],⟨areaIndex (1,7,8),true,(135101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 4, 216, 20, 8, 21],⟨areaIndex (2,5,7),true,(29603/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[3, 23, 7, 20, 4, 11, 226],⟨areaIndex (1,5,8),true,(14789/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[4, 24, 8, 21, 198, 214],⟨areaIndex (3,5,8),false,(2111/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[199, 213, 8, 22, 5, 24],⟨areaIndex (2,4,8),false,(441959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[0, 22, 217, 220, 13, 23],⟨areaIndex (2,3,7),true,(47379/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[1, 23, 218, 221, 201, 217, 2],⟨areaIndex (3,5,7),false,(453051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[13, 23, 219, 5, 9, 17],⟨areaIndex (1,2,7),true,(25631/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[14, 24, 220, 6, 28, 3],⟨areaIndex (2,4,7),false,(130021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 25, 217, 218, 16, 3],⟨areaIndex (2,3,8),true,(95641/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[3, 26, 218, 219, 11, 30, 1],⟨areaIndex (2,4,8),false,(42987/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(42987/100000)⟩, ⟨areaIndex (2,3,8),true,(95641/500000)⟩, ⟨areaIndex (2,4,7),false,(130021/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(25631/125000)⟩, ⟨areaIndex (3,5,7),false,(453051/1000000)⟩, ⟨areaIndex (2,3,7),true,(47379/250000)⟩,
   ⟨areaIndex (2,4,8),false,(441959/1000000)⟩, ⟨areaIndex (3,5,8),false,(2111/15625)⟩, ⟨areaIndex (1,5,8),true,(14789/31250)⟩,
   ⟨areaIndex (2,5,7),true,(29603/200000)⟩, ⟨areaIndex (1,7,8),true,(135101/1000000)⟩, ⟨areaIndex (1,3,8),true,(119883/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,3,4, false⟩,[4, 27, 219, 220, 222, 14],⟨areaIndex (3,4,8),true,(64609/500000)⟩⟩, .regular ⟨.polynomial 31,[4, 237, 6],⟨areaIndex (1,2,3),true,(121891/250000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 12, 225],⟨areaIndex (1,2,8),true,(433149/1000000)⟩⟩, .regular ⟨.polynomial 33,[14, 11, 223],⟨areaIndex (1,3,5),true,(686131/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[5, 20, 3],⟨areaIndex (2,3,4),true,(36119/50000)⟩⟩, .regular ⟨.polynomial 34,[5, 231, 228],⟨areaIndex (4,7,8),false,(24387/100000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 229, 33],⟨areaIndex (2,5,8),true,(233627/500000)⟩⟩, .regular ⟨.polynomial 46,[6, 226, 35],⟨areaIndex (3,4,7),true,(219049/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 39, 21, 3, 214],⟨areaIndex (1,2,4),true,(572153/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 232, 6, 235, 9],⟨areaIndex (1,2,7),true,(217491/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[232, 229, 2, 230, 14],⟨areaIndex (3,4,8),true,(16263/125000)⟩⟩, .regular ⟨.polynomial 58,[2, 233, 246, 6, 221],⟨areaIndex (2,4,5),true,(245017/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(245017/1000000)⟩, ⟨areaIndex (3,4,8),true,(16263/125000)⟩, ⟨areaIndex (1,2,7),true,(217491/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(572153/1000000)⟩, ⟨areaIndex (3,4,7),true,(219049/500000)⟩, ⟨areaIndex (2,5,8),true,(233627/500000)⟩,
   ⟨areaIndex (4,7,8),false,(24387/100000)⟩, ⟨areaIndex (2,3,4),true,(36119/50000)⟩, ⟨areaIndex (1,3,5),true,(686131/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(433149/1000000)⟩, ⟨areaIndex (1,2,3),true,(121891/250000)⟩, ⟨areaIndex (3,4,8),true,(64609/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 48,[238, 231, 235, 4, 6],⟨areaIndex (2,3,7),true,(101267/500000)⟩⟩, .regular ⟨.polynomial 38,[29, 232, 236, 2, 7],⟨areaIndex (2,3,8),true,(25359/125000)⟩⟩,
   .regular ⟨.polynomial 38,[30, 233, 237, 3, 219],⟨areaIndex (4,7,8),true,(219839/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 234, 238, 235, 220],⟨areaIndex (5,7,8),true,(231521/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[238, 6, 251, 3, 12, 242, 226],⟨areaIndex (2,5,7),true,(9727/62500)⟩⟩, .regular ⟨.polynomial 56,[3, 33, 6],⟨areaIndex (2,3,4),true,(91857/125000)⟩⟩,
   .regular ⟨.polynomial 27,[244, 241, 3],⟨areaIndex (2,4,8),true,(405839/1000000)⟩⟩, .regular ⟨.polynomial 28,[2, 242, 3],⟨areaIndex (2,5,8),true,(480153/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[8],⟨areaIndex (2,3,4),false,(754983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[0, 10, 2, 7, 0],⟨areaIndex (2,3,8),false,(1369/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[228, 242, 2, 8, 1, 10],⟨areaIndex (2,4,8),false,(415449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[229, 243, 3, 9, 5, 245],⟨areaIndex (3,4,8),true,(26867/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(26867/200000)⟩, ⟨areaIndex (2,4,8),false,(415449/1000000)⟩, ⟨areaIndex (2,3,8),false,(1369/6250)⟩,
   ⟨areaIndex (2,3,4),false,(754983/1000000)⟩, ⟨areaIndex (2,5,8),true,(480153/1000000)⟩, ⟨areaIndex (2,4,8),true,(405839/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(91857/125000)⟩, ⟨areaIndex (2,5,7),true,(9727/62500)⟩, ⟨areaIndex (5,7,8),true,(231521/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(219839/1000000)⟩, ⟨areaIndex (2,3,8),true,(25359/125000)⟩, ⟨areaIndex (2,3,7),true,(101267/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,3,8, true⟩,[1, 9, 247, 250, 2, 0],⟨areaIndex (3,7,8),false,(90903/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(90903/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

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
  exact false_of_endpoints (l := 244) (u := 0)
    (index := areaIndex (3,7,8)) (low := (93/1000))
    (high := (90903/1000000)) hb20
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmpllhlStage1
