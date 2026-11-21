module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLHHL-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhlStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((68303/500000),(136057/500000)), ((66257/500000),(227311/1000000)), ((350089/500000),(813271/1000000)), ((752011/1000000),(52401/62500)), ((66257/500000),(57677/250000)), ((752011/1000000),(52401/62500)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((152363/250000),(166063/250000)), ((35379/100000),(406713/1000000)), ((134453/200000),(380549/500000)), ((137217/200000),(93177/125000)), ((932819/1000000),(1)), ((680741/2000000),(427207/1000000))]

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
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(242313/500000)⟩, ⟨areaIndex (3,4,7),false,(120878144567/250000000000)⟩, ⟨areaIndex (3,4,5),false,(247989/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(3781764283/7812500000)⟩, ⟨areaIndex (2,3,8),false,(6435311769/25000000000)⟩, ⟨areaIndex (2,3,7),false,(246830222481/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(52401/62500)⟩, ⟨areaIndex (2,3,4),false,(6060629533/7812500000)⟩, ⟨areaIndex (1,5,8),false,(39112058673/62500000000)⟩,
   ⟨areaIndex (1,4,7),false,(265869/500000)⟩, ⟨areaIndex (1,3,5),false,(52401/62500)⟩, ⟨areaIndex (1,3,4),false,(433743/500000)⟩,
   ⟨areaIndex (1,2,8),false,(63430894989/125000000000)⟩, ⟨areaIndex (1,2,4),false,(680757/1000000)⟩, ⟨areaIndex (1,2,3),false,(35672347557/62500000000)⟩,
   ⟨areaIndex (0,3,9),false,(996091/2000000)⟩, ⟨areaIndex (0,3,5),false,(70181/100000)⟩, ⟨areaIndex (0,2,8),false,(299549035449/500000000000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(87224199947/250000000000)⟩, ⟨areaIndex (3,4,5),true,(10099/62500)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(439751347539/1000000000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(1751870467/7812500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(3092541483/20000000000)⟩, ⟨areaIndex (2,3,5),true,(752011/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,5,8),true,(490564969929/1000000000000)⟩, ⟨areaIndex (1,5,7),true,(367794594241/1000000000000)⟩,
   ⟨areaIndex (1,4,5),true,(66257/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(752011/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(48115056303/62500000000)⟩, ⟨areaIndex (1,2,9),true,(321899954447/2000000000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(64320469479/100000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(54020018479/200000000000)⟩, ⟨areaIndex (0,2,8),true,(59098263131/125000000000)⟩, ⟨areaIndex (0,2,7),true,(13939259991/62500000000)⟩,
   ⟨areaIndex (0,2,5),true,(168006660833/500000000000)⟩, ⟨areaIndex (0,2,4),true,(17053396197/31250000000)⟩, ⟨areaIndex (0,2,3),true,(56749904209/100000000000)⟩,
   ⟨areaIndex (0,1,9),true,(154430321267/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(41162273199/250000000000)⟩, ⟨areaIndex (0,1,7),true,(14004340061/125000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(66257/500000)⟩, ⟨areaIndex (0,1,3),true,(21815577817/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (242313/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (120878144567/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (247989/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) false false
      [((-1),[4, 11]), ((1),[2, 11]), ((1),[10]), ((-1),[2])] (3781764283/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (6435311769/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,7) true false
      [((1),[9]), ((-1),[2, 9]), ((-1),[3, 8]), ((1),[2, 3])] (246830222481/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (52401/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (6060629533/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (39112058673/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false false
      [((-1),[4, 9]), ((1),[1, 9]), ((1),[8]), ((-1),[1])] (265869/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (52401/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (433743/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (63430894989/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (680757/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (35672347557/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (996091/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (70181/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (299549035449/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (87224199947/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true true
      [((-1),[4, 5]), ((1),[3, 4]), ((1),[5]), ((-1),[])] (10099/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,5,8) false true
      [((-1),[2, 11]), ((-1),[5, 10]), ((1),[2, 5])] (439751347539/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (1751870467/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (3092541483/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (752011/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (490564969929/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (367794594241/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (66257/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (752011/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (48115056303/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true true
      [((-1),[2, 13]), ((1),[1, 13])] (321899954447/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (64320469479/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (54020018479/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (59098263131/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (13939259991/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (168006660833/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (17053396197/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (56749904209/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (154430321267/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (41162273199/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (14004340061/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (66257/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (21815577817/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,5,7) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 9 1 2 3 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 9 1 3 4 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 0 2 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 2 4 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 2 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 1 3 4 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 7 1 3 5 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 8 0 1 3 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 3 9 0 2 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,4,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,3,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,2,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,5,8) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 2 4 0 3 5 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (3,4,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (3,5,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 20, 19],⟨areaIndex (5,7,8),false,(149313/500000)⟩⟩, .regular ⟨.polynomial 1,[48, 24, 45, 29, 18],⟨areaIndex (2,3,7),true,(72829/500000)⟩⟩,
   .regular ⟨.polynomial 2,[31, 27, 0, 28, 9],⟨areaIndex (2,5,7),true,(4133/31250)⟩⟩, .regular ⟨.polynomial 3,[33, 26, 31, 28, 6],⟨areaIndex (2,3,7),true,(1019/6250)⟩⟩,
   .regular ⟨.polynomial 3,[34, 27, 32, 29, 9],⟨areaIndex (2,4,8),true,(319743/1000000)⟩⟩, .regular ⟨.polynomial 4,[58, 25, 46, 40, 21],⟨areaIndex (1,3,8),true,(128561/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[53, 26, 47, 35, 22],⟨areaIndex (2,3,8),true,(87427/500000)⟩⟩, .regular ⟨.polynomial 6,[42, 3, 41, 36, 7],⟨areaIndex (1,2,3),true,(198653/500000)⟩⟩,
   .regular ⟨.polynomial 7,[38, 28, 1, 30, 14],⟨areaIndex (3,4,8),true,(110679/1000000)⟩⟩, .regular ⟨.polynomial 8,[38, 28, 5, 29, 9],⟨areaIndex (2,3,8),true,(87799/500000)⟩⟩,
   .regular ⟨.polynomial 9,[53, 30, 51, 34, 14],⟨areaIndex (0,5,8),true,(41211/125000)⟩⟩, .regular ⟨.polynomial 10,[3, 49, 7, 59, 45, 53, 26],⟨areaIndex (1,2,7),true,(87589/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(87589/500000)⟩, ⟨areaIndex (0,5,8),true,(41211/125000)⟩, ⟨areaIndex (2,3,8),true,(87799/500000)⟩,
   ⟨areaIndex (3,4,8),true,(110679/1000000)⟩, ⟨areaIndex (1,2,3),true,(198653/500000)⟩, ⟨areaIndex (2,3,8),true,(87427/500000)⟩,
   ⟨areaIndex (1,3,8),true,(128561/1000000)⟩, ⟨areaIndex (2,4,8),true,(319743/1000000)⟩, ⟨areaIndex (2,3,7),true,(1019/6250)⟩,
   ⟨areaIndex (2,5,7),true,(4133/31250)⟩, ⟨areaIndex (2,3,7),true,(72829/500000)⟩, ⟨areaIndex (5,7,8),false,(149313/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[48, 50, 33, 60, 46, 51, 21],⟨areaIndex (0,3,9),true,(348467/1000000)⟩⟩, .regular ⟨.polynomial 12,[57, 7, 36, 66, 56, 47, 27],⟨areaIndex (0,7,8),true,(162819/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[39, 8, 37, 50, 9, 48, 28],⟨areaIndex (4,7,8),true,(99243/500000)⟩⟩, .regular ⟨.polynomial 14,[12, 9, 38, 50, 39, 49, 29],⟨areaIndex (5,7,8),true,(223977/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[38, 4, 49, 12, 51, 41, 27],⟨areaIndex (2,5,7),true,(27631/200000)⟩⟩, .regular ⟨.polynomial 16,[52, 40, 37, 5, 11, 0, 25],⟨areaIndex (2,3,7),true,(166173/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[71, 41, 52, 61, 68, 8, 30],⟨areaIndex (0,3,7),true,(165397/1000000)⟩⟩, .regular ⟨.polynomial 18,[63, 37, 42, 6, 5, 46, 36],⟨areaIndex (3,7,9),true,(11399/100000)⟩⟩,
   .regular ⟨.polynomial 19,[64, 6, 43],⟨areaIndex (0,2,8),true,(478847/1000000)⟩⟩, .regular ⟨.polynomial 20,[62, 10, 41],⟨areaIndex (0,3,5),true,(64461/125000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 60, 2],⟨areaIndex (0,3,9),true,(372387/1000000)⟩⟩, .regular ⟨.polynomial 22,[11, 57, 5],⟨areaIndex (1,2,3),true,(434351/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(434351/1000000)⟩, ⟨areaIndex (0,3,9),true,(372387/1000000)⟩, ⟨areaIndex (0,3,5),true,(64461/125000)⟩,
   ⟨areaIndex (0,2,8),true,(478847/1000000)⟩, ⟨areaIndex (3,7,9),true,(11399/100000)⟩, ⟨areaIndex (0,3,7),true,(165397/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(166173/1000000)⟩, ⟨areaIndex (2,5,7),true,(27631/200000)⟩, ⟨areaIndex (5,7,8),true,(223977/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(99243/500000)⟩, ⟨areaIndex (0,7,8),true,(162819/1000000)⟩, ⟨areaIndex (0,3,9),true,(348467/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[30, 14, 44],⟨areaIndex (2,5,8),false,(284909/500000)⟩⟩, .regular ⟨.polynomial 24,[50, 48, 10],⟨areaIndex (2,4,8),true,(192243/500000)⟩⟩,
   .regular ⟨.polynomial 25,[17, 45, 11],⟨areaIndex (3,4,7),true,(80433/200000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (1,2,5),true,(434351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[45, 51, 14, 72, 5, 55, 46],⟨areaIndex (3,7,9),true,(13637/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,4, false⟩,[45, 49, 18, 70, 81, 40, 62],⟨areaIndex (1,4,8),false,(301229/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[46, 50, 19, 71, 81, 40],⟨areaIndex (1,5,8),false,(37743/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[47, 51, 20, 72, 81, 65, 63],⟨areaIndex (1,7,8),true,(4123/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,4, false⟩,[48, 52, 21, 73, 78, 39, 58],⟨areaIndex (2,4,8),false,(468133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[48, 4, 71, 14, 87, 9, 70],⟨areaIndex (1,2,7),true,(89653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[48, 16, 68, 0, 83, 13, 75],⟨areaIndex (0,7,8),true,(17673/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[47, 58, 3, 1, 7, 10],⟨areaIndex (2,5,7),false,(3713/15625)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(3713/15625)⟩, ⟨areaIndex (0,7,8),true,(17673/100000)⟩, ⟨areaIndex (1,2,7),true,(89653/500000)⟩,
   ⟨areaIndex (2,4,8),false,(468133/1000000)⟩, ⟨areaIndex (1,7,8),true,(4123/31250)⟩, ⟨areaIndex (1,5,8),false,(37743/62500)⟩,
   ⟨areaIndex (1,4,8),false,(301229/500000)⟩, ⟨areaIndex (3,7,9),true,(13637/100000)⟩, ⟨areaIndex (1,2,5),true,(434351/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(80433/200000)⟩, ⟨areaIndex (2,4,8),true,(192243/500000)⟩, ⟨areaIndex (2,5,8),false,(284909/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[46, 56, 67, 30, 8, 42],⟨areaIndex (2,5,8),false,(142169/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[44, 10, 62, 19, 91, 90, 89],⟨areaIndex (0,1,7),true,(29117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[45, 11, 63, 20, 67, 64],⟨areaIndex (2,5,7),true,(69093/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[46, 30, 13, 29, 84, 17, 79],⟨areaIndex (0,5,8),true,(67433/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[7, 25, 63, 65, 70, 30],⟨areaIndex (2,3,7),true,(34551/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 25, 64, 2, 67, 8],⟨areaIndex (2,4,7),false,(170527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[42, 26, 61, 62, 71, 1],⟨areaIndex (2,3,8),true,(177463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[43, 27, 62, 63, 50, 69, 1],⟨areaIndex (2,4,8),false,(116929/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[44, 28, 63, 64, 50, 8],⟨areaIndex (2,5,8),false,(562233/1000000)⟩⟩, .regular ⟨.polynomial 27,[86, 5, 65],⟨areaIndex (0,3,5),true,(104633/200000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 80, 5],⟨areaIndex (1,2,3),true,(445061/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 70, 31],⟨areaIndex (2,5,8),true,(455163/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(455163/1000000)⟩, ⟨areaIndex (1,2,3),true,(445061/1000000)⟩, ⟨areaIndex (0,3,5),true,(104633/200000)⟩,
   ⟨areaIndex (2,5,8),false,(562233/1000000)⟩, ⟨areaIndex (2,4,8),false,(116929/250000)⟩, ⟨areaIndex (2,3,8),true,(177463/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(170527/1000000)⟩, ⟨areaIndex (2,3,7),true,(34551/200000)⟩, ⟨areaIndex (0,5,8),true,(67433/200000)⟩,
   ⟨areaIndex (2,5,7),true,(69093/500000)⟩, ⟨areaIndex (0,1,7),true,(29117/250000)⟩, ⟨areaIndex (2,5,8),false,(142169/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 2,[77, 73, 7, 74, 55],⟨areaIndex (2,5,7),true,(17511/125000)⟩⟩, .regular ⟨.polynomial 3,[79, 72, 6, 74, 5],⟨areaIndex (2,3,7),true,(1083/6250)⟩⟩,
   .regular ⟨.polynomial 7,[80, 70, 7, 72, 56],⟨areaIndex (3,4,8),true,(55591/500000)⟩⟩, .regular ⟨.polynomial 8,[80, 70, 1, 71, 51],⟨areaIndex (2,3,8),true,(177563/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[103, 81, 6, 24, 62],⟨areaIndex (0,2,5),true,(354447/1000000)⟩⟩, .regular ⟨.polynomial 10,[6, 91, 3, 101, 87, 95, 68],⟨areaIndex (1,2,7),true,(187271/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[79, 48, 77, 90, 28, 88, 68],⟨areaIndex (4,7,8),true,(41807/200000)⟩⟩, .regular ⟨.polynomial 14,[6, 49, 78, 90, 7, 89, 69],⟨areaIndex (5,7,8),true,(57063/250000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 30, 76, 102, 97, 82, 63],⟨areaIndex (0,5,8),true,(87899/250000)⟩⟩, .regular ⟨.polynomial 15,[79, 3, 90, 7, 92, 82, 68],⟨areaIndex (2,5,7),true,(35493/250000)⟩⟩,
   .regular ⟨.polynomial 16,[93, 81, 78, 4, 52, 0, 27],⟨areaIndex (2,3,7),true,(1399/8000)⟩⟩, .regular ⟨.polynomial 20,[100, 2, 79],⟨areaIndex (0,3,5),true,(134399/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(134399/250000)⟩, ⟨areaIndex (2,3,7),true,(1399/8000)⟩, ⟨areaIndex (2,5,7),true,(35493/250000)⟩,
   ⟨areaIndex (0,5,8),true,(87899/250000)⟩, ⟨areaIndex (5,7,8),true,(57063/250000)⟩, ⟨areaIndex (4,7,8),true,(41807/200000)⟩,
   ⟨areaIndex (1,2,7),true,(187271/1000000)⟩, ⟨areaIndex (0,2,5),true,(354447/1000000)⟩, ⟨areaIndex (2,3,8),true,(177563/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(55591/500000)⟩, ⟨areaIndex (2,3,7),true,(1083/6250)⟩, ⟨areaIndex (2,5,7),true,(17511/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 22,[6, 94, 1],⟨areaIndex (1,2,3),true,(227573/500000)⟩⟩, .regular ⟨.polynomial 24,[86, 84, 6],⟨areaIndex (2,4,8),true,(79007/200000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 85, 6],⟨areaIndex (2,5,8),true,(57903/125000)⟩⟩, .regular ⟨.polynomial 25,[12, 82, 8],⟨areaIndex (3,4,7),true,(413217/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (1,2,5),true,(227573/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,1,4, false⟩,[82, 88, 30, 109, 117, 78, 35],⟨areaIndex (1,4,7),false,(262681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[82, 86, 9, 107, 28, 100, 98],⟨areaIndex (1,7,8),true,(33131/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[81, 8, 101, 13, 100, 93, 89],⟨areaIndex (4,5,7),true,(78499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[80, 91, 1, 14, 3, 23],⟨areaIndex (2,5,7),false,(114473/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[76, 5, 94, 10, 123, 122, 121],⟨areaIndex (0,1,7),true,(116911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[77, 6, 95, 11, 5, 105, 103],⟨areaIndex (1,5,7),true,(189317/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[78, 20, 9, 19, 18, 11, 111],⟨areaIndex (0,5,8),true,(356869/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(356869/1000000)⟩, ⟨areaIndex (1,5,7),true,(189317/500000)⟩, ⟨areaIndex (0,1,7),true,(116911/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(114473/500000)⟩, ⟨areaIndex (4,5,7),true,(78499/500000)⟩, ⟨areaIndex (1,7,8),true,(33131/250000)⟩,
   ⟨areaIndex (1,4,7),false,(262681/500000)⟩, ⟨areaIndex (1,2,5),true,(227573/500000)⟩, ⟨areaIndex (3,4,7),true,(413217/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(57903/125000)⟩, ⟨areaIndex (2,4,8),true,(79007/200000)⟩, ⟨areaIndex (1,2,3),true,(227573/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[78, 92, 9, 20, 102, 94],⟨areaIndex (3,4,8),true,(111201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[28, 17, 96, 15, 99, 29],⟨areaIndex (2,4,7),false,(81689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[74, 18, 93, 94, 103, 15],⟨areaIndex (2,3,8),true,(177869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[75, 19, 94, 95, 82, 101, 1],⟨areaIndex (2,4,8),false,(58293/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[76, 20, 95, 96, 82, 7],⟨areaIndex (2,5,8),false,(280283/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,7, true⟩,[77, 21, 96, 97, 78, 9],⟨areaIndex (4,7,8),false,(66953/250000)⟩⟩,
   .regular ⟨.polynomial 27,[119, 6, 98],⟨areaIndex (0,3,5),true,(542869/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 98, 24],⟨areaIndex (3,4,7),true,(103309/250000)⟩⟩,
   .regular ⟨.polynomial 7,[110, 100, 5, 102, 86],⟨areaIndex (3,4,8),true,(5563/50000)⟩⟩, .regular ⟨.polynomial 30,[132, 110, 2, 16, 91],⟨areaIndex (0,2,5),true,(378119/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[107, 101, 105, 2, 4],⟨areaIndex (2,3,7),true,(87897/500000)⟩⟩, .regular ⟨.polynomial 10,[22, 121, 0, 131, 117, 125, 98],⟨areaIndex (1,2,7),true,(94967/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(94967/500000)⟩, ⟨areaIndex (2,3,7),true,(87897/500000)⟩, ⟨areaIndex (0,2,5),true,(378119/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(5563/50000)⟩, ⟨areaIndex (3,4,7),true,(103309/250000)⟩, ⟨areaIndex (0,3,5),true,(542869/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(66953/250000)⟩, ⟨areaIndex (2,5,8),false,(280283/500000)⟩, ⟨areaIndex (2,4,8),false,(58293/125000)⟩,
   ⟨areaIndex (2,3,8),true,(177869/1000000)⟩, ⟨areaIndex (2,4,7),false,(81689/500000)⟩, ⟨areaIndex (3,4,8),true,(111201/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[109, 78, 107, 120, 22, 118, 98],⟨areaIndex (4,7,8),true,(105377/500000)⟩⟩, .regular ⟨.polynomial 14,[27, 79, 108, 120, 22, 119, 99],⟨areaIndex (5,7,8),true,(22999/100000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 24, 106, 132, 127, 112, 93],⟨areaIndex (0,5,8),true,(46093/125000)⟩⟩, .regular ⟨.polynomial 15,[109, 3, 120, 4, 122, 112, 98],⟨areaIndex (2,5,7),true,(35713/250000)⟩⟩,
   .regular ⟨.polynomial 20,[129, 1, 108],⟨areaIndex (0,3,5),true,(69343/125000)⟩⟩, .regular ⟨.polynomial 22,[5, 123, 6],⟨areaIndex (1,2,3),true,(57341/125000)⟩⟩,
   .regular ⟨.polynomial 24,[115, 113, 5],⟨areaIndex (2,4,8),true,(198377/500000)⟩⟩, .regular ⟨.polynomial 32,[3, 114, 5],⟨areaIndex (2,5,8),true,(232921/500000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 111, 7],⟨areaIndex (3,4,7),true,(207507/500000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (1,2,5),true,(57341/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[110, 114, 7, 135, 24, 128, 23],⟨areaIndex (1,7,8),true,(134019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[109, 12, 129, 11, 128, 121, 117],⟨areaIndex (4,5,7),true,(157133/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(157133/1000000)⟩, ⟨areaIndex (1,7,8),true,(134019/1000000)⟩, ⟨areaIndex (1,2,5),true,(57341/125000)⟩,
   ⟨areaIndex (3,4,7),true,(207507/500000)⟩, ⟨areaIndex (2,5,8),true,(232921/500000)⟩, ⟨areaIndex (2,4,8),true,(198377/500000)⟩,
   ⟨areaIndex (1,2,3),true,(57341/125000)⟩, ⟨areaIndex (0,3,5),true,(69343/125000)⟩, ⟨areaIndex (2,5,7),true,(35713/250000)⟩,
   ⟨areaIndex (0,5,8),true,(46093/125000)⟩, ⟨areaIndex (5,7,8),true,(22999/100000)⟩, ⟨areaIndex (4,7,8),true,(105377/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[108, 119, 1, 12, 2, 19],⟨areaIndex (2,5,7),false,(14107/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[104, 4, 122, 14, 151, 150, 149],⟨areaIndex (0,1,7),true,(58479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[105, 5, 123, 15, 4, 133, 131],⟨areaIndex (1,5,7),true,(381297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[106, 18, 8, 24, 17, 10, 139],⟨areaIndex (0,5,8),true,(74009/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[23, 14, 123, 12, 126, 24],⟨areaIndex (2,4,7),false,(80221/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[101, 15, 120, 121, 130, 18],⟨areaIndex (2,3,8),true,(89023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[102, 16, 121, 122, 109, 128, 1],⟨areaIndex (2,4,8),false,(465781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[103, 17, 122, 123, 109, 6],⟨areaIndex (2,5,8),false,(279973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,4,7, true⟩,[104, 18, 123, 124, 105, 8],⟨areaIndex (4,7,8),false,(267787/1000000)⟩⟩, .regular ⟨.polynomial 27,[146, 5, 125],⟨areaIndex (0,3,5),true,(111209/200000)⟩⟩,
   .regular ⟨.polynomial 7,[136, 126, 4, 128, 112],⟨areaIndex (3,4,8),true,(55647/500000)⟩⟩, .regular ⟨.polynomial 34,[132, 126, 130, 14, 2],⟨areaIndex (2,3,7),true,(44107/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(44107/250000)⟩, ⟨areaIndex (3,4,8),true,(55647/500000)⟩, ⟨areaIndex (0,3,5),true,(111209/200000)⟩,
   ⟨areaIndex (4,7,8),false,(267787/1000000)⟩, ⟨areaIndex (2,5,8),false,(279973/500000)⟩, ⟨areaIndex (2,4,8),false,(465781/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(89023/500000)⟩, ⟨areaIndex (2,4,7),false,(80221/500000)⟩, ⟨areaIndex (0,5,8),true,(74009/200000)⟩,
   ⟨areaIndex (1,5,7),true,(381297/1000000)⟩, ⟨areaIndex (0,1,7),true,(58479/500000)⟩, ⟨areaIndex (2,5,7),false,(14107/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 10,[18, 146, 0, 156, 142, 150, 123],⟨areaIndex (1,2,7),true,(190799/1000000)⟩⟩, .regular ⟨.polynomial 13,[134, 103, 132, 145, 18, 143, 123],⟨areaIndex (4,7,8),true,(105517/500000)⟩⟩,
   .regular ⟨.polynomial 14,[22, 104, 133, 145, 18, 144, 124],⟨areaIndex (5,7,8),true,(46123/200000)⟩⟩, .regular ⟨.polynomial 31,[5, 20, 131, 157, 152, 137, 118],⟨areaIndex (0,5,8),true,(188343/500000)⟩⟩,
   .regular ⟨.polynomial 15,[134, 3, 145, 4, 147, 137, 123],⟨areaIndex (2,5,7),true,(14311/100000)⟩⟩, .regular ⟨.polynomial 20,[154, 1, 133],⟨areaIndex (0,3,5),true,(281343/500000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 148, 6],⟨areaIndex (1,2,3),true,(460227/1000000)⟩⟩, .regular ⟨.polynomial 24,[140, 138, 5],⟨areaIndex (2,4,8),true,(198517/500000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 139, 5],⟨areaIndex (2,5,8),true,(18669/40000)⟩⟩, .regular ⟨.polynomial 25,[10, 136, 7],⟨areaIndex (3,4,7),true,(12979/31250)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (1,2,5),true,(460227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[135, 139, 7, 160, 21, 153, 20],⟨areaIndex (1,7,8),true,(67189/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(67189/500000)⟩, ⟨areaIndex (1,2,5),true,(460227/1000000)⟩, ⟨areaIndex (3,4,7),true,(12979/31250)⟩,
   ⟨areaIndex (2,5,8),true,(18669/40000)⟩, ⟨areaIndex (2,4,8),true,(198517/500000)⟩, ⟨areaIndex (1,2,3),true,(460227/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(281343/500000)⟩, ⟨areaIndex (2,5,7),true,(14311/100000)⟩, ⟨areaIndex (0,5,8),true,(188343/500000)⟩,
   ⟨areaIndex (5,7,8),true,(46123/200000)⟩, ⟨areaIndex (4,7,8),true,(105517/500000)⟩, ⟨areaIndex (1,2,7),true,(190799/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[134, 12, 154, 11, 153, 146, 142],⟨areaIndex (4,5,7),true,(157177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[133, 144, 1, 12, 2, 17],⟨areaIndex (2,5,7),false,(224699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[129, 4, 147, 14, 176, 175, 174],⟨areaIndex (0,1,7),true,(11699/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[130, 5, 148, 15, 4, 158, 156],⟨areaIndex (1,5,7),true,(47779/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[20, 13, 147, 11, 150, 21],⟨areaIndex (2,4,7),false,(31869/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[125, 14, 144, 145, 154, 17],⟨areaIndex (2,3,8),true,(178167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[126, 15, 145, 146, 133, 152, 1],⟨areaIndex (2,4,8),false,(46557/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[127, 16, 146, 147, 133, 5],⟨areaIndex (2,5,8),false,(559751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,4,7, true⟩,[128, 17, 147, 148, 129, 7],⟨areaIndex (4,7,8),false,(133889/500000)⟩⟩, .regular ⟨.polynomial 7,[159, 149, 3, 151, 135],⟨areaIndex (3,4,8),true,(55659/500000)⟩⟩,
   .regular ⟨.polynomial 34,[155, 149, 153, 12, 1],⟨areaIndex (2,3,7),true,(176543/1000000)⟩⟩, .regular ⟨.polynomial 10,[16, 169, 0, 179, 165, 173, 146],⟨areaIndex (1,2,7),true,(38223/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(38223/200000)⟩, ⟨areaIndex (2,3,7),true,(176543/1000000)⟩, ⟨areaIndex (3,4,8),true,(55659/500000)⟩,
   ⟨areaIndex (4,7,8),false,(133889/500000)⟩, ⟨areaIndex (2,5,8),false,(559751/1000000)⟩, ⟨areaIndex (2,4,8),false,(46557/100000)⟩,
   ⟨areaIndex (2,3,8),true,(178167/1000000)⟩, ⟨areaIndex (2,4,7),false,(31869/200000)⟩, ⟨areaIndex (1,5,7),true,(47779/125000)⟩,
   ⟨areaIndex (0,1,7),true,(11699/100000)⟩, ⟨areaIndex (2,5,7),false,(224699/1000000)⟩, ⟨areaIndex (4,5,7),true,(157177/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 13,[157, 126, 155, 168, 16, 166, 146],⟨areaIndex (4,7,8),true,(5277/25000)⟩⟩, .regular ⟨.polynomial 14,[20, 127, 156, 168, 16, 167, 147],⟨areaIndex (5,7,8),true,(230817/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 18, 154, 180, 175, 160, 141],⟨areaIndex (0,5,8),true,(76057/200000)⟩⟩, .regular ⟨.polynomial 15,[157, 3, 168, 4, 170, 160, 146],⟨areaIndex (2,5,7),true,(71593/500000)⟩⟩,
   .regular ⟨.polynomial 20,[177, 1, 156],⟨areaIndex (0,3,5),true,(113257/200000)⟩⟩, .regular ⟨.polynomial 22,[5, 171, 6],⟨areaIndex (1,2,3),true,(230329/500000)⟩⟩,
   .regular ⟨.polynomial 24,[163, 161, 5],⟨areaIndex (2,4,8),true,(9927/25000)⟩⟩, .regular ⟨.polynomial 32,[3, 162, 5],⟨areaIndex (2,5,8),true,(467003/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 159, 7],⟨areaIndex (3,4,7),true,(207699/500000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (1,2,5),true,(230329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[158, 162, 7, 183, 19, 176, 18],⟨areaIndex (1,7,8),true,(67253/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[157, 12, 177, 11, 176, 169, 165],⟨areaIndex (4,5,7),true,(157193/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(157193/1000000)⟩, ⟨areaIndex (1,7,8),true,(67253/500000)⟩, ⟨areaIndex (1,2,5),true,(230329/500000)⟩,
   ⟨areaIndex (3,4,7),true,(207699/500000)⟩, ⟨areaIndex (2,5,8),true,(467003/1000000)⟩, ⟨areaIndex (2,4,8),true,(9927/25000)⟩,
   ⟨areaIndex (1,2,3),true,(230329/500000)⟩, ⟨areaIndex (0,3,5),true,(113257/200000)⟩, ⟨areaIndex (2,5,7),true,(71593/500000)⟩,
   ⟨areaIndex (0,5,8),true,(76057/200000)⟩, ⟨areaIndex (5,7,8),true,(230817/1000000)⟩, ⟨areaIndex (4,7,8),true,(5277/25000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[156, 167, 1, 12, 2, 16],⟨areaIndex (2,5,7),false,(224371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[152, 4, 170, 14, 199, 198, 197],⟨areaIndex (0,1,7),true,(29249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[153, 5, 171, 15, 4, 181, 179],⟨areaIndex (1,5,7),true,(95623/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[19, 13, 170, 11, 173, 20],⟨areaIndex (2,4,7),false,(158981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[148, 14, 167, 168, 177, 17],⟨areaIndex (2,3,8),true,(17819/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[149, 15, 168, 169, 156, 175, 1],⟨areaIndex (2,4,8),false,(931/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[150, 16, 169, 170, 156, 5],⟨areaIndex (2,5,8),false,(69961/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,4,7, true⟩,[151, 17, 170, 171, 152, 7],⟨areaIndex (4,7,8),false,(10711/40000)⟩⟩,
   .regular ⟨.polynomial 7,[182, 172, 3, 174, 158],⟨areaIndex (3,4,8),true,(55661/500000)⟩⟩, .regular ⟨.polynomial 34,[178, 172, 176, 12, 1],⟨areaIndex (2,3,7),true,(176569/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 192, 0, 202, 188, 196, 169],⟨areaIndex (1,2,7),true,(191203/1000000)⟩⟩, .regular ⟨.polynomial 13,[180, 149, 178, 191, 16, 189, 169],⟨areaIndex (4,7,8),true,(211087/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(211087/1000000)⟩, ⟨areaIndex (1,2,7),true,(191203/1000000)⟩, ⟨areaIndex (2,3,7),true,(176569/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(55661/500000)⟩, ⟨areaIndex (4,7,8),false,(10711/40000)⟩, ⟨areaIndex (2,5,8),false,(69961/125000)⟩,
   ⟨areaIndex (2,4,8),false,(931/2000)⟩, ⟨areaIndex (2,3,8),true,(17819/100000)⟩, ⟨areaIndex (2,4,7),false,(158981/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(95623/250000)⟩, ⟨areaIndex (0,1,7),true,(29249/250000)⟩, ⟨areaIndex (2,5,7),false,(224371/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 14,[20, 150, 179, 191, 16, 190, 170],⟨areaIndex (5,7,8),true,(230879/1000000)⟩⟩, .regular ⟨.polynomial 31,[20, 18, 177, 203, 198, 183, 164],⟨areaIndex (0,5,8),true,(382161/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[180, 3, 191, 4, 193, 183, 169],⟨areaIndex (2,5,7),true,(143207/1000000)⟩⟩, .regular ⟨.polynomial 20,[200, 1, 179],⟨areaIndex (0,3,5),true,(568161/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 194, 6],⟨areaIndex (1,2,3),true,(115193/250000)⟩⟩, .regular ⟨.polynomial 24,[186, 184, 5],⟨areaIndex (2,4,8),true,(397087/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 185, 5],⟨areaIndex (2,5,8),true,(233543/500000)⟩⟩, .regular ⟨.polynomial 25,[10, 182, 7],⟨areaIndex (3,4,7),true,(415409/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (1,2,5),true,(115193/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[181, 185, 7, 206, 19, 199, 18],⟨areaIndex (1,7,8),true,(134541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[180, 12, 200, 11, 199, 192, 188],⟨areaIndex (4,5,7),true,(78599/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[179, 190, 1, 12, 2, 16],⟨areaIndex (2,5,7),false,(224277/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(224277/1000000)⟩, ⟨areaIndex (4,5,7),true,(78599/500000)⟩, ⟨areaIndex (1,7,8),true,(134541/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(115193/250000)⟩, ⟨areaIndex (3,4,7),true,(415409/1000000)⟩, ⟨areaIndex (2,5,8),true,(233543/500000)⟩,
   ⟨areaIndex (2,4,8),true,(397087/1000000)⟩, ⟨areaIndex (1,2,3),true,(115193/250000)⟩, ⟨areaIndex (0,3,5),true,(568161/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(143207/1000000)⟩, ⟨areaIndex (0,5,8),true,(382161/1000000)⟩, ⟨areaIndex (5,7,8),true,(230879/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[175, 4, 193, 14, 222, 221, 220],⟨areaIndex (0,1,7),true,(116997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[176, 5, 194, 15, 4, 204, 202],⟨areaIndex (1,5,7),true,(191279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[19, 13, 193, 11, 196, 20],⟨areaIndex (2,4,7),false,(31773/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[171, 14, 190, 191, 200, 17],⟨areaIndex (2,3,8),true,(35639/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[172, 15, 191, 192, 179, 198, 1],⟨areaIndex (2,4,8),false,(232739/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[173, 16, 192, 193, 179, 5],⟨areaIndex (2,5,8),false,(55967/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,4,7, true⟩,[174, 17, 193, 194, 175, 7],⟨areaIndex (4,7,8),false,(133887/500000)⟩⟩, .regular ⟨.polynomial 7,[205, 195, 3, 197, 181],⟨areaIndex (3,4,8),true,(111323/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[201, 195, 199, 12, 1],⟨areaIndex (2,3,7),true,(88287/500000)⟩⟩, .regular ⟨.polynomial 10,[16, 215, 0, 225, 211, 219, 192],⟨areaIndex (1,2,7),true,(95613/500000)⟩⟩,
   .regular ⟨.polynomial 13,[203, 172, 201, 214, 16, 212, 192],⟨areaIndex (4,7,8),true,(13193/62500)⟩⟩, .regular ⟨.polynomial 14,[20, 173, 202, 214, 16, 213, 193],⟨areaIndex (5,7,8),true,(115449/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(115449/500000)⟩, ⟨areaIndex (4,7,8),true,(13193/62500)⟩, ⟨areaIndex (1,2,7),true,(95613/500000)⟩,
   ⟨areaIndex (2,3,7),true,(88287/500000)⟩, ⟨areaIndex (3,4,8),true,(111323/1000000)⟩, ⟨areaIndex (4,7,8),false,(133887/500000)⟩,
   ⟨areaIndex (2,5,8),false,(55967/100000)⟩, ⟨areaIndex (2,4,8),false,(232739/500000)⟩, ⟨areaIndex (2,3,8),true,(35639/200000)⟩,
   ⟨areaIndex (2,4,7),false,(31773/200000)⟩, ⟨areaIndex (1,5,7),true,(191279/500000)⟩, ⟨areaIndex (0,1,7),true,(116997/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 31,[20, 18, 200, 226, 221, 206, 187],⟨areaIndex (0,5,8),true,(191563/500000)⟩⟩, .regular ⟨.polynomial 15,[203, 3, 214, 4, 216, 206, 192],⟨areaIndex (2,5,7),true,(35803/250000)⟩⟩,
   .regular ⟨.polynomial 20,[223, 1, 202],⟨areaIndex (0,3,5),true,(284563/500000)⟩⟩, .regular ⟨.polynomial 22,[5, 217, 6],⟨areaIndex (1,2,3),true,(288/625)⟩⟩,
   .regular ⟨.polynomial 24,[209, 207, 5],⟨areaIndex (2,4,8),true,(12409/31250)⟩⟩, .regular ⟨.polynomial 32,[3, 208, 5],⟨areaIndex (2,5,8),true,(46711/100000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 205, 7],⟨areaIndex (3,4,7),true,(415411/1000000)⟩⟩, .regular ⟨.polynomial 25,[188, 206, 8],⟨areaIndex (3,4,8),false,(7177/40000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(288/625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[205, 209, 8, 230, 20, 223, 19],⟨areaIndex (1,7,8),true,(2691/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[202, 213, 0, 12, 1, 16],⟨areaIndex (2,5,7),false,(56063/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[17, 11, 214, 9, 217, 18],⟨areaIndex (2,4,7),false,(158831/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(158831/1000000)⟩, ⟨areaIndex (2,5,7),false,(56063/250000)⟩, ⟨areaIndex (1,7,8),true,(2691/20000)⟩,
   ⟨areaIndex (1,2,5),true,(288/625)⟩, ⟨areaIndex (3,4,8),false,(7177/40000)⟩, ⟨areaIndex (3,4,7),true,(415411/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(46711/100000)⟩, ⟨areaIndex (2,4,8),true,(12409/31250)⟩, ⟨areaIndex (1,2,3),true,(288/625)⟩,
   ⟨areaIndex (0,3,5),true,(284563/500000)⟩, ⟨areaIndex (2,5,7),true,(35803/250000)⟩, ⟨areaIndex (0,5,8),true,(191563/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[193, 13, 211, 16, 214, 192],⟨areaIndex (3,5,8),false,(148759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[193, 13, 212, 213, 200, 219, 1],⟨areaIndex (2,4,8),false,(465471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[194, 14, 213, 214, 200, 3],⟨areaIndex (2,5,8),false,(279833/500000)⟩⟩, .regular ⟨.polynomial 34,[220, 214, 218, 8, 20],⟨areaIndex (2,3,7),true,(7063/40000)⟩⟩,
   .regular ⟨.polynomial 10,[12, 234, 0, 244, 230, 238, 211],⟨areaIndex (1,2,7),true,(2988/15625)⟩⟩, .regular ⟨.polynomial 14,[15, 191, 220, 232, 11, 231, 211],⟨areaIndex (5,7,8),true,(230903/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 13, 218, 244, 239, 224, 205],⟨areaIndex (0,5,8),true,(383621/1000000)⟩⟩, .regular ⟨.polynomial 15,[221, 2, 232, 3, 234, 224, 210],⟨areaIndex (2,5,7),true,(143213/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[241, 1, 220],⟨areaIndex (0,3,5),true,(569621/1000000)⟩⟩, .regular ⟨.polynomial 22,[4, 235, 5],⟨areaIndex (1,2,3),true,(460807/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 225, 4],⟨areaIndex (2,5,8),true,(116779/250000)⟩⟩, .regular ⟨.polynomial 26,[1],⟨areaIndex (1,2,5),true,(460807/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(460807/1000000)⟩, ⟨areaIndex (2,5,8),true,(116779/250000)⟩, ⟨areaIndex (1,2,3),true,(460807/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(569621/1000000)⟩, ⟨areaIndex (2,5,7),true,(143213/1000000)⟩, ⟨areaIndex (0,5,8),true,(383621/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(230903/1000000)⟩, ⟨areaIndex (1,2,7),true,(2988/15625)⟩, ⟨areaIndex (2,3,7),true,(7063/40000)⟩,
   ⟨areaIndex (2,5,8),false,(279833/500000)⟩, ⟨areaIndex (2,4,8),false,(465471/1000000)⟩, ⟨areaIndex (3,5,8),false,(148759/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[211, 17, 229, 8, 0, 239, 237],⟨areaIndex (1,5,7),true,(382577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 7, 228, 5, 231, 11],⟨areaIndex (2,4,7),false,(158821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[206, 8, 225, 226, 213, 232, 0],⟨areaIndex (2,4,8),false,(465469/1000000)⟩⟩, .regular ⟨.polynomial 10,[5, 245, 11, 255, 241, 249, 222],⟨areaIndex (1,2,7),true,(191233/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 202, 231, 243, 5, 242, 222],⟨areaIndex (5,7,8),true,(28863/125000)⟩⟩, .regular ⟨.polynomial 31,[8, 24, 229, 255, 250, 235, 216],⟨areaIndex (0,5,8),true,(191937/500000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 244, 14],⟨areaIndex (1,2,3),true,(57601/125000)⟩⟩, .regular ⟨.polynomial 35,[231, 230, 2],⟨areaIndex (3,5,7),true,(52113/125000)⟩⟩,
   .regular ⟨.polynomial 26,[1],⟨areaIndex (1,2,5),true,(57601/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[229, 233, 3, 254, 44, 247, 8],⟨areaIndex (1,7,8),true,(134553/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 240, 1, 244, 220],⟨areaIndex (1,2,4),true,(12617/25000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(12617/25000)⟩, ⟨areaIndex (1,7,8),true,(134553/1000000)⟩, ⟨areaIndex (1,2,5),true,(57601/125000)⟩,
   ⟨areaIndex (3,5,7),true,(52113/125000)⟩, ⟨areaIndex (1,2,3),true,(57601/125000)⟩, ⟨areaIndex (0,5,8),true,(191937/500000)⟩,
   ⟨areaIndex (5,7,8),true,(28863/125000)⟩, ⟨areaIndex (1,2,7),true,(191233/1000000)⟩, ⟨areaIndex (2,4,8),false,(465469/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(158821/1000000)⟩, ⟨areaIndex (1,5,7),true,(382577/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),false,(35672347557/62500000000)⟩, ⟨areaIndex (1,2,4),true,(12617/25000)⟩, ⟨areaIndex (1,2,4),false,(680757/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(321899954447/2000000000000)⟩, ⟨areaIndex (1,3,4),true,(48115056303/62500000000)⟩, ⟨areaIndex (1,3,4),false,(433743/500000)⟩,
   ⟨areaIndex (1,3,5),false,(52401/62500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(128561/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(66257/500000)⟩, ⟨areaIndex (1,4,7),false,(262681/500000)⟩, ⟨areaIndex (1,4,8),false,(301229/500000)⟩,
   ⟨areaIndex (1,7,8),true,(134553/1000000)⟩, ⟨areaIndex (2,3,4),false,(6060629533/7812500000)⟩, ⟨areaIndex (2,3,5),false,(52401/62500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(12409/31250)⟩,
   ⟨areaIndex (2,4,8),false,(465469/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(10099/62500)⟩,
   ⟨areaIndex (3,4,5),false,(247989/1000000)⟩, ⟨areaIndex (3,4,8),true,(111323/1000000)⟩, ⟨areaIndex (3,4,8),false,(7177/40000)⟩,
   ⟨areaIndex (3,5,7),true,(52113/125000)⟩, ⟨areaIndex (3,5,7),false,(242313/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),false,(148759/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(13193/62500)⟩,
   ⟨areaIndex (4,7,8),false,(133887/500000)⟩, ⟨areaIndex (5,7,8),true,(28863/125000)⟩, ⟨areaIndex (5,7,8),false,(149313/500000)⟩]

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
  have hsub : exported.all (state17.contains) = true := by decide +kernel
  intro e he
  exact hb18 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhhlStage2
