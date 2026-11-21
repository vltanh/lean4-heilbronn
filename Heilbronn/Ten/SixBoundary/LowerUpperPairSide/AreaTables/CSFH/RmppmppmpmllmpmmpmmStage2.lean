module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLLmpmmpmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmmpmmStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((131581/1000000),(14119/62500)), ((26993/200000),(24263/62500)), ((347/500),(1341/1600)), ((82417/100000),(905169/1000000)), ((347/500),(1341/1600)), ((919357/1000000),(1)), ((3771/20000),(486217/1000000)), ((112341/500000),(7247/15625)), ((132311/250000),(745487/1000000)), ((275031/1000000),(61517/125000)), ((6247/31250),(679461/2000000)), ((825689/1000000),(888043/1000000)), ((917571/1000000),(1)), ((66061/500000),(211761/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false,
   Bracket.fact (0,3,6) false, Bracket.fact (1,4,6) true, Bracket.fact (6,7,9) false,
   Bracket.fact (0,6,9) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (2,4,6) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (3,5,6) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) false, Bracket.fact (4,6,9) true, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true, Bracket.fact (6,8,9) false,
   Bracket.fact (3,6,7) true, Bracket.fact (0,6,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(780863824499/1000000000000)⟩, ⟨areaIndex (2,8,9),false,(2940401727/7812500000)⟩, ⟨areaIndex (2,4,5),false,(1341/1600)⟩,
   ⟨areaIndex (1,8,9),false,(759608405947/1000000000000)⟩, ⟨areaIndex (1,3,9),false,(133742542329/200000000000)⟩, ⟨areaIndex (0,8,9),false,(23636057873/31250000000)⟩,
   ⟨areaIndex (0,7,8),false,(267628179097/500000000000)⟩, ⟨areaIndex (0,6,9),false,(6642499889/20000000000)⟩, ⟨areaIndex (0,5,9),false,(868419/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(647395075053/1000000000000)⟩, ⟨areaIndex (0,4,9),false,(434021773/500000000)⟩, ⟨areaIndex (0,3,9),false,(773047/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(91451245411/200000000000)⟩, ⟨areaIndex (0,2,5),false,(1164549879/1600000000)⟩, ⟨areaIndex (0,2,4),false,(1341/1600)⟩,
   ⟨areaIndex (0,2,3),false,(254468153/320000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,8,9),true,(279/1000)⟩,
   ⟨areaIndex (6,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(21961852841/100000000000)⟩,
   ⟨areaIndex (3,5,9),true,(612409/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(158613931/1600000000)⟩,
   ⟨areaIndex (3,4,6),true,(30041966887/250000000000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(1343325433/1600000000)⟩, ⟨areaIndex (2,3,4),true,(259/1600)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(1057805002491/2000000000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(55150290319/62500000000)⟩,
   ⟨areaIndex (1,3,4),true,(204541079027/1000000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(347/500)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(91751459883/250000000000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(147607184767/400000000000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(693453/1000000)⟩, ⟨areaIndex (0,3,4),true,(65531847/320000000)⟩, ⟨areaIndex (0,2,9),true,(121110363751/1000000000000)⟩,
   ⟨areaIndex (0,2,7),true,(9603279661/62500000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (780863824499/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (2940401727/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (1341/1600) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (759608405947/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (133742542329/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (23636057873/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,7,8) true false
      [((1),[8, 11]), ((-1),[0, 8]), ((-1),[9, 10]), ((1),[0, 10])] (267628179097/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,6,9) false false
      [((-1),[6, 13]), ((1),[0, 6]), ((1),[7, 12]), ((-1),[0, 12])] (6642499889/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (868419/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (647395075053/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (434021773/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (773047/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,7) false false
      [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8])] (91451245411/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (1164549879/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (1341/1600) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (254468153/320000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,7,8) false true
      [((1),[8, 11]), ((-1),[3, 8]), ((-1),[11]), ((-1),[9, 10]), ((1),[9]), ((1),[3, 10])] (21961852841/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (612409/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,9) true true
      [((-1),[4, 13]), ((1),[3, 4]), ((1),[13]), ((1),[12]), ((-1),[]), ((-1),[3, 12])] (158613931/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,6) true true
      [((-1),[4, 7]), ((1),[3, 4]), ((1),[7]), ((1),[6]), ((-1),[]), ((-1),[3, 6])] (30041966887/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (1343325433/1600000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (259/1600) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (1057805002491/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (55150290319/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (204541079027/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (91751459883/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,8) true true
      [((-1),[11]), ((1),[0]), ((1),[3, 10]), ((-1),[0, 10])] (147607184767/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (693453/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (65531847/320000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (121110363751/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (9603279661/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,7) 6

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,3,9) 6

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,8,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (3,5,7) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,6,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,3,5,6,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,3,6,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨0,3,6,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨6,0,5,7,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,0,3,5,6⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,0,3,6,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,2,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,3,6,7⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,0,5,7,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 2 1 3 4 6

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 2 3 6 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 9 2 5 7 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 3 5 6 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 3 6 7 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 5 0 3 6 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 7 0 3 4 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 9 0 6 7 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 6 9 0 2 3 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,3,6,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,5,6,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,5,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,6,7,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32]

theorem clauses_hold (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 53, 47],⟨areaIndex (3,6,7),false,(271257/1000000)⟩⟩, .regular ⟨.polynomial 1,[12, 54, 47],⟨areaIndex (3,6,9),false,(587047/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 32, 31],⟨areaIndex (7,8,9),false,(47593/250000)⟩⟩, .regular ⟨.polynomial 3,[28, 26, 24],⟨areaIndex (3,5,7),true,(202809/500000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 54, 63, 60, 19],⟨areaIndex (0,1,9),true,(61827/500000)⟩⟩, .regular ⟨.polynomial 5,[63, 52, 62, 58, 17],⟨areaIndex (0,2,6),true,(172401/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 53, 59, 55, 18],⟨areaIndex (0,5,6),true,(215683/1000000)⟩⟩, .regular ⟨.polynomial 7,[60, 52, 57, 54, 19],⟨areaIndex (0,6,9),true,(32013/200000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 52, 59, 0, 19],⟨areaIndex (0,6,8),true,(79949/500000)⟩⟩, .regular ⟨.polynomial 9,[46, 41, 45, 43, 11],⟨areaIndex (2,3,7),true,(111123/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[62, 45, 60, 0, 25],⟨areaIndex (3,7,9),true,(16201/125000)⟩⟩, .regular ⟨.polynomial 11,[47, 30, 42, 36, 11],⟨areaIndex (2,5,8),true,(133221/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(133221/1000000)⟩, ⟨areaIndex (3,7,9),true,(16201/125000)⟩, ⟨areaIndex (2,3,7),true,(111123/1000000)⟩,
   ⟨areaIndex (0,6,8),true,(79949/500000)⟩, ⟨areaIndex (0,6,9),true,(32013/200000)⟩, ⟨areaIndex (0,5,6),true,(215683/1000000)⟩,
   ⟨areaIndex (0,2,6),true,(172401/1000000)⟩, ⟨areaIndex (0,1,9),true,(61827/500000)⟩, ⟨areaIndex (3,5,7),true,(202809/500000)⟩,
   ⟨areaIndex (7,8,9),false,(47593/250000)⟩, ⟨areaIndex (3,6,9),false,(587047/1000000)⟩, ⟨areaIndex (3,6,7),false,(271257/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[5, 30, 59, 34, 19],⟨areaIndex (5,6,7),true,(69259/500000)⟩⟩, .regular ⟨.polynomial 13,[65, 0, 60, 9, 22],⟨areaIndex (3,6,7),true,(117963/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[66, 32, 61, 3, 13],⟨areaIndex (0,7,9),true,(14009/100000)⟩⟩, .regular ⟨.polynomial 15,[10, 43, 59, 58, 18],⟨areaIndex (0,2,9),true,(8149/62500)⟩⟩,
   .regular ⟨.polynomial 16,[66, 36, 1, 40, 24],⟨areaIndex (3,7,9),true,(21639/125000)⟩⟩, .regular ⟨.polynomial 17,[67, 35, 9, 0, 15],⟨areaIndex (0,7,9),true,(19643/125000)⟩⟩,
   .regular ⟨.polynomial 18,[26, 15, 0, 37, 62],⟨areaIndex (5,7,9),false,(217159/1000000)⟩⟩, .regular ⟨.polynomial 19,[61, 13, 46, 79, 57, 77, 33],⟨areaIndex (1,3,6),true,(26483/200000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 4, 38, 78, 3, 14, 18],⟨areaIndex (0,2,7),true,(186981/1000000)⟩⟩, .regular ⟨.polynomial 21,[42, 5, 51, 69, 9, 3, 26],⟨areaIndex (2,5,7),true,(129043/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[40, 63, 42, 2, 44, 62, 26],⟨areaIndex (5,6,7),true,(35987/200000)⟩⟩, .regular ⟨.polynomial 23,[39, 3, 40, 63, 41, 62, 27],⟨areaIndex (6,7,8),true,(32693/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(32693/250000)⟩, ⟨areaIndex (5,6,7),true,(35987/200000)⟩, ⟨areaIndex (2,5,7),true,(129043/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(186981/1000000)⟩, ⟨areaIndex (1,3,6),true,(26483/200000)⟩, ⟨areaIndex (5,7,9),false,(217159/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(19643/125000)⟩, ⟨areaIndex (3,7,9),true,(21639/125000)⟩, ⟨areaIndex (0,2,9),true,(8149/62500)⟩,
   ⟨areaIndex (0,7,9),true,(14009/100000)⟩, ⟨areaIndex (3,6,7),true,(117963/1000000)⟩, ⟨areaIndex (5,6,7),true,(69259/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[77, 2, 71, 60, 76, 57, 37],⟨areaIndex (3,6,7),true,(79707/500000)⟩⟩, .regular ⟨.polynomial 25,[80, 54, 51, 4, 75, 59, 35],⟨areaIndex (2,3,7),true,(117647/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[73, 54, 2, 10, 17, 55, 32],⟨areaIndex (2,6,9),true,(6757/62500)⟩⟩, .regular ⟨.polynomial 27,[85, 45, 1, 19, 79, 0, 25],⟨areaIndex (0,2,7),true,(96701/500000)⟩⟩,
   .regular ⟨.polynomial 28,[81, 75, 3],⟨areaIndex (0,3,7),true,(172707/500000)⟩⟩, .regular ⟨.polynomial 29,[40, 11, 12],⟨areaIndex (0,3,7),false,(442791/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 77, 7],⟨areaIndex (0,5,7),true,(244309/500000)⟩⟩, .regular ⟨.polynomial 31,[39, 13, 51],⟨areaIndex (0,5,7),false,(24731/40000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 14, 52],⟨areaIndex (0,5,9),true,(369381/500000)⟩⟩, .regular ⟨.polynomial 32,[8, 16, 51],⟨areaIndex (3,6,9),true,(212763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[49, 8, 5, 6, 88, 70],⟨areaIndex (3,5,7),true,(467277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 6,0,9, false⟩,[5, 10, 82, 88, 85, 17],⟨areaIndex (0,6,9),true,(89383/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,6,9),true,(89383/500000)⟩, ⟨areaIndex (3,5,7),true,(467277/1000000)⟩, ⟨areaIndex (3,6,9),true,(212763/500000)⟩,
   ⟨areaIndex (0,5,9),true,(369381/500000)⟩, ⟨areaIndex (0,5,7),false,(24731/40000)⟩, ⟨areaIndex (0,5,7),true,(244309/500000)⟩,
   ⟨areaIndex (0,3,7),false,(442791/1000000)⟩, ⟨areaIndex (0,3,7),true,(172707/500000)⟩, ⟨areaIndex (0,2,7),true,(96701/500000)⟩,
   ⟨areaIndex (2,6,9),true,(6757/62500)⟩, ⟨areaIndex (2,3,7),true,(117647/1000000)⟩, ⟨areaIndex (3,6,7),true,(79707/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 6,5,9, false⟩,[6, 11, 83, 89, 44, 60, 17],⟨areaIndex (5,6,9),false,(210307/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 6,0,5, true⟩,[48, 3, 1, 90, 91, 4],⟨areaIndex (0,5,6),true,(49847/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 6,3,9, false⟩,[49, 4, 2, 91, 49],⟨areaIndex (3,6,9),false,(501281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 6,3,7, true⟩,[7, 16, 86, 1, 10, 4],⟨areaIndex (3,6,7),true,(42703/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[48, 60, 22, 9, 90, 64],⟨areaIndex (3,7,9),true,(185139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,6,9), 7,5,9, false⟩,[2, 59, 0, 1, 65, 4],⟨areaIndex (5,7,9),false,(85639/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(85639/1000000)⟩, ⟨areaIndex (3,7,9),true,(185139/1000000)⟩, ⟨areaIndex (3,6,7),true,(42703/250000)⟩,
   ⟨areaIndex (3,6,9),false,(501281/1000000)⟩, ⟨areaIndex (0,5,6),true,(49847/200000)⟩, ⟨areaIndex (5,6,9),false,(210307/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  exact false_of_endpoints (l := 62) (u := 0)
    (index := areaIndex (5,7,9)) (low := (93/1000))
    (high := (85639/1000000)) hb4
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllmpmmpmmStage2
