module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmppmmpmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmmpmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((134503/1000000),(489213/1000000)), ((132411/1000000),(282903/1000000)), ((93/250),(869133/1000000)), ((214387/500000),(104541/125000)), ((132411/1000000),(282903/1000000)), ((482147/1000000),(104541/125000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((455571/1000000),(143099/200000)), ((232897/1000000),(271383/500000)), ((335563/1000000),(179023/250000)), ((536853/1000000),(429467/500000)), ((45719/62500),(1)), ((15777/125000),(122867/250000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(4125191483/6250000000)⟩, ⟨areaIndex (3,4,5),false,(532952381819/1000000000000)⟩, ⟨areaIndex (2,8,9),false,(139329542879/250000000000)⟩,
   ⟨areaIndex (2,5,9),false,(8850501/12500000)⟩, ⟨areaIndex (2,4,9),false,(186437581663/250000000000)⟩, ⟨areaIndex (2,3,8),false,(71235479417/125000000000)⟩,
   ⟨areaIndex (2,3,5),false,(104541/125000)⟩, ⟨areaIndex (2,3,4),false,(103546873649/125000000000)⟩, ⟨areaIndex (1,5,9),false,(39533237127/50000000000)⟩,
   ⟨areaIndex (1,4,9),false,(867589/1000000)⟩, ⟨areaIndex (1,4,5),false,(282903/1000000)⟩, ⟨areaIndex (1,3,8),false,(329047697239/500000000000)⟩,
   ⟨areaIndex (1,3,5),false,(104541/125000)⟩, ⟨areaIndex (1,3,4),false,(867589/1000000)⟩, ⟨areaIndex (0,5,9),false,(28073/40000)⟩,
   ⟨areaIndex (0,4,9),false,(867841417161/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(282903/1000000)⟩, ⟨areaIndex (0,1,3),false,(117482574969/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(21453126351/125000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(149138618187/1000000000000)⟩,
   ⟨areaIndex (1,4,9),true,(448601/1000000)⟩, ⟨areaIndex (1,4,5),true,(132411/1000000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(467047618181/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(717097/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,7),true,(108774720009/500000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(82517425031/200000000000)⟩, ⟨areaIndex (0,2,4),true,(254789946543/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(132411/1000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (4125191483/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (532952381819/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (139329542879/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (8850501/12500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (186437581663/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (71235479417/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (104541/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (103546873649/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (39533237127/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (867589/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (282903/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (329047697239/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (104541/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (867589/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (28073/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (867841417161/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (282903/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (117482574969/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (21453126351/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (149138618187/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (448601/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (132411/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (467047618181/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (717097/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (108774720009/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (82517425031/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (254789946543/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (132411/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 4 0 5 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 7 1 3 4 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 8 1 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 8 0 1 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 1 2 3 4

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 9 2 3 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,5,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,3,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (2,4,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,4,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((-1),[(2,7,8)]), ((-1),[(4,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,3) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,5,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,3,4) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,3,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (2,8,9) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (3,4,9) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 1 7 2 3 4 9

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 2 7 0 1 3 4

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,5,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation43 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 0 7 2 3 4 5

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 3 7 0 1 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,3,5,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,3,5) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,3,4,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[38, 37, 19],⟨areaIndex (1,5,9),true,(167569/500000)⟩⟩, .regular ⟨.polynomial 1,[8, 36, 27],⟨areaIndex (2,4,8),false,(3651/8000)⟩⟩,
   .regular ⟨.polynomial 2,[62, 54, 59, 58, 18],⟨areaIndex (0,2,5),true,(11433/100000)⟩⟩, .regular ⟨.polynomial 3,[63, 47, 61, 51, 20],⟨areaIndex (1,2,4),true,(26899/200000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 38, 49, 40, 8],⟨areaIndex (1,2,3),true,(51659/500000)⟩⟩, .regular ⟨.polynomial 5,[0, 32, 47, 41, 18],⟨areaIndex (2,3,7),true,(107617/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 26, 45, 32, 6],⟨areaIndex (1,4,8),true,(164249/1000000)⟩⟩, .regular ⟨.polynomial 7,[43, 27, 39, 33, 7],⟨areaIndex (2,4,8),true,(68549/500000)⟩⟩,
   .regular ⟨.polynomial 8,[65, 36, 60, 51, 18],⟨areaIndex (0,3,5),true,(245251/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 29, 38, 35, 7],⟨areaIndex (3,8,9),true,(113709/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[31, 5, 41, 54, 2, 52, 21],⟨areaIndex (2,4,7),true,(8457/62500)⟩⟩, .regular ⟨.polynomial 11,[30, 67, 60, 44, 61, 0, 15],⟨areaIndex (0,5,7),true,(103799/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(103799/1000000)⟩, ⟨areaIndex (2,4,7),true,(8457/62500)⟩, ⟨areaIndex (3,8,9),true,(113709/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(245251/1000000)⟩, ⟨areaIndex (2,4,8),true,(68549/500000)⟩, ⟨areaIndex (1,4,8),true,(164249/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(107617/1000000)⟩, ⟨areaIndex (1,2,3),true,(51659/500000)⟩, ⟨areaIndex (1,2,4),true,(26899/200000)⟩,
   ⟨areaIndex (0,2,5),true,(11433/100000)⟩, ⟨areaIndex (2,4,8),false,(3651/8000)⟩, ⟨areaIndex (1,5,9),true,(167569/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 59, 52, 6, 55, 1, 25],⟨areaIndex (2,5,7),true,(119173/1000000)⟩⟩, .regular ⟨.polynomial 13,[57, 44, 40, 59, 55, 5, 18],⟨areaIndex (1,4,7),true,(184927/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[72, 39, 66, 55, 71, 40, 24],⟨areaIndex (0,3,8),true,(165817/1000000)⟩⟩, .regular ⟨.polynomial 15,[10, 36, 59, 46, 11, 39, 22],⟨areaIndex (1,7,8),true,(21441/200000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 35, 44, 46, 49, 39, 22],⟨areaIndex (4,7,9),true,(63641/500000)⟩⟩, .regular ⟨.polynomial 17,[5, 66, 36],⟨areaIndex (0,5,9),true,(289799/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[31, 11, 44],⟨areaIndex (1,3,8),false,(30517/50000)⟩⟩, .regular ⟨.polynomial 19,[61, 3, 43],⟨areaIndex (1,3,8),true,(58641/200000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 51, 44],⟨areaIndex (2,3,8),true,(293617/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 51, 4],⟨areaIndex (2,4,9),true,(177797/500000)⟩⟩,
   .regular ⟨.polynomial 22,[48, 12, 42],⟨areaIndex (3,4,9),true,(299709/1000000)⟩⟩, .support 23 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [76, 40] ⟨areaIndex (1,3,9),true,(29699/250000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(29699/250000)⟩, ⟨areaIndex (3,4,9),true,(299709/1000000)⟩, ⟨areaIndex (2,4,9),true,(177797/500000)⟩,
   ⟨areaIndex (2,3,8),true,(293617/1000000)⟩, ⟨areaIndex (1,3,8),true,(58641/200000)⟩, ⟨areaIndex (1,3,8),false,(30517/50000)⟩,
   ⟨areaIndex (0,5,9),true,(289799/1000000)⟩, ⟨areaIndex (4,7,9),true,(63641/500000)⟩, ⟨areaIndex (1,7,8),true,(21441/200000)⟩,
   ⟨areaIndex (0,3,8),true,(165817/1000000)⟩, ⟨areaIndex (1,4,7),true,(184927/1000000)⟩, ⟨areaIndex (2,5,7),true,(119173/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[19],⟨areaIndex (1,2,5),true,(51659/500000)⟩⟩, .regular ⟨.polynomial 25,[53],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 26,[62],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[42, 10, 76, 78, 87, 23, 72],⟨areaIndex (1,2,7),true,(48723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[42, 47, 77, 16, 83, 56, 5],⟨areaIndex (3,4,7),true,(74941/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[43, 48, 78, 17, 14, 54, 19],⟨areaIndex (3,7,8),true,(105711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[43, 1, 16, 72, 25, 66],⟨areaIndex (2,3,7),true,(11009/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[44, 57, 24, 11, 88, 22, 83],⟨areaIndex (0,5,8),true,(121823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[45, 58, 25, 12, 8, 9],⟨areaIndex (3,8,9),true,(114021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[14, 3, 17, 75, 78, 67, 62],⟨areaIndex (2,7,9),true,(121341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[42, 53, 71, 72, 78, 62, 11],⟨areaIndex (3,4,7),true,(83609/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[43, 54, 72, 73, 15, 60, 2],⟨areaIndex (3,7,8),true,(120513/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(120513/1000000)⟩, ⟨areaIndex (3,4,7),true,(83609/250000)⟩, ⟨areaIndex (2,7,9),true,(121341/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(114021/1000000)⟩, ⟨areaIndex (0,5,8),true,(121823/1000000)⟩, ⟨areaIndex (2,3,7),true,(11009/100000)⟩,
   ⟨areaIndex (3,7,8),true,(105711/1000000)⟩, ⟨areaIndex (3,4,7),true,(74941/250000)⟩, ⟨areaIndex (1,2,7),true,(48723/500000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(51659/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[44, 55, 73, 74, 29, 58, 56],⟨areaIndex (4,7,8),true,(5069/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[44, 2, 26, 6, 44],⟨areaIndex (3,4,7),false,(582973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[45, 64, 30, 17, 98, 97, 96],⟨areaIndex (0,1,8),true,(17219/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[46, 65, 31, 18, 14, 82, 79],⟨areaIndex (1,5,8),true,(43457/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[47, 66, 32, 19, 47],⟨areaIndex (2,4,8),false,(220879/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[48, 67, 33, 20, 75, 18],⟨areaIndex (3,8,9),true,(1823/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[47, 6, 73, 11, 102, 101, 3],⟨areaIndex (0,1,7),true,(65999/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[48, 7, 74, 12, 39, 87, 36],⟨areaIndex (1,4,7),true,(117659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[49, 8, 75, 13, 19, 87, 4],⟨areaIndex (1,5,7),true,(22037/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[50, 9, 76, 14, 81, 37],⟨areaIndex (2,4,7),true,(139739/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[49, 65, 12, 33, 82, 74, 23],⟨areaIndex (3,4,7),true,(67399/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[50, 66, 13, 34, 26, 72, 5],⟨areaIndex (3,7,8),true,(24667/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(24667/200000)⟩, ⟨areaIndex (3,4,7),true,(67399/200000)⟩, ⟨areaIndex (2,4,7),true,(139739/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(22037/125000)⟩, ⟨areaIndex (1,4,7),true,(117659/500000)⟩, ⟨areaIndex (0,1,7),true,(65999/500000)⟩,
   ⟨areaIndex (3,8,9),true,(1823/15625)⟩, ⟨areaIndex (2,4,8),false,(220879/500000)⟩, ⟨areaIndex (1,5,8),true,(43457/250000)⟩,
   ⟨areaIndex (0,1,8),true,(17219/125000)⟩, ⟨areaIndex (3,4,7),false,(582973/1000000)⟩, ⟨areaIndex (4,7,8),true,(5069/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[50, 66, 14, 79, 45, 16, 30],⟨areaIndex (0,5,7),true,(72621/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[50, 71, 74, 75, 72, 32, 68],⟨areaIndex (7,8,9),true,(49491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[12, 13, 2, 76, 109, 108, 7],⟨areaIndex (0,1,8),true,(157649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[51, 71, 9, 77, 64, 27],⟨areaIndex (1,3,8),false,(15159/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[52, 72, 10, 78, 95, 92, 51],⟨areaIndex (1,5,8),true,(104063/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,4, true⟩,[53, 73, 11, 79, 89, 31],⟨areaIndex (2,4,8),true,(14789/100000)⟩⟩,
   .regular ⟨.polynomial 27,[85, 17],⟨areaIndex (2,3,4),true,(70123/100000)⟩⟩, .regular ⟨.polynomial 28,[12, 109, 97],⟨areaIndex (0,1,3),true,(158999/500000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 105, 75],⟨areaIndex (0,5,9),true,(165621/500000)⟩⟩, .regular ⟨.polynomial 30,[70, 99, 13],⟨areaIndex (3,4,7),false,(539271/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[27, 89, 10],⟨areaIndex (2,3,8),true,(13057/40000)⟩⟩, .regular ⟨.polynomial 32,[13, 25, 42],⟨areaIndex (2,4,9),true,(194181/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(194181/500000)⟩, ⟨areaIndex (2,3,8),true,(13057/40000)⟩, ⟨areaIndex (3,4,7),false,(539271/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(165621/500000)⟩, ⟨areaIndex (0,1,3),true,(158999/500000)⟩, ⟨areaIndex (2,3,4),true,(70123/100000)⟩,
   ⟨areaIndex (2,4,8),true,(14789/100000)⟩, ⟨areaIndex (1,5,8),true,(104063/500000)⟩, ⟨areaIndex (1,3,8),false,(15159/25000)⟩,
   ⟨areaIndex (0,1,8),true,(157649/1000000)⟩, ⟨areaIndex (7,8,9),true,(49491/500000)⟩, ⟨areaIndex (0,5,7),true,(72621/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[91, 26, 10],⟨areaIndex (2,8,9),true,(313323/1000000)⟩⟩, .regular ⟨.polynomial 34,[87, 19, 81],⟨areaIndex (3,4,9),true,(18917/62500)⟩⟩,
   .regular ⟨.polynomial 3,[122, 106, 120, 57, 79],⟨areaIndex (1,2,4),true,(136821/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 97, 108, 8, 67],⟨areaIndex (1,2,3),true,(10451/100000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 95, 33, 10, 69],⟨areaIndex (2,4,7),true,(143003/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 18, 107, 10, 78],⟨areaIndex (2,3,7),true,(115761/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[122, 94, 118, 11, 39],⟨areaIndex (0,3,4),true,(445427/1000000)⟩⟩, .regular ⟨.polynomial 37,[111, 30, 23, 93, 9],⟨areaIndex (1,4,8),true,(5481/31250)⟩⟩,
   .regular ⟨.polynomial 38,[13, 31, 3, 94, 10],⟨areaIndex (2,4,8),true,(19561/125000)⟩⟩, .regular ⟨.polynomial 9,[10, 89, 8, 95, 28],⟨areaIndex (3,8,9),true,(134681/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 6, 101, 114, 1, 112, 18],⟨areaIndex (2,4,7),true,(75729/500000)⟩⟩, .regular ⟨.polynomial 39,[9, 43, 11, 113, 105, 27, 78],⟨areaIndex (1,7,9),true,(13203/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(13203/125000)⟩, ⟨areaIndex (2,4,7),true,(75729/500000)⟩, ⟨areaIndex (3,8,9),true,(134681/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(19561/125000)⟩, ⟨areaIndex (1,4,8),true,(5481/31250)⟩, ⟨areaIndex (0,3,4),true,(445427/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(115761/1000000)⟩, ⟨areaIndex (2,4,7),true,(143003/1000000)⟩, ⟨areaIndex (1,2,3),true,(10451/100000)⟩,
   ⟨areaIndex (1,2,4),true,(136821/1000000)⟩, ⟨areaIndex (3,4,9),true,(18917/62500)⟩, ⟨areaIndex (2,8,9),true,(313323/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 40,[16, 1, 5, 44, 130, 6, 85],⟨areaIndex (0,2,7),true,(12321/100000)⟩⟩, .regular ⟨.polynomial 12,[101, 45, 113, 7, 116, 2, 86],⟨areaIndex (2,5,7),true,(65269/500000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 37, 118, 105, 11, 26, 81],⟨areaIndex (1,7,8),true,(28417/250000)⟩⟩, .regular ⟨.polynomial 16,[20, 94, 103, 41, 108, 98, 49],⟨areaIndex (4,7,9),true,(159541/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[118, 1, 28],⟨areaIndex (1,3,8),true,(330003/1000000)⟩⟩, .regular ⟨.polynomial 41,[32, 5, 96],⟨areaIndex (1,5,9),true,(9373/25000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 109, 30],⟨areaIndex (2,3,8),true,(5189/15625)⟩⟩, .regular ⟨.polynomial 21,[8, 45, 3],⟨areaIndex (2,4,9),true,(21617/50000)⟩⟩,
   .regular ⟨.polynomial 22,[106, 10, 100],⟨areaIndex (3,4,9),true,(320681/1000000)⟩⟩, .regular ⟨.polynomial 24,[17],⟨areaIndex (1,2,5),true,(10451/100000)⟩⟩,
   .regular ⟨.polynomial 26,[27],⟨areaIndex (2,4,5),false,(29877/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[98, 7, 132, 134, 143, 20, 128],⟨areaIndex (1,2,7),true,(19539/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(19539/200000)⟩, ⟨areaIndex (2,4,5),false,(29877/100000)⟩, ⟨areaIndex (1,2,5),true,(10451/100000)⟩,
   ⟨areaIndex (3,4,9),true,(320681/1000000)⟩, ⟨areaIndex (2,4,9),true,(21617/50000)⟩, ⟨areaIndex (2,3,8),true,(5189/15625)⟩,
   ⟨areaIndex (1,5,9),true,(9373/25000)⟩, ⟨areaIndex (1,3,8),true,(330003/1000000)⟩, ⟨areaIndex (4,7,9),true,(159541/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(28417/250000)⟩, ⟨areaIndex (2,5,7),true,(65269/500000)⟩, ⟨areaIndex (0,2,7),true,(12321/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[97, 37, 40, 126, 129, 118, 4],⟨areaIndex (2,7,9),true,(207/1600)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[98, 111, 17, 8, 61, 4],⟨areaIndex (3,8,9),true,(13471/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[95, 10, 14, 42, 143, 138, 29],⟨areaIndex (0,5,7),true,(78809/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[95, 106, 15, 42, 10, 112, 1],⟨areaIndex (3,7,8),true,(130177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[96, 107, 16, 43, 20, 110, 108],⟨areaIndex (4,7,8),true,(102691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[96, 115, 20, 10, 25, 102],⟨areaIndex (1,3,8),false,(297279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[97, 116, 21, 11, 97],⟨areaIndex (2,4,8),false,(403279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[98, 117, 22, 12, 125, 10],⟨areaIndex (3,8,9),true,(69501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[97, 4, 123, 26, 152, 36, 41],⟨areaIndex (0,1,7),true,(142849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[98, 5, 124, 27, 30, 137, 25],⟨areaIndex (1,4,7),true,(239351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[99, 6, 125, 28, 12, 137, 41],⟨areaIndex (1,5,7),true,(2309/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[98, 114, 10, 21, 40, 123, 14],⟨areaIndex (3,4,7),true,(342143/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(342143/1000000)⟩, ⟨areaIndex (1,5,7),true,(2309/12500)⟩, ⟨areaIndex (1,4,7),true,(239351/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(142849/1000000)⟩, ⟨areaIndex (3,8,9),true,(69501/500000)⟩, ⟨areaIndex (2,4,8),false,(403279/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(297279/500000)⟩, ⟨areaIndex (4,7,8),true,(102691/1000000)⟩, ⟨areaIndex (3,7,8),true,(130177/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(78809/500000)⟩, ⟨areaIndex (3,8,9),true,(13471/100000)⟩, ⟨areaIndex (2,7,9),true,(207/1600)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[99, 115, 11, 22, 17, 121, 4],⟨areaIndex (3,7,8),true,(66443/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[98, 119, 122, 123, 120, 21, 116],⟨areaIndex (7,8,9),true,(104611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[40, 9, 1, 124, 42, 156, 5],⟨areaIndex (0,1,8),true,(169551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[99, 119, 7, 125, 142, 139, 21],⟨areaIndex (1,5,8),true,(53433/250000)⟩⟩,
   .regular ⟨.polynomial 42,[25, 11],⟨areaIndex (1,3,4),true,(723209/1000000)⟩⟩, .regular ⟨.polynomial 27,[132, 12],⟨areaIndex (2,3,4),true,(702541/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 156, 144],⟨areaIndex (0,1,3),true,(328849/1000000)⟩⟩, .regular ⟨.polynomial 29,[16, 152, 122],⟨areaIndex (0,5,9),true,(171809/500000)⟩⟩,
   .regular ⟨.polynomial 30,[117, 146, 10],⟨areaIndex (3,4,7),false,(267619/500000)⟩⟩, .regular ⟨.polynomial 31,[39, 136, 8],⟨areaIndex (2,3,8),true,(341647/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[35, 21, 30],⟨areaIndex (2,4,9),true,(220187/500000)⟩⟩, .regular ⟨.polynomial 33,[138, 22, 9],⟨areaIndex (2,8,9),true,(163493/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(163493/500000)⟩, ⟨areaIndex (2,4,9),true,(220187/500000)⟩, ⟨areaIndex (2,3,8),true,(341647/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(267619/500000)⟩, ⟨areaIndex (0,5,9),true,(171809/500000)⟩, ⟨areaIndex (0,1,3),true,(328849/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(702541/1000000)⟩, ⟨areaIndex (1,3,4),true,(723209/1000000)⟩, ⟨areaIndex (1,5,8),true,(53433/250000)⟩,
   ⟨areaIndex (0,1,8),true,(169551/1000000)⟩, ⟨areaIndex (7,8,9),true,(104611/1000000)⟩, ⟨areaIndex (3,7,8),true,(66443/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[134, 16, 128],⟨areaIndex (3,4,9),true,(162501/500000)⟩⟩, .regular ⟨.polynomial 3,[169, 8, 167, 45, 126],⟨areaIndex (1,2,4),true,(138057/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7, 150, 167, 9, 122],⟨areaIndex (0,1,4),true,(26497/200000)⟩⟩, .regular ⟨.polynomial 4,[1, 145, 156, 9, 115],⟨areaIndex (1,2,3),true,(26207/250000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 16, 154, 10, 125],⟨areaIndex (2,3,7),true,(116647/1000000)⟩⟩, .regular ⟨.polynomial 36,[169, 141, 165, 11, 30],⟨areaIndex (0,3,4),true,(228307/500000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 25, 20, 140, 9],⟨areaIndex (1,4,8),true,(180343/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 26, 44, 141, 10],⟨areaIndex (2,4,8),true,(80553/500000)⟩⟩,
   .regular ⟨.polynomial 9,[10, 136, 8, 142, 25],⟨areaIndex (3,8,9),true,(154193/1000000)⟩⟩, .regular ⟨.polynomial 44,[15, 30, 145, 44, 150, 171, 91],⟨areaIndex (0,4,7),true,(223397/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[29, 6, 149, 17, 2, 160, 28],⟨areaIndex (2,4,7),true,(156429/1000000)⟩⟩, .regular ⟨.polynomial 39,[10, 35, 12, 161, 153, 25, 126],⟨areaIndex (1,7,9),true,(1433/12500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(1433/12500)⟩, ⟨areaIndex (2,4,7),true,(156429/1000000)⟩, ⟨areaIndex (0,4,7),true,(223397/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(154193/1000000)⟩, ⟨areaIndex (2,4,8),true,(80553/500000)⟩, ⟨areaIndex (1,4,8),true,(180343/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(228307/500000)⟩, ⟨areaIndex (2,3,7),true,(116647/1000000)⟩, ⟨areaIndex (1,2,3),true,(26207/250000)⟩,
   ⟨areaIndex (0,1,4),true,(26497/200000)⟩, ⟨areaIndex (1,2,4),true,(138057/1000000)⟩, ⟨areaIndex (3,4,9),true,(162501/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[17, 1, 6, 36, 9, 7, 133],⟨areaIndex (0,2,7),true,(64261/500000)⟩⟩, .regular ⟨.polynomial 12,[149, 37, 161, 8, 164, 2, 134],⟨areaIndex (2,5,7),true,(133429/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[10, 33, 21, 153, 12, 25, 129],⟨areaIndex (1,7,8),true,(23267/200000)⟩⟩, .regular ⟨.polynomial 16,[21, 142, 151, 38, 156, 146, 97],⟨areaIndex (4,7,9),true,(162819/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[166, 1, 27],⟨areaIndex (1,3,8),true,(342221/1000000)⟩⟩, .regular ⟨.polynomial 41,[30, 5, 144],⟨areaIndex (1,5,9),true,(9809/25000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 157, 29],⟨areaIndex (2,3,8),true,(342533/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 42, 3],⟨areaIndex (2,4,9),true,(448623/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[154, 11, 148],⟨areaIndex (3,4,9),true,(340193/1000000)⟩⟩, .regular ⟨.polynomial 24,[17],⟨areaIndex (1,2,5),true,(26207/250000)⟩⟩,
   .regular ⟨.polynomial 26,[28],⟨areaIndex (2,4,5),false,(297459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[146, 7, 180, 13, 191, 21, 176],⟨areaIndex (1,2,7),true,(24457/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(24457/250000)⟩, ⟨areaIndex (2,4,5),false,(297459/1000000)⟩, ⟨areaIndex (1,2,5),true,(26207/250000)⟩,
   ⟨areaIndex (3,4,9),true,(340193/1000000)⟩, ⟨areaIndex (2,4,9),true,(448623/1000000)⟩, ⟨areaIndex (2,3,8),true,(342533/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(9809/25000)⟩, ⟨areaIndex (1,3,8),true,(342221/1000000)⟩, ⟨areaIndex (4,7,9),true,(162819/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(23267/200000)⟩, ⟨areaIndex (2,5,7),true,(133429/1000000)⟩, ⟨areaIndex (0,2,7),true,(64261/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[145, 36, 38, 174, 177, 166, 4],⟨areaIndex (2,7,9),true,(1639/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[142, 9, 13, 39, 190, 185, 29],⟨areaIndex (0,5,7),true,(8107/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[142, 153, 14, 39, 9, 159, 17],⟨areaIndex (3,7,8),true,(13661/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[143, 154, 15, 40, 20, 157, 155],⟨areaIndex (4,7,8),true,(103273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[143, 162, 20, 9, 24, 149],⟨areaIndex (1,3,8),false,(294843/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[144, 163, 21, 10, 144],⟨areaIndex (2,4,8),false,(196421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[143, 3, 169, 25, 198, 35, 39],⟨areaIndex (0,1,7),true,(147157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[144, 4, 170, 26, 29, 38, 24],⟨areaIndex (1,4,7),true,(242203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[145, 5, 171, 27, 10, 183, 40],⟨areaIndex (1,5,7),true,(18623/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[144, 160, 8, 19, 39, 169, 12],⟨areaIndex (3,4,7),true,(346163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[145, 161, 9, 20, 15, 167, 25],⟨areaIndex (3,7,8),true,(137307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[144, 165, 168, 169, 166, 19, 162],⟨areaIndex (7,8,9),true,(105183/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(105183/1000000)⟩, ⟨areaIndex (3,7,8),true,(137307/1000000)⟩, ⟨areaIndex (3,4,7),true,(346163/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(18623/100000)⟩, ⟨areaIndex (1,4,7),true,(242203/1000000)⟩, ⟨areaIndex (0,1,7),true,(147157/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(196421/500000)⟩, ⟨areaIndex (1,3,8),false,(294843/500000)⟩, ⟨areaIndex (4,7,8),true,(103273/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(13661/100000)⟩, ⟨areaIndex (0,5,7),true,(8107/50000)⟩, ⟨areaIndex (2,7,9),true,(1639/12500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[39, 8, 1, 170, 41, 33, 5],⟨areaIndex (0,1,8),true,(86461/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[145, 165, 28, 171, 188, 185, 19],⟨areaIndex (1,5,8),true,(216189/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[23, 10],⟨areaIndex (1,3,4),true,(363229/500000)⟩⟩, .regular ⟨.polynomial 27,[178, 11],⟨areaIndex (2,3,4),true,(703123/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 202, 190],⟨areaIndex (0,1,3),true,(333157/1000000)⟩⟩, .regular ⟨.polynomial 29,[15, 198, 168],⟨areaIndex (0,5,9),true,(17407/50000)⟩⟩,
   .regular ⟨.polynomial 30,[163, 192, 10],⟨areaIndex (3,4,7),false,(266193/500000)⟩⟩, .regular ⟨.polynomial 31,[38, 182, 8],⟨areaIndex (2,3,8),true,(173477/500000)⟩⟩,
   .regular ⟨.polynomial 32,[33, 19, 28],⟨areaIndex (2,4,9),true,(7037/15625)⟩⟩, .regular ⟨.polynomial 33,[184, 20, 9],⟨areaIndex (2,8,9),true,(329303/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[214, 7, 43, 42, 171],⟨areaIndex (1,2,4),true,(4333/31250)⟩⟩, .regular ⟨.polynomial 43,[6, 195, 212, 8, 167],⟨areaIndex (0,1,4),true,(133529/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(133529/1000000)⟩, ⟨areaIndex (1,2,4),true,(4333/31250)⟩, ⟨areaIndex (2,8,9),true,(329303/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(7037/15625)⟩, ⟨areaIndex (2,3,8),true,(173477/500000)⟩, ⟨areaIndex (3,4,7),false,(266193/500000)⟩,
   ⟨areaIndex (0,5,9),true,(17407/50000)⟩, ⟨areaIndex (0,1,3),true,(333157/1000000)⟩, ⟨areaIndex (2,3,4),true,(703123/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(363229/500000)⟩, ⟨areaIndex (1,5,8),true,(216189/1000000)⟩, ⟨areaIndex (0,1,8),true,(86461/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 4,[1, 190, 201, 8, 160],⟨areaIndex (1,2,3),true,(4199/40000)⟩⟩, .regular ⟨.polynomial 5,[0, 15, 199, 9, 170],⟨areaIndex (2,3,7),true,(58627/500000)⟩⟩,
   .regular ⟨.polynomial 36,[214, 186, 210, 10, 27],⟨areaIndex (0,3,4),true,(57351/125000)⟩⟩, .regular ⟨.polynomial 37,[12, 23, 19, 185, 8],⟨areaIndex (1,4,8),true,(45807/250000)⟩⟩,
   .regular ⟨.polynomial 38,[12, 24, 41, 186, 9],⟨areaIndex (2,4,8),true,(81859/500000)⟩⟩, .regular ⟨.polynomial 9,[9, 181, 7, 187, 23],⟨areaIndex (3,8,9),true,(80047/500000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 28, 190, 41, 195, 216, 136],⟨areaIndex (0,4,7),true,(22999/100000)⟩⟩, .regular ⟨.polynomial 10,[27, 6, 194, 16, 2, 205, 26],⟨areaIndex (2,4,7),true,(6351/40000)⟩⟩,
   .regular ⟨.polynomial 39,[35, 32, 11, 206, 198, 24, 171],⟨areaIndex (1,7,9),true,(117929/1000000)⟩⟩, .regular ⟨.polynomial 40,[16, 1, 6, 33, 9, 7, 178],⟨areaIndex (0,2,7),true,(523/4000)⟩⟩,
   .regular ⟨.polynomial 12,[194, 34, 206, 8, 209, 2, 179],⟨areaIndex (2,5,7),true,(134827/1000000)⟩⟩, .regular ⟨.polynomial 45,[207, 221, 219, 209, 224, 25, 183],⟨areaIndex (3,5,7),true,(23487/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(23487/125000)⟩, ⟨areaIndex (2,5,7),true,(134827/1000000)⟩, ⟨areaIndex (0,2,7),true,(523/4000)⟩,
   ⟨areaIndex (1,7,9),true,(117929/1000000)⟩, ⟨areaIndex (2,4,7),true,(6351/40000)⟩, ⟨areaIndex (0,4,7),true,(22999/100000)⟩,
   ⟨areaIndex (3,8,9),true,(80047/500000)⟩, ⟨areaIndex (2,4,8),true,(81859/500000)⟩, ⟨areaIndex (1,4,8),true,(45807/250000)⟩,
   ⟨areaIndex (0,3,4),true,(57351/125000)⟩, ⟨areaIndex (2,3,7),true,(58627/500000)⟩, ⟨areaIndex (1,2,3),true,(4199/40000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 15,[11, 32, 21, 199, 13, 25, 175],⟨areaIndex (1,7,8),true,(29407/250000)⟩⟩, .regular ⟨.polynomial 16,[21, 188, 197, 36, 202, 192, 143],⟨areaIndex (4,7,9),true,(16357/100000)⟩⟩,
   .regular ⟨.polynomial 46,[212, 29, 2],⟨areaIndex (1,3,5),true,(233563/500000)⟩⟩, .regular ⟨.polynomial 19,[213, 2, 28],⟨areaIndex (1,3,8),true,(69587/200000)⟩⟩,
   .regular ⟨.polynomial 41,[31, 7, 191],⟨areaIndex (1,5,9),true,(397159/1000000)⟩⟩, .regular ⟨.polynomial 20,[15, 204, 30],⟨areaIndex (2,3,8),true,(347561/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 41, 4],⟨areaIndex (2,4,9),true,(90693/200000)⟩⟩, .regular ⟨.polynomial 22,[201, 13, 195],⟨areaIndex (3,4,9),true,(173047/500000)⟩⟩,
   .regular ⟨.polynomial 24,[19],⟨areaIndex (1,2,5),true,(4199/40000)⟩⟩, .regular ⟨.polynomial 26,[29],⟨areaIndex (2,4,5),false,(296877/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[193, 8, 227, 15, 238, 23, 223],⟨areaIndex (1,2,7),true,(24473/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[192, 37, 39, 221, 224, 213, 4],⟨areaIndex (2,7,9),true,(131639/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(131639/1000000)⟩, ⟨areaIndex (1,2,7),true,(24473/250000)⟩, ⟨areaIndex (2,4,5),false,(296877/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(4199/40000)⟩, ⟨areaIndex (3,4,9),true,(173047/500000)⟩, ⟨areaIndex (2,4,9),true,(90693/200000)⟩,
   ⟨areaIndex (2,3,8),true,(347561/1000000)⟩, ⟨areaIndex (1,5,9),true,(397159/1000000)⟩, ⟨areaIndex (1,3,8),true,(69587/200000)⟩,
   ⟨areaIndex (1,3,5),true,(233563/500000)⟩, ⟨areaIndex (4,7,9),true,(16357/100000)⟩, ⟨areaIndex (1,7,8),true,(29407/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[189, 10, 15, 40, 237, 232, 30],⟨areaIndex (0,5,7),true,(82113/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[189, 200, 16, 40, 9, 206, 19],⟨areaIndex (3,7,8),true,(138789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[190, 201, 17, 41, 22, 204, 202],⟨areaIndex (4,7,8),true,(25903/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[190, 209, 22, 9, 26, 196],⟨areaIndex (1,3,8),false,(293467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[191, 210, 23, 10, 191],⟨areaIndex (2,4,8),false,(193907/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[190, 3, 216, 27, 245, 36, 40],⟨areaIndex (0,1,7),true,(29727/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[191, 4, 217, 28, 31, 39, 26],⟨areaIndex (1,4,7),true,(39/160)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[192, 5, 218, 29, 10, 16, 41],⟨areaIndex (1,5,7),true,(186957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[191, 207, 8, 21, 40, 216, 12],⟨areaIndex (3,4,7),true,(86871/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[192, 208, 9, 22, 15, 214, 27],⟨areaIndex (3,7,8),true,(34803/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[191, 212, 215, 216, 213, 20, 209],⟨areaIndex (7,8,9),true,(52657/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[40, 8, 1, 217, 42, 35, 5],⟨areaIndex (0,1,8),true,(175019/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(175019/1000000)⟩, ⟨areaIndex (7,8,9),true,(52657/500000)⟩, ⟨areaIndex (3,7,8),true,(34803/250000)⟩,
   ⟨areaIndex (3,4,7),true,(86871/250000)⟩, ⟨areaIndex (1,5,7),true,(186957/1000000)⟩, ⟨areaIndex (1,4,7),true,(39/160)⟩,
   ⟨areaIndex (0,1,7),true,(29727/200000)⟩, ⟨areaIndex (2,4,8),false,(193907/500000)⟩, ⟨areaIndex (1,3,8),false,(293467/500000)⟩,
   ⟨areaIndex (4,7,8),true,(25903/250000)⟩, ⟨areaIndex (3,7,8),true,(138789/1000000)⟩, ⟨areaIndex (0,5,7),true,(82113/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[192, 212, 30, 218, 21, 232, 19],⟨areaIndex (1,5,8),true,(54219/250000)⟩⟩, .regular ⟨.polynomial 42,[24, 10],⟨areaIndex (1,3,4),true,(72809/100000)⟩⟩,
   .regular ⟨.polynomial 27,[225, 11],⟨areaIndex (2,3,4),true,(351731/500000)⟩⟩, .regular ⟨.polynomial 28,[9, 249, 237],⟨areaIndex (0,1,3),true,(66927/200000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 245, 215],⟨areaIndex (0,5,9),true,(175113/500000)⟩⟩, .regular ⟨.polynomial 30,[210, 239, 10],⟨areaIndex (3,4,7),false,(530839/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[240, 10, 30],⟨areaIndex (1,3,5),true,(467853/1000000)⟩⟩, .regular ⟨.polynomial 31,[41, 230, 9],⟨areaIndex (2,3,8),true,(174733/500000)⟩⟩,
   .regular ⟨.polynomial 32,[36, 20, 30],⟨areaIndex (2,4,9),true,(14187/31250)⟩⟩, .regular ⟨.polynomial 33,[232, 21, 10],⟨areaIndex (2,8,9),true,(329953/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[262, 8, 46, 45, 219],⟨areaIndex (1,2,4),true,(69567/500000)⟩⟩, .regular ⟨.polynomial 43,[7, 243, 260, 9, 215],⟨areaIndex (0,1,4),true,(16743/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(16743/125000)⟩, ⟨areaIndex (1,2,4),true,(69567/500000)⟩, ⟨areaIndex (2,8,9),true,(329953/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(14187/31250)⟩, ⟨areaIndex (2,3,8),true,(174733/500000)⟩, ⟨areaIndex (1,3,5),true,(467853/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(530839/1000000)⟩, ⟨areaIndex (0,5,9),true,(175113/500000)⟩, ⟨areaIndex (0,1,3),true,(66927/200000)⟩,
   ⟨areaIndex (2,3,4),true,(351731/500000)⟩, ⟨areaIndex (1,3,4),true,(72809/100000)⟩, ⟨areaIndex (1,5,8),true,(54219/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 4,[1, 238, 249, 9, 208],⟨areaIndex (1,2,3),true,(105077/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 16, 247, 10, 218],⟨areaIndex (2,3,7),true,(117491/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[262, 234, 258, 11, 28],⟨areaIndex (0,3,4),true,(229907/500000)⟩⟩, .regular ⟨.polynomial 37,[13, 24, 20, 233, 9],⟨areaIndex (1,4,8),true,(11551/62500)⟩⟩,
   .regular ⟨.polynomial 38,[13, 25, 44, 234, 10],⟨areaIndex (2,4,8),true,(165121/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 229, 7, 235, 24],⟨areaIndex (3,8,9),true,(10183/62500)⟩⟩,
   .regular ⟨.polynomial 44,[15, 29, 238, 44, 243, 264, 184],⟨areaIndex (0,4,7),true,(58241/250000)⟩⟩, .regular ⟨.polynomial 10,[28, 6, 242, 17, 2, 253, 27],⟨areaIndex (2,4,7),true,(160079/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[36, 33, 11, 254, 246, 25, 219],⟨areaIndex (1,7,9),true,(1863/15625)⟩⟩, .regular ⟨.polynomial 40,[17, 1, 6, 34, 9, 7, 226],⟨areaIndex (0,2,7),true,(32941/250000)⟩⟩,
   .regular ⟨.polynomial 12,[242, 35, 254, 8, 15, 2, 227],⟨areaIndex (2,5,7),true,(27147/200000)⟩⟩, .regular ⟨.polynomial 45,[255, 269, 267, 257, 272, 26, 231],⟨areaIndex (3,5,7),true,(18833/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(18833/100000)⟩, ⟨areaIndex (2,5,7),true,(27147/200000)⟩, ⟨areaIndex (0,2,7),true,(32941/250000)⟩,
   ⟨areaIndex (1,7,9),true,(1863/15625)⟩, ⟨areaIndex (2,4,7),true,(160079/1000000)⟩, ⟨areaIndex (0,4,7),true,(58241/250000)⟩,
   ⟨areaIndex (3,8,9),true,(10183/62500)⟩, ⟨areaIndex (2,4,8),true,(165121/1000000)⟩, ⟨areaIndex (1,4,8),true,(11551/62500)⟩,
   ⟨areaIndex (0,3,4),true,(229907/500000)⟩, ⟨areaIndex (2,3,7),true,(117491/1000000)⟩, ⟨areaIndex (1,2,3),true,(105077/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 15,[11, 33, 22, 247, 13, 26, 223],⟨areaIndex (1,7,8),true,(59133/500000)⟩⟩, .regular ⟨.polynomial 16,[22, 236, 245, 37, 250, 240, 191],⟨areaIndex (4,7,9),true,(81907/500000)⟩⟩,
   .regular ⟨.polynomial 46,[260, 30, 2],⟨areaIndex (1,3,5),true,(468287/1000000)⟩⟩, .regular ⟨.polynomial 19,[261, 2, 29],⟨areaIndex (1,3,8),true,(175239/500000)⟩⟩,
   .regular ⟨.polynomial 41,[32, 7, 239],⟨areaIndex (1,5,9),true,(399189/1000000)⟩⟩, .regular ⟨.polynomial 20,[15, 252, 31],⟨areaIndex (2,3,8),true,(349703/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 42, 4],⟨areaIndex (2,4,9),true,(113883/250000)⟩⟩, .regular ⟨.polynomial 22,[249, 13, 243],⟨areaIndex (3,4,9),true,(5452/15625)⟩⟩,
   .regular ⟨.polynomial 24,[19],⟨areaIndex (1,2,5),true,(105077/1000000)⟩⟩, .regular ⟨.polynomial 26,[30],⟨areaIndex (2,4,5),false,(148269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[241, 8, 275, 15, 286, 23, 271],⟨areaIndex (1,2,7),true,(97943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[240, 38, 40, 269, 272, 261, 4],⟨areaIndex (2,7,9),true,(131861/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(131861/1000000)⟩, ⟨areaIndex (1,2,7),true,(97943/1000000)⟩, ⟨areaIndex (2,4,5),false,(148269/500000)⟩,
   ⟨areaIndex (1,2,5),true,(105077/1000000)⟩, ⟨areaIndex (3,4,9),true,(5452/15625)⟩, ⟨areaIndex (2,4,9),true,(113883/250000)⟩,
   ⟨areaIndex (2,3,8),true,(349703/1000000)⟩, ⟨areaIndex (1,5,9),true,(399189/1000000)⟩, ⟨areaIndex (1,3,8),true,(175239/500000)⟩,
   ⟨areaIndex (1,3,5),true,(468287/1000000)⟩, ⟨areaIndex (4,7,9),true,(81907/500000)⟩, ⟨areaIndex (1,7,8),true,(59133/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[237, 10, 15, 41, 285, 280, 31],⟨areaIndex (0,5,7),true,(165267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[237, 248, 16, 41, 35, 257, 5],⟨areaIndex (3,4,7),true,(348357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[238, 249, 17, 42, 10, 255, 20],⟨areaIndex (3,7,8),true,(6991/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[239, 250, 18, 43, 23, 253, 251],⟨areaIndex (4,7,8),true,(103799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[239, 258, 23, 10, 27, 245],⟨areaIndex (1,3,8),false,(585453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[240, 259, 24, 11, 240],⟨areaIndex (2,4,8),false,(48209/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[239, 3, 265, 28, 294, 38, 42],⟨areaIndex (0,1,7),true,(74671/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[240, 4, 266, 29, 32, 41, 27],⟨areaIndex (1,4,7),true,(30583/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[241, 5, 267, 30, 11, 17, 43],⟨areaIndex (1,5,7),true,(93699/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[240, 256, 9, 22, 15, 262, 27],⟨areaIndex (3,7,8),true,(140123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[239, 260, 263, 264, 261, 20, 257],⟨areaIndex (7,8,9),true,(105357/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[41, 7, 1, 265, 43, 35, 4],⟨areaIndex (0,1,8),true,(43971/250000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(43971/250000)⟩, ⟨areaIndex (7,8,9),true,(105357/1000000)⟩, ⟨areaIndex (3,7,8),true,(140123/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(93699/500000)⟩, ⟨areaIndex (1,4,7),true,(30583/125000)⟩, ⟨areaIndex (0,1,7),true,(74671/500000)⟩,
   ⟨areaIndex (2,4,8),false,(48209/125000)⟩, ⟨areaIndex (1,3,8),false,(585453/1000000)⟩, ⟨areaIndex (4,7,8),true,(103799/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(6991/50000)⟩, ⟨areaIndex (3,4,7),true,(348357/1000000)⟩, ⟨areaIndex (0,5,7),true,(165267/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[240, 260, 30, 266, 21, 280, 19],⟨areaIndex (1,5,8),true,(108663/500000)⟩⟩, .regular ⟨.polynomial 42,[24, 9],⟨areaIndex (1,3,4),true,(145783/200000)⟩⟩,
   .regular ⟨.polynomial 27,[273, 10],⟨areaIndex (2,3,4),true,(703649/1000000)⟩⟩, .regular ⟨.polynomial 28,[8, 297, 285],⟨areaIndex (0,1,3),true,(167671/500000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 293, 263],⟨areaIndex (0,5,9),true,(351267/1000000)⟩⟩, .regular ⟨.polynomial 30,[258, 287, 9],⟨areaIndex (3,4,7),false,(21197/40000)⟩⟩,
   .regular ⟨.polynomial 47,[288, 9, 30],⟨areaIndex (1,3,5),true,(58591/125000)⟩⟩, .regular ⟨.polynomial 31,[41, 278, 9],⟨areaIndex (2,3,8),true,(175307/500000)⟩⟩,
   .regular ⟨.polynomial 32,[36, 20, 30],⟨areaIndex (2,4,9),true,(227877/500000)⟩⟩, .regular ⟨.polynomial 33,[280, 21, 10],⟨areaIndex (2,8,9),true,(165109/500000)⟩⟩,
   .regular ⟨.polynomial 3,[310, 8, 46, 45, 267],⟨areaIndex (1,2,4),true,(69681/500000)⟩⟩, .regular ⟨.polynomial 43,[7, 291, 308, 9, 263],⟨areaIndex (0,1,4),true,(33537/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(33537/250000)⟩, ⟨areaIndex (1,2,4),true,(69681/500000)⟩, ⟨areaIndex (2,8,9),true,(165109/500000)⟩,
   ⟨areaIndex (2,4,9),true,(227877/500000)⟩, ⟨areaIndex (2,3,8),true,(175307/500000)⟩, ⟨areaIndex (1,3,5),true,(58591/125000)⟩,
   ⟨areaIndex (3,4,7),false,(21197/40000)⟩, ⟨areaIndex (0,5,9),true,(351267/1000000)⟩, ⟨areaIndex (0,1,3),true,(167671/500000)⟩,
   ⟨areaIndex (2,3,4),true,(703649/1000000)⟩, ⟨areaIndex (1,3,4),true,(145783/200000)⟩, ⟨areaIndex (1,5,8),true,(108663/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 4,[1, 286, 297, 9, 256],⟨areaIndex (1,2,3),true,(105129/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 23, 295, 10, 266],⟨areaIndex (2,3,7),true,(58819/500000)⟩⟩,
   .regular ⟨.polynomial 36,[310, 282, 306, 11, 28],⟨areaIndex (0,3,4),true,(230199/500000)⟩⟩, .regular ⟨.polynomial 37,[13, 23, 19, 281, 9],⟨areaIndex (1,4,8),true,(185713/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 24, 44, 282, 10],⟨areaIndex (2,4,8),true,(1037/6250)⟩⟩, .regular ⟨.polynomial 9,[9, 277, 7, 283, 23],⟨areaIndex (3,8,9),true,(82087/500000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 29, 286, 44, 291, 312, 232],⟨areaIndex (0,4,7),true,(46883/200000)⟩⟩, .regular ⟨.polynomial 10,[27, 6, 290, 17, 2, 301, 26],⟨areaIndex (2,4,7),true,(10049/62500)⟩⟩,
   .regular ⟨.polynomial 39,[36, 33, 11, 302, 294, 24, 267],⟨areaIndex (1,7,9),true,(11989/100000)⟩⟩, .regular ⟨.polynomial 40,[17, 1, 6, 34, 9, 7, 274],⟨areaIndex (0,2,7),true,(13231/100000)⟩⟩,
   .regular ⟨.polynomial 12,[290, 35, 302, 8, 15, 2, 275],⟨areaIndex (2,5,7),true,(34079/250000)⟩⟩, .regular ⟨.polynomial 45,[303, 317, 315, 305, 320, 33, 279],⟨areaIndex (3,5,7),true,(188617/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(188617/1000000)⟩, ⟨areaIndex (2,5,7),true,(34079/250000)⟩, ⟨areaIndex (0,2,7),true,(13231/100000)⟩,
   ⟨areaIndex (1,7,9),true,(11989/100000)⟩, ⟨areaIndex (2,4,7),true,(10049/62500)⟩, ⟨areaIndex (0,4,7),true,(46883/200000)⟩,
   ⟨areaIndex (3,8,9),true,(82087/500000)⟩, ⟨areaIndex (2,4,8),true,(1037/6250)⟩, ⟨areaIndex (1,4,8),true,(185713/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(230199/500000)⟩, ⟨areaIndex (2,3,7),true,(58819/500000)⟩, ⟨areaIndex (1,2,3),true,(105129/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 15,[11, 32, 22, 295, 13, 26, 271],⟨areaIndex (1,7,8),true,(5929/50000)⟩⟩, .regular ⟨.polynomial 16,[22, 284, 293, 37, 298, 288, 239],⟨areaIndex (4,7,9),true,(40981/250000)⟩⟩,
   .regular ⟨.polynomial 46,[308, 29, 2],⟨areaIndex (1,3,5),true,(93803/200000)⟩⟩, .regular ⟨.polynomial 19,[309, 2, 29],⟨areaIndex (1,3,8),true,(351703/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[31, 7, 287],⟨areaIndex (1,5,9),true,(12509/31250)⟩⟩, .regular ⟨.polynomial 48,[276, 12, 295],⟨areaIndex (2,3,8),false,(113891/200000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 301, 32],⟨areaIndex (2,3,8),true,(350761/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 43, 5],⟨areaIndex (2,4,9),true,(456569/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[298, 14, 292],⟨areaIndex (3,4,9),true,(175087/500000)⟩⟩, .regular ⟨.polynomial 24,[20],⟨areaIndex (1,2,5),true,(105129/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[31],⟨areaIndex (2,4,5),false,(296351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[290, 9, 324, 16, 335, 24, 320],⟨areaIndex (1,2,7),true,(6123/62500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(6123/62500)⟩, ⟨areaIndex (2,4,5),false,(296351/1000000)⟩, ⟨areaIndex (1,2,5),true,(105129/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(175087/500000)⟩, ⟨areaIndex (2,4,9),true,(456569/1000000)⟩, ⟨areaIndex (2,3,8),true,(350761/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(113891/200000)⟩, ⟨areaIndex (1,5,9),true,(12509/31250)⟩, ⟨areaIndex (1,3,8),true,(351703/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(93803/200000)⟩, ⟨areaIndex (4,7,9),true,(40981/250000)⟩, ⟨areaIndex (1,7,8),true,(5929/50000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[289, 46, 40, 318, 321, 310, 4],⟨areaIndex (2,7,9),true,(32993/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[286, 11, 16, 41, 334, 329, 32],⟨areaIndex (0,5,7),true,(20729/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[286, 297, 17, 41, 36, 306, 5],⟨areaIndex (3,4,7),true,(348789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[287, 298, 18, 42, 11, 304, 21],⟨areaIndex (3,7,8),true,(70149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[288, 299, 19, 43, 24, 302, 300],⟨areaIndex (4,7,8),true,(20781/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[288, 307, 24, 10, 28, 294],⟨areaIndex (1,3,8),false,(58461/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[289, 308, 25, 11, 289],⟨areaIndex (2,4,8),false,(192307/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[13, 3, 314, 29, 343, 39, 43],⟨areaIndex (0,1,7),true,(1497/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[14, 4, 315, 30, 33, 42, 28],⟨areaIndex (1,4,7),true,(245219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[15, 5, 316, 31, 11, 18, 44],⟨areaIndex (1,5,7),true,(93867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[289, 305, 9, 23, 15, 311, 28],⟨areaIndex (3,7,8),true,(140559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[288, 309, 312, 313, 310, 21, 306],⟨areaIndex (7,8,9),true,(3293/31250)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(3293/31250)⟩, ⟨areaIndex (3,7,8),true,(140559/1000000)⟩, ⟨areaIndex (1,5,7),true,(93867/500000)⟩,
   ⟨areaIndex (1,4,7),true,(245219/1000000)⟩, ⟨areaIndex (0,1,7),true,(1497/10000)⟩, ⟨areaIndex (2,4,8),false,(192307/500000)⟩,
   ⟨areaIndex (1,3,8),false,(58461/100000)⟩, ⟨areaIndex (4,7,8),true,(20781/200000)⟩, ⟨areaIndex (3,7,8),true,(70149/500000)⟩,
   ⟨areaIndex (3,4,7),true,(348789/1000000)⟩, ⟨areaIndex (0,5,7),true,(20729/125000)⟩, ⟨areaIndex (2,7,9),true,(32993/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[42, 7, 1, 314, 44, 36, 4],⟨areaIndex (0,1,8),true,(88163/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[289, 309, 31, 315, 22, 329, 20],⟨areaIndex (1,5,8),true,(217583/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[25, 9],⟨areaIndex (1,3,4),true,(145867/200000)⟩⟩, .regular ⟨.polynomial 27,[322, 10],⟨areaIndex (2,3,4),true,(140751/200000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 346, 334],⟨areaIndex (0,1,3),true,(3357/10000)⟩⟩, .regular ⟨.polynomial 29,[15, 342, 312],⟨areaIndex (0,5,9),true,(43979/125000)⟩⟩,
   .regular ⟨.polynomial 30,[307, 336, 9],⟨areaIndex (3,4,7),false,(52937/100000)⟩⟩, .regular ⟨.polynomial 47,[337, 9, 31],⟨areaIndex (1,3,5),true,(469351/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[42, 327, 9],⟨areaIndex (2,3,8),true,(351197/1000000)⟩⟩, .regular ⟨.polynomial 32,[37, 20, 31],⟨areaIndex (2,4,9),true,(11417/25000)⟩⟩,
   .regular ⟨.polynomial 33,[329, 21, 10],⟨areaIndex (2,8,9),true,(82587/250000)⟩⟩, .regular ⟨.polynomial 3,[359, 8, 47, 46, 316],⟨areaIndex (1,2,4),true,(139477/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(139477/1000000)⟩, ⟨areaIndex (2,8,9),true,(82587/250000)⟩, ⟨areaIndex (2,4,9),true,(11417/25000)⟩,
   ⟨areaIndex (2,3,8),true,(351197/1000000)⟩, ⟨areaIndex (1,3,5),true,(469351/1000000)⟩, ⟨areaIndex (3,4,7),false,(52937/100000)⟩,
   ⟨areaIndex (0,5,9),true,(43979/125000)⟩, ⟨areaIndex (0,1,3),true,(3357/10000)⟩, ⟨areaIndex (2,3,4),true,(140751/200000)⟩,
   ⟨areaIndex (1,3,4),true,(145867/200000)⟩, ⟨areaIndex (1,5,8),true,(217583/1000000)⟩, ⟨areaIndex (0,1,8),true,(88163/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 43,[7, 340, 357, 9, 312],⟨areaIndex (0,1,4),true,(134251/1000000)⟩⟩, .regular ⟨.polynomial 4,[1, 335, 346, 9, 305],⟨areaIndex (1,2,3),true,(26289/250000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 23, 344, 10, 315],⟨areaIndex (2,3,7),true,(7357/62500)⟩⟩, .regular ⟨.polynomial 36,[359, 331, 355, 11, 28],⟨areaIndex (0,3,4),true,(230361/500000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 23, 19, 330, 9],⟨areaIndex (1,4,8),true,(93117/500000)⟩⟩, .regular ⟨.polynomial 38,[13, 24, 45, 331, 10],⟨areaIndex (2,4,8),true,(166379/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[9, 326, 7, 332, 23],⟨areaIndex (3,8,9),true,(82399/500000)⟩⟩, .regular ⟨.polynomial 44,[15, 29, 335, 45, 340, 361, 281],⟨areaIndex (0,4,7),true,(117601/500000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 6, 339, 17, 2, 350, 26],⟨areaIndex (2,4,7),true,(8059/50000)⟩⟩, .regular ⟨.polynomial 39,[36, 33, 11, 351, 343, 24, 316],⟨areaIndex (1,7,9),true,(60107/500000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 1, 6, 34, 9, 7, 323],⟨areaIndex (0,2,7),true,(26521/200000)⟩⟩, .regular ⟨.polynomial 12,[339, 35, 351, 8, 15, 2, 324],⟨areaIndex (2,5,7),true,(27333/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(27333/200000)⟩, ⟨areaIndex (0,2,7),true,(26521/200000)⟩, ⟨areaIndex (1,7,9),true,(60107/500000)⟩,
   ⟨areaIndex (2,4,7),true,(8059/50000)⟩, ⟨areaIndex (0,4,7),true,(117601/500000)⟩, ⟨areaIndex (3,8,9),true,(82399/500000)⟩,
   ⟨areaIndex (2,4,8),true,(166379/1000000)⟩, ⟨areaIndex (1,4,8),true,(93117/500000)⟩, ⟨areaIndex (0,3,4),true,(230361/500000)⟩,
   ⟨areaIndex (2,3,7),true,(7357/62500)⟩, ⟨areaIndex (1,2,3),true,(26289/250000)⟩, ⟨areaIndex (0,1,4),true,(134251/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 45,[352, 366, 364, 354, 369, 33, 328],⟨areaIndex (3,5,7),true,(188759/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 32, 22, 344, 13, 26, 320],⟨areaIndex (1,7,8),true,(118737/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[22, 333, 342, 37, 347, 337, 288],⟨areaIndex (4,7,9),true,(163981/1000000)⟩⟩, .regular ⟨.polynomial 46,[357, 29, 2],⟨areaIndex (1,3,5),true,(469493/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[30, 6, 335],⟨areaIndex (1,5,9),true,(100237/250000)⟩⟩, .regular ⟨.polynomial 48,[324, 11, 343],⟨areaIndex (2,3,8),false,(142249/250000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 349, 31],⟨areaIndex (2,3,8),true,(351271/1000000)⟩⟩, .regular ⟨.polynomial 21,[10, 42, 4],⟨areaIndex (2,4,9),true,(457133/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[346, 13, 340],⟨areaIndex (3,4,9),true,(175399/500000)⟩⟩, .regular ⟨.polynomial 24,[19],⟨areaIndex (1,2,5),true,(26289/250000)⟩⟩,
   .regular ⟨.polynomial 26,[30],⟨areaIndex (2,4,5),false,(59249/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[338, 8, 372, 15, 383, 23, 368],⟨areaIndex (1,2,7),true,(4899/50000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(4899/50000)⟩, ⟨areaIndex (2,4,5),false,(59249/200000)⟩, ⟨areaIndex (1,2,5),true,(26289/250000)⟩,
   ⟨areaIndex (3,4,9),true,(175399/500000)⟩, ⟨areaIndex (2,4,9),true,(457133/1000000)⟩, ⟨areaIndex (2,3,8),true,(351271/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(142249/250000)⟩, ⟨areaIndex (1,5,9),true,(100237/250000)⟩, ⟨areaIndex (1,3,5),true,(469493/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(163981/1000000)⟩, ⟨areaIndex (1,7,8),true,(118737/1000000)⟩, ⟨areaIndex (3,5,7),true,(188759/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[337, 45, 39, 366, 369, 358, 4],⟨areaIndex (2,7,9),true,(2063/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[334, 10, 15, 40, 382, 377, 31],⟨areaIndex (0,5,7),true,(166157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[334, 345, 16, 40, 35, 354, 5],⟨areaIndex (3,4,7),true,(349017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[335, 346, 17, 41, 22, 349, 347],⟨areaIndex (4,7,8),true,(51983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[335, 354, 22, 9, 26, 341],⟨areaIndex (1,3,8),false,(292063/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[336, 355, 23, 10, 336],⟨areaIndex (2,4,8),false,(48013/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[12, 43, 361, 27, 390, 37, 41],⟨areaIndex (0,1,7),true,(74953/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[13, 44, 362, 28, 31, 40, 26],⟨areaIndex (1,4,7),true,(245559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[14, 45, 363, 29, 10, 16, 42],⟨areaIndex (1,5,7),true,(187963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[336, 352, 8, 21, 14, 358, 26],⟨areaIndex (3,7,8),true,(140781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[335, 356, 359, 360, 357, 19, 353],⟨areaIndex (7,8,9),true,(52693/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[40, 7, 1, 361, 42, 34, 4],⟨areaIndex (0,1,8),true,(44141/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(44141/250000)⟩, ⟨areaIndex (7,8,9),true,(52693/500000)⟩, ⟨areaIndex (3,7,8),true,(140781/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(187963/1000000)⟩, ⟨areaIndex (1,4,7),true,(245559/1000000)⟩, ⟨areaIndex (0,1,7),true,(74953/500000)⟩,
   ⟨areaIndex (2,4,8),false,(48013/125000)⟩, ⟨areaIndex (1,3,8),false,(292063/500000)⟩, ⟨areaIndex (4,7,8),true,(51983/500000)⟩,
   ⟨areaIndex (3,4,7),true,(349017/1000000)⟩, ⟨areaIndex (0,5,7),true,(166157/1000000)⟩, ⟨areaIndex (2,7,9),true,(2063/15625)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[336, 356, 29, 362, 20, 376, 19],⟨areaIndex (1,5,8),true,(13609/62500)⟩⟩, .regular ⟨.polynomial 42,[23, 9],⟨areaIndex (1,3,4),true,(729553/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[369, 10],⟨areaIndex (2,3,4),true,(87977/125000)⟩⟩, .regular ⟨.polynomial 28,[8, 393, 381],⟨areaIndex (0,1,3),true,(167953/500000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 389, 359],⟨areaIndex (0,5,9),true,(352157/1000000)⟩⟩, .regular ⟨.polynomial 30,[354, 383, 9],⟨areaIndex (3,4,7),false,(52903/100000)⟩⟩,
   .regular ⟨.polynomial 47,[384, 9, 29],⟨areaIndex (1,3,5),true,(234861/500000)⟩⟩, .regular ⟨.polynomial 31,[40, 374, 9],⟨areaIndex (2,3,8),true,(351493/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[35, 19, 29],⟨areaIndex (2,4,9),true,(457193/1000000)⟩⟩, .regular ⟨.polynomial 33,[376, 20, 10],⟨areaIndex (2,8,9),true,(165209/500000)⟩⟩,
   .regular ⟨.polynomial 3,[406, 8, 45, 44, 363],⟨areaIndex (1,2,4),true,(8721/62500)⟩⟩, .regular ⟨.polynomial 43,[7, 387, 404, 9, 359],⟨areaIndex (0,1,4),true,(33577/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(33577/250000)⟩, ⟨areaIndex (1,2,4),true,(8721/62500)⟩, ⟨areaIndex (2,8,9),true,(165209/500000)⟩,
   ⟨areaIndex (2,4,9),true,(457193/1000000)⟩, ⟨areaIndex (2,3,8),true,(351493/1000000)⟩, ⟨areaIndex (1,3,5),true,(234861/500000)⟩,
   ⟨areaIndex (3,4,7),false,(52903/100000)⟩, ⟨areaIndex (0,5,9),true,(352157/1000000)⟩, ⟨areaIndex (0,1,3),true,(167953/500000)⟩,
   ⟨areaIndex (2,3,4),true,(87977/125000)⟩, ⟨areaIndex (1,3,4),true,(729553/1000000)⟩, ⟨areaIndex (1,5,8),true,(13609/62500)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 4,[1, 382, 393, 9, 352],⟨areaIndex (1,2,3),true,(105171/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 22, 391, 10, 362],⟨areaIndex (2,3,7),true,(117753/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[406, 378, 402, 11, 27],⟨areaIndex (0,3,4),true,(230453/500000)⟩⟩, .regular ⟨.polynomial 37,[13, 23, 19, 377, 9],⟨areaIndex (1,4,8),true,(9327/50000)⟩⟩,
   .regular ⟨.polynomial 38,[13, 24, 43, 378, 10],⟨areaIndex (2,4,8),true,(166649/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 373, 7, 379, 23],⟨areaIndex (3,8,9),true,(33021/200000)⟩⟩,
   .regular ⟨.polynomial 44,[15, 28, 382, 43, 387, 408, 328],⟨areaIndex (0,4,7),true,(235647/1000000)⟩⟩, .regular ⟨.polynomial 10,[27, 6, 386, 17, 2, 397, 26],⟨areaIndex (2,4,7),true,(32281/200000)⟩⟩,
   .regular ⟨.polynomial 39,[35, 32, 11, 398, 390, 24, 363],⟨areaIndex (1,7,9),true,(30097/250000)⟩⟩, .regular ⟨.polynomial 40,[17, 1, 6, 33, 9, 7, 370],⟨areaIndex (0,2,7),true,(33193/250000)⟩⟩,
   .regular ⟨.polynomial 12,[386, 34, 398, 8, 15, 2, 371],⟨areaIndex (2,5,7),true,(68433/500000)⟩⟩, .regular ⟨.polynomial 45,[399, 413, 411, 401, 416, 32, 375],⟨areaIndex (3,5,7),true,(94417/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(94417/500000)⟩, ⟨areaIndex (2,5,7),true,(68433/500000)⟩, ⟨areaIndex (0,2,7),true,(33193/250000)⟩,
   ⟨areaIndex (1,7,9),true,(30097/250000)⟩, ⟨areaIndex (2,4,7),true,(32281/200000)⟩, ⟨areaIndex (0,4,7),true,(235647/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(33021/200000)⟩, ⟨areaIndex (2,4,8),true,(166649/1000000)⟩, ⟨areaIndex (1,4,8),true,(9327/50000)⟩,
   ⟨areaIndex (0,3,4),true,(230453/500000)⟩, ⟨areaIndex (2,3,7),true,(117753/1000000)⟩, ⟨areaIndex (1,2,3),true,(105171/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 15,[11, 32, 22, 391, 13, 26, 367],⟨areaIndex (1,7,8),true,(59409/500000)⟩⟩, .regular ⟨.polynomial 16,[22, 380, 389, 36, 394, 384, 335],⟨areaIndex (4,7,9),true,(41003/250000)⟩⟩,
   .regular ⟨.polynomial 46,[404, 29, 2],⟨areaIndex (1,3,5),true,(469797/1000000)⟩⟩, .regular ⟨.polynomial 41,[30, 6, 382],⟨areaIndex (1,5,9),true,(401351/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[371, 11, 390],⟨areaIndex (2,3,8),false,(284363/500000)⟩⟩, .regular ⟨.polynomial 20,[15, 396, 31],⟨areaIndex (2,3,8),true,(175767/500000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 41, 4],⟨areaIndex (2,4,9),true,(457449/1000000)⟩⟩, .regular ⟨.polynomial 22,[393, 13, 387],⟨areaIndex (3,4,9),true,(70221/200000)⟩⟩,
   .regular ⟨.polynomial 24,[19],⟨areaIndex (1,2,5),true,(105171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[384, 7, 418, 14, 429, 22, 414],⟨areaIndex (1,2,7),true,(48993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[383, 43, 38, 412, 415, 404, 3],⟨areaIndex (2,7,9),true,(66033/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[380, 9, 14, 39, 428, 423, 30],⟨areaIndex (0,5,7),true,(3327/20000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(3327/20000)⟩, ⟨areaIndex (2,7,9),true,(66033/500000)⟩, ⟨areaIndex (1,2,7),true,(48993/500000)⟩,
   ⟨areaIndex (1,2,5),true,(105171/1000000)⟩, ⟨areaIndex (3,4,9),true,(70221/200000)⟩, ⟨areaIndex (2,4,9),true,(457449/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(175767/500000)⟩, ⟨areaIndex (2,3,8),false,(284363/500000)⟩, ⟨areaIndex (1,5,9),true,(401351/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(469797/1000000)⟩, ⟨areaIndex (4,7,9),true,(41003/250000)⟩, ⟨areaIndex (1,7,8),true,(59409/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[380, 391, 15, 39, 34, 400, 4],⟨areaIndex (3,4,7),true,(21821/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[381, 392, 16, 40, 21, 395, 393],⟨areaIndex (4,7,8),true,(52001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[381, 400, 21, 8, 25, 387],⟨areaIndex (1,3,8),false,(291921/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[382, 401, 22, 9, 382],⟨areaIndex (2,4,8),false,(383841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 42, 407, 26, 436, 36, 40],⟨areaIndex (0,1,7),true,(75011/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[12, 43, 408, 27, 30, 39, 25],⟨areaIndex (1,4,7),true,(245749/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[13, 44, 409, 28, 9, 15, 41],⟨areaIndex (1,5,7),true,(188103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[382, 398, 8, 20, 13, 404, 25],⟨areaIndex (3,7,8),true,(4403/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[381, 402, 405, 406, 403, 18, 399],⟨areaIndex (7,8,9),true,(105391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[39, 7, 1, 407, 41, 33, 4],⟨areaIndex (0,1,8),true,(88351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[382, 402, 28, 408, 19, 422, 18],⟨areaIndex (1,5,8),true,(217843/1000000)⟩⟩, .regular ⟨.polynomial 42,[22, 9],⟨areaIndex (1,3,4),true,(72967/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(72967/100000)⟩, ⟨areaIndex (1,5,8),true,(217843/1000000)⟩, ⟨areaIndex (0,1,8),true,(88351/500000)⟩,
   ⟨areaIndex (7,8,9),true,(105391/1000000)⟩, ⟨areaIndex (3,7,8),true,(4403/31250)⟩, ⟨areaIndex (1,5,7),true,(188103/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(245749/1000000)⟩, ⟨areaIndex (0,1,7),true,(75011/500000)⟩, ⟨areaIndex (2,4,8),false,(383841/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(291921/500000)⟩, ⟨areaIndex (4,7,8),true,(52001/500000)⟩, ⟨areaIndex (3,4,7),true,(21821/62500)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 27,[415, 10],⟨areaIndex (2,3,4),true,(175963/250000)⟩⟩, .regular ⟨.polynomial 28,[8, 439, 427],⟨areaIndex (0,1,3),true,(168011/500000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 435, 405],⟨areaIndex (0,5,9),true,(7047/20000)⟩⟩, .regular ⟨.polynomial 30,[400, 429, 9],⟨areaIndex (3,4,7),false,(13221/25000)⟩⟩,
   .regular ⟨.polynomial 47,[430, 9, 28],⟨areaIndex (1,3,5),true,(469937/1000000)⟩⟩, .regular ⟨.polynomial 31,[39, 420, 9],⟨areaIndex (2,3,8),true,(351649/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[34, 19, 28],⟨areaIndex (2,4,9),true,(457483/1000000)⟩⟩, .regular ⟨.polynomial 33,[422, 20, 10],⟨areaIndex (2,8,9),true,(330457/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[452, 8, 44, 43, 409],⟨areaIndex (1,2,4),true,(8723/62500)⟩⟩, .regular ⟨.polynomial 43,[7, 433, 450, 9, 405],⟨areaIndex (0,1,4),true,(6717/50000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 428, 439, 9, 398],⟨areaIndex (1,2,3),true,(5259/50000)⟩⟩, .regular ⟨.polynomial 5,[0, 22, 437, 10, 408],⟨areaIndex (2,3,7),true,(4711/40000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(4711/40000)⟩, ⟨areaIndex (1,2,3),true,(5259/50000)⟩, ⟨areaIndex (0,1,4),true,(6717/50000)⟩,
   ⟨areaIndex (1,2,4),true,(8723/62500)⟩, ⟨areaIndex (2,8,9),true,(330457/1000000)⟩, ⟨areaIndex (2,4,9),true,(457483/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(351649/1000000)⟩, ⟨areaIndex (1,3,5),true,(469937/1000000)⟩, ⟨areaIndex (3,4,7),false,(13221/25000)⟩,
   ⟨areaIndex (0,5,9),true,(7047/20000)⟩, ⟨areaIndex (0,1,3),true,(168011/500000)⟩, ⟨areaIndex (2,3,4),true,(175963/250000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 37,[12, 22, 18, 422, 8],⟨areaIndex (1,4,8),true,(186713/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 23, 41, 423, 9],⟨areaIndex (2,4,8),true,(41701/250000)⟩⟩,
   .regular ⟨.polynomial 9,[8, 418, 6, 424, 22],⟨areaIndex (3,8,9),true,(33053/200000)⟩⟩, .regular ⟨.polynomial 44,[14, 27, 427, 41, 432, 453, 373],⟨areaIndex (0,4,7),true,(58977/250000)⟩⟩,
   .regular ⟨.polynomial 10,[26, 5, 431, 16, 2, 442, 25],⟨areaIndex (2,4,7),true,(32307/200000)⟩⟩, .regular ⟨.polynomial 39,[33, 31, 10, 443, 435, 23, 408],⟨areaIndex (1,7,9),true,(120481/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[430, 32, 442, 6, 13, 1, 415],⟨areaIndex (2,5,7),true,(136981/1000000)⟩⟩, .regular ⟨.polynomial 45,[443, 457, 455, 445, 460, 30, 419],⟨areaIndex (3,5,7),true,(188873/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 30, 20, 435, 11, 24, 411],⟨areaIndex (1,7,8),true,(59431/500000)⟩⟩, .regular ⟨.polynomial 16,[20, 424, 433, 34, 438, 428, 379],⟨areaIndex (4,7,9),true,(16403/100000)⟩⟩,
   .regular ⟨.polynomial 46,[448, 27, 2],⟨areaIndex (1,3,5),true,(58747/125000)⟩⟩, .regular ⟨.polynomial 48,[414, 9, 433],⟨areaIndex (2,3,8),false,(568571/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(568571/1000000)⟩, ⟨areaIndex (1,3,5),true,(58747/125000)⟩, ⟨areaIndex (4,7,9),true,(16403/100000)⟩,
   ⟨areaIndex (1,7,8),true,(59431/500000)⟩, ⟨areaIndex (3,5,7),true,(188873/1000000)⟩, ⟨areaIndex (2,5,7),true,(136981/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(120481/1000000)⟩, ⟨areaIndex (2,4,7),true,(32307/200000)⟩, ⟨areaIndex (0,4,7),true,(58977/250000)⟩,
   ⟨areaIndex (3,8,9),true,(33053/200000)⟩, ⟨areaIndex (2,4,8),true,(41701/250000)⟩, ⟨areaIndex (1,4,8),true,(186713/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 20,[12, 439, 28],⟨areaIndex (2,3,8),true,(351671/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 38, 3],⟨areaIndex (2,4,9),true,(457631/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[436, 11, 430],⟨areaIndex (3,4,9),true,(70253/200000)⟩⟩, .regular ⟨.polynomial 24,[16],⟨areaIndex (1,2,5),true,(5259/50000)⟩⟩,
   .regular ⟨.polynomial 26,[27],⟨areaIndex (2,4,5),false,(74037/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[428, 7, 462, 13, 473, 20, 458],⟨areaIndex (1,2,7),true,(9799/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[427, 41, 36, 456, 459, 448, 4],⟨areaIndex (2,7,9),true,(66043/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[424, 9, 13, 37, 472, 467, 28],⟨areaIndex (0,5,7),true,(83231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[424, 435, 14, 37, 32, 444, 5],⟨areaIndex (3,4,7),true,(349201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[425, 436, 15, 38, 20, 439, 437],⟨areaIndex (4,7,8),true,(52011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[425, 444, 20, 9, 425],⟨areaIndex (2,4,8),false,(47963/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[11, 39, 450, 23, 479, 33, 37],⟨areaIndex (0,1,7),true,(18761/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(18761/125000)⟩, ⟨areaIndex (2,4,8),false,(47963/125000)⟩, ⟨areaIndex (4,7,8),true,(52011/500000)⟩,
   ⟨areaIndex (3,4,7),true,(349201/1000000)⟩, ⟨areaIndex (0,5,7),true,(83231/500000)⟩, ⟨areaIndex (2,7,9),true,(66043/500000)⟩,
   ⟨areaIndex (1,2,7),true,(9799/100000)⟩, ⟨areaIndex (2,4,5),false,(74037/250000)⟩, ⟨areaIndex (1,2,5),true,(5259/50000)⟩,
   ⟨areaIndex (3,4,9),true,(70253/200000)⟩, ⟨areaIndex (2,4,9),true,(457631/1000000)⟩, ⟨areaIndex (2,3,8),true,(351671/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[12, 40, 451, 24, 27, 36, 23],⟨areaIndex (1,4,7),true,(49171/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[13, 41, 452, 25, 9, 14, 38],⟨areaIndex (1,5,7),true,(94093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[425, 441, 7, 19, 13, 447, 23],⟨areaIndex (3,7,8),true,(35239/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[424, 445, 448, 449, 446, 17, 442],⟨areaIndex (7,8,9),true,(52697/500000)⟩⟩,
   .regular ⟨.polynomial 42,[19, 6],⟨areaIndex (1,3,4),true,(364867/500000)⟩⟩, .regular ⟨.polynomial 27,[456, 7],⟨areaIndex (2,3,4),true,(10998/15625)⟩⟩,
   .regular ⟨.polynomial 28,[6, 480, 468],⟨areaIndex (0,1,3),true,(42011/125000)⟩⟩, .regular ⟨.polynomial 29,[11, 476, 446],⟨areaIndex (0,5,9),true,(176231/500000)⟩⟩,
   .regular ⟨.polynomial 30,[441, 470, 11],⟨areaIndex (1,4,7),false,(106347/250000)⟩⟩, .regular ⟨.polynomial 30,[442, 471, 8],⟨areaIndex (3,4,7),false,(264367/500000)⟩⟩,
   .regular ⟨.polynomial 31,[34, 461, 7],⟨areaIndex (2,3,8),true,(351731/1000000)⟩⟩, .regular ⟨.polynomial 32,[30, 16, 25],⟨areaIndex (2,4,9),true,(457651/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(457651/1000000)⟩, ⟨areaIndex (2,3,8),true,(351731/1000000)⟩, ⟨areaIndex (3,4,7),false,(264367/500000)⟩,
   ⟨areaIndex (1,4,7),false,(106347/250000)⟩, ⟨areaIndex (0,5,9),true,(176231/500000)⟩, ⟨areaIndex (0,1,3),true,(42011/125000)⟩,
   ⟨areaIndex (2,3,4),true,(10998/15625)⟩, ⟨areaIndex (1,3,4),true,(364867/500000)⟩, ⟨areaIndex (7,8,9),true,(52697/500000)⟩,
   ⟨areaIndex (3,7,8),true,(35239/250000)⟩, ⟨areaIndex (1,5,7),true,(94093/500000)⟩, ⟨areaIndex (1,4,7),true,(49171/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 33,[463, 17, 8],⟨areaIndex (2,8,9),true,(4131/12500)⟩⟩, .regular ⟨.polynomial 3,[493, 8, 39, 38, 450],⟨areaIndex (1,2,4),true,(69793/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 468, 479, 8, 438],⟨areaIndex (1,2,3),true,(3287/31250)⟩⟩, .regular ⟨.polynomial 49,[448, 22, 475, 9, 463],⟨areaIndex (1,2,4),false,(293431/500000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 18, 15, 462, 6],⟨areaIndex (1,4,8),true,(18681/100000)⟩⟩, .regular ⟨.polynomial 9,[6, 457, 4, 463, 18],⟨areaIndex (3,8,9),true,(3307/20000)⟩⟩,
   .regular ⟨.polynomial 39,[27, 24, 6, 480, 472, 17, 445],⟨areaIndex (1,7,9),true,(30133/250000)⟩⟩, .regular ⟨.polynomial 15,[4, 21, 14, 470, 5, 16, 446],⟨areaIndex (1,7,8),true,(59443/500000)⟩⟩,
   .regular ⟨.polynomial 19,[482, 0, 17],⟨areaIndex (1,3,8),true,(176421/500000)⟩⟩, .regular ⟨.polynomial 22,[467, 3, 461],⟨areaIndex (3,4,9),true,(7027/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[455, 468, 5, 1, 455],⟨areaIndex (1,4,8),false,(421747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[451, 462, 4, 21, 18, 471, 1],⟨areaIndex (3,4,7),true,(87309/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(87309/250000)⟩, ⟨areaIndex (1,4,8),false,(421747/1000000)⟩, ⟨areaIndex (3,4,9),true,(7027/20000)⟩,
   ⟨areaIndex (1,3,8),true,(176421/500000)⟩, ⟨areaIndex (1,7,8),true,(59443/500000)⟩, ⟨areaIndex (1,7,9),true,(30133/250000)⟩,
   ⟨areaIndex (3,8,9),true,(3307/20000)⟩, ⟨areaIndex (1,4,8),true,(18681/100000)⟩, ⟨areaIndex (1,2,4),false,(293431/500000)⟩,
   ⟨areaIndex (1,2,3),true,(3287/31250)⟩, ⟨areaIndex (1,2,4),true,(69793/500000)⟩, ⟨areaIndex (2,8,9),true,(4131/12500)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(42011/125000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(176231/500000)⟩, ⟨areaIndex (1,2,4),false,(293431/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),false,(106347/250000)⟩, ⟨areaIndex (1,4,8),false,(421747/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(10998/15625)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(4131/12500)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(87309/250000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(7027/20000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmmpmpStage1
