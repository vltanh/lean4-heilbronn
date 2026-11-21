module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((15953/125000),(697543/2000000)), ((3351/31250),(28539/100000)), ((253617/500000),(26121/31250)), ((687089/1000000),(907/1000)), ((3351/31250),(28539/100000)), ((687089/1000000),(39793/40000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((533679/1000000),(727013/1000000)), ((167081/500000),(525491/1000000)), ((505911/1000000),(26121/31250)), ((37409/62500),(213579/250000)), ((79469/100000),(1)), ((680741/2000000),(560281/1000000))]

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
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(69347411073/125000000000)⟩, ⟨areaIndex (2,3,4),false,(427783907/500000000)⟩, ⟨areaIndex (1,3,9),false,(31616792841/62500000000)⟩,
   ⟨areaIndex (1,3,5),false,(1231759187/1250000000)⟩, ⟨areaIndex (1,3,4),false,(27899/31250)⟩, ⟨areaIndex (1,2,4),false,(2277/3125)⟩,
   ⟨areaIndex (1,2,3),false,(2065239/3125000)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩, ⟨areaIndex (0,3,4),false,(5077396557/6250000000)⟩,
   ⟨areaIndex (0,2,8),false,(5578897059/7812500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(3351/31250)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(687089/1000000)⟩, ⟨areaIndex (1,3,4),true,(71461/100000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(68463417897/400000000000)⟩, ⟨areaIndex (0,4,7),true,(594225993093/2000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(98383133677/200000000000)⟩, ⟨areaIndex (0,2,9),true,(209333774741/1000000000000)⟩,
   ⟨areaIndex (0,2,7),true,(43218336147/250000000000)⟩, ⟨areaIndex (0,2,5),true,(34321227759/200000000000)⟩, ⟨areaIndex (0,2,4),true,(367724702457/1000000000000)⟩,
   ⟨areaIndex (0,1,9),true,(1941167957/15625000000)⟩, ⟨areaIndex (0,1,8),true,(14383009863/125000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(3351/31250)⟩, ⟨areaIndex (0,1,3),true,(1172603443/6250000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (69347411073/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (427783907/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (31616792841/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (1231759187/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (27899/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (2277/3125) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (2065239/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (1133259/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (5077396557/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (5578897059/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (3351/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (687089/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (71461/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (68463417897/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (594225993093/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (98383133677/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (209333774741/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true true
      [((-1),[2, 9]), ((1),[0, 2]), ((-1),[0, 8])] (43218336147/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (34321227759/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (367724702457/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (1941167957/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (14383009863/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (3351/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (1172603443/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,3,4) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 9 1 2 3 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 0 7 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 2 4 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 2 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 0 3 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 7 1 3 4 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 7 1 3 4 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 8 9 1 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,2,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,3,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,4,7,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (3,4,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,5,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,8,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,3,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 0 9 1 3 4 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 2 4 0 3 5 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 7 9 2 3 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,3,5,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,4,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 3 5 0 2 4 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,2,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 45, 18],⟨areaIndex (0,4,8),false,(39149/62500)⟩⟩, .regular ⟨.polynomial 1,[46, 43, 18],⟨areaIndex (0,3,5),true,(178579/500000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 43, 15],⟨areaIndex (0,4,9),true,(60389/125000)⟩⟩, .regular ⟨.polynomial 3,[7, 37, 21],⟨areaIndex (1,4,8),false,(44173/62500)⟩⟩,
   .regular ⟨.polynomial 4,[5, 32, 22],⟨areaIndex (2,4,8),false,(10462/15625)⟩⟩, .regular ⟨.polynomial 5,[35, 27, 33, 31, 0],⟨areaIndex (2,3,7),true,(10931/100000)⟩⟩,
   .regular ⟨.polynomial 6,[61, 25, 52, 41, 10],⟨areaIndex (0,3,7),true,(879/8000)⟩⟩, .regular ⟨.polynomial 7,[62, 25, 52, 44, 15],⟨areaIndex (1,3,8),true,(20657/200000)⟩⟩,
   .regular ⟨.polynomial 8,[38, 24, 2, 26, 8],⟨areaIndex (2,3,8),true,(67331/500000)⟩⟩, .regular ⟨.polynomial 9,[59, 29, 53, 39, 17],⟨areaIndex (2,4,5),true,(15193/125000)⟩⟩,
   .regular ⟨.polynomial 10,[60, 28, 56, 35, 11],⟨areaIndex (0,4,8),true,(3131/15625)⟩⟩, .regular ⟨.polynomial 11,[50, 52, 5, 62, 46, 58, 18],⟨areaIndex (1,2,7),true,(20823/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(20823/200000)⟩, ⟨areaIndex (0,4,8),true,(3131/15625)⟩, ⟨areaIndex (2,4,5),true,(15193/125000)⟩,
   ⟨areaIndex (2,3,8),true,(67331/500000)⟩, ⟨areaIndex (1,3,8),true,(20657/200000)⟩, ⟨areaIndex (0,3,7),true,(879/8000)⟩,
   ⟨areaIndex (2,3,7),true,(10931/100000)⟩, ⟨areaIndex (2,4,8),false,(10462/15625)⟩, ⟨areaIndex (1,4,8),false,(44173/62500)⟩,
   ⟨areaIndex (0,4,9),true,(60389/125000)⟩, ⟨areaIndex (0,3,5),true,(178579/500000)⟩, ⟨areaIndex (0,4,8),false,(39149/62500)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[22, 67, 52, 47, 53, 4, 14],⟨areaIndex (0,7,8),true,(104771/1000000)⟩⟩, .regular ⟨.polynomial 13,[39, 5, 35, 50, 38, 48, 19],⟨areaIndex (4,7,8),true,(154357/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[38, 6, 36, 50, 37, 49, 20],⟨areaIndex (5,7,8),true,(37621/250000)⟩⟩, .regular ⟨.polynomial 15,[61, 37, 33, 63, 60, 41, 14],⟨areaIndex (2,3,7),true,(112509/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[36, 4, 49, 0, 52, 42, 20],⟨areaIndex (2,5,7),true,(95933/1000000)⟩⟩, .regular ⟨.polynomial 17,[54, 39, 35, 5, 9, 43, 13],⟨areaIndex (2,3,7),true,(60661/500000)⟩⟩,
   .regular ⟨.polynomial 18,[38, 49, 51, 32, 54, 30, 22],⟨areaIndex (5,8,9),true,(1747/15625)⟩⟩, .regular ⟨.polynomial 19,[67, 6, 41],⟨areaIndex (0,2,8),true,(92661/250000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 61, 35],⟨areaIndex (0,3,9),true,(2367/8000)⟩⟩, .regular ⟨.polynomial 21,[9, 56, 3],⟨areaIndex (1,2,3),true,(318437/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[48, 44, 8],⟨areaIndex (2,4,8),true,(340357/1000000)⟩⟩, .regular ⟨.polynomial 23,[6, 45, 8],⟨areaIndex (2,5,8),true,(339417/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(339417/1000000)⟩, ⟨areaIndex (2,4,8),true,(340357/1000000)⟩, ⟨areaIndex (1,2,3),true,(318437/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(2367/8000)⟩, ⟨areaIndex (0,2,8),true,(92661/250000)⟩, ⟨areaIndex (5,8,9),true,(1747/15625)⟩,
   ⟨areaIndex (2,3,7),true,(60661/500000)⟩, ⟨areaIndex (2,5,7),true,(95933/1000000)⟩, ⟨areaIndex (2,3,7),true,(112509/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(37621/250000)⟩, ⟨areaIndex (4,7,8),true,(154357/1000000)⟩, ⟨areaIndex (0,7,8),true,(104771/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[42, 40, 10],⟨areaIndex (3,4,7),true,(340357/1000000)⟩⟩, .regular ⟨.polynomial 25,[42, 39, 6],⟨areaIndex (3,5,9),true,(18613/62500)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(318437/1000000)⟩⟩, .regular ⟨.polynomial 27,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[37, 50, 15, 76, 7, 55, 42],⟨areaIndex (3,7,9),true,(119421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[37, 47, 18, 74, 83, 33],⟨areaIndex (1,4,8),false,(84511/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[38, 48, 19, 75, 80, 31],⟨areaIndex (2,4,8),false,(123517/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[38, 2, 72, 24, 87, 9, 69],⟨areaIndex (1,2,7),true,(13/100)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[38, 14, 67, 0, 84, 12, 77],⟨areaIndex (0,7,8),true,(136121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[34, 8, 59, 15, 89, 88, 87],⟨areaIndex (0,1,7),true,(52651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[35, 52, 11, 25, 90, 89, 88],⟨areaIndex (0,1,8),true,(132879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[36, 53, 12, 26, 85, 81],⟨areaIndex (0,4,8),true,(117831/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(117831/500000)⟩, ⟨areaIndex (0,1,8),true,(132879/1000000)⟩, ⟨areaIndex (0,1,7),true,(52651/500000)⟩,
   ⟨areaIndex (0,7,8),true,(136121/1000000)⟩, ⟨areaIndex (1,2,7),true,(13/100)⟩, ⟨areaIndex (2,4,8),false,(123517/200000)⟩,
   ⟨areaIndex (1,4,8),false,(84511/125000)⟩, ⟨areaIndex (3,7,9),true,(119421/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(318437/1000000)⟩, ⟨areaIndex (3,5,9),true,(18613/62500)⟩, ⟨areaIndex (3,4,7),true,(340357/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[37, 54, 13, 27, 85, 34, 80],⟨areaIndex (0,5,8),true,(20663/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[38, 55, 14, 28, 43, 42],⟨areaIndex (1,2,8),false,(7781/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[10, 55, 14, 29, 10],⟨areaIndex (2,5,8),false,(339669/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[8, 25, 61, 65, 69, 30],⟨areaIndex (2,3,7),true,(24957/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[1, 25, 62, 23, 67, 14, 54],⟨areaIndex (3,7,9),true,(121037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[41, 27, 57, 59, 71, 1],⟨areaIndex (2,3,8),true,(17157/125000)⟩⟩,
   .regular ⟨.polynomial 1,[87, 5, 59],⟨areaIndex (0,3,5),true,(39263/100000)⟩⟩, .regular ⟨.polynomial 28,[10, 84, 53],⟨areaIndex (0,8,9),true,(322121/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[79, 76, 3],⟨areaIndex (1,3,9),true,(307037/1000000)⟩⟩, .regular ⟨.polynomial 5,[75, 67, 3, 71, 14],⟨areaIndex (2,3,7),true,(5007/40000)⟩⟩,
   .regular ⟨.polynomial 6,[101, 21, 92, 81, 50],⟨areaIndex (0,3,7),true,(122769/1000000)⟩⟩, .regular ⟨.polynomial 8,[77, 63, 1, 65, 47],⟨areaIndex (2,3,8),true,(137321/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(137321/1000000)⟩, ⟨areaIndex (0,3,7),true,(122769/1000000)⟩, ⟨areaIndex (2,3,7),true,(5007/40000)⟩,
   ⟨areaIndex (1,3,9),true,(307037/1000000)⟩, ⟨areaIndex (0,8,9),true,(322121/1000000)⟩, ⟨areaIndex (0,3,5),true,(39263/100000)⟩,
   ⟨areaIndex (2,3,8),true,(17157/125000)⟩, ⟨areaIndex (3,7,9),true,(121037/1000000)⟩, ⟨areaIndex (2,3,7),true,(24957/200000)⟩,
   ⟨areaIndex (2,5,8),false,(339669/500000)⟩, ⟨areaIndex (1,2,8),false,(7781/12500)⟩, ⟨areaIndex (0,5,8),true,(20663/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[101, 77, 5, 21, 51],⟨areaIndex (0,2,5),true,(192377/1000000)⟩⟩, .regular ⟨.polynomial 31,[86, 90, 24, 100, 84, 46, 56],⟨areaIndex (1,4,7),true,(67801/250000)⟩⟩,
   .regular ⟨.polynomial 13,[76, 42, 72, 87, 27, 85, 56],⟨areaIndex (4,7,8),true,(162991/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 28, 68, 101, 96, 41, 52],⟨areaIndex (0,5,8),true,(209377/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[89, 74, 70, 20, 44, 78, 22],⟨areaIndex (2,3,7),true,(32597/250000)⟩⟩, .regular ⟨.polynomial 33,[83, 64, 73, 74, 43, 12, 25],⟨areaIndex (4,7,9),true,(19383/200000)⟩⟩,
   .regular ⟨.polynomial 34,[99, 2, 71],⟨areaIndex (0,3,5),true,(395377/1000000)⟩⟩, .regular ⟨.polynomial 20,[8, 96, 14],⟨areaIndex (0,3,9),true,(168403/500000)⟩⟩,
   .regular ⟨.polynomial 35,[99, 97, 2],⟨areaIndex (0,4,9),true,(487027/1000000)⟩⟩, .regular ⟨.polynomial 21,[25, 92, 4],⟨areaIndex (1,2,3),true,(88347/250000)⟩⟩,
   .regular ⟨.polynomial 22,[84, 80, 7],⟨areaIndex (2,4,8),true,(348991/1000000)⟩⟩, .regular ⟨.polynomial 24,[77, 75, 8],⟨areaIndex (3,4,7),true,(348991/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(348991/1000000)⟩, ⟨areaIndex (2,4,8),true,(348991/1000000)⟩, ⟨areaIndex (1,2,3),true,(88347/250000)⟩,
   ⟨areaIndex (0,4,9),true,(487027/1000000)⟩, ⟨areaIndex (0,3,9),true,(168403/500000)⟩, ⟨areaIndex (0,3,5),true,(395377/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(19383/200000)⟩, ⟨areaIndex (2,3,7),true,(32597/250000)⟩, ⟨areaIndex (0,5,8),true,(209377/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(162991/1000000)⟩, ⟨areaIndex (1,4,7),true,(67801/250000)⟩, ⟨areaIndex (0,2,5),true,(192377/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 26,[2],⟨areaIndex (1,2,5),true,(88347/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[70, 83, 28, 109, 5, 88, 75],⟨areaIndex (3,7,9),true,(124751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[70, 80, 26, 107, 28, 97, 12],⟨areaIndex (1,7,8),true,(14351/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[70, 1, 104, 16, 119, 5, 101],⟨areaIndex (1,2,7),true,(135737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[26, 86, 1, 0, 19, 91, 78],⟨areaIndex (3,7,9),true,(124977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[67, 0, 97, 100, 30, 110, 21],⟨areaIndex (0,7,8),true,(72487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[67, 6, 92, 13, 122, 121, 120],⟨areaIndex (0,1,7),true,(105453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[68, 85, 8, 19, 123, 122, 121],⟨areaIndex (0,1,8),true,(66939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[69, 86, 9, 20, 118, 114],⟨areaIndex (0,4,8),true,(120313/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[70, 87, 10, 21, 20, 14, 113],⟨areaIndex (0,5,8),true,(227143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[71, 88, 11, 22, 76, 75],⟨areaIndex (1,2,8),false,(155449/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[71, 20, 87, 89, 101, 18],⟨areaIndex (2,3,8),true,(27639/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(27639/200000)⟩, ⟨areaIndex (1,2,8),false,(155449/250000)⟩, ⟨areaIndex (0,5,8),true,(227143/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(120313/500000)⟩, ⟨areaIndex (0,1,8),true,(66939/500000)⟩, ⟨areaIndex (0,1,7),true,(105453/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(72487/500000)⟩, ⟨areaIndex (3,7,9),true,(124977/1000000)⟩, ⟨areaIndex (1,2,7),true,(135737/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(14351/125000)⟩, ⟨areaIndex (3,7,9),true,(124751/1000000)⟩, ⟨areaIndex (1,2,5),true,(88347/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 1,[117, 2, 89],⟨areaIndex (0,3,5),true,(413143/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 114, 83],⟨areaIndex (0,8,9),true,(165487/500000)⟩⟩,
   .regular ⟨.polynomial 29,[109, 106, 9],⟨areaIndex (1,3,9),true,(310977/1000000)⟩⟩, .regular ⟨.polynomial 6,[130, 15, 121, 110, 79],⟨areaIndex (0,3,7),true,(15573/125000)⟩⟩,
   .regular ⟨.polynomial 30,[129, 105, 3, 15, 79],⟨areaIndex (0,2,5),true,(213659/1000000)⟩⟩, .regular ⟨.polynomial 31,[114, 118, 17, 128, 112, 20, 84],⟨areaIndex (1,4,7),true,(273739/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[104, 70, 100, 115, 19, 113, 84],⟨areaIndex (4,7,8),true,(82103/500000)⟩⟩, .regular ⟨.polynomial 17,[116, 101, 97, 15, 71, 105, 49],⟨areaIndex (2,3,7),true,(131177/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[110, 91, 100, 101, 70, 15, 52],⟨areaIndex (4,7,9),true,(97443/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 122, 16],⟨areaIndex (0,3,9),true,(342561/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[125, 123, 1],⟨areaIndex (0,4,9),true,(97511/200000)⟩⟩, .regular ⟨.polynomial 21,[19, 118, 3],⟨areaIndex (1,2,3),true,(179957/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(179957/500000)⟩, ⟨areaIndex (0,4,9),true,(97511/200000)⟩, ⟨areaIndex (0,3,9),true,(342561/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(97443/1000000)⟩, ⟨areaIndex (2,3,7),true,(131177/1000000)⟩, ⟨areaIndex (4,7,8),true,(82103/500000)⟩,
   ⟨areaIndex (1,4,7),true,(273739/1000000)⟩, ⟨areaIndex (0,2,5),true,(213659/1000000)⟩, ⟨areaIndex (0,3,7),true,(15573/125000)⟩,
   ⟨areaIndex (1,3,9),true,(310977/1000000)⟩, ⟨areaIndex (0,8,9),true,(165487/500000)⟩, ⟨areaIndex (0,3,5),true,(413143/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[110, 106, 5],⟨areaIndex (2,4,8),true,(175103/500000)⟩⟩, .regular ⟨.polynomial 24,[103, 101, 6],⟨areaIndex (3,4,7),true,(175103/500000)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (1,2,5),true,(179957/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[96, 109, 21, 135, 5, 114, 101],⟨areaIndex (3,7,9),true,(125501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[96, 106, 19, 133, 21, 123, 10],⟨areaIndex (1,7,8),true,(28779/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[96, 1, 130, 13, 145, 5, 127],⟨areaIndex (1,2,7),true,(17101/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[19, 112, 1, 0, 15, 117, 104],⟨areaIndex (3,7,9),true,(62801/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[93, 0, 123, 126, 23, 136, 17],⟨areaIndex (0,7,8),true,(146899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[93, 6, 118, 12, 148, 147, 146],⟨areaIndex (0,1,7),true,(52733/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[94, 111, 8, 21, 149, 148, 147],⟨areaIndex (0,1,8),true,(134027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[95, 112, 9, 22, 17, 21, 138],⟨areaIndex (0,5,8),true,(118579/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[96, 113, 10, 23, 101, 100],⟨areaIndex (1,2,8),false,(6217/10000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),false,(6217/10000)⟩, ⟨areaIndex (0,5,8),true,(118579/500000)⟩, ⟨areaIndex (0,1,8),true,(134027/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(52733/500000)⟩, ⟨areaIndex (0,7,8),true,(146899/1000000)⟩, ⟨areaIndex (3,7,9),true,(62801/500000)⟩,
   ⟨areaIndex (1,2,7),true,(17101/125000)⟩, ⟨areaIndex (1,7,8),true,(28779/250000)⟩, ⟨areaIndex (3,7,9),true,(125501/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(179957/500000)⟩, ⟨areaIndex (3,4,7),true,(175103/500000)⟩, ⟨areaIndex (2,4,8),true,(175103/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[96, 17, 112, 114, 126, 16],⟨areaIndex (2,3,8),true,(138327/1000000)⟩⟩, .regular ⟨.polynomial 36,[145, 5, 119],⟨areaIndex (0,2,8),true,(103193/250000)⟩⟩,
   .regular ⟨.polynomial 1,[143, 3, 115],⟨areaIndex (0,3,5),true,(211579/500000)⟩⟩, .regular ⟨.polynomial 28,[7, 140, 109],⟨areaIndex (0,8,9),true,(332899/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[135, 132, 9],⟨areaIndex (1,3,9),true,(155801/500000)⟩⟩, .regular ⟨.polynomial 6,[156, 15, 147, 136, 105],⟨areaIndex (0,3,7),true,(124839/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[155, 131, 3, 15, 105],⟨areaIndex (0,2,5),true,(220053/1000000)⟩⟩, .regular ⟨.polynomial 31,[140, 144, 17, 154, 138, 20, 110],⟨areaIndex (1,4,7),true,(68523/250000)⟩⟩,
   .regular ⟨.polynomial 13,[130, 96, 126, 141, 19, 139, 110],⟨areaIndex (4,7,8),true,(164377/1000000)⟩⟩, .regular ⟨.polynomial 17,[142, 127, 123, 15, 97, 131, 75],⟨areaIndex (2,3,7),true,(5253/40000)⟩⟩,
   .regular ⟨.polynomial 37,[156, 123, 21, 7, 8, 126, 78],⟨areaIndex (0,4,8),true,(30427/125000)⟩⟩, .regular ⟨.polynomial 33,[137, 118, 127, 128, 97, 16, 79],⟨areaIndex (4,7,9),true,(97527/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(97527/1000000)⟩, ⟨areaIndex (0,4,8),true,(30427/125000)⟩, ⟨areaIndex (2,3,7),true,(5253/40000)⟩,
   ⟨areaIndex (4,7,8),true,(164377/1000000)⟩, ⟨areaIndex (1,4,7),true,(68523/250000)⟩, ⟨areaIndex (0,2,5),true,(220053/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(124839/1000000)⟩, ⟨areaIndex (1,3,9),true,(155801/500000)⟩, ⟨areaIndex (0,8,9),true,(332899/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(211579/500000)⟩, ⟨areaIndex (0,2,8),true,(103193/250000)⟩, ⟨areaIndex (2,3,8),true,(138327/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[6, 149, 17],⟨areaIndex (0,3,9),true,(343441/1000000)⟩⟩, .regular ⟨.polynomial 35,[152, 150, 1],⟨areaIndex (0,4,9),true,(487639/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[20, 145, 4],⟨areaIndex (1,2,3),true,(361133/1000000)⟩⟩, .regular ⟨.polynomial 22,[137, 133, 6],⟨areaIndex (2,4,8),true,(350377/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[130, 128, 7],⟨areaIndex (3,4,7),true,(350377/1000000)⟩⟩, .regular ⟨.polynomial 26,[2],⟨areaIndex (1,2,5),true,(361133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[123, 136, 22, 162, 5, 141, 128],⟨areaIndex (3,7,9),true,(25123/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[123, 133, 8, 160, 22, 150, 11],⟨areaIndex (1,7,8),true,(57579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[123, 1, 157, 14, 172, 5, 154],⟨areaIndex (1,2,7),true,(8563/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[21, 139, 1, 0, 16, 144, 131],⟨areaIndex (3,7,9),true,(1257/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[120, 0, 150, 153, 24, 163, 18],⟨areaIndex (0,7,8),true,(73649/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[120, 6, 145, 13, 175, 174, 173],⟨areaIndex (0,1,7),true,(105469/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(105469/1000000)⟩, ⟨areaIndex (0,7,8),true,(73649/500000)⟩, ⟨areaIndex (3,7,9),true,(1257/10000)⟩,
   ⟨areaIndex (1,2,7),true,(8563/62500)⟩, ⟨areaIndex (1,7,8),true,(57579/500000)⟩, ⟨areaIndex (3,7,9),true,(25123/200000)⟩,
   ⟨areaIndex (1,2,5),true,(361133/1000000)⟩, ⟨areaIndex (3,4,7),true,(350377/1000000)⟩, ⟨areaIndex (2,4,8),true,(350377/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(361133/1000000)⟩, ⟨areaIndex (0,4,9),true,(487639/1000000)⟩, ⟨areaIndex (0,3,9),true,(343441/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[121, 138, 8, 23, 176, 175, 174],⟨areaIndex (0,1,8),true,(4189/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[122, 139, 9, 24, 18, 22, 165],⟨areaIndex (0,5,8),true,(121009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[123, 140, 10, 25, 128, 127],⟨areaIndex (1,2,8),false,(621687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[123, 18, 139, 141, 153, 17],⟨areaIndex (2,3,8),true,(8647/62500)⟩⟩,
   .regular ⟨.polynomial 36,[172, 5, 146],⟨areaIndex (0,2,8),true,(413171/1000000)⟩⟩, .regular ⟨.polynomial 1,[170, 3, 142],⟨areaIndex (0,3,5),true,(214009/500000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 167, 136],⟨areaIndex (0,8,9),true,(166649/500000)⟩⟩, .regular ⟨.polynomial 29,[162, 159, 9],⟨areaIndex (1,3,9),true,(3117/10000)⟩⟩,
   .regular ⟨.polynomial 6,[183, 15, 174, 163, 132],⟨areaIndex (0,3,7),true,(999/8000)⟩⟩, .regular ⟨.polynomial 30,[182, 158, 3, 15, 132],⟨areaIndex (0,2,5),true,(111179/500000)⟩⟩,
   .regular ⟨.polynomial 31,[167, 171, 17, 181, 165, 20, 137],⟨areaIndex (1,4,7),true,(8567/31250)⟩⟩, .regular ⟨.polynomial 13,[157, 123, 153, 168, 19, 166, 137],⟨areaIndex (4,7,8),true,(164401/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(164401/1000000)⟩, ⟨areaIndex (1,4,7),true,(8567/31250)⟩, ⟨areaIndex (0,2,5),true,(111179/500000)⟩,
   ⟨areaIndex (0,3,7),true,(999/8000)⟩, ⟨areaIndex (1,3,9),true,(3117/10000)⟩, ⟨areaIndex (0,8,9),true,(166649/500000)⟩,
   ⟨areaIndex (0,3,5),true,(214009/500000)⟩, ⟨areaIndex (0,2,8),true,(413171/1000000)⟩, ⟨areaIndex (2,3,8),true,(8647/62500)⟩,
   ⟨areaIndex (1,2,8),false,(621687/1000000)⟩, ⟨areaIndex (0,5,8),true,(121009/500000)⟩, ⟨areaIndex (0,1,8),true,(4189/31250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 17,[169, 154, 150, 15, 124, 158, 102],⟨areaIndex (2,3,7),true,(16419/125000)⟩⟩, .regular ⟨.polynomial 37,[183, 150, 21, 7, 8, 153, 105],⟨areaIndex (0,4,8),true,(122707/500000)⟩⟩,
   .regular ⟨.polynomial 33,[164, 145, 154, 155, 124, 16, 106],⟨areaIndex (4,7,9),true,(4877/50000)⟩⟩, .regular ⟨.polynomial 35,[178, 176, 0],⟨areaIndex (0,4,9),true,(121913/250000)⟩⟩,
   .regular ⟨.polynomial 21,[19, 171, 3],⟨areaIndex (1,2,3),true,(4517/12500)⟩⟩, .regular ⟨.polynomial 22,[163, 159, 5],⟨areaIndex (2,4,8),true,(350401/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[156, 154, 6],⟨areaIndex (3,4,7),true,(350401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[147, 157, 5, 184, 19, 174, 8],⟨areaIndex (1,7,8),true,(28791/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[147, 22, 181, 11, 196, 3, 178],⟨areaIndex (1,2,7),true,(27409/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[18, 163, 1, 0, 13, 168, 155],⟨areaIndex (3,7,9),true,(25143/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[144, 0, 174, 177, 21, 187, 15],⟨areaIndex (0,7,8),true,(147377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[144, 161, 5, 19, 13, 17, 187],⟨areaIndex (0,5,8),true,(244269/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(244269/1000000)⟩, ⟨areaIndex (0,7,8),true,(147377/1000000)⟩, ⟨areaIndex (3,7,9),true,(25143/200000)⟩,
   ⟨areaIndex (1,2,7),true,(27409/200000)⟩, ⟨areaIndex (1,7,8),true,(28791/250000)⟩, ⟨areaIndex (3,4,7),true,(350401/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(350401/1000000)⟩, ⟨areaIndex (1,2,3),true,(4517/12500)⟩, ⟨areaIndex (0,4,9),true,(121913/250000)⟩,
   ⟨areaIndex (4,7,9),true,(4877/50000)⟩, ⟨areaIndex (0,4,8),true,(122707/500000)⟩, ⟨areaIndex (2,3,7),true,(16419/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[145, 162, 6, 20, 150, 149],⟨areaIndex (1,2,8),false,(124337/200000)⟩⟩, .regular ⟨.polynomial 36,[193, 2, 167],⟨areaIndex (0,2,8),true,(1653/4000)⟩⟩,
   .regular ⟨.polynomial 1,[191, 2, 163],⟨areaIndex (0,3,5),true,(430269/1000000)⟩⟩, .regular ⟨.polynomial 29,[182, 179, 5],⟨areaIndex (1,3,9),true,(62343/200000)⟩⟩,
   .regular ⟨.polynomial 6,[203, 9, 194, 183, 152],⟨areaIndex (0,3,7),true,(1561/12500)⟩⟩, .regular ⟨.polynomial 31,[186, 190, 10, 200, 184, 13, 156],⟨areaIndex (1,4,7),true,(274151/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[176, 142, 172, 187, 12, 185, 156],⟨areaIndex (4,7,8),true,(32881/200000)⟩⟩, .regular ⟨.polynomial 17,[188, 173, 169, 10, 143, 177, 121],⟨areaIndex (2,3,7),true,(131357/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[202, 169, 14, 5, 6, 172, 124],⟨areaIndex (0,4,8),true,(246303/1000000)⟩⟩, .regular ⟨.polynomial 21,[12, 188, 1],⟨areaIndex (1,2,3),true,(180701/500000)⟩⟩,
   .regular ⟨.polynomial 22,[180, 176, 3],⟨areaIndex (2,4,8),true,(70081/200000)⟩⟩, .regular ⟨.polynomial 24,[173, 171, 4],⟨areaIndex (3,4,7),true,(70081/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(70081/200000)⟩, ⟨areaIndex (2,4,8),true,(70081/200000)⟩, ⟨areaIndex (1,2,3),true,(180701/500000)⟩,
   ⟨areaIndex (0,4,8),true,(246303/1000000)⟩, ⟨areaIndex (2,3,7),true,(131357/1000000)⟩, ⟨areaIndex (4,7,8),true,(32881/200000)⟩,
   ⟨areaIndex (1,4,7),true,(274151/1000000)⟩, ⟨areaIndex (0,3,7),true,(1561/12500)⟩, ⟨areaIndex (1,3,9),true,(62343/200000)⟩,
   ⟨areaIndex (0,3,5),true,(430269/1000000)⟩, ⟨areaIndex (0,2,8),true,(1653/4000)⟩, ⟨areaIndex (1,2,8),false,(124337/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[164, 174, 3, 201, 36, 191, 6],⟨areaIndex (1,7,8),true,(23033/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[164, 15, 198, 8, 213, 3, 195],⟨areaIndex (1,2,7),true,(34263/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[13, 180, 1, 0, 10, 185, 172],⟨areaIndex (3,7,9),true,(62859/500000)⟩⟩, .regular ⟨.polynomial 29,[194, 191, 0],⟨areaIndex (1,3,9),true,(155859/500000)⟩⟩,
   .regular ⟨.polynomial 6,[215, 4, 206, 195, 164],⟨areaIndex (0,3,7),true,(124881/1000000)⟩⟩, .regular ⟨.polynomial 17,[198, 183, 179, 3, 153, 187, 131],⟨areaIndex (2,3,7),true,(65679/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4, 197, 0],⟨areaIndex (1,2,3),true,(36141/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[170, 4, 204, 2, 219, 0, 201],⟨areaIndex (1,2,7),true,(137053/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 7, 186],⟨areaIndex (1,2,8),true,(172609/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(172609/500000)⟩, ⟨areaIndex (1,2,7),true,(137053/1000000)⟩, ⟨areaIndex (1,2,3),true,(36141/100000)⟩,
   ⟨areaIndex (2,3,7),true,(65679/500000)⟩, ⟨areaIndex (0,3,7),true,(124881/1000000)⟩, ⟨areaIndex (1,3,9),true,(155859/500000)⟩,
   ⟨areaIndex (3,7,9),true,(62859/500000)⟩, ⟨areaIndex (1,2,7),true,(34263/250000)⟩, ⟨areaIndex (1,7,8),true,(23033/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(2277/3125)⟩, ⟨areaIndex (1,2,8),true,(172609/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(155859/500000)⟩, ⟨areaIndex (1,7,8),true,(23033/200000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(70081/200000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state13.contains) = true := by decide +kernel
  intro e he
  exact hb14 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhStage1
