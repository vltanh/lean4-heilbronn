module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmmHLm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhlmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((108837/500000),(89649/250000)), ((121317/500000),(361109/1000000)), ((737483/1000000),(175679/200000)), ((101827/125000),(907/1000)), ((25139/62500),(610597/1000000)), ((101827/125000),(1)), ((175061/1000000),(16521/50000)), ((15013/62500),(175641/500000)), ((97347/125000),(859899/1000000)), ((20771/40000),(308213/500000)), ((57311/125000),(281659/500000)), ((294683/500000),(692937/1000000)), ((892973/1000000),(1)), ((142229/1000000),(223843/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) false, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,6) true, Bracket.fact (0,3,6) false,
   Bracket.fact (0,6,7) true, Bracket.fact (0,6,8) true, Bracket.fact (1,4,6) true,
   Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false, Bracket.fact (2,4,6) true,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true,
   Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (4,6,8) true, Bracket.fact (4,6,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (5,6,9) true,
   Bracket.fact (5,7,9) false, Bracket.fact (6,7,8) true, Bracket.fact (6,7,9) false,
   Bracket.fact (6,8,9) false, Bracket.fact (0,6,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(194139025027/1000000000000)⟩, ⟨areaIndex (5,7,9),false,(401206590043/1000000000000)⟩, ⟨areaIndex (3,8,9),false,(51766584219/125000000000)⟩,
   ⟨areaIndex (2,3,5),false,(931414081/1000000000)⟩, ⟨areaIndex (1,3,9),false,(289605776593/500000000000)⟩, ⟨areaIndex (1,3,4),false,(7842017907/12500000000)⟩,
   ⟨areaIndex (1,2,4),false,(635761/1000000)⟩, ⟨areaIndex (1,2,3),false,(576635227/1000000000)⟩, ⟨areaIndex (0,8,9),false,(51776252651/100000000000)⟩,
   ⟨areaIndex (0,7,9),false,(92725416011/200000000000)⟩, ⟨areaIndex (0,5,8),false,(110174579417/250000000000)⟩, ⟨areaIndex (0,5,7),false,(336360672537/500000000000)⟩,
   ⟨areaIndex (0,4,9),false,(165678498133/200000000000)⟩, ⟨areaIndex (0,3,9),false,(764771/1000000)⟩, ⟨areaIndex (0,3,5),false,(391163/500000)⟩,
   ⟨areaIndex (0,3,4),false,(16944425031/31250000000)⟩, ⟨areaIndex (0,2,7),false,(268719708983/500000000000)⟩, ⟨areaIndex (0,2,4),false,(205025584537/250000000000)⟩,
   ⟨areaIndex (0,2,3),false,(42015566579/50000000000)⟩, ⟨areaIndex (0,1,8),false,(322737125697/1000000000000)⟩, ⟨areaIndex (0,1,7),false,(200730537637/500000000000)⟩,
   ⟨areaIndex (0,1,5),false,(141252479767/500000000000)⟩, ⟨areaIndex (0,1,4),false,(3520112491/7812500000)⟩, ⟨areaIndex (0,1,3),false,(139157405009/250000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,6,9),true,(37408888701/100000000000)⟩, ⟨areaIndex (4,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,6,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(221296548269/1000000000000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(25139/62500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(101827/125000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(146075929179/500000000000)⟩, ⟨areaIndex (1,5,7),true,(527753096847/1000000000000)⟩, ⟨areaIndex (1,4,9),true,(29751116101/62500000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,6),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(4657982093/12500000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(101827/125000)⟩, ⟨areaIndex (1,3,4),true,(51575673/125000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(55455509721/250000000000)⟩, ⟨areaIndex (1,2,7),true,(3908832177/20000000000)⟩,
   ⟨areaIndex (1,2,5),true,(19162517649/62500000000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,7),true,(171039908497/500000000000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(128106494027/1000000000000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,9),true,(167133136297/1000000000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(279/1000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (7,8,9) true false
      [((1),[10, 13]), ((-1),[9, 10]), ((-1),[8, 13]), ((-1),[11, 12]), ((1),[8, 11]), ((1),[9, 12])] (194139025027/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (401206590043/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (51766584219/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (931414081/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (289605776593/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (7842017907/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (635761/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (576635227/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (51776252651/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,7,9) false false
      [((-1),[8, 13]), ((1),[0, 8]), ((1),[9, 12]), ((-1),[0, 12])] (92725416011/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false false
      [((1),[5, 10]), ((-1),[0, 10])] (110174579417/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (336360672537/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (165678498133/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (764771/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (391163/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (16944425031/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (268719708983/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (205025584537/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (42015566579/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (322737125697/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (200730537637/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (141252479767/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (3520112491/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (139157405009/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,6,9) true true
      [((-1),[6, 13]), ((1),[6]), ((1),[4, 13]), ((1),[7, 12]), ((-1),[4, 7]), ((-1),[12])] (37408888701/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,6,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,6,7) false true
      [((1),[6, 9]), ((-1),[2, 9]), ((-1),[7, 8]), ((1),[2, 7])] (221296548269/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (25139/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (101827/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (146075929179/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (527753096847/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (29751116101/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (4657982093/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (101827/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (51575673/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (55455509721/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true true
      [((-1),[2, 9]), ((1),[1, 9])] (3908832177/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (19162517649/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (171039908497/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (128106494027/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (167133136297/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,8) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,7) 6

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,7,9) 6

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (1,2,3) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (1,2,4) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,1,3,6,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,1,3,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨0,1,3,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨0,2,6,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨0,3,6,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨0,4,6,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨0,6,7,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨2,0,4,7,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨4,0,1,2,6⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨6,0,2,4,7⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨6,0,2,7,9⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨6,0,4,7,9⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨6,0,7,8,9⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨7,3,4,6,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨8,0,3,7,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨8,0,5,7,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨9,0,2,7,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 0 3 1 4 8 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 0 3 1 5 7 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 0 3 4 6 8 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 0 3 5 7 8 9

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 0 6 1 2 3 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 0 9 1 3 4 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 0 9 1 4 6 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 4 0 2 6 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 1 4 0 3 5 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 1 4 0 6 7 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 3 5 2 4 8 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 4 5 1 2 3 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 4 8 0 6 7 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 5 7 0 3 4 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 7 9 1 2 3 5

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,1,6,7)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,1,6,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,6,7,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (1,3,7,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (1,4,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (1,4,8,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def terms52 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms53 : SignedPoly := [((-1),[(0,7,9),(0,1,7)]), ((1023/1000),[(0,7,9)]), ((-1023/1000),[(1,7,9)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms54 : SignedPoly := [((1),[(0,1,7),(0,1,8)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(1,7,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 7) (c := 3) (d := 8) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms55 : SignedPoly := [((1),[(0,1,8),(0,1,7)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,7,8)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 8) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[22, 75, 52],⟨areaIndex (0,4,6),false,(10583/40000)⟩⟩, .regular ⟨.polynomial 1,[20, 76, 48],⟨areaIndex (0,6,8),false,(68369/500000)⟩⟩,
   .regular ⟨.polynomial 2,[71, 64, 42],⟨areaIndex (0,2,7),true,(6364/15625)⟩⟩, .regular ⟨.polynomial 2,[19, 72, 65],⟨areaIndex (2,6,7),false,(4393/12500)⟩⟩,
   .regular ⟨.polynomial 3,[13, 66, 65],⟨areaIndex (6,7,9),false,(69407/250000)⟩⟩, .regular ⟨.polynomial 4,[64, 59, 50],⟨areaIndex (1,2,3),true,(381441/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[64, 57, 47],⟨areaIndex (1,2,4),true,(203911/500000)⟩⟩, .regular ⟨.polynomial 6,[30, 5, 82, 73, 80],⟨areaIndex (0,3,6),false,(48361/200000)⟩⟩,
   .regular ⟨.polynomial 7,[82, 74, 81, 75, 31],⟨areaIndex (0,7,8),true,(23307/250000)⟩⟩, .regular ⟨.polynomial 8,[82, 74, 81, 75, 17],⟨areaIndex (0,1,3),true,(403987/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[83, 75, 82, 76, 33],⟨areaIndex (0,8,9),true,(187889/500000)⟩⟩, .regular ⟨.polynomial 9,[8, 72, 79, 73, 20],⟨areaIndex (0,2,6),true,(107397/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(107397/1000000)⟩, ⟨areaIndex (0,8,9),true,(187889/500000)⟩, ⟨areaIndex (0,1,3),true,(403987/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(23307/250000)⟩, ⟨areaIndex (0,3,6),false,(48361/200000)⟩, ⟨areaIndex (1,2,4),true,(203911/500000)⟩,
   ⟨areaIndex (1,2,3),true,(381441/1000000)⟩, ⟨areaIndex (6,7,9),false,(69407/250000)⟩, ⟨areaIndex (2,6,7),false,(4393/12500)⟩,
   ⟨areaIndex (0,2,7),true,(6364/15625)⟩, ⟨areaIndex (0,6,8),false,(68369/500000)⟩, ⟨areaIndex (0,4,6),false,(10583/40000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[79, 73, 77, 74, 21],⟨areaIndex (0,3,6),true,(78933/500000)⟩⟩, .regular ⟨.polynomial 11,[77, 74, 76, 75, 22],⟨areaIndex (0,4,6),true,(207829/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[78, 75, 77, 76, 13],⟨areaIndex (0,7,9),true,(364189/1000000)⟩⟩, .regular ⟨.polynomial 12,[77, 4, 76, 6, 24],⟨areaIndex (0,6,8),true,(47039/500000)⟩⟩,
   .regular ⟨.polynomial 13,[86, 54, 84, 58, 32],⟨areaIndex (2,4,9),true,(142259/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 62, 88, 71, 24],⟨areaIndex (0,3,7),true,(177083/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[0, 62, 83, 63, 36],⟨areaIndex (3,7,9),true,(19281/200000)⟩⟩, .regular ⟨.polynomial 16,[74, 64, 73, 65, 26],⟨areaIndex (3,5,7),true,(262763/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[90, 72, 6, 13, 42],⟨areaIndex (2,4,6),true,(331353/1000000)⟩⟩, .regular ⟨.polynomial 18,[97, 62, 91, 72, 27],⟨areaIndex (0,4,8),true,(142331/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[0, 5, 85, 63, 39],⟨areaIndex (4,8,9),true,(103389/1000000)⟩⟩, .regular ⟨.polynomial 20,[3, 49, 59, 51, 24],⟨areaIndex (3,5,8),true,(110889/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(110889/500000)⟩, ⟨areaIndex (4,8,9),true,(103389/1000000)⟩, ⟨areaIndex (0,4,8),true,(142331/1000000)⟩,
   ⟨areaIndex (2,4,6),true,(331353/1000000)⟩, ⟨areaIndex (3,5,7),true,(262763/1000000)⟩, ⟨areaIndex (3,7,9),true,(19281/200000)⟩,
   ⟨areaIndex (0,3,7),true,(177083/1000000)⟩, ⟨areaIndex (2,4,9),true,(142259/1000000)⟩, ⟨areaIndex (0,6,8),true,(47039/500000)⟩,
   ⟨areaIndex (0,7,9),true,(364189/1000000)⟩, ⟨areaIndex (0,4,6),true,(207829/1000000)⟩, ⟨areaIndex (0,3,6),true,(78933/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 21,[12, 57, 86, 3, 23],⟨areaIndex (2,6,7),true,(9189/40000)⟩⟩, .regular ⟨.polynomial 22,[87, 64, 86, 0, 20],⟨areaIndex (0,2,6),true,(54053/500000)⟩⟩,
   .regular ⟨.polynomial 23,[88, 57, 87, 59, 21],⟨areaIndex (0,4,6),true,(54693/250000)⟩⟩, .regular ⟨.polynomial 24,[25, 22, 88, 52, 89],⟨areaIndex (6,8,9),false,(315197/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[63, 57, 9, 61, 23],⟨areaIndex (3,4,7),true,(64017/500000)⟩⟩, .regular ⟨.polynomial 26,[95, 53, 18, 63, 31],⟨areaIndex (0,7,8),true,(105271/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 56, 19, 58, 40],⟨areaIndex (7,8,9),true,(20303/200000)⟩⟩, .regular ⟨.polynomial 28,[103, 75, 96, 88, 35],⟨areaIndex (0,2,9),true,(69133/500000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 61, 95, 70, 41],⟨areaIndex (2,4,9),true,(83473/500000)⟩⟩, .regular ⟨.polynomial 30,[1, 2, 22, 71, 42],⟨areaIndex (2,8,9),true,(26413/250000)⟩⟩,
   .regular ⟨.polynomial 31,[85, 99, 11, 24, 84, 100, 49],⟨areaIndex (1,8,9),true,(69427/250000)⟩⟩, .regular ⟨.polynomial 32,[84, 101, 63, 25, 83, 17, 49],⟨areaIndex (1,7,8),true,(176891/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(176891/1000000)⟩, ⟨areaIndex (1,8,9),true,(69427/250000)⟩, ⟨areaIndex (2,8,9),true,(26413/250000)⟩,
   ⟨areaIndex (2,4,9),true,(83473/500000)⟩, ⟨areaIndex (0,2,9),true,(69133/500000)⟩, ⟨areaIndex (7,8,9),true,(20303/200000)⟩,
   ⟨areaIndex (0,7,8),true,(105271/1000000)⟩, ⟨areaIndex (3,4,7),true,(64017/500000)⟩, ⟨areaIndex (6,8,9),false,(315197/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(54693/250000)⟩, ⟨areaIndex (0,2,6),true,(54053/500000)⟩, ⟨areaIndex (2,6,7),true,(9189/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[68, 101, 13, 23, 67, 102, 8],⟨areaIndex (0,3,4),true,(14677/40000)⟩⟩, .regular ⟨.polynomial 34,[65, 102, 63, 19, 64, 103, 51],⟨areaIndex (7,8,9),true,(136717/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[66, 103, 64, 20, 65, 104, 38],⟨areaIndex (0,3,5),true,(550933/1000000)⟩⟩, .regular ⟨.polynomial 35,[33, 101, 84, 114, 93, 13, 31],⟨areaIndex (1,2,7),true,(224051/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[96, 25, 11, 112, 94, 103, 53],⟨areaIndex (1,4,7),true,(308859/1000000)⟩⟩, .regular ⟨.polynomial 37,[93, 26, 74, 113, 0, 102, 53],⟨areaIndex (1,6,7),true,(2637/20000)⟩⟩,
   .regular ⟨.polynomial 38,[16, 1, 104, 35, 39, 94, 38],⟨areaIndex (0,1,4),true,(77677/250000)⟩⟩, .regular ⟨.polynomial 39,[4, 94, 19, 0, 109, 96, 48],⟨areaIndex (0,5,8),true,(61687/250000)⟩⟩,
   .regular ⟨.polynomial 40,[106, 94, 29, 96, 105, 3, 66],⟨areaIndex (6,7,9),true,(23717/100000)⟩⟩, .regular ⟨.polynomial 41,[86, 81, 11, 82, 12, 21, 48],⟨areaIndex (4,8,9),true,(23919/200000)⟩⟩,
   .regular ⟨.polynomial 42,[91, 99, 100, 89, 6, 83, 53],⟨areaIndex (4,5,7),true,(32221/200000)⟩⟩, .regular ⟨.polynomial 43,[109, 1, 32, 79, 108, 77, 42],⟨areaIndex (0,4,8),true,(193211/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(193211/1000000)⟩, ⟨areaIndex (4,5,7),true,(32221/200000)⟩, ⟨areaIndex (4,8,9),true,(23919/200000)⟩,
   ⟨areaIndex (6,7,9),true,(23717/100000)⟩, ⟨areaIndex (0,5,8),true,(61687/250000)⟩, ⟨areaIndex (0,1,4),true,(77677/250000)⟩,
   ⟨areaIndex (1,6,7),true,(2637/20000)⟩, ⟨areaIndex (1,4,7),true,(308859/1000000)⟩, ⟨areaIndex (1,2,7),true,(224051/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(550933/1000000)⟩, ⟨areaIndex (7,8,9),true,(136717/1000000)⟩, ⟨areaIndex (0,3,4),true,(14677/40000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 44,[11, 76, 0, 28, 114, 1, 59],⟨areaIndex (3,4,8),true,(9279/62500)⟩⟩, .regular ⟨.polynomial 45,[43, 76, 104, 87, 109, 30, 52],⟨areaIndex (1,7,9),true,(22733/100000)⟩⟩,
   .regular ⟨.polynomial 46,[125, 112, 8],⟨areaIndex (0,1,7),true,(6357/20000)⟩⟩, .regular ⟨.polynomial 47,[126, 35, 98],⟨areaIndex (0,1,8),true,(140039/500000)⟩⟩,
   .regular ⟨.polynomial 48,[114, 113, 7],⟨areaIndex (0,7,9),true,(42317/100000)⟩⟩, .regular ⟨.polynomial 49,[107, 3, 34],⟨areaIndex (1,3,9),true,(83347/200000)⟩⟩,
   .regular ⟨.polynomial 50,[105, 18, 84],⟨areaIndex (1,4,7),true,(362891/1000000)⟩⟩, .regular ⟨.polynomial 51,[106, 20, 9],⟨areaIndex (1,4,9),true,(490303/1000000)⟩⟩,
   .support 52 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [5, 65] ⟨areaIndex (0,1,9),true,(173799/1000000)⟩, .support 53 ⟨areaIndex (0,7,9), areaIndex (0,1,7), areaIndex (1,7,9), (1023/1000)⟩ [4, 77] ⟨areaIndex (1,7,9),true,(257103/1000000)⟩,
   .support 54 ⟨areaIndex (0,1,7), areaIndex (0,1,8), areaIndex (1,7,8), (1023/1000)⟩ [7, 77] ⟨areaIndex (1,7,8),true,(108787/500000)⟩, .support 55 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [7, 79] ⟨areaIndex (0,7,8),true,(34033/200000)⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(34033/200000)⟩, ⟨areaIndex (1,7,8),true,(108787/500000)⟩, ⟨areaIndex (1,7,9),true,(257103/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(173799/1000000)⟩, ⟨areaIndex (1,4,9),true,(490303/1000000)⟩, ⟨areaIndex (1,4,7),true,(362891/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(83347/200000)⟩, ⟨areaIndex (0,7,9),true,(42317/100000)⟩, ⟨areaIndex (0,1,8),true,(140039/500000)⟩,
   ⟨areaIndex (0,1,7),true,(6357/20000)⟩, ⟨areaIndex (1,7,9),true,(22733/100000)⟩, ⟨areaIndex (3,4,8),true,(9279/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 6,1,7, false⟩,[82, 112, 33, 135, 9, 5],⟨areaIndex (1,6,7),true,(140507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,7), 6,0,8, true⟩,[81, 0, 123, 136, 9, 1],⟨areaIndex (0,6,8),true,(1043/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 6,7,9, true⟩,[81, 109, 0, 137, 9, 4, 24],⟨areaIndex (6,7,9),true,(129083/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[78, 14, 15, 129, 6, 9, 7],⟨areaIndex (1,8,9),true,(6293/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,0,1, true⟩,[75, 92, 4, 20, 85, 84],⟨areaIndex (0,1,8),false,(9871/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,7), 6,1,8, true⟩,[74, 2, 126, 127, 0, 6, 1],⟨areaIndex (1,6,8),false,(8239/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,6,8),false,(8239/100000)⟩, ⟨areaIndex (0,1,8),false,(9871/31250)⟩, ⟨areaIndex (1,8,9),true,(6293/20000)⟩,
   ⟨areaIndex (6,7,9),true,(129083/500000)⟩, ⟨areaIndex (0,6,8),true,(1043/10000)⟩, ⟨areaIndex (1,6,7),true,(140507/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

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
  exact false_of_endpoints (l := 113) (u := 0)
    (index := areaIndex (1,6,8)) (low := (93/1000))
    (high := (8239/100000)) hb6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmhlmStage1
